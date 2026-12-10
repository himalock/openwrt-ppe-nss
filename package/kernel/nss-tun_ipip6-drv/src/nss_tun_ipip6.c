// SPDX-License-Identifier: GPL-2.0-only
/*
 * nss-tun-ipip6-drv — NSS IPIP6 (IPv4-in-IPv6) tunnel offload.
 *
 * The tunnel lives in its own module. nss-wifi-drv stays the one
 * host driver that owns the NSS core, its rings and its message transport; this
 * module reaches the firmware only through the transport nss-wifi-drv exports
 * (nss_wifi_core_get, nss_msg_send, nss_flow_dyn_alloc/free). For each ip6tnl
 * device it builds the firmware's node pair — an inner encapsulating node and an
 * outer decapsulating node, cross-referenced by sibling_if_num — so the firmware
 * can carry IPv4 inside IPv6 at line rate.
 *
 * The node pair and the create payload follow the vendor NSS tunipip6 ABI
 * (FW 11.4): NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER/OUTER, ENCAP_IF_CREATE
 * to the inner node, DECAP_IF_CREATE to the outer.
 */
#include <linux/module.h>
#include <linux/mutex.h>
#include <linux/spinlock.h>
#include <linux/workqueue.h>
#include <linux/stddef.h>
#include <linux/atomic.h>
#include <linux/ip.h>
#include <linux/jhash.h>
#include <linux/tcp.h>
#include <linux/udp.h>
#include <linux/netfilter_netdev.h>
#include <net/ip.h>
#include <linux/netdevice.h>
#include <linux/notifier.h>
#include <linux/rtnetlink.h>
#include <net/net_namespace.h>
#include <net/ip6_tunnel.h>
#include <net/dst_cache.h>
#include <net/neighbour.h>
#include <net/route.h>
#include <linux/if_bridge.h>
#include <linux/gfp.h>
#include <linux/dma-mapping.h>
#include <linux/etherdevice.h>
#include <linux/if_ether.h>
#include <nss-wifi-drv/nss_transport.h>
#include <linux/debugfs.h>
#include <linux/if_arp.h>
#include <linux/netfilter.h>
#include <linux/rcupdate.h>
#include <linux/seq_file.h>
#include <linux/slab.h>
#include <linux/unaligned.h>
#include <net/flow_offload.h>
#include <net/dsa.h>
#include <net/pkt_cls.h>
#include <net/netfilter/nf_conntrack.h>
#include <net/netfilter/nf_flow_table.h>

#define NSS_TUNIPIP6_FMR_MAX		255

/*
 * [T3-3] Gate for the outer-v6 rule: the v6 rule that gives the firmware
 * the tunnel's outer connection (flow = local v6, proto 4). Without it
 * the decap direction has no v6 CE entry to match — golden holds exactly
 * one such entry per tunnel — and DL stays in software.
 *
 * The tried forms of the outer rule swallowed
 * the tunnel's return traffic and killed DL outright, so the knob stays
 * OFF by default, and with it OFF nothing in this module changes. When
 * ON, the rule is built per tunnel, and only once an inner-v4 rule is
 * installed for that tunnel AND the tunnel's dst_cache is satisfied —
 * the vendor chain (UL traffic through ip6_tunnel populates the cache;
 * only then may the outer rule be created). Turning the knob OFF
 * withdraws every outer rule at once: that is the recovery path if a
 * created rule breaks DL. The setter and the builder live in the [T3-3]
 * block below; they are forward-declared here because the parameter is.
 */
static bool nss_tun_outer_rule = true; /* default ON: build the outer-v6 rule by
	 * vendor. The knob stays as a debug/disarm control (setting it 0 withdraws
	 * the outer rules via nss_tun_outer_disarm_all). */
static int nss_tun_outer_rule_set(const char *val,
				  const struct kernel_param *kp);
static void nss_tun_outer_kick_all(void);
static void nss_tun_outer_disarm_all(void);

static const struct kernel_param_ops nss_tun_outer_rule_ops = {
	.set = nss_tun_outer_rule_set,
	.get = param_get_bool,
};
module_param_cb(tunnel_outer_rule, &nss_tun_outer_rule_ops,
		&nss_tun_outer_rule, 0644);
MODULE_PARM_DESC(tunnel_outer_rule, "build the outer-v6 rule per tunnel once UL has populated its dst_cache (T3-3; default ON; set 0 to withdraw)");

/*
 * [T3-3b] Operator override for a bridged egress, used only when the
 * bridge FDB names no member (learning off in the offload setup, or
 * the entry aged out). The value is the firmware number (DSA index)
 * of the WAN member; it is validated against the bridge's actual DSA
 * members on every attempt, so a stale or wrong value resolves to a
 * skip, never to a rule with a guessed port. 0 (default) is pure
 * automatic resolution. This is operator-supplied board knowledge,
 * like the tunnel endpoints themselves.
 */
static int nss_tun_outer_egress_ifnum;
module_param_named(outer_egress_ifnum, nss_tun_outer_egress_ifnum,
		   int, 0644);
MODULE_PARM_DESC(outer_egress_ifnum, "firmware ifnum of the WAN member when the tunnel egress is a bridge and the FDB names none (T3-3b; 0 = auto)");

/*
 * The firmware ships with default connection tables and refuses host
 * reconfiguration of them (CONN_CFG_RULE answered error 6 — "already
 * configured"; the vendor driver skips the call for exactly this
 * reason). The initialization here predates that knowledge; it is kept
 * behind a parameter so a build without it can be compared on the
 * hardware (the downlink black hole investigation).
 */
static int nss_tun_ce_init_enable = 1;
module_param_named(ce_init, nss_tun_ce_init_enable, int, 0444);
MODULE_PARM_DESC(ce_init, "configure the firmware connection tables at load (1; 0 skips — FW default tables are already configured)");

/* One firmware node pair per tunnel device, kept so NETDEV_DOWN can free it. */
struct nss_tun {
	struct list_head list;
	struct net_device *dev;
	int ifindex;
	int inner;
	int outer;
	struct in6_addr local;	/* tunnel local (B4) v6 — offer matching */
	struct in6_addr remote;	/* tunnel remote (AFTR) v6 */
};

static DEFINE_MUTEX(nss_tun_lock);
static LIST_HEAD(nss_tun_list);

static struct nss_tun *nss_tun_find(struct net_device *dev)
{
	struct nss_tun *t;

	list_for_each_entry(t, &nss_tun_list, list)
		if (t->dev == dev)
			return t;
	return NULL;
}

/* Build { cmn header + create payload } and send it to one node. nss_msg_send
 * fills version/len and waits for the firmware's answer.
 */
static int nss_tun_send_create(struct nss_core *core, int if_num, u32 type,
			       const struct nss_tunipip6_create_msg *create)
{
	struct {
		struct nss_cmn_msg cm;
		struct nss_tunipip6_create_msg tun;
	} msg = {};

	msg.cm.interface = if_num;
	msg.cm.type = type;
	msg.tun = *create;
	return nss_msg_send(core, &msg, sizeof(msg));
}

/* RX callback for the tunnel inner (encap) node. The firmware's
 * decapsulation exception for a flow that has no inner connection entry
 * arrives on the inner node's interface number as bare IP (the firmware
 * already stripped the outer header). nss_data_recv()'s generic Ethernet
 * path would misparse that, so the node's rx callback is registered instead:
 * it routes the inner packet and, mirroring the vendor qca-nss-tunipip6
 * glue's nss_tunipip6_encap_exception(), hands a downlink packet (route not
 * crossing another tunnel) back up the stack with netif_receive_skb(), while
 * an uplink packet whose route still crosses a tunnel is re-encapsulated and
 * transmitted. This is what lets a not-yet-offloaded flow's SYN-ACK reach
 * conntrack and establish.
 */
static void nss_tun_encap_exception(struct net_device *dev, struct sk_buff *skb,
			    struct napi_struct *napi)
{
	const struct net_device_ops *ops = dev->netdev_ops;
	struct netdev_queue *queue;
	struct iphdr *iph;
	struct rtable *rt;
	struct flowi4 fl4 = {};
	int cpu;

	if (unlikely(!pskb_may_pull(skb, sizeof(struct iphdr)))) {
		dev_kfree_skb_any(skb);
		return;
	}
	skb_reset_network_header(skb);
	iph = ip_hdr(skb);
	if (iph->version != IPVERSION) {
		dev_kfree_skb_any(skb);
		return;
	}

	fl4.daddr = iph->daddr;
	rt = ip_route_output_key(&init_net, &fl4);
	if (unlikely(IS_ERR(rt))) {
		dev_kfree_skb_any(skb);
		return;
	}

	if (rt->dst.dev->type != ARPHRD_TUNNEL6) {
		skb->dev = dev;
		skb->protocol = htons(ETH_P_IP);
		skb->pkt_type = PACKET_HOST;
		skb->skb_iif = dev->ifindex;
		skb->ip_summed = CHECKSUM_NONE;
		ip_rt_put(rt);
		netif_receive_skb(skb);
		return;
	}

	skb_dst_drop(skb);
	skb_dst_set(skb, &rt->dst);
	if (!(iph->frag_off & htons(IP_DF)))
		skb->ignore_df = true;
	skb->protocol = htons(ETH_P_IP);
	skb->pkt_type = PACKET_HOST;
	skb->skb_iif = dev->ifindex;
	skb->dev = dev;
	skb->ip_summed = CHECKSUM_NONE;
	cpu = smp_processor_id();
	queue = skb_get_tx_queue(dev, skb);
	HARD_TX_LOCK(dev, queue, cpu);
	if (unlikely(netif_xmit_frozen_or_stopped(queue))) {
		HARD_TX_UNLOCK(dev, queue);
		skb_dst_drop(skb);
		dev_kfree_skb_any(skb);
		return;
	}
	ops->ndo_start_xmit(skb, dev);
	HARD_TX_UNLOCK(dev, queue);
}

static int nss_tun_create(struct net_device *dev)
{
	struct ip6_tnl *tun = netdev_priv(dev);
	struct flowi6 *fl6 = &tun->fl.u.ip6;
	struct nss_tunipip6_create_msg create = {};
	struct nss_core *core = nss_wifi_core_get();
	struct nss_tun *t;
	int i, inner, outer, ret;

	if (!core)
		return -ENODEV;

	inner = nss_flow_dyn_alloc(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER);
	if (inner < 0)
		return inner;
	outer = nss_flow_dyn_alloc(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_OUTER);
	if (outer < 0) {
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER, inner);
		return outer;
	}
	nss_flow_reg_iface(core, inner, dev);
	nss_flow_reg_iface(core, outer, dev);
	nss_flow_reg_rx_cb(core, inner, nss_tun_encap_exception);

	for (i = 0; i < 4; i++) {
		create.saddr[i] = ntohl(fl6->saddr.s6_addr32[i]);
		create.daddr[i] = ntohl(fl6->daddr.s6_addr32[i]);
	}
	create.flowlabel = fl6->flowlabel;
	create.flags = ntohl(tun->parms.flags);
	create.hop_limit = tun->parms.hop_limit;
	create.ttl_inherit = false;
	create.tos_inherit = true;
	create.frag_id_update = false;
	create.fmr_max = NSS_TUNIPIP6_FMR_MAX;

	/* The encapsulating (inner) node is created first, pointing at its outer
	 * sibling; then the decapsulating (outer) node points back at the inner.
	 */
	create.sibling_if_num = outer;
	ret = nss_tun_send_create(core, inner, NSS_TUNIPIP6_TX_ENCAP_IF_CREATE, &create);
	if (ret)
		goto err;
	create.sibling_if_num = inner;
	ret = nss_tun_send_create(core, outer, NSS_TUNIPIP6_TX_DECAP_IF_CREATE, &create);
	if (ret)
		goto err;

	t = kzalloc(sizeof(*t), GFP_KERNEL);
	if (!t) {
		ret = -ENOMEM;
		goto err;
	}
	t->dev = dev;
	t->ifindex = dev->ifindex;
	t->inner = inner;
	t->outer = outer;
	t->local = fl6->saddr;
	t->remote = fl6->daddr;
	dev_hold(dev);
	mutex_lock(&nss_tun_lock);
	list_add(&t->list, &nss_tun_list);
	mutex_unlock(&nss_tun_lock);
	netdev_info(dev, "nss tunipip6 nodes built: inner %d outer %d\n", inner, outer);
	return 0;

err:
	nss_flow_reg_rx_cb(core, inner, NULL);
	nss_flow_unreg_iface(core, inner);
	nss_flow_unreg_iface(core, outer);
	nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_OUTER, outer);
	nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER, inner);
	return ret;
}

/* Defined with the rule table below: withdraw every installed rule that
 * points at the tunnel on @ifindex, so no rule outlives the firmware nodes
 * it names. Called before the nodes are freed.
 */
static void nss_tun_rules_withdraw_tun(int ifindex);

/* [T3-3] Defined in the [T3-3] block below: withdraw (and drop the record
 * of) the outer-v6 rule of the tunnel on @ifindex. The caller of
 * nss_tun_rules_withdraw_tun() holds the rule lock, and so does this.
 * nss_tun_dir_ifnum() is defined with the flow backend further down; the
 * outer rule's egress resolution uses it too.
 */
static void nss_tun_outer_withdraw_tun(int ifindex);
static void nss_tun_outer_withdraw_all(void);
static int nss_tun_dir_ifnum(int ifindex, int *ifnum, u32 *mtu);

/* Free an entry already removed from the list, with its firmware nodes.
 * nss_tun_free() below used to hand the device back to itself after
 * removing it from the list: the re-search found nothing and returned
 * early, leaking the nodes, the dev reference and the entry.
 */
static void nss_tun_destroy(struct nss_tun *t)
{
	struct nss_core *core = nss_wifi_core_get();

	if (core) {
		nss_flow_reg_rx_cb(core, t->inner, NULL);
		nss_flow_unreg_iface(core, t->inner);
		nss_flow_unreg_iface(core, t->outer);
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_OUTER, t->outer);
		nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_TUNIPIP6_INNER, t->inner);
	}
	dev_put(t->dev);
	kfree(t);
}

static void nss_tun_free(struct net_device *dev)
{
	struct nss_tun *t;

	mutex_lock(&nss_tun_lock);
	t = nss_tun_find(dev);
	if (t)
		list_del(&t->list);
	mutex_unlock(&nss_tun_lock);

	if (!t)
		return;

	/* The tunnel is going away: pull its rules first, while the nodes
	 * they name still exist. The flowtable will also send DESTROY for
	 * these flows; by then the entries are already gone, which is fine.
	 */
	nss_tun_rules_withdraw_tun(t->ifindex);
	nss_tun_destroy(t);
}

/* [PS] forward declarations. The shuttle gate, params and helpers are used
 * by the netdev notifier and the rule install/withdraw paths below, ahead
 * of their definitions in the [PS] block; declare them here so those uses
 * compile. The three variables are defined here (the notifier reads them);
 * their module_param macros and the function definitions stay in the [PS]
 * block further down.
 */
struct nss_tun_rule;
static bool nss_tun_ps_enable;
static char *nss_tun_ps_lan_dev = "br-lan";
static char *nss_tun_ps_wan_dev = "wan";
static int nss_tun_ps_apply(bool enable);
static void nss_tun_ps_install(struct nss_tun_rule *r);
static void nss_tun_ps_remove(struct nss_tun_rule *r);

static int nss_tun_netdev_event(struct notifier_block *nb, unsigned long event,
			    void *ptr)
{
	struct net_device *dev = netdev_notifier_info_to_dev(ptr);

	/* [PS]: (re)arm the shuttle when the LAN bridge comes up, and
	 * retry a pending pair allocation when a tunnel comes up. A
	 * bridge going down takes the shuttle down with it; the pair is
	 * freed and re-allocated on the next UP.
	 */
	if (READ_ONCE(nss_tun_ps_enable)) {
		const char *lan_name = READ_ONCE(nss_tun_ps_lan_dev);

		if (lan_name && !strcmp(dev->name, lan_name)) {
			if (event == NETDEV_UP || event == NETDEV_REGISTER)
				nss_tun_ps_apply(true);
			else if (event == NETDEV_DOWN ||
				 event == NETDEV_UNREGISTER)
				nss_tun_ps_apply(false);
		} else if (dev->type == ARPHRD_TUNNEL6 &&
			   event == NETDEV_UP) {
			nss_tun_ps_apply(true);
		}
	}

	if (dev->type != ARPHRD_TUNNEL6)
		return NOTIFY_DONE;

	if (event == NETDEV_UP)
		nss_tun_create(dev);
	else if (event == NETDEV_DOWN)
		nss_tun_free(dev);

	return NOTIFY_DONE;
}

static struct notifier_block nss_tun_nb = {
	.notifier_call = nss_tun_netdev_event,
};

/*
 * NSS FW connection-engine (CE) init - FW 11.4 ABI, from the vendor
 * qca-nss-drv (nss_ipv4.h / nss_ipv6.h). The firmware only accelerates routed
 * connections once the connection entry (CE) and connection match entry (CME)
 * tables exist; without them the tunipip6 nodes are created but nothing
 * carries (flows bounce with TCP_NO_ICME / exception 9). Run once per family
 * at load, idempotent, never freed.
 * Type numbers and payload layout mirror the vendor byte for byte.
 */
#define NSS_CE_CONN_TABLE_SIZE_MSG	10
#define NSS_CE_CONN_CFG_RULE_MSG	5
#define NSS_CE_NUM_CONN_REQUEST		1024
/* Interface numbers the firmware dispatches on (nss-wifi-drv nss_drv.h):
 * NSS_SPECIAL_IF_START(156) + 5 (IPv4) / + 7 (IPv6).
 */
#define NSS_CE_IPV4_IF_NUM			161
#define NSS_CE_IPV6_IF_NUM			163

struct nss_conn_table_size_msg {
	__be32 num_conn;
	__be32 ce_table_size;
	__be32 cme_table_size;
};

struct nss_conn_cfg_rule_msg {
	__be32 num_conn;
	__be32 ce_mem;
	__be32 cme_mem;
};

struct nss_conn_table_size_xact {
	struct nss_cmn_msg cm;
	struct nss_conn_table_size_msg size;
};

struct nss_conn_cfg_rule_xact {
	struct nss_cmn_msg cm;
	struct nss_conn_cfg_rule_msg cfg;
};

/* The tables outlive the module on purpose (the firmware DMA's them); keep
 * the handles so a later move to the core (ADR-005) can take them over.
 * The DMA addresses and sizes are kept for the [N4-2] debugfs dump: the
 * question it answers is whether the firmware writes connection entries
 * into the tables at all, which the host cannot see any other way.
 */
static void *nss_tun_ce_mem[2];
static void *nss_tun_cme_mem[2];
static dma_addr_t nss_tun_ce_dma[2], nss_tun_cme_dma[2];
static u32 nss_tun_ce_size[2], nss_tun_cme_size[2];

static int nss_tun_ce_init_family(struct nss_core *core, int if_num, int slot,
				  const char *name)
{
	struct device *dev = nss_wifi_dev_get();
	struct nss_conn_table_size_xact size = {};
	struct nss_conn_cfg_rule_xact cfg = {};
	void *ce_mem, *cme_mem;
	dma_addr_t ce_dma, cme_dma;
	unsigned long ce_order, cme_order;
	u32 ce_size, cme_size, num_conn = NSS_CE_NUM_CONN_REQUEST;
	int ret;

	if (!dev)
		return -ENODEV;
	if (nss_tun_ce_mem[slot])		/* idempotent: one shot per family */
		return -EALREADY;

	/* type 10: how large must the CE/CME tables be for NSS_CE_NUM_CONN? */
	size.cm.interface = if_num;
	size.cm.type = NSS_CE_CONN_TABLE_SIZE_MSG;
	size.size.num_conn = htonl(NSS_CE_NUM_CONN_REQUEST);
	ret = nss_msg_send(core, &size, sizeof(size));
	if (ret)
		return ret;
	ce_size = ntohl(size.size.ce_table_size);
	cme_size = ntohl(size.size.cme_table_size);
	/* The vendor carries the count the firmware answered with into the
	 * configuration message (nss_ipv4_update_conn_count_callback reads
	 * num_conn back from the size answer); do the same, so a count the
	 * firmware adjusted is used rather than silently overwritten by the
	 * requested one.
	 */
	if (ntohl(size.size.num_conn))
		num_conn = ntohl(size.size.num_conn);
	if (!ce_size || !cme_size)
		return -EINVAL;

	ce_order = get_order(ce_size);
	cme_order = get_order(cme_size);
	ce_mem = (void *)__get_free_pages(GFP_KERNEL | __GFP_ZERO, ce_order);
	cme_mem = (void *)__get_free_pages(GFP_KERNEL | __GFP_ZERO, cme_order);
	if (!ce_mem || !cme_mem) {
		ret = -ENOMEM;
		goto err_pages;
	}

	ce_dma = dma_map_single(dev, ce_mem, ce_size, DMA_TO_DEVICE);
	cme_dma = dma_map_single(dev, cme_mem, cme_size, DMA_TO_DEVICE);
	if (dma_mapping_error(dev, ce_dma) || dma_mapping_error(dev, cme_dma)) {
		ret = -EIO;
		goto err_unmap;
	}

	/* type 5: register the tables with the firmware. */
	cfg.cm.interface = if_num;
	cfg.cm.type = NSS_CE_CONN_CFG_RULE_MSG;
	cfg.cfg.num_conn = htonl(num_conn);
	cfg.cfg.ce_mem = (__force __be32)(unsigned int)ce_dma;
	cfg.cfg.cme_mem = (__force __be32)(unsigned int)cme_dma;
	ret = nss_msg_send(core, &cfg, sizeof(cfg));
	if (ret)
		goto err_unmap;

	nss_tun_ce_mem[slot] = ce_mem;
	nss_tun_cme_mem[slot] = cme_mem;
	nss_tun_ce_dma[slot] = ce_dma;
	nss_tun_cme_dma[slot] = cme_dma;
	nss_tun_ce_size[slot] = ce_size;
	nss_tun_cme_size[slot] = cme_size;
	pr_info("nss-tun-ipip6: %s CE init: %u conn (asked %u), ce %u B, cme %u B, ce dma %pad\n",
		name, num_conn, NSS_CE_NUM_CONN_REQUEST, ce_size, cme_size,
		&ce_dma);
	return 0;

err_unmap:
	dma_unmap_single(dev, ce_dma, ce_size, DMA_TO_DEVICE);
	dma_unmap_single(dev, cme_dma, cme_size, DMA_TO_DEVICE);
err_pages:
	if (ce_mem)
		free_pages((unsigned long)ce_mem, ce_order);
	if (cme_mem)
		free_pages((unsigned long)cme_mem, cme_order);
	return ret;
}

static void nss_tun_ce_init(void)
{
	struct nss_core *core = nss_wifi_core_get();

	if (!core)
		return;
	nss_tun_ce_init_family(core, NSS_CE_IPV4_IF_NUM, 0, "ipv4");
	nss_tun_ce_init_family(core, NSS_CE_IPV6_IF_NUM, 1, "ipv6");
}

/*
 * [N4-2] Connection inquiry — the vendor's probe for "does the firmware
 * have a connection entry for this tuple" (nss_ipv4_conn_inquiry,
 * NSS_IPV4_TX_CONN_CFG_INQUIRY_MSG, type 9). The rules are accepted by
 * the firmware yet the registered CE/CME tables stay empty, so the
 * question is whether the connection engine knows the rule at all. Sent
 * on demand (debugfs "inq", write 1) for the most recently created
 * rule; the answer lands in the same buffer and is kept in a small ring
 * for reading back. The tuple words are the host-order ones the create
 * message carried.
 */
#define NSS_CE_CONN_INQUIRY_MSG	9

struct nss_tun_inq_rec {
	u32 rc;		/* the send's return */
	u32 resp;	/* cm.response of the answer */
	u32 error;	/* cm.error of the answer */
	u32 words[20];	/* answer payload, first 20 words */
	u32 sent[20];	/* what the request carried, first 20 words */
};

static struct nss_tun_inq_rec nss_tun_inq_ring[8];
static unsigned int nss_tun_inq_next;
static struct nss_ipv4_rule_create_msg nss_tun_inq_last;
static bool nss_tun_inq_last_valid;
static bool nss_tun_inq_done;

static void nss_tun_inq_do(struct nss_core *core)
{
	struct nss_ipv4_msg *m;
	struct nss_tun_inq_rec *rec;
	int i;

	m = kzalloc(sizeof(*m), GFP_KERNEL);
	if (!m)
		return;
	memcpy(&m->msg.rule_create, &nss_tun_inq_last,
	       sizeof(nss_tun_inq_last));
	m->cm.interface = NSS_CE_IPV4_IF_NUM;
	m->cm.type = NSS_CE_CONN_INQUIRY_MSG;

	rec = &nss_tun_inq_ring[nss_tun_inq_next];
	nss_tun_inq_next = (nss_tun_inq_next + 1) % ARRAY_SIZE(nss_tun_inq_ring);
	memset(rec, 0, sizeof(*rec));
	for (i = 0; i < 20; i++)
		rec->sent[i] = ((const u32 *)&m->msg.rule_create)[i];

	rec->rc = nss_msg_send_quiet(core, m,
				     offsetof(struct nss_ipv4_msg, msg) +
				     sizeof(m->msg.rule_create));
	rec->resp = m->cm.response;
	rec->error = m->cm.error;
	for (i = 0; i < 20; i++)
		rec->words[i] = ((const u32 *)&m->msg.rule_create)[i];

	pr_info("nss-tun-ipip6: inquiry rc %d resp %u error %u tuple %08x:%08x -> %08x:%08x proto %u\n",
		rec->rc, rec->resp, rec->error,
		m->msg.rule_create.tuple.flow_ip,
		m->msg.rule_create.tuple.flow_ident,
		m->msg.rule_create.tuple.return_ip,
		m->msg.rule_create.tuple.return_ident,
		m->msg.rule_create.tuple.protocol);
	kfree(m);
}

/*
 * [T3-2] Inner-v4 rule — the ECM-equivalent, built here in the tunnel module.
 *
 * nss_flow_replace() refuses every tunnel flow three times over (not-ours,
 * no ifnum for the tunnel, tunnel encap action), so the inner-v4 rule is
 * built here from the conntrack entry, mirroring nss_flow_send_v4()
 * (nss-wifi-drv nss_flow.c:708-845) and the golden reconstruction
 * (ECM qca-nss-ecm 30fbfa4).
 *
 * Interface numbers (Part 1: vendor ECM, qca-nss-ecm 30fbfa4):
 * ecm_nss_ported_ipv4_connection_accelerate() (frontends/nss/
 * ecm_nss_ported_ipv4.c L749-845) fills the rule from the connection's two
 * interface hierarchies: flow_interface_num is the ae id of the first
 * (innermost, wire-facing) interface of the FROM hierarchy, and
 * return_interface_num the first of the TO hierarchy; the nexthops are the
 * ae ids of the last (outermost) interfaces of each hierarchy (L806-812).
 * ecm_interface_heirarchy_construct() (ecm_interface.c L9750-9812) walks
 * from the outermost logical device down to the wire, but stops at a
 * tunnel: for ARPHRD_TUNNEL6 the next-device step is an unimplemented
 * TODO (L10588-10596), so the TO hierarchy of a MAP-E flow is the single
 * entry [ipip6-wan2 TUNIPIP6]. That entry's ae id is the dynamic node
 * number for the netdev and type (ecm_nss_common.h L166-208 ->
 * nss_cmn_get_interface_number_by_dev_and_type()), i.e. the inner node
 * (41 here, 36 on golden) — not the static NSS_TUNIPIP6_INTERFACE (23).
 * So for the MAP-E inner-v4 rule:
 *   flow_interface_num   = LAN port ifnum (FROM first; lan1 = 6 here)
 *   return_interface_num = inner node ifnum (TO first and only entry)
 *   flow_nexthop         = flow_interface_num (nss_flow_send_v4's rule: a
 *                          zero nexthop names interface 0, so the nexthop
 *                          repeats the connection rule's interfaces. ECM
 *                          would put the FROM hierarchy's outermost entry
 *                          here — lan1 if the hierarchy is single-entry,
 *                          br-lan if it includes the bridge — and br-lan
 *                          has no NSS number in this driver, so the lan1
 *                          value is the only expressible one.)
 *   return_nexthop       = return_interface_num
 * The first candidate (flow_interface_num = inner node) is
 * therefore refuted by the ECM source; it is kept in nss_tun_rule_v4() as a
 * one-line switch, to be tried only if the primary form is refused or does
 * not carry, one field at a time.
 *
 * MACs: flow_mac is the REPLY direction's rewritten dst MAC (the LAN host),
 * return_mac the ORIGINAL direction's (the TO-side / WAN next-hop MAC).
 * That is nss_flow_send_v4's assignment, and it is also ECM's: flow_mac is
 * the FROM node address, return_mac the TO node address, which for an
 * EGRESS_NAT (SNAT) connection ECM overwrites with the TO-side MAC.
 * No separate overwrite is needed here; the ORIGINAL
 * direction's mangle already carries the post-NAT next-hop MAC.
 *
 * The rule is one per connection, keyed by the conntrack entry. Each
 * direction's offer fills its own half (seen bitmask); only when both are
 * seen (seen == 0x3, as in the vendor conn install) is the rule sent.
 * A refresh that changes a direction's MAC or ifnum re-sends the create
 * (no withdraw first: if the create then fails, the old rule is still in
 * the firmware and the flow keeps working, only with the stale next hop).
 * FLOW_CLS_DESTROY sends the destroy and drops the entry; the first destroy
 * takes it down and the second finds nothing.
 *
 * What is NOT here: any change to nss_flow_replace() — it keeps refusing
 * tunnel flows, so no flow is ever claimed twice. The outer-v6 rule is
 * T3-3, in its own block below: it is built per tunnel (not from offers)
 * behind the tunnel_outer_rule knob, default OFF.
 */

#define NSS_TUN_VLAN_NONE			0xfff /* nss_flow.c NSS_FLOW_VLAN_NONE; not exported */

struct nss_tun_dir {
	bool seen;
	int ifnum;
	u32 mtu;
	u8 mac[ETH_ALEN];
};

struct nss_tun_rule {
	struct list_head list;
	struct hlist_node hnode;	/* [CE] tuple hash index (nss_tun_rule_hash) */
	u32 gen;			/* [CE] creation generation (stale-FLUSH guard) */
	struct nf_conn *ct;		/* key: one entry per connection */
	struct flow_offload *flow;	/* DESTROY lookup when flow->ct is NULL */
	int tun_ifindex;		/* the managed tunnel carrying it */
	int inner;			/* that tunnel's inner node ifnum */
	struct nss_tun_dir dir[FLOW_OFFLOAD_DIR_MAX];
	u8 seen;			/* BIT(dir) per direction seen */
	u8 protocol;
	u32 priority;
	bool installed;
	bool fw_gone;			/* [CE] firmware dropped the entry (walk saw FLUSH/EVICT) */
	unsigned long lastused;		/* [CE] jiffies of the last connection-engine walk touch */
	u32 rx_pkts, tx_pkts;		/* [CE] packets the firmware carried for this rule */
	u64 rx_bytes, tx_bytes;		/* [CE] bytes the firmware carried for this rule */
	struct nss_ipv4_5tuple tuple;	/* stored at create; destroy reuses it */
};

static LIST_HEAD(nss_tun_rules);
/* [CE] Rules are indexed by their 5-tuple so the connection-engine walk
 * finds a rule without scanning the list (one bucket per hash).
 */
#define NSS_TUN_RULE_HASH_BITS	10
static struct hlist_head nss_tun_rule_hash[1 << NSS_TUN_RULE_HASH_BITS];
static u32 nss_tun_rule_gen;
static DEFINE_MUTEX(nss_tun_rule_lock);
static u32 nss_tun_rule_pushed, nss_tun_rule_failed;

/*
 * [CE] Connection-engine walk — the golden model's steady state.
 *
 * The firmware holds one connection entry (CE) per offloaded connection and
 * drops it on the terminal event (or ages it out). The host learns nothing by
 * sitting still: it must page the CE table — CONN_STATS_SYNC_MANY (type 7),
 * index/size in, next/count/conn_sync[] out — to see which entries the
 * firmware still holds, refresh their liveness, and collect the statistics.
 * One walk serves every connection, so a single delayed work does it for all
 * the tunnel rules. This is the piece the vendor stack runs at ~21 ms and
 * this tree was missing: without it the host never sees
 * the firmware's view, so it tears rules down on its own schedule and the
 * DESTROY that follows lands after the firmware already flushed the entry
 * (the error-5 misses).
 *
 * Each record is matched to a rule by its 5-tuple. A record that still carries
 * traffic refreshes the rule (the host-side counterpart of the firmware's
 * defunct-timer touch) and banks its counters; a record flagged FLUSH/EVICT is
 * the firmware saying the entry is gone, which retires the rule's installed
 * flag so the next offer re-establishes it instead of trusting a stale rule.
 *
 * The walk is read-only against the data path: it never changes what the
 * firmware carries, it only observes. Gated by the ce_walk knob.
 */
#define NSS_TUN_WALK_BUF	1984	/* == nss-wifi-drv NSS_EMPTY_BUFFER_SIZE */
#define NSS_TUN_WALK_ROUNDS	8

static int nss_tun_ce_walk_enable = 1;
module_param_named(ce_walk, nss_tun_ce_walk_enable, int, 0644);
MODULE_PARM_DESC(ce_walk, "page the firmware CE table (CONN_STATS_SYNC_MANY) to observe tunnel rules (1)");

static int nss_tun_walk_period_ms = 100;
module_param_named(ce_walk_period_ms, nss_tun_walk_period_ms, int, 0644);
MODULE_PARM_DESC(ce_walk_period_ms, "interval between CE table walks, ms");

static int nss_tun_destroy_defer = 1;
module_param_named(destroy_defer, nss_tun_destroy_defer, int, 0644);
MODULE_PARM_DESC(destroy_defer, "1 (default, golden model): drop the rule on teardown without sending DESTROY_RULE and let the firmware age the CE out; 0: send the destroy on every teardown");

static u64 nss_tun_walk_req, nss_tun_walk_rec, nss_tun_walk_touch,
	nss_tun_walk_gone, nss_tun_walk_miss, nss_tun_walk_err,
	nss_tun_walk_stale;
static unsigned int nss_tun_walk_err_streak;
#define NSS_TUN_WALK_BACKOFF_MAX	16
static u16 nss_tun_walk_index;
static struct delayed_work nss_tun_walk_work;
/* [CE] The walk gets its own workqueue (it does blocking firmware
 * round-trips; the shared power-efficient queue would couple it to unrelated
 * work) and one preallocated message buffer (no per-cycle allocation).
 */
static struct workqueue_struct *nss_tun_walk_wq;
static struct nss_ipv4_msg *nss_tun_walk_buf;
static u32 nss_tun_walk_start_gen;

/* [CE] Bucket for a rule's (or a firmware record's) 5-tuple. */
static u32 nss_tun_tuple_hash5(u32 flow_ip, u32 flow_ident, u32 return_ip,
			       u32 return_ident, u8 protocol)
{
	u32 key[5];

	key[0] = flow_ip;
	key[1] = flow_ident;
	key[2] = return_ip;
	key[3] = return_ident;
	key[4] = protocol;
	return jhash(key, sizeof(key), 0) & (ARRAY_SIZE(nss_tun_rule_hash) - 1);
}

/* [CE] Fill the rule's tuple from the conntrack entry, the same host-endian
 * words the create message uses. Caller holds rule_lock and has set
 * r->protocol.
 */
static void nss_tun_rule_set_tuple(struct nss_tun_rule *r, struct nf_conn *ct)
{
	const struct nf_conntrack_tuple *o =
		&ct->tuplehash[IP_CT_DIR_ORIGINAL].tuple;

	r->tuple.flow_ip = ntohl(o->src.u3.ip);
	r->tuple.flow_ident = ntohs(o->src.u.all);
	r->tuple.return_ip = ntohl(o->dst.u3.ip);
	r->tuple.return_ident = ntohs(o->dst.u.all);
	r->tuple.protocol = r->protocol;
}

/* Match one firmware record against the rule hash. Caller holds rule_lock. */
static void nss_tun_walk_mark(const struct nss_ipv4_conn_sync *s)
{
	struct nss_tun_rule *r;

	hlist_for_each_entry(r,
		&nss_tun_rule_hash[nss_tun_tuple_hash5(s->flow_ip,
							s->flow_ident,
							s->return_ip,
							s->return_ident,
							s->protocol)],
		hnode) {
		if (r->tuple.flow_ip != s->flow_ip ||
		    r->tuple.flow_ident != s->flow_ident ||
		    r->tuple.return_ip != s->return_ip ||
		    r->tuple.return_ident != s->return_ident ||
		    r->tuple.protocol != s->protocol)
			continue;

		if (s->reason == NSS_IPV4_RULE_SYNC_REASON_FLUSH ||
		    s->reason == NSS_IPV4_RULE_SYNC_REASON_EVICT) {
			/* [CE] A FLUSH/EVICT whose tuple rule is newer than
			 * this walk belongs to an earlier connection that
			 * reused the tuple: marking it would drop a live
			 * rule, so count it and leave the rule alone.
			 */
			if (r->gen > nss_tun_walk_start_gen) {
				nss_tun_walk_stale++;
				return;
			}
			nss_tun_walk_gone++;
			r->fw_gone = true;
			r->installed = false;
		} else {
			nss_tun_walk_touch++;
			r->fw_gone = false;
			r->lastused = jiffies;
			r->rx_pkts += s->flow_rx_packet_count +
				      s->return_rx_packet_count;
			r->tx_pkts += s->flow_tx_packet_count +
				      s->return_tx_packet_count;
			r->rx_bytes += s->flow_rx_byte_count +
				       s->return_rx_byte_count;
			r->tx_bytes += s->flow_tx_byte_count +
				       s->return_tx_byte_count;
		}
		return;
	}
	nss_tun_walk_miss++;
}

/* [CE] Requeue delay: after a failed transact, wait proportionally longer
 * (capped) so a sick firmware is not hammered every period.
 */
static unsigned long nss_tun_walk_backoff_delay(void)
{
	unsigned long ms = READ_ONCE(nss_tun_walk_period_ms);
	unsigned int streak = nss_tun_walk_err_streak;

	if (streak) {
		unsigned int mult = streak + 1;

		if (mult > NSS_TUN_WALK_BACKOFF_MAX)
			mult = NSS_TUN_WALK_BACKOFF_MAX;
		ms *= mult;
	}
	return msecs_to_jiffies(ms);
}

static void nss_tun_walk_fn(struct work_struct *work)
{
	struct nss_core *core = nss_wifi_core_get();
	struct nss_ipv4_msg *m;
	struct nss_ipv4_conn_sync_many_msg *s;
	bool has_rules;
	int rounds = NSS_TUN_WALK_ROUNDS, i;

	mutex_lock(&nss_tun_rule_lock);
	has_rules = !list_empty(&nss_tun_rules);
	mutex_unlock(&nss_tun_rule_lock);

	/* Nothing to observe: stop, and let the next rule kick it again. */
	if (!has_rules || !READ_ONCE(nss_tun_ce_walk_enable))
		return;

	/* [CE] Generation at walk start: a FLUSH/EVICT record for a tuple
	 * whose rule is newer than this belongs to an earlier connection.
	 */
	nss_tun_walk_start_gen = nss_tun_rule_gen;

	m = nss_tun_walk_buf;
	if (m) {
		s = &m->msg.conn_stats_many;
		do {
			memset(&m->cm, 0, sizeof(m->cm) + sizeof(*s));
			m->cm.interface = NSS_CE_IPV4_IF_NUM;
			m->cm.type = NSS_IPV4_TX_CONN_STATS_SYNC_MANY_MSG;
			s->index = nss_tun_walk_index;
			s->size = NSS_TUN_WALK_BUF;
			nss_tun_walk_req++;
			if (nss_msg_transact(core, m,
					     offsetof(struct nss_ipv4_msg, msg) +
					     sizeof(*s), NSS_TUN_WALK_BUF)) {
				nss_tun_walk_err++;
				nss_tun_walk_err_streak++;
				break;
			}
			nss_tun_walk_err_streak = 0;
			mutex_lock(&nss_tun_rule_lock);
			for (i = 0;
			     i < s->count &&
			     offsetof(struct nss_ipv4_msg, msg) + sizeof(*s) +
			     (i + 1) * sizeof(s->conn_sync[0]) <= NSS_TUN_WALK_BUF;
			     i++) {
				nss_tun_walk_rec++;
				nss_tun_walk_mark(&s->conn_sync[i]);
			}
			mutex_unlock(&nss_tun_rule_lock);
			nss_tun_walk_index = s->next;
		} while (nss_tun_walk_index && --rounds);
	}

	if (READ_ONCE(nss_tun_ce_walk_enable))
		queue_delayed_work(nss_tun_walk_wq, &nss_tun_walk_work,
				   nss_tun_walk_backoff_delay());
}

/* Start the walk if it is not already pending. Called when a rule lands. */
static void nss_tun_walk_kick(void)
{
	if (READ_ONCE(nss_tun_ce_walk_enable))
		queue_delayed_work(nss_tun_walk_wq, &nss_tun_walk_work,
				   nss_tun_walk_backoff_delay());
}

/* rule_lock is held across the firmware round-trip on every path that sends
 * a rule message, so a destroy for a connection can never overtake a create
 * for the same connection: both go through the one serialized message
 * transport, in the order they were sent.
 */

static void nss_tun_mac(u16 out[3], const u8 *mac)
{
	memcpy(out, mac, ETH_ALEN);
}

/* The inner node number of the managed tunnel on @ifindex, or -ENODEV. */
static int nss_tun_inner_of(int ifindex)
{
	struct nss_tun *t;
	int inner = -ENODEV;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list) {
		if (t->ifindex == ifindex) {
			inner = t->inner;
			break;
		}
	}
	mutex_unlock(&nss_tun_lock);
	return inner;
}

/* Identify the managed tunnel a flow rides, from the tunnel information the
 * kernel records in the flowtuple. The flowtable walks the egress path of a
 * flow; when that path crosses an ip6tnl tunnel it stores the tunnel's v6
 * endpoints and inner protocol in the tuple of the direction whose egress
 * crossed it, and counts them in tun_num. For a DS-Lite inner-v4 connection
 * that is the reply tuple — the tuple's iifidx/oifidx name the underlay
 * device (the bridge port below the tunnel), never the tunnel itself, so the
 * interface indexes cannot be used to find the tunnel. Match the endpoints
 * against the managed tunnels, in both orders (the kernel stores them
 * swapped). Returns the matched tunnel's inner node ifnum, or -ENODEV.
 */
static int nss_tun_inner_by_tun(const struct flow_offload_tunnel *tun,
				int *tun_ifindex)
{
	struct nss_tun *t;
	int inner = -ENODEV;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list) {
		bool hit = ipv6_addr_equal(&tun->src_v6, &t->local) &&
			   ipv6_addr_equal(&tun->dst_v6, &t->remote);

		if (!hit)
			hit = ipv6_addr_equal(&tun->src_v6, &t->remote) &&
			      ipv6_addr_equal(&tun->dst_v6, &t->local);
		if (hit) {
			inner = t->inner;
			if (tun_ifindex)
				*tun_ifindex = t->ifindex;
			break;
		}
	}
	mutex_unlock(&nss_tun_lock);

	return inner;
}

static struct nss_tun_rule *nss_tun_rule_find(struct nf_conn *ct)
{
	struct nss_tun_rule *r;

	list_for_each_entry(r, &nss_tun_rules, list)
		if (r->ct == ct)
			return r;
	return NULL;
}

static struct nss_tun_rule *nss_tun_rule_find_flow(struct flow_offload *flow)
{
	struct nss_tun_rule *r;

	list_for_each_entry(r, &nss_tun_rules, list)
		if (r->flow == flow)
			return r;
	return NULL;
}

static int nss_tun_rule_v4(struct nss_core *core, struct nss_tun_rule *r,
			   struct nf_conn *ct)
{
	const struct nf_conntrack_tuple *o, *rp;
	struct nss_ipv4_rule_create_msg *c;
	struct nss_ipv4_msg *m;
	int ret;

	m = kzalloc(sizeof(*m), GFP_KERNEL);
	if (!m)
		return -ENOMEM;

	o = &ct->tuplehash[IP_CT_DIR_ORIGINAL].tuple;
	rp = &ct->tuplehash[IP_CT_DIR_REPLY].tuple;
	c = &m->msg.rule_create;

	/* The firmware matches on host-endian words. */
	c->tuple.protocol = r->protocol;
	c->tuple.flow_ip = ntohl(o->src.u3.ip);
	c->tuple.flow_ident = ntohs(o->src.u.all);
	c->tuple.return_ip = ntohl(o->dst.u3.ip);
	c->tuple.return_ident = ntohs(o->dst.u.all);

	/* Translation is what the connection's two tuples differ by: the
	 * reply's destination is where the flow direction is rewritten to,
	 * and the reply's source is where the return direction comes from.
	 * For MAP-E: flow_ip_xlate is the SNAT public address (G4),
	 * return_ip_xlate the address on the far side of the tunnel.
	 */
	c->conn_rule.flow_ip_xlate = ntohl(rp->dst.u3.ip);
	c->conn_rule.flow_ident_xlate = ntohs(rp->dst.u.all);
	c->conn_rule.return_ip_xlate = ntohl(rp->src.u3.ip);
	c->conn_rule.return_ident_xlate = ntohs(rp->src.u.all);

	/* flow_mac is the REPLY direction's dst MAC (the LAN host),
	 * return_mac the ORIGINAL direction's (the TO-side MAC). See the
	 * block comment above: this is also ECM's EGRESS_NAT assignment.
	 */
	nss_tun_mac(c->conn_rule.flow_mac,
		    r->dir[FLOW_OFFLOAD_DIR_REPLY].mac);
	nss_tun_mac(c->conn_rule.return_mac,
		    r->dir[FLOW_OFFLOAD_DIR_ORIGINAL].mac);

	/* Interface numbers: the Part 1 finding. flow_interface_num is the
	 * ORIGINAL direction's ingress — the LAN port. The return interface
	 * is the inner node: the flowtable records the REPLY tuple's iifidx
	 * as the underlay device (the bridge port below the tunnel), never
	 * the tunnel itself, so r->dir[REPLY].ifnum would name the underlay
	 * port, not the tunnel. Use r->inner instead — the inner node
	 * resolved from the tuple's tunnel endpoints (nss_tun_inner_by_tun)
	 * — which is the TO hierarchy's first and only entry, per the ECM
	 * source (block comment above).
	 */
	c->conn_rule.flow_interface_num =
		r->dir[FLOW_OFFLOAD_DIR_ORIGINAL].ifnum;
	/* ONE-LINE SWITCH (first candidate, refuted by the ECM
	 * source — see the block comment above): flow_interface_num =
	 * r->inner. Try it only if the primary form is refused or does not
	 * carry, and only one field at a time.
	 */
	c->conn_rule.return_interface_num = r->inner;
	c->conn_rule.flow_mtu = r->dir[FLOW_OFFLOAD_DIR_ORIGINAL].mtu;
	c->conn_rule.return_mtu = r->dir[FLOW_OFFLOAD_DIR_REPLY].mtu;

	c->vlan_primary_rule.ingress_vlan_tag = NSS_TUN_VLAN_NONE;
	c->vlan_primary_rule.egress_vlan_tag = NSS_TUN_VLAN_NONE;
	c->vlan_secondary_rule.ingress_vlan_tag = NSS_TUN_VLAN_NONE;
	c->vlan_secondary_rule.egress_vlan_tag = NSS_TUN_VLAN_NONE;

	c->qos_rule.flow_qos_tag = r->priority;
	c->qos_rule.return_qos_tag = r->priority;

	/* Left zero the nexthop fields name interface 0 and the frames go
	 * there, so they repeat the connection rule's interfaces.
	 */
	c->nexthop_rule.flow_nexthop = c->conn_rule.flow_interface_num;
	c->nexthop_rule.return_nexthop = c->conn_rule.return_interface_num;

	/* A tunnel flow always crosses a routed boundary (the tunnel is a
	 * routed interface); it is never a bridged flow.
	 */
	c->rule_flags = NSS_IPV4_RULE_CREATE_FLAG_ROUTED;
	c->valid_flags = NSS_IPV4_RULE_CREATE_CONN_VALID |
			 NSS_IPV4_RULE_CREATE_QOS_VALID |
			 NSS_IPV4_RULE_CREATE_NEXTHOP_VALID;

	if (r->protocol == IPPROTO_TCP) {
		spin_lock_bh(&ct->lock);
		c->tcp_rule.flow_window_scale = ct->proto.tcp.seen[IP_CT_DIR_ORIGINAL].td_scale;
		c->tcp_rule.flow_max_window = ct->proto.tcp.seen[IP_CT_DIR_ORIGINAL].td_maxwin;
		c->tcp_rule.flow_end = ct->proto.tcp.seen[IP_CT_DIR_ORIGINAL].td_end;
		c->tcp_rule.flow_max_end = ct->proto.tcp.seen[IP_CT_DIR_ORIGINAL].td_maxend;
		c->tcp_rule.return_window_scale = ct->proto.tcp.seen[IP_CT_DIR_REPLY].td_scale;
		c->tcp_rule.return_max_window = ct->proto.tcp.seen[IP_CT_DIR_REPLY].td_maxwin;
		c->tcp_rule.return_end = ct->proto.tcp.seen[IP_CT_DIR_REPLY].td_end;
		c->tcp_rule.return_max_end = ct->proto.tcp.seen[IP_CT_DIR_REPLY].td_maxend;
		spin_unlock_bh(&ct->lock);
		c->valid_flags |= NSS_IPV4_RULE_CREATE_TCP_VALID;
		/* Both directions are marked liberal when the flow is handed
		 * over, so a window snapshot from before the handoff must
		 * not be enforced against packets it never saw.
		 */
		c->rule_flags |= NSS_IPV4_RULE_CREATE_FLAG_NO_SEQ_CHECK;
	}

	/* The destroy message is built from this tuple, so it never needs
	 * the conntrack entry again.
	 */
	r->tuple = c->tuple;

	/* Keep the last rule for the on-demand connection inquiry
	 * (debugfs "inq"); the caller holds the rule lock.
	 */
	nss_tun_inq_last = *c;
	nss_tun_inq_last_valid = true;

	/* [N4-2] Ask the firmware right away whether the rule it just
	 * accepted produced a connection entry — the rules are accepted
	 * yet the registered tables stay empty, and an inquiry minutes
	 * later could answer for a rule already withdrawn. One shot, so
	 * the normal path pays one extra message.
	 */
	if (!nss_tun_inq_done) {
		nss_tun_inq_done = true;
		nss_tun_inq_do(core);
	}

	/* NSS_INTERFACE_IPV4 (161) from nss_drv.h, which is not installed
	 * for external modules — the same value NSS_CE_IPV4_IF_NUM already
	 * repeats above for the CE messages.
	 */
	m->cm.interface = NSS_CE_IPV4_IF_NUM;
	m->cm.type = NSS_IPV4_TX_CREATE_RULE_MSG;
	ret = nss_msg_send(core, m, offsetof(struct nss_ipv4_msg, msg) +
				    sizeof(*c));
	if (m->cm.error) {
		pr_warn_ratelimited("nss-tun-ipip6: v4 rule refused: error %u proto %u if %d->%d\n",
				    m->cm.error, r->protocol,
				    c->conn_rule.flow_interface_num,
				    c->conn_rule.return_interface_num);
		if (!ret)
			ret = -EIO;
	}
	kfree(m);
	return ret;
}

static int nss_tun_rule_v4_destroy(struct nss_core *core,
				   struct nss_tun_rule *r)
{
	struct nss_ipv4_msg *m;
	int ret;

	m = kzalloc(sizeof(*m), GFP_KERNEL);
	if (!m)
		return -ENOMEM;

	m->cm.interface = NSS_CE_IPV4_IF_NUM;
	m->cm.type = NSS_IPV4_TX_DESTROY_RULE_MSG;
	m->msg.rule_destroy.tuple = r->tuple;
	ret = nss_msg_send(core, m, offsetof(struct nss_ipv4_msg, msg) +
				    sizeof(m->msg.rule_destroy));
	kfree(m);
	return ret;
}

/* [CE] teardowns that dropped the rule without a DESTROY_RULE (destroy_defer) */
static u64 nss_tun_destroy_deferred;

/* Send the destroy for an installed entry and drop it. Caller holds
 * rule_lock. A failed destroy still drops the entry: the firmware is gone,
 * or the rule is already gone with it.
 *
 * [CE] With destroy_defer the DESTROY is not sent at all: the firmware ages
 * the connection entry out on its own (it flushes on the terminal event, so
 * a host DESTROY here would only land after the entry is already gone — the
 * error-5 misses). The rule is dropped locally and the connection-
 * engine walk confirms the firmware's view. Default (0) keeps the old send.
 */
static void __nss_tun_rule_withdraw(struct nss_tun_rule *r)
{
	struct nss_core *core;

	if (r->installed) {
		if (READ_ONCE(nss_tun_destroy_defer)) {
			nss_tun_destroy_deferred++;
		} else {
			core = nss_wifi_core_get();
			if (core)
				nss_tun_rule_v4_destroy(core, r);
		}
		r->installed = false;
	}
	nss_tun_ps_remove(r);
	if (!hlist_unhashed(&r->hnode))
		hlist_del(&r->hnode);
	list_del(&r->list);
	kfree(r);
}

static void nss_tun_rules_withdraw_tun(int ifindex)
{
	struct nss_tun_rule *r, *tmp;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry_safe(r, tmp, &nss_tun_rules, list)
		if (r->tun_ifindex == ifindex)
			__nss_tun_rule_withdraw(r);
	/* [T3-3] The tunnel's outer-v6 rule names the same nodes; it goes
	 * with them, before they are freed.
	 */
	nss_tun_outer_withdraw_tun(ifindex);
	mutex_unlock(&nss_tun_rule_lock);
}

static void nss_tun_rules_withdraw_all(void)
{
	struct nss_tun_rule *r, *tmp;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry_safe(r, tmp, &nss_tun_rules, list)
		__nss_tun_rule_withdraw(r);
	/* [T3-3] Every outer-v6 rule too (records dropped with them). */
	nss_tun_outer_withdraw_all();
	mutex_unlock(&nss_tun_rule_lock);
}

/*
 * [T3-3] Outer-v6 rule — the tunnel's outer connection, built per tunnel.
 *
 * Reverse engineering settled what DL is missing: golden's v6 CE holds
 * exactly one proto-4 entry per tunnel — both directions of the outer
 * tuple in a single entry, no CME pair, completed on the IMEM side —
 * and PPE-NSS never creates the rule that produces it, so a DL packet
 * has nothing to match and decap stays in software. The vendor creates
 * that entry from a rule for the outer connection itself (ECM's
 * non-ported IPv6 path; the only TUNIPIP6-specific act there is
 * clearing QOS_VALID — ecm_nss_non_ported_ipv6.c), so
 * the rule here is per tunnel, not per inner connection, and not built
 * from a flowtable offer: the v6 offers stay refused, as before.
 *
 * Field reconstruction (vendor ECM, qca-nss-ecm 30fbfa4; the generic fill
 * is the same hierarchy logic as T3-2's Part 1):
 *   tuple            proto 4, flow = tunnel local, return = tunnel
 *                    remote, idents 0 (proto 4 has no ports) — exactly
 *                    CE6[0]'s shape.
 *   flow_interface_num   the OUTER (decap) node. The FROM hierarchy of
 *                    the outer connection is the single entry [tunnel]
 *                    (the walk stops at ARPHRD_TUNNEL6), whose ae id is
 *                    the outer node for an IPv6 connection
 *                    (ecm_nss_common.h: ip_version 6 -> TUNIPIP6_OUTER).
 *   return_interface_num the WAN egress port the tunnel's route
 *                    resolves to (a DSA port index here, via
 *                    nss_tun_dir_ifnum()).
 *   nexthop          repeats the interface numbers, as in T3-2 and in
 *                    nss_flow_send_v6().
 *   flow_mac         zero: a TUNIPIP6 node's address is never filled
 *                    (the vendor leaves it empty), and this module never
 *                    gates on a MAC.
 *   return_mac       the resolved next hop's neighbour address, or
 *                    zero while no neighbour is resolved.
 *   flow_mtu         the tunnel device's MTU; return_mtu the egress
 *                    device's MTU (each direction's own, as in T3-2).
 *   rule_flags       ROUTED. valid_flags CONN | NEXTHOP — QOS_VALID is
 *                    the one flag the TUNIPIP6 branch clears, so QoS is
 *                    not claimed and the tags stay zero.
 *
 * Gating (the vendor chain, and the reason this is not built at node
 * creation): the rule is attempted only when the knob is ON, an
 * inner-v4 rule is installed for the tunnel, and the tunnel's
 * dst_cache holds an entry. ip6_tunnel fills that cache only on its
 * transmit path, so a satisfied cache is this module's proof that UL
 * traffic has flowed through the tunnel — the closest in-module signal
 * to "UL carry observed": the firmware's xnode counters live in
 * nss-wifi-drv and are not exported, so the operator arms the knob
 * after seeing them, and these gates then enforce the ordering
 * mechanically. Attempts happen when an inner rule is installed, on
 * every refresh of an installed rule, and when the knob is turned ON;
 * a failed precondition is counted, never sticky — the next attempt
 * re-reads everything. The cache is per-CPU (as in ip6_tunnel itself):
 * an attempt running on a CPU whose slot is empty skips with
 * skip_nodst and a later attempt, on whatever CPU the flowtable work
 * runs, retries.
 *
 * Lifecycle mirrors T3-2: the destroy is sent from the stored tuple,
 * and the rule is withdrawn when the tunnel's inner rules are (tunnel
 * down, block unbind, module exit) and when the knob is turned OFF —
 * the OFF withdraw is the recovery path if a created rule breaks DL
 * (a wrongly-shaped outer rule blackholed DL; turning the
 * knob OFF must always be enough to get software DL back).
 */

enum nss_tun_outer_state {
	NSS_TUN_OUTER_OFF = 0,	/* knob off, or withdrawn */
	NSS_TUN_OUTER_PENDING,	/* knob on, preconditions not yet met */
	NSS_TUN_OUTER_SENT,	/* create sent and the firmware accepted it */
};

struct nss_tun_outer_rec {
	struct list_head list;
	int tun_ifindex;
	int outer;		/* outer node ifnum, as created */
	int wan_ifnum;		/* egress port ifnum, as created */
	int br_ifnum;		/* bridge node ifnum for the return nexthop, -1 */
	u8 state;
	u32 fw_error;		/* cm.error of the last refused create */
	struct nss_ipv6_5tuple tuple;	/* stored at create; destroy reuses it */
	u32 creates, destroys;
	u32 skip_nodst, skip_noegress, skip_notun, skip_fw;
};

/* One record per tunnel that has been attempted, guarded by
 * nss_tun_rule_lock like the rule table it shadows.
 */
static LIST_HEAD(nss_tun_outer_recs);

static const char *const nss_tun_outer_state_name[] = {
	[NSS_TUN_OUTER_OFF]	= "off",
	[NSS_TUN_OUTER_PENDING]	= "pending",
	[NSS_TUN_OUTER_SENT]	= "sent",
};

/* A snapshot of one managed tunnel, taken under nss_tun_lock. The
 * device reference is held so the caller can resolve routes against it
 * after the lock is dropped; the caller dev_put()s it.
 */
struct nss_tun_snap {
	struct net_device *dev;
	int inner, outer;
	struct in6_addr local, remote;
};

static int nss_tun_snapshot(int ifindex, struct nss_tun_snap *s)
{
	struct nss_tun *t;
	int ret = -ENODEV;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list) {
		if (t->ifindex != ifindex)
			continue;
		s->dev = t->dev;
		dev_hold(s->dev);
		s->inner = t->inner;
		s->outer = t->outer;
		s->local = t->local;
		s->remote = t->remote;
		ret = 0;
		break;
	}
	mutex_unlock(&nss_tun_lock);
	return ret;
}

static struct nss_tun_outer_rec *nss_tun_outer_rec_find(int ifindex)
{
	struct nss_tun_outer_rec *rec;

	list_for_each_entry(rec, &nss_tun_outer_recs, list)
		if (rec->tun_ifindex == ifindex)
			return rec;
	return NULL;
}

/* Resolve the tunnel's outer route the way ip6_tunnel itself does: the
 * tunnel's dst_cache, which its transmit path fills and a timeout
 * expires. No fresh route lookup is done here — a cache that UL traffic
 * has not populated is exactly the "not yet" this gate exists to
 * express (the earlier driver's chain: dst_cache empty -> no rule).
 * On success the egress port's firmware number and MTU
 * come from nss_tun_dir_ifnum() — or, when the egress is a bridge, from
 * the bridge FDB fallback below — and the next hop's address from the
 * destination's neighbour, when one is resolved. Returns 0,
 * -EAGAIN (cache empty) or -ENODEV (egress has no firmware number).
 */
/* The WAN-side nexthop names the device above the member port, not the
 * port itself: the golden firmware stores {wan 5 -> nexthop 30} in the
 * outer connection's CME pair, and 30 is the ae id of br-ONU, the TO
 * hierarchy's top — ECM puts the hierarchy's outermost entry there.
 * A bridge has no static NSS number, so give it a BRIDGE
 * dynamic node — the allocation the golden ECM makes for it — and reuse
 * that number for the module's lifetime.
 */
struct nss_tun_br_node {
	int ifindex;
	int ifnum;
};

static struct nss_tun_br_node nss_tun_br_nodes[4];
static DEFINE_MUTEX(nss_tun_br_lock);

static int nss_tun_bridge_ifnum(struct net_device *br)
{
	struct nss_core *core;
	struct nss_tun_br_node *node;
	int ifnum, i;

	if (!br || !netif_is_bridge_master(br))
		return -ENODEV;

	mutex_lock(&nss_tun_br_lock);
	for (i = 0; i < ARRAY_SIZE(nss_tun_br_nodes); i++) {
		node = &nss_tun_br_nodes[i];
		if (node->ifindex == br->ifindex) {
			ifnum = node->ifnum;
			mutex_unlock(&nss_tun_br_lock);
			return ifnum;
		}
	}
	mutex_unlock(&nss_tun_br_lock);

	core = nss_wifi_core_get();
	if (!core)
		return -ENODEV;

	ifnum = nss_flow_dyn_alloc(core, NSS_DYNAMIC_INTERFACE_TYPE_BRIDGE);
	if (ifnum < 0)
		return ifnum;

	mutex_lock(&nss_tun_br_lock);
	for (i = 0; i < ARRAY_SIZE(nss_tun_br_nodes); i++) {
		node = &nss_tun_br_nodes[i];
		if (node->ifindex == br->ifindex) {
			/* Lost the race for this bridge; the other node wins. */
			mutex_unlock(&nss_tun_br_lock);
			pr_warn("nss-tun-ipip6: duplicate bridge node %d for ifindex %d, freeing\n",
				ifnum, br->ifindex);
			nss_flow_dyn_free(core, NSS_DYNAMIC_INTERFACE_TYPE_BRIDGE,
					  ifnum);
			return node->ifnum;
		}
		if (!node->ifindex) {
			node->ifindex = br->ifindex;
			node->ifnum = ifnum;
			mutex_unlock(&nss_tun_br_lock);
			pr_info("nss-tun-ipip6: bridge %s (ifindex %d) got dynamic node %d for the WAN nexthop\n",
				br->name, br->ifindex, ifnum);
			return ifnum;
		}
	}
	mutex_unlock(&nss_tun_br_lock);
	pr_warn("nss-tun-ipip6: bridge node cache full; node %d for ifindex %d stays allocated\n",
		ifnum, br->ifindex);
	return ifnum;
}

/* The bridge's DSA member whose firmware number is @ifnum, or NULL.
 * The operator knob (outer_egress_ifnum) names the WAN member this
 * way; the value must be one of the bridge's actual members, so a
 * stale or wrong value resolves to nothing instead of a guessed port
 * (T3-3b). Caller holds RTNL.
 */
static struct net_device *
nss_tun_bridge_member_for_ifnum(struct net_device *br, int ifnum)
{
	struct net_device *lower;
	struct list_head *iter;

	netdev_for_each_lower_dev(br, lower, iter) {
		struct dsa_port *dp;

		if (!dsa_user_dev_check(lower))
			continue;
		dp = dsa_port_from_netdev(lower);
		if (!IS_ERR(dp) && (int)dp->index == ifnum)
			return lower;
	}
	return NULL;
}

static int nss_tun_outer_resolve(struct net_device *tun_dev,
				 const struct in6_addr *remote,
				 int *wan_ifnum, u32 *wan_mtu,
				 int *br_ifnum, u8 neigh_mac[ETH_ALEN])
{
	struct ip6_tnl *tun = netdev_priv(tun_dev);
	struct dst_entry *dst;
	struct neighbour *neigh;
	struct net_device *egress = NULL;
	int egress_ifindex = -1;
	bool have_mac = false;
	int ret = 0;

	memset(neigh_mac, 0, ETH_ALEN);

	/* dst_cache_get() takes no reference (the per-CPU cache is read
	 * the same way in ip6_tunnel's own transmit path); the values
	 * used are snapshotted under the read lock. The egress device is
	 * held across the lock so the bridge fallback below can use it
	 * after rcu_read_unlock().
	 */
	rcu_read_lock();
	dst = dst_cache_get(&tun->dst_cache);
	if (!dst) {
		ret = -EAGAIN;
		goto out;
	}
	if (dst->dev == tun_dev) {
		ret = -ENODEV;
		goto out;
	}
	egress = dst->dev;
	dev_hold(egress);
	egress_ifindex = egress->ifindex;
	neigh = dst_neigh_lookup(dst, remote);
	if (neigh) {
		neigh_ha_snapshot(neigh_mac, neigh, dst->dev);
		have_mac = true;
		neigh_release(neigh);
	}
out:
	rcu_read_unlock();

	if (ret)
		goto put;

	/* Direct: the egress is a DSA switch port or a managed tunnel,
	 * which nss_tun_dir_ifnum() names directly.
	 */
	if (!nss_tun_dir_ifnum(egress_ifindex, wan_ifnum, wan_mtu))
		goto put;

	/* Fallback: the egress is a bridge (this board tunnels over
	 * br-ONU, which bridges lan2 and wan). The next hop's MAC
	 * identifies the member port through the bridge FDB; that port's
	 * firmware number is the WAN egress. br_fdb_find_port() requires
	 * RTNL and returns a borrowed reference (NULL when the MAC is
	 * unknown or the device is not a bridge).
	 *
	 * When the FDB names no member (learning off in the offload
	 * setup, or the entry aged out — seen empty in earlier rounds),
	 * the operator knob outer_egress_ifnum picks the WAN member,
	 * validated against the bridge's actual DSA members (T3-3b).
	 */
	ret = -ENODEV;
	if (netif_is_bridge_master(egress)) {
		struct net_device *port = NULL;
		bool via_knob = false;
		int forced = READ_ONCE(nss_tun_outer_egress_ifnum);

		rtnl_lock();
		if (have_mac)
			port = br_fdb_find_port(egress, neigh_mac, 0);
		if (!port && forced) {
			port = nss_tun_bridge_member_for_ifnum(egress, forced);
			via_knob = !!port;
		}
		if (port && !nss_tun_dir_ifnum(port->ifindex, wan_ifnum, wan_mtu))
			ret = 0;
		rtnl_unlock();
		if (via_knob)
			pr_info("nss-tun-ipip6: %s egress via operator knob outer_egress_ifnum=%d (%s)\n",
				egress->name, forced,
				ret ? "ifnum resolution failed" : "member");
		if (!ret && br_ifnum)
			*br_ifnum = nss_tun_bridge_ifnum(egress);
	}
put:
	if (egress)
		dev_put(egress);
	return ret;
}

static int nss_tun_outer_rule_v6(struct nss_core *core,
				 struct nss_tun_outer_rec *rec,
				 const struct nss_tun_snap *snap,
				 int wan_ifnum, u32 wan_mtu,
				 int br_ifnum,
				 const u8 *neigh_mac)
{
	struct nss_ipv6_rule_create_msg *c;
	struct nss_ipv6_msg *m;
	int i, ret;

	m = kzalloc(sizeof(*m), GFP_KERNEL);
	if (!m)
		return -ENOMEM;
	c = &m->msg.rule_create;

	/* The outer connection is the tunnel itself: local -> remote,
	 * protocol 4, no ports. Word order as in nss_flow_addr6() and in
	 * the node create payload above.
	 */
	c->tuple.protocol = IPPROTO_IPIP;
	for (i = 0; i < 4; i++) {
		c->tuple.flow_ip[i] = ntohl(snap->local.s6_addr32[i]);
		c->tuple.return_ip[i] = ntohl(snap->remote.s6_addr32[i]);
	}

	/* flow_mac stays zero (the outer node's address is never
	 * filled); return_mac is the next hop's, from the neighbour the
	 * route resolution found.
	 */
	nss_tun_mac(c->conn_rule.return_mac, neigh_mac);

	c->conn_rule.flow_interface_num = snap->outer;
	/* ONE-LINE SWITCH (the A/B naming doubt — DECAP here, the
	 * ENCAP/inner naming was the other candidate): flow_interface_num
	 * = snap->inner. TRIED 2026-12-10 against the DL blackhole:
	 * inner form also blackholed DL, so flow_interface_num is NOT the
	 * cause; reverted to the primary (outer/decap) form.
	 */
	c->conn_rule.return_interface_num = wan_ifnum;
	c->conn_rule.flow_mtu = snap->dev->mtu;
	c->conn_rule.return_mtu = wan_mtu;

	c->vlan_primary_rule.ingress_vlan_tag = NSS_TUN_VLAN_NONE;
	c->vlan_primary_rule.egress_vlan_tag = NSS_TUN_VLAN_NONE;
	c->vlan_secondary_rule.ingress_vlan_tag = NSS_TUN_VLAN_NONE;
	c->vlan_secondary_rule.egress_vlan_tag = NSS_TUN_VLAN_NONE;

	/* The flow-side nexthop repeats the flow interface: the outer node
	 * names itself, exactly as the golden CME pair stores it. The
	 * WAN-side nexthop names the device above the member port —
	 * golden stores {wan 5 -> nexthop 30 = br-ONU}, the TO hierarchy's
	 * top, not a repeat of return_interface_num. When the
	 * egress resolved through a bridge, point the return nexthop at
	 * the bridge's dynamic node; with no bridge in the path, the
	 * repeat stays the only expressible form, as before.
	 */
	c->nexthop_rule.flow_nexthop = c->conn_rule.flow_interface_num;
	c->nexthop_rule.return_nexthop = br_ifnum >= 0 ?
					 br_ifnum :
					 c->conn_rule.return_interface_num;

	c->rule_flags = NSS_IPV6_RULE_CREATE_FLAG_ROUTED;
	c->valid_flags = NSS_IPV6_RULE_CREATE_CONN_VALID |
			 NSS_IPV6_RULE_CREATE_NEXTHOP_VALID;

	/* The destroy message is built from this tuple, so it never needs
	 * the tunnel again.
	 */
	rec->tuple = c->tuple;
	rec->fw_error = 0;

	/* NSS_INTERFACE_IPV6 (163), as with the CE messages above. */
	m->cm.interface = NSS_CE_IPV6_IF_NUM;
	m->cm.type = NSS_IPV6_TX_CREATE_RULE_MSG;
	ret = nss_msg_send(core, m, offsetof(struct nss_ipv6_msg, msg) +
				    sizeof(*c));
	if (m->cm.error) {
		rec->fw_error = m->cm.error;
		pr_warn_ratelimited("nss-tun-ipip6: outer v6 rule refused: error %u if %d->%d\n",
				    m->cm.error,
				    c->conn_rule.flow_interface_num,
				    c->conn_rule.return_interface_num);
		if (!ret)
			ret = -EIO;
	}
	kfree(m);
	return ret;
}

static int nss_tun_outer_rule_v6_destroy(struct nss_core *core,
					 struct nss_tun_outer_rec *rec)
{
	struct nss_ipv6_msg *m;
	int ret;

	m = kzalloc(sizeof(*m), GFP_KERNEL);
	if (!m)
		return -ENOMEM;

	m->cm.interface = NSS_CE_IPV6_IF_NUM;
	m->cm.type = NSS_IPV6_TX_DESTROY_RULE_MSG;
	m->msg.rule_destroy.tuple = rec->tuple;
	ret = nss_msg_send_quiet(core, m, offsetof(struct nss_ipv6_msg, msg) +
				     sizeof(m->msg.rule_destroy));
	if (ret && m->cm.error != NSS_IPV6_DR_NO_CONNECTION_ENTRY_ERROR)
		pr_warn_ratelimited("nss-tun-ipip6: outer v6 rule destroy refused: error %u\n",
				    m->cm.error);
	kfree(m);
	return ret;
}

/* Send the destroy for a created outer rule. Caller holds rule_lock. */
static void __nss_tun_outer_withdraw(struct nss_tun_outer_rec *rec)
{
	struct nss_core *core;

	if (rec->state == NSS_TUN_OUTER_SENT) {
		core = nss_wifi_core_get();
		if (core)
			nss_tun_outer_rule_v6_destroy(core, rec);
		rec->destroys++;
	}
	rec->state = NSS_TUN_OUTER_OFF;
}

/* One creation attempt for a tunnel. Caller holds rule_lock. Every
 * unmet precondition is a counted skip, not an error: the next inner
 * install or refresh retries with fresh state.
 */
static void nss_tun_outer_maybe(int tun_ifindex)
{
	struct nss_tun_outer_rec *rec;
	struct nss_tun_snap snap;
	struct nss_tun_rule *r;
	struct nss_core *core;
	u8 neigh_mac[ETH_ALEN];
	int wan_ifnum = -1;
	int br_ifnum = -1;
	u32 wan_mtu = 0;
	bool have_inner = false;
	int ret;

	if (!READ_ONCE(nss_tun_outer_rule))
		return;

	list_for_each_entry(r, &nss_tun_rules, list)
		if (r->tun_ifindex == tun_ifindex && r->installed) {
			have_inner = true;
			break;
		}
	if (!have_inner)
		return;

	rec = nss_tun_outer_rec_find(tun_ifindex);
	if (!rec) {
		rec = kzalloc(sizeof(*rec), GFP_KERNEL);
		if (!rec)
			return;
		rec->tun_ifindex = tun_ifindex;
		rec->wan_ifnum = -1;
		rec->br_ifnum = -1;
		list_add(&rec->list, &nss_tun_outer_recs);
	}
	if (rec->state == NSS_TUN_OUTER_SENT)
		return;
	rec->state = NSS_TUN_OUTER_PENDING;

	if (nss_tun_snapshot(tun_ifindex, &snap)) {
		rec->skip_notun++;
		return;
	}

	ret = nss_tun_outer_resolve(snap.dev, &snap.remote, &wan_ifnum,
				    &wan_mtu, &br_ifnum, neigh_mac);
	if (ret == -EAGAIN) {
		rec->skip_nodst++;
		goto out;
	}
	if (ret) {
		rec->skip_noegress++;
		goto out;
	}

	core = nss_wifi_core_get();
	if (!core)
		goto out;

	ret = nss_tun_outer_rule_v6(core, rec, &snap, wan_ifnum, wan_mtu,
				    br_ifnum, neigh_mac);
	if (ret) {
		rec->skip_fw++;
		goto out;
	}
	rec->state = NSS_TUN_OUTER_SENT;
	rec->outer = snap.outer;
	rec->wan_ifnum = wan_ifnum;
	rec->br_ifnum = br_ifnum;
	rec->creates++;
out:
	dev_put(snap.dev);
}

static void nss_tun_outer_withdraw_tun(int ifindex)
{
	struct nss_tun_outer_rec *rec = nss_tun_outer_rec_find(ifindex);

	if (!rec)
		return;
	__nss_tun_outer_withdraw(rec);
	list_del(&rec->list);
	kfree(rec);
}

static void nss_tun_outer_withdraw_all(void)
{
	struct nss_tun_outer_rec *rec, *tmp;

	list_for_each_entry_safe(rec, tmp, &nss_tun_outer_recs, list) {
		__nss_tun_outer_withdraw(rec);
		list_del(&rec->list);
		kfree(rec);
	}
}

/* The knob's OFF path: withdraw every outer rule, keep the records so
 * the debugfs counters survive the recovery they document.
 */
static void nss_tun_outer_disarm_all(void)
{
	struct nss_tun_outer_rec *rec;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(rec, &nss_tun_outer_recs, list)
		__nss_tun_outer_withdraw(rec);
	mutex_unlock(&nss_tun_rule_lock);
}

/* The knob's ON path: attempt creation for every tunnel that already
 * has an installed inner rule.
 */
static void nss_tun_outer_kick_all(void)
{
	struct nss_tun_rule *r;
	int tried[16];
	unsigned int n = 0, i;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(r, &nss_tun_rules, list) {
		if (!r->installed)
			continue;
		for (i = 0; i < n; i++)
			if (tried[i] == r->tun_ifindex)
				break;
		if (i < n)
			continue;
		if (n < ARRAY_SIZE(tried))
			tried[n++] = r->tun_ifindex;
		nss_tun_outer_maybe(r->tun_ifindex);
	}
	mutex_unlock(&nss_tun_rule_lock);
}

static int nss_tun_outer_rule_set(const char *val,
				  const struct kernel_param *kp)
{
	int ret = param_set_bool(val, kp);

	if (ret)
		return ret;
	if (READ_ONCE(nss_tun_outer_rule))
		nss_tun_outer_kick_all();
	else
		nss_tun_outer_disarm_all();
	return 0;
}

static int nss_tun_outer_show(struct seq_file *s, void *v)
{
	struct nss_tun_outer_rec *rec;
	struct nss_tun *t;

	seq_printf(s, "knob %s\n", nss_tun_outer_rule ? "on" : "off");
	seq_printf(s, "outer_egress_ifnum %d\n",
		   READ_ONCE(nss_tun_outer_egress_ifnum));

	/* The records carry the state; the tunnel list only names them.
	 * Both locks are taken in turn, never nested: a tunnel whose
	 * record is printed without a name line below was unbound
	 * between the two walks, which a status file can tolerate.
	 */
	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(rec, &nss_tun_outer_recs, list) {
		__be32 flow_ip[4], return_ip[4];
		int i;

		for (i = 0; i < 4; i++) {
			flow_ip[i] = htonl(rec->tuple.flow_ip[i]);
			return_ip[i] = htonl(rec->tuple.return_ip[i]);
		}
		seq_printf(s, "tun_ifindex %d state %s outer %d wan %d br %d creates %u destroys %u skip nodst %u noegress %u notun %u fw %u fw_error %u\n",
			   rec->tun_ifindex,
			   nss_tun_outer_state_name[rec->state],
			   rec->outer, rec->wan_ifnum, rec->br_ifnum, rec->creates,
			   rec->destroys, rec->skip_nodst,
			   rec->skip_noegress, rec->skip_notun,
			   rec->skip_fw, rec->fw_error);
		if (rec->state == NSS_TUN_OUTER_SENT)
			seq_printf(s, "  tuple %pI6 -> %pI6 proto %u\n",
				   flow_ip, return_ip, rec->tuple.protocol);
	}
	mutex_unlock(&nss_tun_rule_lock);

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list)
		seq_printf(s, "%s ifindex=%d inner=%d outer=%d\n",
			   t->dev->name, t->ifindex, t->inner, t->outer);
	mutex_unlock(&nss_tun_lock);

	return 0;
}

/* FLOW_CLS_DESTROY for one direction of a connection: the rule is one per
 * connection, so the first destroy takes it down and the second finds
 * nothing. The flowtable calls destroy before it frees the flow, so the
 * conntrack entry is still the one the rule was built from; if it is
 * somehow NULL already, the stored flow pointer is the fallback key. The
 * entry is never dereferenced after this point, so no conntrack reference
 * is held (cf. nss_flow_replace, which holds one because its entry can
 * outlive the flow).
 */
static struct flow_offload *nss_tun_flow_of(unsigned long cookie);

static void nss_tun_rule_destroy(struct flow_cls_offload *f)
{
	struct flow_offload *flow = nss_tun_flow_of(f->cookie);
	struct nss_tun_rule *r;

	mutex_lock(&nss_tun_rule_lock);
	r = flow->ct ? nss_tun_rule_find(flow->ct) :
		       nss_tun_rule_find_flow(flow);
	if (r)
		__nss_tun_rule_withdraw(r);
	mutex_unlock(&nss_tun_rule_lock);
}

/*
 * [PS] Packet shuttle (T3-4) — UL first, DL not yet.
 *
 * T3-2 proved the rule goes in and the firmware accepts it (16 v4
 * rule-creates, failed 0), but nothing carries: the encap node rx stays
 * 0. The software fastpath keeps forwarding
 * because nothing ever hands an offloaded packet to the firmware. The
 * shuttle is the hand: an NF_NETDEV_INGRESS hook on the LAN bridge,
 * ahead of the flowtable, takes only packets of flows this module has
 * installed a rule for, frames them as the firmware expects, and sends
 * them down the H2N data ring with NSS_H2N_FLAG_VIRTUAL_BUFFER — the
 * PR #41 (nss_redir.c) mechanism, where the firmware routes the frame
 * as if it had arrived on the paired device and either sends the result
 * out or hands the frame back unrouted in the same buffer.
 *
 * What the firmware does with it is the egress path: the
 * frame enters the Ethernet/connection-engine entry, the installed
 * inner-v4 rule matches it (flow_interface_num = LAN port), NAT44
 * applies, and the encap node wraps it for the AFTR. The WAN exit is
 * the design's open (a)/(b): either the firmware sends the outer
 * packet straight to the switch port, or it comes back on the N2H ring
 * as NSS_N2H_BUFFER_PACKET_VIRTUAL and nss_ps_recv() (nss-wifi-drv,
 * nss_redir.c) dev_queue_xmit()s it on the egress device. The counters
 * tell which happened: ps xmit > 0 means (b); encap rx moving with
 * xmit 0 means (a).
 *
 * The injection point is a generic-redirect H2N node (a pair allocated
 * through nss_wifi_ps_pair()), NOT the tunipip6 inner node: the inner
 * node is downstream of the connection engine, so feeding it the
 * pre-NAT LAN frame would encapsulate the private source address and
 * skip the NAT the rule exists to do. The one-line switch in
 * nss_tun_ps_hook() tries the inner node anyway, as a diagnostic only.
 *
 * DL is not in this patch: the return direction needs the outer-v6 rule
 * (T3-3, still OFF) and a second hook on the WAN underlay feeding the
 * decap node. UL first, because the inner-v4 rule is the only one that
 * exists and is proven.
 *
 * Gating: ps_enable defaults OFF. OFF changes nothing — the hook is
 * not even registered, and the T3-2 rule path is untouched. ON
 * allocates the pair and registers the hook; a packet the firmware
 * does not route comes back and goes up the stack, so reachability
 * never depends on the firmware answering.
 */
/* nss_tun_ps_enable / nss_tun_ps_lan_dev / nss_tun_ps_wan_dev are defined
 * near the top of the file (the netdev notifier reads them before this
 * point); only the module_param macros stay here.
 */
module_param_named(ps_lan_dev, nss_tun_ps_lan_dev, charp, 0644);
MODULE_PARM_DESC(ps_lan_dev, "bridge whose ingress the shuttle hooks (UL)");
module_param_named(ps_wan_dev, nss_tun_ps_wan_dev, charp, 0644);
MODULE_PARM_DESC(ps_wan_dev, "underlay device the firmware's routed packets leave on");

/* Counters. The hook runs in softirq; the rest run in process context. */
static atomic64_t nss_tun_ps_hit, nss_tun_ps_miss, nss_tun_ps_no_pair,
	nss_tun_ps_no_core, nss_tun_ps_inject_fail, nss_tun_ps_nomem,
	nss_tun_ps_over_mtu, nss_tun_ps_non_ip, nss_tun_ps_frag,
	nss_tun_ps_syn_fin_rst, nss_tun_ps_shared, nss_tun_ps_table_full,
	nss_tun_ps_no_dev;

/* The pair and the hook, under nss_tun_ps_mutex (process context only).
 * The hook itself only reads nss_tun_ps_h2n and the shadow table.
 */
static DEFINE_MUTEX(nss_tun_ps_mutex);
static int nss_tun_ps_h2n = -1, nss_tun_ps_n2h = -1;
static struct net_device *nss_tun_ps_hook_dev;
static struct nf_hook_ops nss_tun_ps_ops;
static bool nss_tun_ps_hooked;

/* The hook runs in softirq and cannot take the rule mutex, so the
 * installed rules are shadowed here in a small hash the hook can read
 * under a spinlock. Installed in nss_tun_offer() once a rule is sent,
 * removed in __nss_tun_rule_withdraw(). Keys are network order, as the
 * packet carries them.
 */
#define NSS_TUN_PS_SLOTS	256

struct nss_tun_ps_entry {
	bool valid;
	__be32 flow_ip, return_ip;
	__be16 flow_ident, return_ident;
	u8 protocol;
	int inner;
	int tun_ifindex;
};

static struct nss_tun_ps_entry nss_tun_ps_table[NSS_TUN_PS_SLOTS];
static DEFINE_SPINLOCK(nss_tun_ps_lock);

static u32 nss_tun_ps_hash(__be32 saddr, __be32 daddr, __be16 sport,
			   __be16 dport, u8 protocol)
{
	return jhash_3words((u32)saddr, (u32)daddr,
			    (((u32)sport << 16) | (u32)dport) ^ protocol, 0) %
		NSS_TUN_PS_SLOTS;
}

static void nss_tun_ps_install(struct nss_tun_rule *r)
{
	__be32 flow_ip = htonl(r->tuple.flow_ip);
	__be32 return_ip = htonl(r->tuple.return_ip);
	__be16 flow_ident = htons(r->tuple.flow_ident);
	__be16 return_ident = htons(r->tuple.return_ident);
	u32 h, i;

	h = nss_tun_ps_hash(flow_ip, return_ip, flow_ident, return_ident,
			    r->tuple.protocol);
	spin_lock_bh(&nss_tun_ps_lock);
	for (i = 0; i < 8; i++) {
		struct nss_tun_ps_entry *e =
			&nss_tun_ps_table[(h + i) % NSS_TUN_PS_SLOTS];

		if (!e->valid ||
		    (e->flow_ip == flow_ip && e->return_ip == return_ip &&
		     e->flow_ident == flow_ident &&
		     e->return_ident == return_ident &&
		     e->protocol == r->tuple.protocol)) {
			e->valid = true;
			e->flow_ip = flow_ip;
			e->return_ip = return_ip;
			e->flow_ident = flow_ident;
			e->return_ident = return_ident;
			e->protocol = r->tuple.protocol;
			e->inner = r->inner;
			e->tun_ifindex = r->tun_ifindex;
			spin_unlock_bh(&nss_tun_ps_lock);
			return;
		}
	}
	spin_unlock_bh(&nss_tun_ps_lock);
	atomic64_inc(&nss_tun_ps_table_full);
}

static void nss_tun_ps_remove(struct nss_tun_rule *r)
{
	__be32 flow_ip = htonl(r->tuple.flow_ip);
	__be32 return_ip = htonl(r->tuple.return_ip);
	__be16 flow_ident = htons(r->tuple.flow_ident);
	__be16 return_ident = htons(r->tuple.return_ident);
	u32 h, i;

	h = nss_tun_ps_hash(flow_ip, return_ip, flow_ident, return_ident,
			    r->tuple.protocol);
	spin_lock_bh(&nss_tun_ps_lock);
	for (i = 0; i < 8; i++) {
		struct nss_tun_ps_entry *e =
			&nss_tun_ps_table[(h + i) % NSS_TUN_PS_SLOTS];

		if (!e->valid)
			break;
		if (e->flow_ip == flow_ip && e->return_ip == return_ip &&
		    e->flow_ident == flow_ident &&
		    e->return_ident == return_ident &&
		    e->protocol == r->tuple.protocol) {
			e->valid = false;
			break;
		}
	}
	spin_unlock_bh(&nss_tun_ps_lock);
}

static void nss_tun_ps_table_clear(void)
{
	spin_lock_bh(&nss_tun_ps_lock);
	memset(nss_tun_ps_table, 0, sizeof(nss_tun_ps_table));
	spin_unlock_bh(&nss_tun_ps_lock);
}

/* [diag] The last few keys the hook looked up without a match, and the
 * last few it matched. The miss keys say whether the flow's packets reach
 * the hook with the tuple the rule was installed under; the occupancy says
 * whether an entry is there to match at all.
 */
struct nss_tun_ps_key {
	__be32 saddr, daddr;
	__be16 sport, dport;
	u8 protocol;
};
static struct nss_tun_ps_key nss_tun_ps_miss_ring[8];
static unsigned int nss_tun_ps_miss_next;
static struct nss_tun_ps_key nss_tun_ps_hit_ring[4];
static unsigned int nss_tun_ps_hit_next;

static bool nss_tun_ps_lookup(__be32 saddr, __be32 daddr, __be16 sport,
			      __be16 dport, u8 protocol,
			      struct nss_tun_ps_entry *out)
{
	u32 h, i;
	bool found = false;

	h = nss_tun_ps_hash(saddr, daddr, sport, dport, protocol);
	spin_lock_bh(&nss_tun_ps_lock);
	for (i = 0; i < 8; i++) {
		struct nss_tun_ps_entry *e =
			&nss_tun_ps_table[(h + i) % NSS_TUN_PS_SLOTS];

		if (!e->valid)
			break;
		if (e->flow_ip == saddr && e->return_ip == daddr &&
		    e->flow_ident == sport && e->return_ident == dport &&
		    e->protocol == protocol) {
			*out = *e;
			found = true;
			break;
		}
	}
	spin_unlock_bh(&nss_tun_ps_lock);
	return found;
}

/* Take one LAN frame and hand it to the firmware. NF_STOLEN means the
 * shuttle owns it now; NF_ACCEPT leaves it with the software path,
 * exactly as if the shuttle were off.
 */
static unsigned int nss_tun_ps_hook(void *priv, struct sk_buff *skb,
				    const struct nf_hook_state *state)
{
	struct nss_tun_ps_entry hit;
	struct nss_core *core;
	const struct iphdr *iph;
	const struct tcphdr *th;
	const __be16 *ports;
	unsigned int thoff;
	int ifnum;
	u8 l4;

	if (!READ_ONCE(nss_tun_ps_enable) || skb->tc_skip_classify)
		return NF_ACCEPT;
	if (skb_shared(skb)) {
		atomic64_inc(&nss_tun_ps_shared);
		return NF_ACCEPT;
	}
	/* The frame arrived as Ethernet; anything else is not a LAN IPv4
	 * packet this shuttle can carry.
	 */
	if (skb->protocol != htons(ETH_P_IP) ||
	    skb_vlan_tag_present(skb) || skb->mac_len != ETH_HLEN) {
		atomic64_inc(&nss_tun_ps_non_ip);
		return NF_ACCEPT;
	}
	if (!pskb_may_pull(skb, sizeof(*iph)))
		return NF_ACCEPT;
	iph = ip_hdr(skb);
	if (iph->ihl != 5 || ip_is_fragment(iph) ||
	    ipv4_is_multicast(iph->daddr) || ipv4_is_lbcast(iph->daddr)) {
		atomic64_inc(&nss_tun_ps_frag);
		return NF_ACCEPT;
	}
	l4 = iph->protocol;
	thoff = sizeof(*iph);
	if (l4 == IPPROTO_UDP) {
		if (!pskb_may_pull(skb, thoff + sizeof(struct udphdr)))
			return NF_ACCEPT;
	} else if (l4 == IPPROTO_TCP) {
		if (!pskb_may_pull(skb, thoff + sizeof(*th)))
			return NF_ACCEPT;
		/* A TCP segment that opens or closes a connection stays
		 * with the host: no rule waits for the first, and
		 * conntrack must see the second.
		 */
		th = (const void *)skb->data + thoff;
		if (th->syn || th->fin || th->rst) {
			atomic64_inc(&nss_tun_ps_syn_fin_rst);
			return NF_ACCEPT;
		}
	} else {
		atomic64_inc(&nss_tun_ps_non_ip);
		return NF_ACCEPT;
	}

	/* Only a packet of a flow this module has installed a rule for.
	 * Everything else is the software path's, untouched. The pulls
	 * above may have moved the head, so re-read the headers here.
	 */
	iph = ip_hdr(skb);
	ports = (const void *)skb->data + thoff;
	if (!nss_tun_ps_lookup(iph->saddr, iph->daddr, ports[0], ports[1],
				l4, &hit)) {
		struct nss_tun_ps_key *k =
			&nss_tun_ps_miss_ring[nss_tun_ps_miss_next];

		nss_tun_ps_miss_next =
			(nss_tun_ps_miss_next + 1) %
			ARRAY_SIZE(nss_tun_ps_miss_ring);
		k->saddr = iph->saddr;
		k->daddr = iph->daddr;
		k->sport = ports[0];
		k->dport = ports[1];
		k->protocol = l4;
		atomic64_inc(&nss_tun_ps_miss);
		return NF_ACCEPT;
	}

	{
		struct nss_tun_ps_key *k =
			&nss_tun_ps_hit_ring[nss_tun_ps_hit_next];

		nss_tun_ps_hit_next =
			(nss_tun_ps_hit_next + 1) %
			ARRAY_SIZE(nss_tun_ps_hit_ring);
		k->saddr = iph->saddr;
		k->daddr = iph->daddr;
		k->sport = ports[0];
		k->dport = ports[1];
		k->protocol = l4;
	}

	if (skb->len > skb->dev->mtu) {
		atomic64_inc(&nss_tun_ps_over_mtu);
		return NF_ACCEPT;
	}

	ifnum = READ_ONCE(nss_tun_ps_h2n);
	if (ifnum < 0) {
		atomic64_inc(&nss_tun_ps_no_pair);
		return NF_ACCEPT;
	}
	/* The ps-switch diagnostic (ifnum = hit.inner; feed the tunipip6
	 * inner node directly, skipping the redirect pair and the NAT) ran
	 * on 2026-12-09: the encap node's rx never moved and nothing
	 * came back. It is off again — the injection goes to the pair's H2N
	 * as designed. Re-enable by restoring the one-line assignment here.
	 */
	core = nss_wifi_core_get();
	if (!core) {
		atomic64_inc(&nss_tun_ps_no_core);
		return NF_ACCEPT;
	}

	/* Four more than the frame, for the word alignment the send may
	 * need; then the Ethernet header back on, as the frame arrived.
	 * Same shape as nss_redir_inject().
	 */
	if (skb_cow_head(skb, ETH_HLEN + 4)) {
		atomic64_inc(&nss_tun_ps_nomem);
		return NF_ACCEPT;
	}
	skb_push(skb, ETH_HLEN);

	if (nss_data_send(core, skb, ifnum, NSS_H2N_FLAG_VIRTUAL_BUFFER)) {
		/* The send may have moved the data to a word boundary. */
		skb_reset_mac_header(skb);
		skb_pull(skb, ETH_HLEN);
		skb_reset_network_header(skb);
		atomic64_inc(&nss_tun_ps_inject_fail);
		return NF_ACCEPT;
	}

	atomic64_inc(&nss_tun_ps_hit);
	return NF_STOLEN;
}

static int nss_tun_ps_hook_attach(struct net_device *dev)
{
	int ret;

	if (nss_tun_ps_hooked)
		return 0;

	nss_tun_ps_ops = (struct nf_hook_ops){
		.hook = nss_tun_ps_hook,
		.pf = NFPROTO_NETDEV,
		.hooknum = NF_NETDEV_INGRESS,
		.priority = INT_MIN + 1,
		.dev = dev,
		.priv = NULL,
	};
	ret = nf_register_net_hook(&init_net, &nss_tun_ps_ops);
	if (ret)
		return ret;
	dev_hold(dev);
	nss_tun_ps_hook_dev = dev;
	nss_tun_ps_hooked = true;
	return 0;
}

static void nss_tun_ps_hook_detach(void)
{
	if (!nss_tun_ps_hooked)
		return;
	nf_unregister_net_hook(&init_net, &nss_tun_ps_ops);
	synchronize_net();
	dev_put(nss_tun_ps_hook_dev);
	nss_tun_ps_hook_dev = NULL;
	nss_tun_ps_hooked = false;
}

/* Allocate the redirect pair for the shuttle, if it is enabled and not
 * yet allocated. The pair's MAC is the LAN bridge's: the firmware sees
 * the injected frame as arriving on that device. The egress device is
 * where the firmware's routed packets leave. Both names are module
 * params so a renamed bridge/port needs no rebuild. Runs in process
 * context (param set, netdev notifier, init) and may sleep on the
 * firmware round-trip.
 */
static int nss_tun_ps_pair_ensure(void)
{
	struct nss_core *core;
	struct net_device *lan, *wan;
	int h2n, n2h, ret;

	if (nss_tun_ps_h2n >= 0)
		return 0;
	core = nss_wifi_core_get();
	if (!core)
		return -ENODEV;
	lan = dev_get_by_name(&init_net, nss_tun_ps_lan_dev);
	wan = dev_get_by_name(&init_net, nss_tun_ps_wan_dev);
	if (!lan || !wan) {
		atomic64_inc(&nss_tun_ps_no_dev);
		ret = -ENODEV;
		goto out_put;
	}
	ret = nss_wifi_ps_pair(core, lan->dev_addr, lan, wan, &h2n, &n2h);
	if (ret)
		goto out_put;
	nss_tun_ps_h2n = h2n;
	nss_tun_ps_n2h = n2h;
	netdev_info(lan, "nss tunipip6: packet shuttle pair %d/%d\n", h2n,
		    n2h);
	ret = 0;
out_put:
	if (wan)
		dev_put(wan);
	if (lan)
		dev_put(lan);
	return ret;
}

static void nss_tun_ps_pair_free(void)
{
	struct nss_core *core;

	if (nss_tun_ps_h2n < 0)
		return;
	core = nss_wifi_core_get();
	nss_wifi_ps_unpair(core, nss_tun_ps_h2n, nss_tun_ps_n2h);
	nss_tun_ps_h2n = -1;
	nss_tun_ps_n2h = -1;
}

/* Enable or disable the shuttle. Called from the ps_enable param set
 * (process context) and from init / the netdev notifier. Takes
 * nss_tun_ps_mutex; the hook itself never takes it.
 */
static int nss_tun_ps_apply(bool enable)
{
	struct net_device *lan;
	int ret = 0;

	mutex_lock(&nss_tun_ps_mutex);
	if (enable) {
		ret = nss_tun_ps_pair_ensure();
		if (ret)
			goto out;
		lan = dev_get_by_name(&init_net, nss_tun_ps_lan_dev);
		if (!lan) {
			atomic64_inc(&nss_tun_ps_no_dev);
			ret = -ENODEV;
			goto out;
		}
		ret = nss_tun_ps_hook_attach(lan);
		dev_put(lan);
	} else {
		nss_tun_ps_hook_detach();
		nss_tun_ps_pair_free();
	}
out:
	mutex_unlock(&nss_tun_ps_mutex);
	return ret;
}

static int nss_tun_ps_set(const char *val, const struct kernel_param *kp)
{
	int ret = param_set_bool(val, kp);

	if (ret)
		return ret;
	return nss_tun_ps_apply(READ_ONCE(nss_tun_ps_enable));
}

static const struct kernel_param_ops nss_tun_ps_param_ops = {
	.set = nss_tun_ps_set,
	.get = param_get_bool,
};
module_param_cb(ps_enable, &nss_tun_ps_param_ops, &nss_tun_ps_enable, 0644);
MODULE_PARM_DESC(ps_enable, "shuttle offloaded LAN packets to the firmware (UL only; default OFF)");

static int nss_tun_ps_show(struct seq_file *s, void *v)
{
	u64 back = 0, xmit = 0, drop = 0;

	mutex_lock(&nss_tun_ps_mutex);
	nss_wifi_ps_stats(&back, &xmit, &drop);
	seq_printf(s, "enabled %u pair %d/%d hook %s\n",
		   nss_tun_ps_enable, nss_tun_ps_h2n, nss_tun_ps_n2h,
		   nss_tun_ps_hooked && nss_tun_ps_hook_dev ?
			nss_tun_ps_hook_dev->name : "-");
	seq_printf(s, "lan %s wan %s\n", nss_tun_ps_lan_dev,
		   nss_tun_ps_wan_dev);
	mutex_unlock(&nss_tun_ps_mutex);
	seq_printf(s, "hit %llu miss %llu\n",
		   atomic64_read(&nss_tun_ps_hit),
		   atomic64_read(&nss_tun_ps_miss));
	seq_printf(s, "back %llu xmit %llu drop %llu\n", back, xmit, drop);
	seq_printf(s, "no_pair %llu no_core %llu inject_fail %llu nomem %llu over_mtu %llu non_ip %llu frag %llu syn_fin_rst %llu shared %llu table_full %llu no_dev %llu\n",
		   atomic64_read(&nss_tun_ps_no_pair),
		   atomic64_read(&nss_tun_ps_no_core),
		   atomic64_read(&nss_tun_ps_inject_fail),
		   atomic64_read(&nss_tun_ps_nomem),
		   atomic64_read(&nss_tun_ps_over_mtu),
		   atomic64_read(&nss_tun_ps_non_ip),
		   atomic64_read(&nss_tun_ps_frag),
		   atomic64_read(&nss_tun_ps_syn_fin_rst),
		   atomic64_read(&nss_tun_ps_shared),
		   atomic64_read(&nss_tun_ps_table_full),
		   atomic64_read(&nss_tun_ps_no_dev));
	{
		unsigned int i, live = 0;

		spin_lock_bh(&nss_tun_ps_lock);
		for (i = 0; i < NSS_TUN_PS_SLOTS; i++)
			live += nss_tun_ps_table[i].valid ? 1 : 0;
		spin_unlock_bh(&nss_tun_ps_lock);
		seq_printf(s, "shadow %u entries\n", live);

		for (i = 0; i < ARRAY_SIZE(nss_tun_ps_hit_ring); i++) {
			struct nss_tun_ps_key *k =
				&nss_tun_ps_hit_ring[(nss_tun_ps_hit_next + i) %
						     ARRAY_SIZE(nss_tun_ps_hit_ring)];

			seq_printf(s, "hitkey %pI4:%u -> %pI4:%u proto %u\n",
				   &k->saddr, ntohs(k->sport), &k->daddr,
				   ntohs(k->dport), k->protocol);
		}
		for (i = 0; i < ARRAY_SIZE(nss_tun_ps_miss_ring); i++) {
			struct nss_tun_ps_key *k =
				&nss_tun_ps_miss_ring[(nss_tun_ps_miss_next + i) %
						      ARRAY_SIZE(nss_tun_ps_miss_ring)];

			seq_printf(s, "misskey %pI4:%u -> %pI4:%u proto %u\n",
				   &k->saddr, ntohs(k->sport), &k->daddr,
				   ntohs(k->dport), k->protocol);
		}
	}
	return 0;
}

/*
 * [FB] Flow backend — observation stage (T3-1).
 *
 * The flowtable offers every connection it holds to each block callback it
 * carries, whichever device the connection arrived at. nss-wifi-drv holds the
 * callbacks on its wireless devices and takes a connection only when a station
 * or a modem is one end of it; the DS-Lite connections that face the WAN —
 * the inner IPv4 side riding an ipip6 tunnel — are offered to nobody who
 * would take them, and stay in software.
 *
 * This module takes the flowtable's indirect block on the managed ip6tnl
 * devices (the ones whose firmware node pair [TM] built) and watches the same
 * offers: it records what a tunnel connection is made of — tuple, ingress,
 * actions, redirect, conntrack — and judges who should take it.
 *
 * [T3-2] It takes the claim offers now: an IPv4 connection with a managed
 * tunnel at one end, no foreign end and a conntrack entry gets its inner-v4
 * rule built here (nss_tun_rule_v4(), above) once both directions have been
 * seen. Everything else is still refused, so the software path keeps
 * carrying it and the flowtable's bookkeeping stays untouched. IPv6 flows
 * are observed but refused: the outer-v6 rule is T3-3, behind the
 * tunnel_outer_rule knob (default OFF).
 */

enum nss_tun_offer_why {
	NSS_TUN_OFFER_CLAIM,	/* a managed tunnel end, no foreign end */
	NSS_TUN_OFFER_NO_TUNNEL,	/* no managed tunnel at either end */
	NSS_TUN_OFFER_FOREIGN,	/* a wireless or raw-IP end: nss-wifi-drv's */
	NSS_TUN_OFFER_NO_META,
	NSS_TUN_OFFER_NO_BASIC,
	NSS_TUN_OFFER_NO_CT,
	NSS_TUN_OFFER_V6,	/* v6 flow: outer rule is T3-3, knob off */
	NSS_TUN_OFFER_ACTION,	/* an action the rule builder has no field for */
	NSS_TUN_OFFER_NO_IFNUM,	/* ingress has no NSS interface number */
	NSS_TUN_OFFER_NO_MAC,	/* no rewritten dst MAC in the offer */
	NSS_TUN_OFFER_FW,	/* the firmware refused the rule */
};

static const char *const nss_tun_why_name[] = {
	[NSS_TUN_OFFER_CLAIM]	= "claim",
	[NSS_TUN_OFFER_NO_TUNNEL] = "no-tunnel",
	[NSS_TUN_OFFER_FOREIGN]	= "foreign",
	[NSS_TUN_OFFER_NO_META]	= "no-meta",
	[NSS_TUN_OFFER_NO_BASIC] = "no-basic",
	[NSS_TUN_OFFER_NO_CT]	= "no-ct",
	[NSS_TUN_OFFER_V6]	= "v6",
	[NSS_TUN_OFFER_ACTION]	= "action",
	[NSS_TUN_OFFER_NO_IFNUM] = "no-ifnum",
	[NSS_TUN_OFFER_NO_MAC]	= "no-mac",
	[NSS_TUN_OFFER_FW]	= "fw",
};

#define NSS_TUN_OFFER_RING	32
#define NSS_TUN_ACT_MAX		6

struct nss_tun_offer_rec {
	u64 seq;
	u64 cookie;
	u32 ts;
	u8 dir, l3proto, proto;
	u8 why;
	u8 has_ct, snat, dnat;
	u32 iifidx, oifidx, redir_ifidx, meta_iifidx;
	u16 sport, dport;
	u32 sip[4], dip[4];
	u32 act_n;
	u32 act[NSS_TUN_ACT_MAX];
	int ifnum;		/* resolved NSS ifnum for this direction, or -1 */
	u8 mac[ETH_ALEN];	/* rewritten dst MAC for this direction */
	u8 tun_num;			/* tun_num of the tuple that carried it */
	int tun_inner;		/* matched tunnel inner ifnum, or -1 */
	struct in6_addr tun_saddr, tun_daddr; /* tunnel endpoints from tuple */
	char iifname[IFNAMSIZ], oname[IFNAMSIZ], rname[IFNAMSIZ];
};

static LIST_HEAD(nss_tun_blocks);
static DEFINE_MUTEX(nss_tun_fb_lock);
static u32 nss_tun_fb_bound;
static u32 nss_tun_fb_replace, nss_tun_fb_destroy;
static u32 nss_tun_fb_why[NSS_TUN_OFFER_FW + 1];
static struct nss_tun_offer_rec nss_tun_ring[NSS_TUN_OFFER_RING];
static u32 nss_tun_ring_next;
static u64 nss_tun_seq;

/* The connection an offer belongs to, out of the cookie the flowtable passes
 * as the address of the direction's tuple — the same walk nss-wifi-drv does.
 */
static struct flow_offload *nss_tun_flow_of(unsigned long cookie)
{
	const struct flow_offload_tuple *t = (const void *)cookie;
	struct flow_offload_tuple_rhash *th;

	th = container_of(t, struct flow_offload_tuple_rhash, tuple);

	return container_of(th - t->dir, struct flow_offload, tuplehash[0]);
}

/* Does a tunnel device carry a firmware node pair? */
static bool nss_tun_has_nodes(int ifindex)
{
	return nss_tun_inner_of(ifindex) >= 0;
}

/* The firmware's number for the device a direction arrived on, and its MTU.
 * A DSA switch port's number is its DSA index: nss_iface_bind() in
 * nss-wifi-drv binds core->iface[dp->index], so the number is derived here
 * from the DSA subsystem rather than read out of the core (struct nss_core
 * is opaque to this module and nss_flow_ifnum() is not exported). A managed
 * tunnel's number is its inner node number. Anything else (br-lan itself,
 * a wireless device, the router's own address) has no number this module
 * can name, so the flow is not claimed. Returns 0 or -ENODEV.
 */
static int nss_tun_dir_ifnum(int ifindex, int *ifnum, u32 *mtu)
{
	struct net_device *dev;
	struct dsa_port *dp;
	int inner;

	dev = dev_get_by_index(&init_net, ifindex);
	if (!dev)
		return -ENODEV;

	inner = nss_tun_inner_of(ifindex);
	if (inner >= 0) {
		*ifnum = inner;
	} else if (dsa_user_dev_check(dev)) {
		dp = dsa_port_from_netdev(dev);
		if (IS_ERR(dp)) {
			dev_put(dev);
			return -ENODEV;
		}
		*ifnum = dp->index;
	} else {
		dev_put(dev);
		return -ENODEV;
	}
	*mtu = dev->mtu;
	dev_put(dev);
	return 0;
}

/* Record one offer and judge it. A claim offer is taken: the direction's
 * half of the rule is recorded, and once both directions have been seen the
 * inner-v4 rule is sent. Every other verdict is a refusal, so the
 * connection stays on the software path and the flowtable's bookkeeping
 * stays untouched.
 */
static int nss_tun_offer(struct flow_cls_offload *f)
{
	struct flow_rule *rule = flow_cls_offload_flow_rule(f);
	struct flow_offload *flow;
	const struct flow_offload_tuple *t;
	struct flow_match_meta meta = {};
	struct flow_match_basic basic = {};
	struct flow_action_entry *act;
	struct nss_tun_offer_rec rec = {};
	struct net_device *dev;
	struct ethhdr eth = {};
	bool tunnel = false, foreign = false, bad_action = false;
	u32 i, priority = 0;
	int dir_ifnum = -ENODEV, tun_ifindex = -1, inner = -ENODEV;
	u32 dir_mtu = 0;
	int ret = -EOPNOTSUPP;

	nss_tun_fb_replace++;

	t = (const struct flow_offload_tuple *)f->cookie;
	flow = nss_tun_flow_of(f->cookie);

	rec.seq = ++nss_tun_seq;
	rec.ts = jiffies;
	rec.cookie = f->cookie;
	rec.dir = t->dir;
	rec.l3proto = t->l3proto;
	rec.proto = t->l4proto;
	rec.sport = t->src_port;
	rec.dport = t->dst_port;
	rec.iifidx = t->iifidx;
	rec.oifidx = flow->tuplehash[!t->dir].tuple.iifidx;
	rec.ifnum = -1;
	memcpy(rec.sip, &t->src_v6, sizeof(rec.sip));
	memcpy(rec.dip, &t->dst_v6, sizeof(rec.dip));
	rec.has_ct = !!flow->ct;
	rec.snat = test_bit(NF_FLOW_SNAT, &flow->flags);
	rec.dnat = test_bit(NF_FLOW_DNAT, &flow->flags);
	rec.tun_inner = -1;

	if (!flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_META)) {
		rec.why = NSS_TUN_OFFER_NO_META;
		goto record;
	}
	if (!flow_rule_match_key(rule, FLOW_DISSECTOR_KEY_BASIC)) {
		rec.why = NSS_TUN_OFFER_NO_BASIC;
		goto record;
	}

	flow_rule_match_meta(rule, &meta);
	flow_rule_match_basic(rule, &basic);
	rec.meta_iifidx = meta.key->ingress_ifindex;

	/* The rewritten header this direction delivers with, and the actions
	 * the rule has fields for — the same walk nss_flow_parse_dir() does.
	 * Anything else (a tunnel, VLAN/PPPoE or other encap this rule has
	 * no field for) is not claimed: leaving the flow in software is the
	 * only honest answer.
	 */
	flow_action_for_each(i, act, &rule->action) {
		if (rec.act_n < NSS_TUN_ACT_MAX)
			rec.act[rec.act_n] = act->id;
		rec.act_n++;
		switch (act->id) {
		case FLOW_ACTION_MANGLE:
			if (act->mangle.htype != FLOW_ACT_MANGLE_HDR_TYPE_ETH)
				break;
			if (act->mangle.offset > sizeof(eth) - sizeof(u32)) {
				bad_action = true;
				break;
			}
			*(u32 *)((u8 *)&eth + act->mangle.offset) =
				(*(u32 *)((u8 *)&eth + act->mangle.offset) &
				 ~act->mangle.mask) | act->mangle.val;
			break;
		case FLOW_ACTION_REDIRECT:
			if (act->dev)
				rec.redir_ifidx = act->dev->ifindex;
			break;
		case FLOW_ACTION_PRIORITY:
			priority = act->priority;
			break;
		case FLOW_ACTION_VLAN_POP:
		case FLOW_ACTION_CSUM:
			break;
		default:
			bad_action = true;
			break;
		}
	}

	rcu_read_lock();
	dev = dev_get_by_index_rcu(&init_net, rec.iifidx);
	if (dev) {
		strscpy(rec.iifname, dev->name, sizeof(rec.iifname));
		if (dev->ieee80211_ptr || dev->type == ARPHRD_RAWIP)
			foreign = true;
	}
	dev = dev_get_by_index_rcu(&init_net, rec.oifidx);
	if (dev) {
		strscpy(rec.oname, dev->name, sizeof(rec.oname));
		if (dev->ieee80211_ptr || dev->type == ARPHRD_RAWIP)
			foreign = true;
	}
	if (rec.redir_ifidx) {
		dev = dev_get_by_index_rcu(&init_net, rec.redir_ifidx);
		if (dev) {
			strscpy(rec.rname, dev->name, sizeof(rec.rname));
			if (dev->ieee80211_ptr || dev->type == ARPHRD_RAWIP)
				foreign = true;
		}
	}
	rcu_read_unlock();

	/* Identify the tunnel this connection rides. The kernel walks the
	 * egress path through the tunnel and records the tunnel's v6 endpoints
	 * and inner protocol in the tuple of the direction whose egress crossed
	 * it — for a DS-Lite inner-v4 connection that is the reply tuple —
	 * counting them in tun_num. The tuple's iifidx/oifidx name the
	 * underlay device, not the tunnel, so match the endpoints against the
	 * managed tunnels instead of the interface indexes.
	 */
	{
		const struct flow_offload_tuple *tt = NULL;

		if (t->tun_num)
			tt = t;
		else if (flow->tuplehash[!t->dir].tuple.tun_num)
			tt = &flow->tuplehash[!t->dir].tuple;

		if (tt) {
			rec.tun_num = tt->tun_num;
			rec.tun_saddr = tt->tun.src_v6;
			rec.tun_daddr = tt->tun.dst_v6;
			inner = nss_tun_inner_by_tun(&tt->tun, &tun_ifindex);
			rec.tun_inner = inner;
			tunnel = (inner >= 0);
		}
	}
	if (!tunnel) {
		/* Fallback: a managed tunnel device appearing directly at one
		 * of the ends (the shape other tunnel types / kernels use).
		 */
		tunnel = nss_tun_has_nodes(rec.iifidx) ||
			 nss_tun_has_nodes(rec.oifidx) ||
			 nss_tun_has_nodes(rec.redir_ifidx);
		if (tunnel) {
			inner = nss_tun_inner_of(rec.iifidx);
			if (inner >= 0)
				tun_ifindex = rec.iifidx;
			else {
				inner = nss_tun_inner_of(rec.oifidx);
				if (inner >= 0)
					tun_ifindex = rec.oifidx;
				else {
					inner = nss_tun_inner_of(rec.redir_ifidx);
					if (inner >= 0)
						tun_ifindex = rec.redir_ifidx;
				}
			}
		}
	}

	if (!tunnel) {
		rec.why = NSS_TUN_OFFER_NO_TUNNEL;
		goto record;
	}
	if (foreign) {
		rec.why = NSS_TUN_OFFER_FOREIGN;
		goto record;
	}
	if (!flow->ct) {
		rec.why = NSS_TUN_OFFER_NO_CT;
		goto record;
	}
	/* IPv6 flows are observed but refused: the outer-v6 rule is T3-3,
	 * behind the tunnel_outer_rule knob (default OFF).
	 */
	if (t->l3proto != NFPROTO_IPV4) {
		rec.why = NSS_TUN_OFFER_V6;
		goto record;
	}
	if (bad_action) {
		rec.why = NSS_TUN_OFFER_ACTION;
		goto record;
	}

	/* The offered direction's own ingress, resolved to the firmware's
	 * number and MTU.
	 */
	if (nss_tun_dir_ifnum(rec.meta_iifidx, &dir_ifnum, &dir_mtu)) {
		rec.why = NSS_TUN_OFFER_NO_IFNUM;
		goto record;
	}
	/* The MAC is NOT a gate. TUNIPIP6 offload holds with a zero/blank
	 * MAC: the node_addr of a TUNIPIP6 node is not filled (SIT/TUNIPIP6
	 * spec), and carry is unchanged with a blank rule MAC (prior
	 * analysis — the golden rule's "MAC" 45:00:xx was the IP header's
	 * first bytes; user policy: never gate on the MAC). And a DS-Lite
	 * egress is the tunnel, so the ORIGINAL direction's mangle carries
	 * no dst MAC — gating on it refused every DS-Lite connection. This
	 * is the same class of wrong gate as ECM's accel_delay_pkts=1,
	 * which demanded a return packet a one-way-visible tunnel flow
	 * never shows. Record whatever the mangle carried (zero for the
	 * DS-Lite ORIGINAL direction) and move on.
	 */
	rec.ifnum = dir_ifnum;
	memcpy(rec.mac, eth.h_dest, ETH_ALEN);

	/* The managed tunnel and its inner node were resolved above, from the
	 * tuple's tunnel endpoints (inner / tun_ifindex).
	 */

	/* Both directions of one connection arrive as separate offers; the
	 * rule needs both (seen == 0x3), like the vendor conn install.
	 * Returning 0 on the first direction claims the flow for this block,
	 * so the flowtable offers the other direction here next — the same
	 * shape as nss_flow_replace().
	 */
	mutex_lock(&nss_tun_rule_lock);
	{
		struct nss_tun_rule *r = nss_tun_rule_find(flow->ct);
		struct nss_tun_dir old;
		struct nss_core *core;

		if (!r) {
			r = kzalloc(sizeof(*r), GFP_KERNEL);
			if (!r) {
				mutex_unlock(&nss_tun_rule_lock);
				nss_tun_rule_failed++;
				rec.why = NSS_TUN_OFFER_CLAIM;
				ret = -ENOMEM;
				goto record;
			}
			r->ct = flow->ct;
			r->flow = flow;
			r->tun_ifindex = tun_ifindex;
			r->inner = inner;
			r->protocol = t->l4proto;
			/* [CE] Index by tuple and stamp the creation generation
			 * before the rule becomes visible to the walk.
			 */
			nss_tun_rule_set_tuple(r, flow->ct);
			r->gen = ++nss_tun_rule_gen;
			list_add(&r->list, &nss_tun_rules);
			hlist_add_head(&r->hnode,
				       &nss_tun_rule_hash[nss_tun_tuple_hash5(
					       r->tuple.flow_ip,
					       r->tuple.flow_ident,
					       r->tuple.return_ip,
					       r->tuple.return_ident,
					       r->tuple.protocol)]);
		}

		old = r->dir[t->dir];
		r->dir[t->dir].seen = true;
		r->dir[t->dir].ifnum = dir_ifnum;
		r->dir[t->dir].mtu = dir_mtu;
		memcpy(r->dir[t->dir].mac, eth.h_dest, ETH_ALEN);
		r->seen |= BIT(t->dir);
		r->priority = priority;

		if (r->seen != 0x3) {
			mutex_unlock(&nss_tun_rule_lock);
			rec.why = NSS_TUN_OFFER_CLAIM;
			ret = 0;
			goto record;
		}

		/* A refresh of an installed rule asks for nothing new unless
		 * the next hop moved.
		 */
		if (r->installed &&
		    ether_addr_equal(old.mac, r->dir[t->dir].mac) &&
		    old.ifnum == r->dir[t->dir].ifnum &&
		    old.mtu == r->dir[t->dir].mtu) {
			/* [T3-3] A refresh of an installed rule is one of
			 * the outer rule's attempt points: the flow is
			 * alive, and UL may have filled the dst_cache
			 * since the last attempt.
			 */
			nss_tun_outer_maybe(r->tun_ifindex);
			mutex_unlock(&nss_tun_rule_lock);
			rec.why = NSS_TUN_OFFER_CLAIM;
			ret = 0;
			goto record;
		}

		core = nss_wifi_core_get();
		r->installed = false;
		ret = core ? nss_tun_rule_v4(core, r, flow->ct) : -ENODEV;
		if (ret) {
			nss_tun_rule_failed++;
			/* Keep the entry: the next refresh re-offers and
			 * retries. Return the error so the flowtable does
			 * not mark the flow offloaded without a rule.
			 */
			mutex_unlock(&nss_tun_rule_lock);
			rec.why = NSS_TUN_OFFER_FW;
			goto record;
		}
		r->installed = true;
		nss_tun_rule_pushed++;
		nss_tun_ps_install(r);
		/* [CE] a rule just landed: make sure the connection-engine
		 * walk is running so its entry gets observed.
		 */
		nss_tun_walk_kick();
		/* [T3-3] An inner rule just landed for this tunnel: one of
		 * the outer rule's attempt points (its gates decide).
		 */
		nss_tun_outer_maybe(r->tun_ifindex);
		mutex_unlock(&nss_tun_rule_lock);
	}
	rec.why = NSS_TUN_OFFER_CLAIM;
	ret = 0;

record:
	nss_tun_fb_why[rec.why]++;

	mutex_lock(&nss_tun_fb_lock);
	nss_tun_ring[nss_tun_ring_next] = rec;
	nss_tun_ring_next = (nss_tun_ring_next + 1) % NSS_TUN_OFFER_RING;
	mutex_unlock(&nss_tun_fb_lock);

	return ret;
}

static int nss_tun_flow_block_cb(enum tc_setup_type type, void *type_data,
					void *cb_priv)
{
	struct flow_cls_offload *f = type_data;

	if (type != TC_SETUP_CLSFLOWER)
		return -EOPNOTSUPP;

	switch (f->command) {
	case FLOW_CLS_REPLACE:
		return nss_tun_offer(f);
	case FLOW_CLS_DESTROY:
		nss_tun_fb_destroy++;
		nss_tun_rule_destroy(f);
		return 0;
	default:
		return -EOPNOTSUPP;
	}
}

/* The flowtable's offer path for a device without ndo_setup_tc: an ip6tnl is
 * one, so its block arrives through here with the flowtable as @data. Only a
 * managed tunnel (one whose firmware node pair exists) is taken; everything
 * else is refused exactly as before.
 */
static int nss_tun_indr_cb(struct net_device *dev, struct Qdisc *sch,
					void *cb_priv, enum tc_setup_type type,
					void *type_data, void *data,
					void (*cleanup)(struct flow_block_cb *block_cb))
{
	struct flow_block_offload *f = type_data;
	struct flow_block_cb *block_cb;

	if (type != TC_SETUP_FT)
		return -EOPNOTSUPP;
	if (dev->type != ARPHRD_TUNNEL6 || !nss_tun_has_nodes(dev->ifindex))
		return -EOPNOTSUPP;
	if (f->binder_type != FLOW_BLOCK_BINDER_TYPE_CLSACT_INGRESS)
		return -EOPNOTSUPP;

	f->driver_block_list = &nss_tun_blocks;

	switch (f->command) {
	case FLOW_BLOCK_BIND:
		/* A catch-up bind (this module loading after the flowtable) carries
		 * no block pointer: nothing to look up yet.
		 */
		block_cb = NULL;
		if (f->block)
			block_cb = flow_block_cb_lookup(f->block,
					nss_tun_flow_block_cb, dev);
		if (block_cb) {
			flow_block_cb_incref(block_cb);
			return 0;
		}

		block_cb = flow_indr_block_cb_alloc(nss_tun_flow_block_cb,
					dev, dev, NULL, f, dev,
					sch, data, &nss_tun_blocks,
					cleanup);
		if (IS_ERR(block_cb))
			return PTR_ERR(block_cb);

		flow_block_cb_incref(block_cb);
		flow_block_cb_add(block_cb, f);
		list_add_tail(&block_cb->driver_list, &nss_tun_blocks);
		nss_tun_fb_bound++;
		netdev_info(dev, "nss tunipip6: flowtable block bound\n");
		return 0;
	case FLOW_BLOCK_UNBIND:
		/* A catch-up bind (this module loading after the flowtable) carries
		 * no block pointer: nothing to look up yet.
		 */
		block_cb = NULL;
		if (f->block)
			block_cb = flow_block_cb_lookup(f->block,
					nss_tun_flow_block_cb, dev);
		if (!block_cb)
			return -ENOENT;

		if (!flow_block_cb_decref(block_cb)) {
			/* T3-2: withdraw this device's rules before letting go. */
			nss_tun_rules_withdraw_tun(dev->ifindex);
			flow_indr_block_cb_remove(block_cb, f);
			list_del(&block_cb->driver_list);
			nss_tun_fb_bound--;
			netdev_info(dev, "nss tunipip6: flowtable block released\n");
		}
		return 0;
	default:
		return -EOPNOTSUPP;
	}
}

/* ---- debugfs: what the offers say, and a probe for the firmware ---- */

static struct dentry *nss_tun_dbg;

static int nss_tun_stats_show(struct seq_file *s, void *v)
{
	seq_printf(s, "bound %u\n", nss_tun_fb_bound);
	seq_printf(s, "replace %u destroy %u\n", nss_tun_fb_replace,
			nss_tun_fb_destroy);
	seq_printf(s, "verdict claim %u no-tunnel %u foreign %u no-meta %u no-basic %u no-ct %u v6 %u action %u no-ifnum %u no-mac %u fw %u\n",
			nss_tun_fb_why[NSS_TUN_OFFER_CLAIM],
			nss_tun_fb_why[NSS_TUN_OFFER_NO_TUNNEL],
			nss_tun_fb_why[NSS_TUN_OFFER_FOREIGN],
			nss_tun_fb_why[NSS_TUN_OFFER_NO_META],
			nss_tun_fb_why[NSS_TUN_OFFER_NO_BASIC],
			nss_tun_fb_why[NSS_TUN_OFFER_NO_CT],
			nss_tun_fb_why[NSS_TUN_OFFER_V6],
			nss_tun_fb_why[NSS_TUN_OFFER_ACTION],
			nss_tun_fb_why[NSS_TUN_OFFER_NO_IFNUM],
			nss_tun_fb_why[NSS_TUN_OFFER_NO_MAC],
			nss_tun_fb_why[NSS_TUN_OFFER_FW]);
	seq_printf(s, "rules pushed %u failed %u\n", nss_tun_rule_pushed,
			nss_tun_rule_failed);
	seq_printf(s, "ps enabled %u hit %llu\n", nss_tun_ps_enable,
			atomic64_read(&nss_tun_ps_hit));
	return 0;
}

static int nss_tun_offers_show(struct seq_file *s, void *v)
{
	struct nss_tun_offer_rec *r;
	u32 i, j, idx;

	mutex_lock(&nss_tun_fb_lock);
	for (i = 0; i < NSS_TUN_OFFER_RING; i++) {
		idx = (nss_tun_ring_next + NSS_TUN_OFFER_RING - 1 - i) %
			NSS_TUN_OFFER_RING;
		r = &nss_tun_ring[idx];
		if (!r->seq)
			continue;

		if (r->l3proto == NFPROTO_IPV4)
			seq_printf(s, "#%llu ts=%u dir=%u v4 %pI4:%u -> %pI4:%u\n",
					r->seq, r->ts, r->dir,
					(const __be32 *)r->sip, r->sport,
					(const __be32 *)r->dip, r->dport);
			else
			seq_printf(s, "#%llu ts=%u dir=%u v6 %pI6:%u -> %pI6:%u\n",
					r->seq, r->ts, r->dir,
					r->sip, r->sport, r->dip, r->dport);

		seq_printf(s, "  iif=%u(%s) meta_iif=%u other=%u(%s) redir=%u(%s) ct=%u snat=%u dnat=%u ifnum=%d mac=%pM act=",
					r->iifidx, r->iifname, r->meta_iifidx,
					r->oifidx, r->oname, r->redir_ifidx, r->rname,
					r->has_ct, r->snat, r->dnat, r->ifnum, r->mac);
		for (j = 0; j < r->act_n && j < NSS_TUN_ACT_MAX; j++)
			seq_printf(s, "%s%u", j ? "," : "", r->act[j]);
		seq_printf(s, " (%u) => %s", r->act_n, nss_tun_why_name[r->why]);
		if (r->tun_num)
			seq_printf(s, " tun_num=%u tun %pI6<->%pI6 inner=%d",
					r->tun_num, &r->tun_saddr, &r->tun_daddr,
					r->tun_inner);
		seq_printf(s, "\n");
	}
	mutex_unlock(&nss_tun_fb_lock);

	return 0;
}

static int nss_tun_tunnels_show(struct seq_file *s, void *v)
{
	struct nss_tun *t;

	mutex_lock(&nss_tun_lock);
	list_for_each_entry(t, &nss_tun_list, list)
		seq_printf(s, "%s ifindex=%d inner=%d outer=%d\n",
					t->dev->name, t->ifindex, t->inner, t->outer);
	mutex_unlock(&nss_tun_lock);

	return 0;
}

static int nss_tun_rules_show(struct seq_file *s, void *v)
{
	struct nss_tun_rule *r;
	__be32 flow_ip, return_ip;

	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(r, &nss_tun_rules, list) {
		/* The tuple is host-endian; %pI4 wants network order. */
		flow_ip = htonl(r->tuple.flow_ip);
		return_ip = htonl(r->tuple.return_ip);
		seq_printf(s, "%pI4:%u -> %pI4:%u proto %u tun_ifindex %d inner %d seen 0x%x installed %u prio %u\n",
					&flow_ip, r->tuple.flow_ident,
					&return_ip, r->tuple.return_ident,
					r->tuple.protocol, r->tun_ifindex, r->inner,
					r->seen, r->installed, r->priority);
	}
	mutex_unlock(&nss_tun_rule_lock);

	return 0;
}

/* [CE] The connection-engine walk's view: how much of the firmware's CE table
 * it has paged, what it matched, and the per-rule counters it banks. This is
 * the board-side proof that the CE/CME tables are being driven.
 */
static int nss_tun_cewalk_show(struct seq_file *s, void *v)
{
	struct nss_tun_rule *r;
	__be32 flow_ip, return_ip;

	seq_printf(s, "walk enable %d period_ms %d index %u\n",
		   READ_ONCE(nss_tun_ce_walk_enable),
		   READ_ONCE(nss_tun_walk_period_ms), nss_tun_walk_index);
	seq_printf(s, "req %llu rec %llu touch %llu gone %llu miss %llu err %llu stale %llu\n",
		   nss_tun_walk_req, nss_tun_walk_rec, nss_tun_walk_touch,
		   nss_tun_walk_gone, nss_tun_walk_miss, nss_tun_walk_err,
		   nss_tun_walk_stale);
	seq_printf(s, "destroy_defer %d deferred %llu\n",
		   READ_ONCE(nss_tun_destroy_defer), nss_tun_destroy_deferred);
	seq_puts(s, "rules (lastused jiffies; rx/tx firmware-carried pkts/bytes):\n");
	mutex_lock(&nss_tun_rule_lock);
	list_for_each_entry(r, &nss_tun_rules, list) {
		flow_ip = htonl(r->tuple.flow_ip);
		return_ip = htonl(r->tuple.return_ip);
		seq_printf(s, "  %pI4:%u -> %pI4:%u proto %u installed %u fw_gone %u lastused %lu rx %u/%llu tx %u/%llu\n",
				&flow_ip, r->tuple.flow_ident,
				&return_ip, r->tuple.return_ident,
				r->tuple.protocol, r->installed, r->fw_gone,
				r->lastused, r->rx_pkts, r->rx_bytes,
				r->tx_pkts, r->tx_bytes);
	}
	mutex_unlock(&nss_tun_rule_lock);
	return 0;
}

/* A raw message for the firmware, in hex: the byte-level probe the rule
 * format questions need (design 0.6: the golden rule bodies were never
 * captured, so the firmware itself is the oracle). The answer comes back in
 * the buffer — nss_msg_send writes the firmware's reply over it — and is
 * rendered into probe_result.
 */
static char nss_tun_probe_out[1024];
static DEFINE_MUTEX(nss_tun_probe_lock);

static int nss_tun_hex(int c)
{
	if (c >= '0' && c <= '9')
		return c - '0';
	if (c >= 'a' && c <= 'f')
		return c - 'a' + 10;
	if (c >= 'A' && c <= 'F')
		return c - 'A' + 10;
	return -1;
}

static ssize_t nss_tun_probe_write(struct file *file, const char __user *ubuf,
					size_t count, loff_t *ppos)
{
	u8 *buf, *msg;
	size_t mlen = 0, i, off;
	struct nss_core *core;
	int hi, lo, ret;

	if (count == 0 || count > 2048)
		return -EINVAL;

	/* Heap, not stack: the frame budget is tight and this is a probe. */
	buf = kmalloc(count, GFP_KERNEL);
	if (!buf)
		return -ENOMEM;
	if (copy_from_user(buf, ubuf, count)) {
		ret = -EFAULT;
		goto out_buf;
	}

	msg = kmalloc(512, GFP_KERNEL);
	if (!msg) {
		ret = -ENOMEM;
		goto out_buf;
	}

	hi = -1;
	for (i = 0; i < count; ) {
		int c = buf[i++];

		if (c == ' ' || c == '\n' || c == '\r' || c == '\t')
			continue;
		hi = nss_tun_hex(c);
		if (i >= count) {
			hi = -1;
			break;
		}
		lo = nss_tun_hex(buf[i++]);
		if (hi < 0 || lo < 0 || mlen >= 512)
			break;
		msg[mlen++] = (hi << 4) | lo;
	}

	if (hi < 0 || mlen == 0) {
		ret = -EINVAL;
		goto out_msg;
	}

	core = nss_wifi_core_get();
	ret = core ? nss_msg_send(core, msg, mlen) : -ENODEV;

	mutex_lock(&nss_tun_probe_lock);
	off = scnprintf(nss_tun_probe_out, sizeof(nss_tun_probe_out),
				"probe len=%zu ret=%d cm.error=%u cm.response=%u resp:",
				mlen, ret, ((struct nss_cmn_msg *)msg)->error,
				((struct nss_cmn_msg *)msg)->response);
	for (i = 0; i < mlen && i < 64; i++) {
		if (off >= sizeof(nss_tun_probe_out) - 4)
			break;
		off += scnprintf(nss_tun_probe_out + off,
						sizeof(nss_tun_probe_out) - off,
						" %02x", msg[i]);
	}
	mutex_unlock(&nss_tun_probe_lock);

	out_msg:
	kfree(msg);
	out_buf:
	kfree(buf);
	if (ret < 0)
		return ret;
	*ppos = count;
	return count;
}

static int nss_tun_probe_show(struct seq_file *s, void *v)
{
	mutex_lock(&nss_tun_probe_lock);
	seq_printf(s, "%s\n", nss_tun_probe_out);
	mutex_unlock(&nss_tun_probe_lock);

	return 0;
}

/* [N4-2] CE/CME table dump. The firmware is supposed to write a connection
 * entry into the tables registered at CE init, and look them up for every
 * packet the ipv4/ipv6 nodes see. A table that stays empty while rules are
 * installed and traffic flows says the rules create nothing in it - which
 * is what the TCP_NO_ICME exceptions and the destroy's "no connection
 * entry" refusals point at from outside. Reads the tables back after
 * syncing them for the CPU; layout
 * (CE entry 0x54 B, CME entry 0xC0 B; addresses and ports as the
 * firmware stores them, network order).
 */
#define NSS_TUN_CE_ENT		0x54
#define NSS_TUN_CME_ENT		0xC0
/* The IPv6 CE entry is 0x5C B, not 0x54 — the v4
 * stride misreads the v6 table. Field map: +0x08 proto, +0x0c flow
 * addr, +0x1c flow port, +0x28 return addr, +0x38 return port,
 * +0x48 node, +0x4c flags, +0x50 live. Addresses are the raw
 * network-order bytes.
 */
#define NSS_TUN_CE6_ENT		0x5C

static int nss_tun_ce_show(struct seq_file *s, void *unused)
{
	struct device *dev = nss_wifi_dev_get();
	static const char *const fam_name[] = { "ipv4", "ipv6" };
	int fam, i, j;

	for (fam = 0; fam < 2; fam++) {
		void *ce = nss_tun_ce_mem[fam];
		void *cme = nss_tun_cme_mem[fam];
		u32 ce_n, cme_n, ce_live = 0, cme_live = 0;

		seq_printf(s, "%s: ce %px dma %pad %u B, cme %px dma %pad %u B\n",
			   fam_name[fam], ce, &nss_tun_ce_dma[fam],
			   nss_tun_ce_size[fam], cme, &nss_tun_cme_dma[fam],
			   nss_tun_cme_size[fam]);
		if (!dev || !ce || !cme)
			continue;

		dma_sync_single_for_cpu(dev, nss_tun_ce_dma[fam],
					 nss_tun_ce_size[fam], DMA_FROM_DEVICE);
		dma_sync_single_for_cpu(dev, nss_tun_cme_dma[fam],
					 nss_tun_cme_size[fam], DMA_FROM_DEVICE);

		ce_n = nss_tun_ce_size[fam] / (fam ? NSS_TUN_CE6_ENT :
					       NSS_TUN_CE_ENT);
		for (i = 0; i < (int)ce_n; i++) {
			const u8 *e = ce + (size_t)i * (fam ? NSS_TUN_CE6_ENT :
						       NSS_TUN_CE_ENT);
			u32 w[23];
			int live = 0;

			for (j = 0; j < (fam ? 23 : 21); j++)
				w[j] = get_unaligned_le32(e + j * 4);
			if (fam) {
				/* [T3-3] R2's IPv6 CE map (see NSS_TUN_CE6_ENT
				 * above). This is the read that confirms the
				 * outer rule's entry: proto 4, the tunnel's
				 * two endpoints, an IMEM-side node pointer,
				 * and — unlike the ordinary entries, whose
				 * flags read 0x2000 — flags 0.
				 */
				live = w[20] || w[2];
				if (!live)
					continue;
				ce_live++;
				if (ce_live <= 32)
					seq_printf(s,
						   "  ce6[%d] proto %u %pI6:%u -> %pI6:%u node %08x flags %08x live %u\n",
						   i, w[2] & 0xff, e + 0x0c,
						   w[7] & 0xffff, e + 0x28,
						   w[14] & 0xffff, w[18],
						   w[19], w[20]);
				continue;
			}
			for (j = 2; j < 19; j++)
				live |= w[j] ? 1 : 0;
			if (!live)
				continue;
			ce_live++;
			if (ce_live <= 32)
				seq_printf(s,
					   "  ce[%d] proto %u %pI4:%u -> %pI4:%u"
					   " xlate %pI4:%u %pI4:%u"
					   " node %08x out %08x accel %08x act %u\n",
					   i, w[2], &w[3], w[5], &w[9], w[11],
					   &w[4], w[6], &w[10], w[12],
					   w[16], w[17], w[18], w[15]);
		}

		cme_n = nss_tun_cme_size[fam] / NSS_TUN_CME_ENT;
		for (i = 0; i < (int)cme_n; i++) {
			const u8 *e = cme + (size_t)i * NSS_TUN_CME_ENT;
			u32 w[20];
			int live = 0;

			for (j = 0; j < 20; j++)
				w[j] = get_unaligned_le32(e + j * 4);
			for (j = 1; j < 20; j++)
				live |= w[j] ? 1 : 0;
			if (!live)
				continue;
			cme_live++;
			if (fam == 0 && cme_live <= 8)
				seq_printf(s,
					   "  cme[%d] proto/mtu %08x %pI4 -> %pI4"
					   " %u -> %u ce %08x pair %08x\n",
					   i, w[0], &w[1], &w[2], w[3], w[4],
					   w[7], w[9]);
		}

		dma_sync_single_for_device(dev, nss_tun_ce_dma[fam],
						nss_tun_ce_size[fam],
						DMA_TO_DEVICE);
		dma_sync_single_for_device(dev, nss_tun_cme_dma[fam],
						nss_tun_cme_size[fam],
						DMA_TO_DEVICE);

		seq_printf(s, "%s: %u CE slots, %u live; %u CME slots, %u live\n",
			   fam_name[fam], ce_n, ce_live, cme_n, cme_live);
	}
	return 0;
}

/* [N4-2] The connection inquiry's answers (see nss_tun_inq_do). Read:
 * the ring. Write "1": inquire the last created rule; "0": clear.
 */
static int nss_tun_inq_show(struct seq_file *s, void *unused)
{
	unsigned int i, start = nss_tun_inq_next;
	int j;

	for (i = 0; i < ARRAY_SIZE(nss_tun_inq_ring); i++) {
		struct nss_tun_inq_rec *r =
			&nss_tun_inq_ring[(start + i) % ARRAY_SIZE(nss_tun_inq_ring)];
		int diff = 0;

		for (j = 0; j < 20; j++)
			diff |= (r->words[j] != r->sent[j]) ? 1 : 0;
		seq_printf(s, "inq[%u] rc %d resp %u error %u diff %d\n",
			   (start + i) % ARRAY_SIZE(nss_tun_inq_ring),
			   r->rc, r->resp, r->error, diff);
		for (j = 0; j < 20; j++)
			seq_printf(s, "  w[%02d] sent %08x -> ans %08x\n",
				   j, r->sent[j], r->words[j]);
	}
	return 0;
}

static ssize_t nss_tun_inq_write(struct file *file, const char __user *user,
				 size_t count, loff_t *ppos)
{
	char buf[8];
	struct nss_core *core;

	if (count >= sizeof(buf))
		count = sizeof(buf) - 1;
	if (copy_from_user(buf, user, count))
		return -EFAULT;
	buf[count] = '\0';

	if (buf[0] == '0') {
		memset(nss_tun_inq_ring, 0, sizeof(nss_tun_inq_ring));
		nss_tun_inq_next = 0;
	} else {
		core = nss_wifi_core_get();
		if (!core)
			return -ENODEV;
		mutex_lock(&nss_tun_rule_lock);
		if (!nss_tun_inq_last_valid) {
			mutex_unlock(&nss_tun_rule_lock);
			return -ENODATA;
		}
		nss_tun_inq_do(core);
		mutex_unlock(&nss_tun_rule_lock);
	}
	return count;
}

static int nss_tun_inq_open(struct inode *inode, struct file *file)
{
	return single_open(file, nss_tun_inq_show, NULL);
}

static const struct file_operations nss_tun_inq_fops = {
	.open			= nss_tun_inq_open,
	.read		= seq_read,
	.llseek	= seq_lseek,
	.release	= single_release,
	.write	= nss_tun_inq_write,
};

#define NSS_TUN_DBG_SEQ(_name, _show)									\
static int _name ## _open(struct inode *inode, struct file *file)	\
{															\
	return single_open(file, _show, NULL);									\
}																			\
	\
static const struct file_operations _name ## _fops = {						\
	.open			= _name ## _open,								\
	.read		= seq_read,										\
	.llseek	= seq_lseek,										\
	.release	= single_release,						\
};

NSS_TUN_DBG_SEQ(nss_tun_stats, nss_tun_stats_show)
NSS_TUN_DBG_SEQ(nss_tun_offers, nss_tun_offers_show)
NSS_TUN_DBG_SEQ(nss_tun_tunnels, nss_tun_tunnels_show)
NSS_TUN_DBG_SEQ(nss_tun_rules, nss_tun_rules_show)
NSS_TUN_DBG_SEQ(nss_tun_outer, nss_tun_outer_show)
NSS_TUN_DBG_SEQ(nss_tun_ps, nss_tun_ps_show)
NSS_TUN_DBG_SEQ(nss_tun_ce, nss_tun_ce_show)
NSS_TUN_DBG_SEQ(nss_tun_cewalk, nss_tun_cewalk_show)
NSS_TUN_DBG_SEQ(nss_tun_probe_res, nss_tun_probe_show)

static int nss_tun_probe_open(struct inode *inode, struct file *file)
{
	return single_open(file, nss_tun_probe_show, NULL);
}

static const struct file_operations nss_tun_probe_fops = {
	.open			= nss_tun_probe_open,
	.read		= seq_read,
	.llseek	= seq_lseek,
	.release	= single_release,
	.write		= nss_tun_probe_write,
};

static void nss_tun_fb_init(void)
{
	int ret;

	/* Registration catches up on flowtables already bound (the module
	 * normally loads after firewall4): the kernel replays the bind for
	 * every device an earlier indr setup touched, so the tunnels the
	 * flowtable lists get this module's block callback right away.
	 * The priv names the registration the way nss-wifi-drv names its
	 * own, so a later unregister finds this module's block callbacks.
	 */
	ret = flow_indr_dev_register(nss_tun_indr_cb, &nss_tun_blocks);
	if (ret) {
		pr_warn("nss-tun-ipip6: flowtable registration failed: %d\n",
			ret);
		return;
	}

	nss_tun_dbg = debugfs_create_dir("nss_tun_ipip6", NULL);
	debugfs_create_file("stats", 0444, nss_tun_dbg, NULL,
				&nss_tun_stats_fops);
	debugfs_create_file("offers", 0444, nss_tun_dbg, NULL,
				&nss_tun_offers_fops);
	debugfs_create_file("tunnels", 0444, nss_tun_dbg, NULL,
				&nss_tun_tunnels_fops);
	debugfs_create_file("rules", 0444, nss_tun_dbg, NULL,
				&nss_tun_rules_fops);
	debugfs_create_file("outer", 0444, nss_tun_dbg, NULL,
				&nss_tun_outer_fops);
	debugfs_create_file("ps", 0444, nss_tun_dbg, NULL,
				&nss_tun_ps_fops);
	debugfs_create_file("ce", 0444, nss_tun_dbg, NULL,
				&nss_tun_ce_fops);
	debugfs_create_file("cewalk", 0444, nss_tun_dbg, NULL,
				&nss_tun_cewalk_fops);
	debugfs_create_file("inq", 0644, nss_tun_dbg, NULL,
				&nss_tun_inq_fops);
	debugfs_create_file("probe", 0644, nss_tun_dbg, NULL,
				&nss_tun_probe_fops);
	debugfs_create_file("probe_result", 0444, nss_tun_dbg, NULL,
				&nss_tun_probe_res_fops);
}

static void nss_tun_fb_exit(void)
{
	debugfs_remove_recursive(nss_tun_dbg);
	flow_indr_dev_unregister(nss_tun_indr_cb, &nss_tun_blocks, NULL);
}

static int __init nss_tun_init(void)
{
	struct net *net;
	struct net_device *dev;
	int ret;

	/* [CE] the connection-engine walk's work item, before anything can
	 * kick it (a rule landing arms it; see nss_tun_walk_kick).
	 */
	INIT_DELAYED_WORK(&nss_tun_walk_work, nss_tun_walk_fn);

	/* [CE] The walk's own workqueue and its one message buffer. */
	nss_tun_walk_wq = alloc_workqueue("nss_tun_ce", WQ_UNBOUND, 1);
	if (!nss_tun_walk_wq)
		return -ENOMEM;

	nss_tun_walk_buf = kzalloc(NSS_TUN_WALK_BUF, GFP_KERNEL);
	if (!nss_tun_walk_buf) {
		destroy_workqueue(nss_tun_walk_wq);
		return -ENOMEM;
	}

	ret = register_netdevice_notifier(&nss_tun_nb);
	if (ret) {
		kfree(nss_tun_walk_buf);
		nss_tun_walk_buf = NULL;
		destroy_workqueue(nss_tun_walk_wq);
		return ret;
	}

	/* Tunnels already up when the module loads never see NETDEV_UP. */
	rtnl_lock();
	for_each_net(net) {
		for_each_netdev(net, dev) {
			if (dev->type == ARPHRD_TUNNEL6 && !nss_tun_find(dev))
				nss_tun_create(dev);
		}
	}
	rtnl_unlock();

	if (READ_ONCE(nss_tun_ce_init_enable))
		nss_tun_ce_init();

	nss_tun_fb_init();

	/* [PS]: if the knob was given at load time, arm the shuttle. A
	 * failed arm here is retried on the next tunnel NETDEV_UP.
	 */
	if (READ_ONCE(nss_tun_ps_enable))
		nss_tun_ps_apply(true);

	return 0;
}

static void __exit nss_tun_exit(void)
{
	struct nss_tun *t;

	/* [CE]: stop the connection-engine walk before the rules go away. */
	cancel_delayed_work_sync(&nss_tun_walk_work);
	destroy_workqueue(nss_tun_walk_wq);
	kfree(nss_tun_walk_buf);
	nss_tun_walk_buf = NULL;

	/* [PS]: stop injecting first, so no hook can fire while the rules
	 * and nodes go away; then drop the shadow table.
	 */
	nss_tun_ps_apply(false);
	nss_tun_ps_table_clear();

	/* Pull every rule first, while the firmware nodes they name still
	 * exist. fb_exit() below also withdraws per device on unbind; this
	 * covers the case where the unbind callbacks do not run.
	 */
	nss_tun_rules_withdraw_all();

	nss_tun_fb_exit();

	unregister_netdevice_notifier(&nss_tun_nb);

	mutex_lock(&nss_tun_lock);
	while (!list_empty(&nss_tun_list)) {
		t = list_first_entry(&nss_tun_list, struct nss_tun, list);
		list_del(&t->list);
		mutex_unlock(&nss_tun_lock);
		/* Free directly: nss_tun_free() would search the list for a
		 * device that is no longer on it and free nothing.
		 */
		nss_tun_destroy(t);
		mutex_lock(&nss_tun_lock);
	}
	mutex_unlock(&nss_tun_lock);
}

module_init(nss_tun_init);
module_exit(nss_tun_exit);

MODULE_LICENSE("GPL v2");
MODULE_AUTHOR("himalock <dev.clef@gmail.com>");
MODULE_DESCRIPTION("NSS IPIP6 (IPv4-in-IPv6) tunnel offload");
