/* SPDX-License-Identifier: GPL-2.0-only */
/*
 * nss-tun-ipip6-drv — shared definitions (Track C2 split).
 *
 * Structures, the outer-state enum and the shared state (locks, lists,
 * the rule hash) used across the per-subsystem units and the core.
 * Pure refactoring: these definitions move here verbatim from
 * nss_tun_ipip6.c, no behaviour change. The shared state is defined
 * non-static in nss_tun_ipip6.c and declared extern here.
 */
#ifndef _NSS_TUN_IPIP6_H
#define _NSS_TUN_IPIP6_H

#include <linux/module.h>
#include <linux/mutex.h>
#include <linux/list.h>
#include <linux/rbtree.h>
#include <linux/netdevice.h>
#include <linux/in6.h>
#include <linux/if_ether.h>
#include <net/flow_offload.h>
#include <net/netfilter/nf_conntrack.h>
#include <nss-wifi-drv/nss_transport.h>

struct nss_tun {
	struct list_head list;
	struct net_device *dev;
	int ifindex;
	int inner;
	int outer;
	struct in6_addr local;	/* tunnel local (B4) v6 — offer matching */
	struct in6_addr remote;	/* tunnel remote (AFTR) v6 */
};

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

struct nss_tun_snap {
	struct net_device *dev;
	int inner, outer;
	struct in6_addr local, remote;
};

/* Shared state — defined (non-static) in nss_tun_ipip6.c. */
extern struct mutex nss_tun_lock;
extern struct list_head nss_tun_list;
extern struct list_head nss_tun_rules;
#define NSS_TUN_RULE_HASH_BITS	10
extern struct hlist_head nss_tun_rule_hash[1 << NSS_TUN_RULE_HASH_BITS];
extern u32 nss_tun_rule_gen;
extern struct list_head nss_tun_outer_recs;

#endif /* _NSS_TUN_IPIP6_H */
