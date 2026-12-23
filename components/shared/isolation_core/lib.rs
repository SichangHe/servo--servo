/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Verified isolation core: the single source of truth for which partition a message from a
//! script event loop may reach, for web storage and for network state, which documents the
//! constellation may place in one event loop, which URLs their event loop may claim, and which
//! messages the constellation accepts from it.
//!
//! This file is plain Rust for `cargo` (the `verus!` macro erases specs and proofs when
//! `verus_keep_ghost` is unset) and is checked as is by Verus:
//! `verus --crate-type=lib components/shared/isolation_core/lib.rs`.
//!
//! The callers in `storage` and `net` reduce a message to a [`StorageRequest`] or
//! [`NetRequest`] (a total match on the message enum) and act only on what these functions
//! return. The constellation reduces a message from script to a list of [`Claim`]s.
//! Assumptions (not checked here): the `Eq`/`Hash` impls of the id and site types are
//! lawful (`obeys_key_model`, `obeys_concrete_eq`), and the caller passes the registered domain
//! of the message's own origin as the claimed site.

#![allow(unused_parens)]

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::laws_eq::obeys_concrete_eq;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash::obeys_key_model;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash::{hash_map_inv, hash_set_inv};

use std::collections::{HashMap, HashSet};
use std::hash::Hash;

verus! {

#[cfg(verus_keep_ghost)]
broadcast use vstd::std_specs::hash::group_hash_axioms;

/// Assumption on the id and site types used by Servo (derived `Eq`/`Hash`).
pub open spec fn lawful<L: PartialEq, W: PartialEq, S: PartialEq>() -> bool {
    &&& obeys_key_model::<L>() && obeys_concrete_eq::<L>()
    &&& obeys_key_model::<W>() && obeys_concrete_eq::<W>()
    &&& obeys_concrete_eq::<S>()
}

/// `a == b` on sites, with its meaning.
pub fn same_site<S: PartialEq>(a: &Option<S>, b: &Option<S>) -> (r: bool)
    requires obeys_concrete_eq::<S>(),
    ensures r == (*a == *b),
{
    proof { reveal(obeys_concrete_eq); }
    match (a, b) {
        (Some(x), Some(y)) => x.eq(y),
        (None, None) => true,
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// Web storage

/// Partition of one scope (one pipeline's channel, or an event loop's own channel): the
/// top-level site of its frame tree, the site of the frame, and the webviews it may name.
/// `None` sites are opaque (sandboxed, or not a frame): no data access.
pub struct StorageGrant<W, S> {
    pub top: Option<S>,
    pub site: Option<S>,
    pub webviews: HashSet<W>,
}

/// A web storage message from a script, reduced to what the check needs.
pub enum StorageRequest<W, S> {
    /// Length/Key/Keys/GetItem/SetItem/RemoveItem/Clear: the webview and the registered domain
    /// of the claimed origin.
    Data { webview: W, claimed_site: Option<S> },
    /// Clone of session storage; `dest_has_session_data` is `session_data.contains_key(dest)`.
    Clone { src: W, dest: W, dest_has_session_data: bool },
    /// Everything else (ListOrigins, ClearDataForSites, Exit, CollectMemoryReport, Grant,
    /// nested FromScript): never allowed from a script.
    Other,
}

/// Grants of all script event loops, as sent by the constellation. Only the verified functions
/// change them:
/// ```compile_fail,E0616
/// let mut grants = isolation_core::StorageGrants::<u8, u8, u8>::new();
/// grants.grants.clear();
/// ```
pub struct StorageGrants<L, W, S> {
    grants: HashMap<L, StorageGrant<W, S>>,
}

pub open spec fn storage_allows<W, S>(g: StorageGrant<W, S>, webview: W, claimed: Option<S>) -> bool {
    g.webviews@.contains(webview) && g.top is Some && g.site is Some && claimed == g.site
}

/// Top-level part of the storage key the handler uses: `None` for first-party
/// (top == frame site: the unpartitioned key, as before), else `Some(top)`.
pub open spec fn canon_top<S>(top: S, site: S) -> Option<S> {
    if top == site { None } else { Some(top) }
}

/// The storage partition of a granted loop: (top-level key part, frame site).
pub open spec fn storage_partition<W, S>(g: StorageGrant<W, S>) -> (Option<S>, Option<S>) {
    (canon_top(g.top.unwrap(), g.site.unwrap()), g.site)
}

pub open spec fn storage_may_send_spec<L, W, S>(
    grants: Map<L, StorageGrant<W, S>>, el: L, req: StorageRequest<W, S>) -> bool {
    grants.contains_key(el) && match req {
        StorageRequest::Data { webview, claimed_site } => storage_allows(grants[el], webview, claimed_site),
        StorageRequest::Clone { src, dest, dest_has_session_data } =>
            grants[el].webviews@.contains(src) && grants[el].webviews@.contains(dest) && !dest_has_session_data,
        StorageRequest::Other => false,
    }
}

impl<L: Eq + Hash + Copy, W: Eq + Hash + Copy, S: PartialEq> StorageGrants<L, W, S> {
    pub closed spec fn view(&self) -> Map<L, StorageGrant<W, S>> { self.grants@ }

    pub closed spec fn wf(&self) -> bool {
        &&& hash_map_inv(&self.grants)
        &&& forall|el: L| #[trigger] self.grants@.contains_key(el) ==> hash_set_inv(&self.grants@[el].webviews)
    }

    pub fn new() -> (r: Self)
        ensures r.view() == Map::<L, StorageGrant<W, S>>::empty(), r.wf(),
    {
        StorageGrants { grants: HashMap::new() }
    }

    /// Whether a script event loop may send `req`: only data requests within its grant.
    pub fn script_may_send(&self, el: L, req: &StorageRequest<W, S>) -> (r: bool)
        requires lawful::<L, W, S>(), self.wf(),
        ensures r == storage_may_send_spec(self.view(), el, *req),
    {
        let Some(g) = self.grants.get(&el) else { return false };
        match req {
            StorageRequest::Data { webview, claimed_site } =>
                g.webviews.contains(webview) && g.top.is_some() && g.site.is_some()
                    && same_site(claimed_site, &g.site),
            StorageRequest::Clone { src, dest, dest_has_session_data } =>
                g.webviews.contains(src) && g.webviews.contains(dest) && !*dest_has_session_data,
            StorageRequest::Other => false,
        }
    }

    /// Top-level part of the key for an accepted data request of `el` (see [`canon_top`]):
    /// taken from the grant, never from the message.
    pub fn partition_top(&self, el: L) -> (r: Option<&S>)
        requires lawful::<L, W, S>(), self.wf(),
            self.view().contains_key(el), self.view()[el].top is Some, self.view()[el].site is Some,
        ensures
            (match r { Some(t) => Some(*t), None => None })
                == storage_partition(self.view()[el]).0,
    {
        proof { reveal(obeys_concrete_eq); }
        let g = self.grants.get(&el).unwrap();
        let (Some(top), Some(site)) = (&g.top, &g.site) else { return None };
        if top.eq(site) { None } else { Some(top) }
    }

    /// Constellation's `Grant { event_loop, webview, top, site }`: the first grant with a
    /// site fixes (top, site) together; webviews add up.
    pub fn grant(&mut self, el: L, webview: W, top: Option<S>, site: Option<S>)
        requires lawful::<L, W, S>(), old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view().contains_key(el),
            final(self).view()[el].site == (if old(self).view().contains_key(el)
                && old(self).view()[el].site is Some { old(self).view()[el].site } else { site }),
            final(self).view()[el].top == (if old(self).view().contains_key(el)
                && old(self).view()[el].site is Some { old(self).view()[el].top } else { top }),
            final(self).view()[el].webviews@ == (if old(self).view().contains_key(el)
                { old(self).view()[el].webviews@ } else { Set::empty() }).insert(webview),
            forall|o: L| o != el ==> (#[trigger] final(self).view().contains_key(o)) == old(self).view().contains_key(o)
                && (old(self).view().contains_key(o) ==> final(self).view()[o] == old(self).view()[o]),
    {
        let (new_top, new_site, mut views) = match self.grants.remove(&el) {
            Some(g) => match g.site {
                Some(s) => (g.top, Some(s), g.webviews),
                None => (top, site, g.webviews),
            },
            None => (top, site, HashSet::new()),
        };
        views.insert(webview);
        self.grants.insert(el, StorageGrant { top: new_top, site: new_site, webviews: views });
    }

    /// The last sender of `el` is gone: no message of it can follow.
    pub fn forget(&mut self, el: L)
        requires lawful::<L, W, S>(), old(self).wf(),
        ensures final(self).wf(), final(self).view() == old(self).view().remove(el),
    {
        self.grants.remove(&el);
    }
}

/// Which storage of site `claimed` a scope with the partition (`top`, `site`) may use: `None` if
/// none, else the top-level part of its key (see [`canon_top`]).
pub open spec fn storage_key_part_spec<S>(top: Option<S>, site: Option<S>, claimed: Option<S>) -> Option<Option<S>> {
    if top is Some && site is Some && claimed == site {
        Some(canon_top(top.unwrap(), site.unwrap()))
    } else {
        None
    }
}

/// For the storage threads whose messages carry the partition in their stamp (IndexedDB, Cache
/// API, storage buckets).
pub fn storage_key_part<'a, S: PartialEq>(top: &'a Option<S>, site: &Option<S>, claimed: &Option<S>)
    -> (r: Option<Option<&'a S>>)
    requires obeys_concrete_eq::<S>(),
    ensures
        (match r { None => None, Some(None) => Some(None), Some(Some(t)) => Some(Some(*t)) })
            == storage_key_part_spec(*top, *site, *claimed),
{
    proof { reveal(obeys_concrete_eq); }
    let (Some(top), Some(own)) = (top, site) else { return None };
    if !same_site(claimed, site) { return None; }
    if top.eq(own) { Some(None) } else { Some(Some(top)) }
}

/// Two scopes that get at storage under the same key, for claims `c1` and `c2`, have the same
/// top-level site and the same site, and that is the site of the storage. So a scope reaches
/// nothing that a scope with another partition can reach.
pub proof fn lemma_storage_key_parts_separate<S>(
    t1: Option<S>, s1: Option<S>, c1: Option<S>, t2: Option<S>, s2: Option<S>, c2: Option<S>)
    requires
        storage_key_part_spec(t1, s1, c1) is Some, storage_key_part_spec(t2, s2, c2) is Some,
        (storage_key_part_spec(t1, s1, c1), c1) == (storage_key_part_spec(t2, s2, c2), c2),
    ensures t1 == t2, s1 == s2, c1 == s1,
{
}

/// Grant site of a loop (lifecycle.rs `threads[th]`).
pub open spec fn storage_key<L, W, S>(grants: Map<L, StorageGrant<W, S>>, el: L) -> Option<S> {
    if grants.contains_key(el) { grants[el].site } else { None }
}

/// An accepted data request is for the scope's own granted (top, site), never another one.
/// The handler keys an entry by `(partition_top, origin)` (`O` = origin, `site_of` = its
/// registered domain), so it writes `store.insert((partition_top, origin), v)`; every entry
/// whose (top part, origin site) differs from the grant's partition is unchanged
/// (lifecycle.rs Send step, with the partition key now two-dimensional).
pub proof fn lemma_storage_data_stays_in_partition<L, W, S, O, V>(
    grants: Map<L, StorageGrant<W, S>>, el: L, webview: W, origin: O, site_of: spec_fn(O) -> Option<S>,
    store: Map<(Option<S>, O), V>, v: V)
    requires storage_may_send_spec(grants, el, StorageRequest::Data { webview, claimed_site: site_of(origin) }),
    ensures
        storage_key(grants, el) is Some,
        grants[el].top is Some,
        site_of(origin) == storage_key(grants, el),
        grants[el].webviews@.contains(webview),
        forall|t: Option<S>, o: O| (t, site_of(o)) != storage_partition(grants[el]) ==>
            (#[trigger] store.insert((storage_partition(grants[el]).0, origin), v).contains_key((t, o)))
                == store.contains_key((t, o))
            && (store.contains_key((t, o)) ==>
                store.insert((storage_partition(grants[el]).0, origin), v)[(t, o)] == store[(t, o)]),
{
}

/// Two grants with different (top, site) pairs never share a storage key: the same frame
/// site under two different top-level sites (an a.com iframe in b.com vs. an a.com tab, or
/// vs. an a.com iframe in c.com) gets two different keys.
pub proof fn lemma_storage_partition_injective<W, S>(g1: StorageGrant<W, S>, g2: StorageGrant<W, S>)
    requires g1.top is Some, g1.site is Some, g2.top is Some, g2.site is Some,
    ensures storage_partition(g1) == storage_partition(g2) <==> (g1.top == g2.top && g1.site == g2.site),
{
}

/// An accepted Clone only fills `dest`, a webview of the same loop with no session data yet.
pub proof fn lemma_storage_clone_only_own_empty_dest<L, W, S>(
    grants: Map<L, StorageGrant<W, S>>, el: L, src: W, dest: W, busy: bool)
    requires storage_may_send_spec(grants, el, StorageRequest::Clone { src, dest, dest_has_session_data: busy }),
    ensures !busy, grants[el].webviews@.contains(src), grants[el].webviews@.contains(dest),
{
}

// ---------------------------------------------------------------------------------------------
// Network state

/// What isolates two sets of network state.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum PartitionKey<S, L> {
    /// `Site(top, frame)`: registered domain (or IP) of the top-level document of the frame
    /// tree, and of the frame itself. An a.com frame under b.com is `Site(b.com, a.com)`,
    /// an a.com tab is `Site(a.com, a.com)`: different partitions.
    Site(S, S),
    /// Sandboxed / opaque: nothing is shared with any other event loop.
    Opaque(L),
}

/// A `CoreResourceMsg` from a script, reduced to what routing needs.
pub enum NetRequest<S> {
    /// Fetch, cookies, keep-alive, file manager, history state, ...: acts in the loop's own
    /// partition, if all claims hold.
    InPartition(Vec<NetClaim<S>>),
    /// Exit, list/clear/delete-all, embedder, cache-to-disk, memory report, token, grant,
    /// nested FromScript: never allowed from a script.
    Forbidden,
}

/// What a script message says about itself, or asks for.
pub enum NetClaim<S> {
    /// Site of an origin that a request acts for: the one that servers and the response
    /// filters are told. `None` is opaque.
    Origin(Option<S>),
    /// Site of the origin or URL whose data the message reads or changes.
    Owner(Option<S>),
    /// A URL to fetch.
    Fetch(FetchClaim<S>),
    /// Any other comparison that the resource thread made itself.
    Fact(bool),
}

pub struct FetchClaim<S> {
    /// Site of the URL.
    pub site: Option<S>,
    /// It is the very URL that the scope's document was granted for.
    pub is_document: bool,
    /// `file:`
    pub is_file: bool,
    /// As a navigation: the event loop gets the response whatever origin it has.
    pub navigates: bool,
}

/// Where a script message is processed.
pub enum Route<'a, S, L> {
    Drop,
    Partition(&'a PartitionKey<S, L>),
}

pub open spec fn key_from_grant<S, L>(el: L, top: Option<S>, site: Option<S>) -> PartitionKey<S, L> {
    match (top, site) {
        (Some(t), Some(s)) => PartitionKey::Site(t, s),
        _ => PartitionKey::Opaque(el),
    }
}

/// What the constellation granted to one scope.
pub struct NetGrant<S, L> {
    pub key: PartitionKey<S, L>,
    /// Site of the URL of the document that the scope belongs to. If the document is sandboxed,
    /// it still has to request that URL, in an opaque partition.
    pub document: Option<S>,
    /// The document is a local file, so it may read others.
    pub reads_files: bool,
}

/// The frame site of a partition; `None` is opaque.
pub open spec fn key_site<S, L>(key: PartitionKey<S, L>) -> Option<S> {
    match key { PartitionKey::Site(_, site) => Some(site), PartitionKey::Opaque(_) => None }
}

pub open spec fn net_claim_ok<S, L>(grant: NetGrant<S, L>, claim: NetClaim<S>) -> bool {
    match claim {
        NetClaim::Origin(site) => site is None || site == key_site(grant.key),
        NetClaim::Owner(site) => site is Some && site == key_site(grant.key),
        NetClaim::Fetch(fetch) => fetch.is_document || (if fetch.is_file { grant.reads_files }
            else { !fetch.navigates || (fetch.site is Some
                && (fetch.site == key_site(grant.key) || fetch.site == grant.document)) }),
        NetClaim::Fact(holds) => holds,
    }
}

pub open spec fn net_claims_ok<S, L>(grant: NetGrant<S, L>, claims: Seq<NetClaim<S>>) -> bool {
    forall|i: int| 0 <= i < claims.len() ==> net_claim_ok(grant, #[trigger] claims[i])
}

pub enum RouteSpec<S, L> { Drop, Partition(PartitionKey<S, L>) }

pub open spec fn net_route_spec<S, L>(grants: Map<L, NetGrant<S, L>>, el: L, req: NetRequest<S>) -> RouteSpec<S, L> {
    match req {
        NetRequest::InPartition(claims) => if grants.contains_key(el) && net_claims_ok(grants[el], claims@) {
            RouteSpec::Partition(grants[el].key)
        } else { RouteSpec::Drop },
        NetRequest::Forbidden => RouteSpec::Drop,
    }
}

pub open spec fn route_view<'a, S, L>(r: Route<'a, S, L>) -> RouteSpec<S, L> {
    match r { Route::Drop => RouteSpec::Drop, Route::Partition(k) => RouteSpec::Partition(*k) }
}

/// Partition of each script event loop of one (public or private) group. Only the verified
/// functions change them:
/// ```compile_fail,E0616
/// let mut grants = isolation_core::NetGrants::<u8, u8>::new();
/// grants.grants.clear();
/// ```
pub struct NetGrants<L, S> {
    grants: HashMap<L, NetGrant<S, L>>,
}

impl<S: PartialEq, L> NetGrant<S, L> {
    fn is_site(&self, site: &Option<S>) -> (r: bool)
        requires obeys_concrete_eq::<S>(),
        ensures r == (site is Some && *site == key_site(self.key)),
    {
        proof { reveal(obeys_concrete_eq); }
        match (site, &self.key) {
            (Some(site), PartitionKey::Site(_, own)) => site.eq(own),
            _ => false,
        }
    }

    fn claim_holds(&self, claim: &NetClaim<S>) -> (r: bool)
        requires obeys_concrete_eq::<S>(),
        ensures r == net_claim_ok(*self, *claim),
    {
        match claim {
            NetClaim::Origin(site) => site.is_none() || self.is_site(site),
            NetClaim::Owner(site) => self.is_site(site),
            NetClaim::Fetch(fetch) => {
                if fetch.is_document { return true; }
                if fetch.is_file { return self.reads_files; }
                !fetch.navigates || self.is_site(&fetch.site)
                    || (fetch.site.is_some() && same_site(&fetch.site, &self.document))
            },
            NetClaim::Fact(holds) => *holds,
        }
    }
}

impl<L: Eq + Hash + Copy, S: PartialEq> NetGrants<L, S> {
    pub closed spec fn view(&self) -> Map<L, NetGrant<S, L>> { self.grants@ }

    /// An opaque partition belongs to exactly one loop.
    pub closed spec fn inv(&self) -> bool {
        &&& hash_map_inv(&self.grants)
        &&& forall|el: L| #[trigger] self.view().contains_key(el) && self.view()[el].key is Opaque
            ==> self.view()[el].key == PartitionKey::<S, L>::Opaque(el)
    }

    /// What the lemmas below require of the grants holds for all grants made here.
    pub proof fn lemma_opaque_keys_are_own(&self)
        requires self.inv(),
        ensures
            forall|el: L| #[trigger] self.view().contains_key(el) && self.view()[el].key is Opaque
                ==> self.view()[el].key == PartitionKey::<S, L>::Opaque(el),
    {
    }

    pub fn new() -> (r: Self)
        ensures r.view() == Map::<L, NetGrant<S, L>>::empty(), r.inv(),
    {
        NetGrants { grants: HashMap::new() }
    }

    /// `GrantEventLoop`: the first grant for a scope fixes its partition (top, frame) and
    /// document; an opaque top or frame gives a partition of the scope's own.
    pub fn grant(&mut self, el: L, top: Option<S>, site: Option<S>, document: Option<S>, reads_files: bool)
        requires lawful::<L, L, S>(), old(self).inv(),
        ensures
            final(self).inv(),
            final(self).view() == (if old(self).view().contains_key(el) { old(self).view() }
                else { old(self).view().insert(el,
                    NetGrant { key: key_from_grant(el, top, site), document, reads_files }) }),
    {
        if !self.grants.contains_key(&el) {
            let key = match (top, site) {
                (Some(t), Some(s)) => PartitionKey::Site(t, s),
                _ => PartitionKey::Opaque(el),
            };
            self.grants.insert(el, NetGrant { key, document, reads_files });
        }
    }

    /// The channel of `el` is closed and empty: no message of it can follow.
    pub fn forget(&mut self, el: L)
        requires lawful::<L, L, S>(), old(self).inv(),
        ensures final(self).inv(), final(self).view() == old(self).view().remove(el),
    {
        self.grants.remove(&el);
    }

    pub fn partition_of(&self, el: L) -> (r: Option<&PartitionKey<S, L>>)
        requires lawful::<L, L, S>(), self.inv(),
        ensures r is Some <==> self.view().contains_key(el),
            r is Some ==> *r.unwrap() == self.view()[el].key,
    {
        match self.grants.get(&el) {
            Some(grant) => Some(&grant.key),
            None => None,
        }
    }

    /// Where a script message from `el` is processed, or `Drop`. The partition comes from the
    /// grant only, never from a message field.
    pub fn route(&self, el: L, req: &NetRequest<S>) -> (r: Route<'_, S, L>)
        requires lawful::<L, L, S>(), self.inv(),
        ensures route_view(r) == net_route_spec(self.view(), el, *req),
    {
        let NetRequest::InPartition(claims) = req else { return Route::Drop };
        let Some(grant) = self.grants.get(&el) else { return Route::Drop };
        let mut i: usize = 0;
        while i < claims.len()
            invariant
                0 <= i <= claims@.len(), obeys_concrete_eq::<S>(),
                *req == NetRequest::InPartition(*claims),
                self.view().contains_key(el), *grant == self.view()[el],
                forall|k: int| 0 <= k < i ==> net_claim_ok(*grant, #[trigger] claims@[k]),
            decreases claims@.len() - i,
        {
            if !grant.claim_holds(&claims[i]) {
                assert(!net_claim_ok(*grant, claims@[i as int]));
                assert(!net_claims_ok(*grant, claims@));
                return Route::Drop;
            }
            i += 1;
        }
        assert(net_claims_ok(*grant, claims@));
        Route::Partition(&grant.key)
    }
}

/// A routed partition is the loop's own grant; an opaque one is the loop itself; so the state
/// that a script message touches is never another site's or another opaque loop's.
pub proof fn lemma_net_route_own_partition<S, L>(grants: Map<L, NetGrant<S, L>>, el: L, req: NetRequest<S>)
    requires
        forall|e: L| #[trigger] grants.contains_key(e) && grants[e].key is Opaque
            ==> grants[e].key == PartitionKey::<S, L>::Opaque(e),
    ensures
        net_route_spec(grants, el, req) is Partition ==> {
            let key = net_route_spec(grants, el, req)->Partition_0;
            key == grants[el].key && (key is Opaque ==> key == PartitionKey::<S, L>::Opaque(el))
        },
        (req is Forbidden || !grants.contains_key(el)) ==> net_route_spec(grants, el, req) is Drop,
{
}

/// What an accepted message can say and get: it acts for no other site than the granted one;
/// it reads a response as a navigation only from the granted site or that of its document; and
/// it reads a local file only if its document is one, or if it is that document.
pub proof fn lemma_net_claims_are_of_site<S, L>(
    grants: Map<L, NetGrant<S, L>>, el: L, claims: Vec<NetClaim<S>>, i: int)
    requires
        net_route_spec(grants, el, NetRequest::InPartition(claims)) is Partition,
        0 <= i < claims@.len(),
    ensures ({
        let site = key_site(grants[el].key);
        match claims@[i] {
            NetClaim::Origin(claimed) => claimed is None || claimed == site,
            NetClaim::Owner(claimed) => claimed is Some && claimed == site,
            NetClaim::Fetch(fetch) => !fetch.is_document ==> {
                &&& fetch.is_file ==> grants[el].reads_files
                &&& fetch.navigates && !fetch.is_file ==> fetch.site is Some
                    && (fetch.site == site || fetch.site == grants[el].document)
            },
            NetClaim::Fact(holds) => holds,
        }
    }),
{
    assert(net_claims_ok(grants[el], claims@));
    assert(net_claim_ok(grants[el], claims@[i]));
}

/// Granted scopes with different (top, frame) pairs never share network state: in
/// particular an a.com frame under b.com and an a.com tab (or an a.com frame under c.com)
/// are routed to different partitions, whatever they send.
pub proof fn lemma_net_top_level_separation<S, L>(
    grants: Map<L, NetGrant<S, L>>, e1: L, e2: L, r1: NetRequest<S>, r2: NetRequest<S>,
    t1: Option<S>, s1: Option<S>, t2: Option<S>, s2: Option<S>)
    requires
        forall|e: L| #[trigger] grants.contains_key(e) && grants[e].key is Opaque
            ==> grants[e].key == PartitionKey::<S, L>::Opaque(e),
        grants.contains_key(e1), grants[e1].key == key_from_grant(e1, t1, s1),
        grants.contains_key(e2), grants[e2].key == key_from_grant(e2, t2, s2),
        net_route_spec(grants, e1, r1) is Partition, net_route_spec(grants, e2, r2) is Partition,
        e1 != e2 && (t1 != t2 || s1 != s2 || t1 is None || s1 is None),
    ensures
        net_route_spec(grants, e1, r1)->Partition_0 != net_route_spec(grants, e2, r2)->Partition_0,
{
}

// ---------------------------------------------------------------------------------------------
// Which script event loop hosts a document (constellation)

/// Key under which the constellation looks up an event loop in a browsing context group.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct LoopKey<S> {
    /// Top-level site; `None` when loops are not split by top-level site.
    pub top: Option<S>,
    /// Site of the document itself.
    pub site: S,
}

pub open spec fn loop_key_spec<S>(split: bool, top: Option<S>, site: Option<S>) -> Option<LoopKey<S>> {
    match (split, top, site) {
        (false, _, Some(s)) => Some(LoopKey { top: None, site: s }),
        (true, Some(t), Some(s)) => Some(LoopKey { top: Some(t), site: s }),
        _ => None,
    }
}

/// Lookup key for a document of `site` under `top`; `None` means "never share by lookup, use a
/// new loop". Without `split` this is the site alone, as in upstream Servo. With `split`, a
/// document whose own site or top-level site is opaque never shares a loop by lookup.
pub fn loop_key<S>(split: bool, top: Option<S>, site: Option<S>) -> (r: Option<LoopKey<S>>)
    ensures r == loop_key_spec(split, top, site),
{
    match (split, top, site) {
        (false, _, Some(site)) => Some(LoopKey { top: None, site }),
        (true, Some(top), Some(site)) => Some(LoopKey { top: Some(top), site }),
        _ => None,
    }
}

/// One attempt to hand a loop the channels of a pipeline: (private browsing, top-level site,
/// site). A `None` site is opaque.
pub type LoopGrant<S> = (bool, Option<S>, Option<S>);

/// What one event loop may be granted. The constellation keeps one per event loop, for the
/// lifetime of the loop, and hands the loop a pipeline's channels only if [`Self::bind`]
/// returns true.
pub struct LoopBinding<S> {
    split: bool,
    private: bool,
    /// With `split`: (top-level site, site) of the first grant, never changed afterwards.
    key: Option<(Option<S>, Option<S>)>,
}

pub closed spec fn new_binding<S>(split: bool, private: bool) -> LoopBinding<S> {
    LoopBinding { split, private, key: None }
}

pub closed spec fn loop_admits_spec<S>(b: LoopBinding<S>, g: LoopGrant<S>) -> bool {
    !b.split || (g.0 == b.private && (b.key is None || b.key == Some((g.1, g.2))))
}

/// State after an attempt; a refused attempt changes nothing.
pub closed spec fn loop_bind_spec<S>(b: LoopBinding<S>, g: LoopGrant<S>) -> LoopBinding<S> {
    if b.split && loop_admits_spec(b, g) {
        LoopBinding { split: b.split, private: b.private, key: Some((g.1, g.2)) }
    } else {
        b
    }
}

impl<S: PartialEq> LoopBinding<S> {
    pub fn new(split: bool, private: bool) -> (r: Self)
        ensures r == new_binding::<S>(split, private),
    {
        LoopBinding { split, private, key: None }
    }

    /// Whether the loop may be handed channels for (private, top, site). Always true without
    /// `split`.
    pub fn admits(&self, private: bool, top: &Option<S>, site: &Option<S>) -> (r: bool)
        requires obeys_concrete_eq::<S>(),
        ensures r == loop_admits_spec(*self, (private, *top, *site)),
    {
        if !self.split { return true; }
        if private != self.private { return false; }
        match &self.key {
            None => true,
            Some((bound_top, bound_site)) => same_site(top, bound_top) && same_site(site, bound_site),
        }
    }

    /// Record a grant. The caller sends channels to the loop only if this returns true.
    pub fn bind(&mut self, private: bool, top: Option<S>, site: Option<S>) -> (r: bool)
        requires obeys_concrete_eq::<S>(),
        ensures
            r == loop_admits_spec(*old(self), (private, top, site)),
            *final(self) == loop_bind_spec(*old(self), (private, top, site)),
    {
        if !self.admits(private, &top, &site) { return false; }
        if self.split { self.key = Some((top, site)); }
        true
    }
}

/// Binding of a loop after any sequence of grant attempts.
pub open spec fn loop_run<S>(b: LoopBinding<S>, attempts: Seq<LoopGrant<S>>) -> LoopBinding<S>
    decreases attempts.len(),
{
    if attempts.len() == 0 { b } else {
        loop_bind_spec(loop_run(b, attempts.drop_last()), attempts.last())
    }
}

/// The `i`-th attempt was accepted, so the loop holds its channels.
pub open spec fn loop_holds<S>(b: LoopBinding<S>, attempts: Seq<LoopGrant<S>>, i: int) -> bool {
    0 <= i < attempts.len() && loop_admits_spec(loop_run(b, attempts.take(i)), attempts[i])
}

/// After any attempts, the binding remembers the key of every accepted one.
proof fn lemma_loop_run_remembers<S>(private: bool, attempts: Seq<LoopGrant<S>>, i: int)
    requires loop_holds(new_binding(true, private), attempts, i),
    ensures ({
        let b = loop_run(new_binding(true, private), attempts);
        &&& b.split && b.private == private
        &&& b.key == Some((attempts[i].1, attempts[i].2))
        &&& attempts[i].0 == private
    }),
    decreases attempts.len(),
{
    let start = new_binding::<S>(true, private);
    let before = attempts.drop_last();
    lemma_loop_run_fixed(start, before);
    if i < before.len() {
        assert(before.take(i) == attempts.take(i));
        assert(before[i] == attempts[i]);
        lemma_loop_run_remembers(private, before, i);
    } else {
        assert(before == attempts.take(i));
    }
}

proof fn lemma_loop_run_fixed<S>(b: LoopBinding<S>, attempts: Seq<LoopGrant<S>>)
    ensures
        loop_run(b, attempts).split == b.split,
        loop_run(b, attempts).private == b.private,
        !b.split ==> loop_run(b, attempts) == b,
    decreases attempts.len(),
{
    if attempts.len() > 0 { lemma_loop_run_fixed(b, attempts.drop_last()); }
}

/// With `split`, all pipeline channels a loop ever holds have one (private, top, site),
/// whatever sequence of pipelines the constellation tried to place in it.
pub proof fn lemma_split_loop_one_key<S>(private: bool, attempts: Seq<LoopGrant<S>>, i: int, j: int)
    requires
        loop_holds(new_binding(true, private), attempts, i),
        loop_holds(new_binding(true, private), attempts, j),
    ensures attempts[i] == attempts[j], attempts[i].0 == private,
{
    lemma_loop_run_remembers(private, attempts, i);
    lemma_loop_run_remembers(private, attempts, j);
}

/// Without `split`, nothing is ever refused and the lookup depends on the site alone: event
/// loop selection is what it was.
pub proof fn lemma_unsplit_unchanged<S>(private: bool, attempts: Seq<LoopGrant<S>>, g: LoopGrant<S>,
    t1: Option<S>, s1: S, t2: Option<S>, s2: S)
    ensures
        loop_admits_spec(loop_run(new_binding(false, private), attempts), g),
        (loop_key_spec(false, t1, Some(s1)) == loop_key_spec(false, t2, Some(s2))) <==> s1 == s2,
        loop_key_spec(false, t1, Some(s1)) is Some,
        loop_key_spec::<S>(false, t1, None) is None,
{
    lemma_loop_run_fixed(new_binding::<S>(false, private), attempts);
}

/// With `split`, documents find the same loop by lookup only if both sites are equal and
/// neither is opaque.
pub proof fn lemma_split_loop_key_injective<S>(t1: Option<S>, s1: Option<S>, t2: Option<S>, s2: Option<S>)
    requires
        loop_key_spec(true, t1, s1) is Some,
        loop_key_spec(true, t1, s1) == loop_key_spec(true, t2, s2),
    ensures t1 == t2, s1 == s2, t1 is Some, s1 is Some,
{
}

/// What a compromised loop can reach with `split`: scopes `e1`, `e2` are channels it holds
/// (accepted attempts `i`, `j`), granted as the constellation grants them. Whatever it sends
/// on them, network messages go to one and the same partition, or each to an opaque partition
/// that belongs to that very scope; web storage accepts one and the same partition.
pub proof fn lemma_split_loop_one_partition<L, W, S>(
    private: bool, attempts: Seq<LoopGrant<S>>, i: int, j: int,
    net: Map<L, NetGrant<S, L>>, storage: Map<L, StorageGrant<W, S>>, e1: L, e2: L,
    r1: NetRequest<S>, r2: NetRequest<S>, q1: StorageRequest<W, S>, q2: StorageRequest<W, S>)
    requires
        loop_holds(new_binding(true, private), attempts, i),
        loop_holds(new_binding(true, private), attempts, j),
        net.contains_key(e1), net[e1].key == key_from_grant(e1, attempts[i].1, attempts[i].2),
        net.contains_key(e2), net[e2].key == key_from_grant(e2, attempts[j].1, attempts[j].2),
        storage.contains_key(e1), storage[e1].top == attempts[i].1, storage[e1].site == attempts[i].2,
        storage.contains_key(e2), storage[e2].top == attempts[j].1, storage[e2].site == attempts[j].2,
    ensures
        net_route_spec(net, e1, r1) is Partition && net_route_spec(net, e2, r2) is Partition ==> {
            let (k1, k2) = (net_route_spec(net, e1, r1)->Partition_0, net_route_spec(net, e2, r2)->Partition_0);
            k1 == k2 || (k1 == PartitionKey::<S, L>::Opaque(e1) && k2 == PartitionKey::<S, L>::Opaque(e2))
        },
        q1 is Data && q2 is Data && storage_may_send_spec(storage, e1, q1) && storage_may_send_spec(storage, e2, q2)
            ==> storage_partition(storage[e1]) == storage_partition(storage[e2]),
{
    lemma_split_loop_one_key(private, attempts, i, j);
}

// ---------------------------------------------------------------------------------------------
// Navigation: which site a document is granted, and which URLs its event loop may claim

/// Where the bytes of a document come from.
#[derive(Clone, Debug)]
pub enum DocumentContent<S> {
    /// The response to a request for its URL.
    Requested,
    /// An event loop: about:blank, about:srcdoc, and results of `javascript:` URLs. `S` is the
    /// site granted to the document that wrote it; `None` is opaque.
    Authored(Option<S>),
}

/// What an event loop says about a document that it wants the constellation to load, reduced to
/// what decides whose site the document may get.
pub struct LoadRequest {
    pub url: LoadUrlKind,
    /// It comes with the result of a `javascript:` URL.
    pub has_result: bool,
    /// It comes with the text of a `srcdoc` attribute.
    pub has_srcdoc: bool,
    /// It comes with the text of a crash page.
    pub has_crash: bool,
}

pub enum LoadUrlKind {
    /// about:blank
    Blank,
    /// about:srcdoc
    Srcdoc,
    /// The event loop evaluates these itself, and sends the result.
    JavaScript,
    /// file:
    File,
    Other,
}

/// Which document a load replaces.
#[derive(Clone, Copy)]
pub enum LoadTarget {
    /// The one that the message comes from.
    Itself,
    /// That of an iframe in the one that the message comes from.
    Child,
}

/// Whose document it is that an event loop asks for.
pub enum LoadContent {
    /// The server's.
    Requested,
    /// The one that it replaces. The constellation takes the URL from there, too, and checks
    /// that the sender hosts it.
    Replaced,
    /// The one that the message names as its creator, which the sender must host.
    Creator,
    /// The one around the iframe, which the message comes from.
    Parent,
    /// Show about:blank with an opaque origin instead.
    Blocked,
}

pub open spec fn load_content_spec(request: LoadRequest, target: LoadTarget, reads_files: bool) -> Option<LoadContent> {
    if request.has_crash || request.url is JavaScript { None }
    else if request.has_result { if request.has_srcdoc { None } else { Some(LoadContent::Replaced) } }
    else if request.url is Srcdoc { if target is Child { Some(LoadContent::Parent) } else { None } }
    else if request.has_srcdoc { None }
    else if request.url is Blank { Some(LoadContent::Creator) }
    else if request.url is File && !reads_files { Some(LoadContent::Blocked) }
    else { Some(LoadContent::Requested) }
}

/// Whose content the document has that an event loop asks for; `None`: refuse the message.
/// `reads_files`: the document it comes from is a local file.
pub fn load_content(request: &LoadRequest, target: LoadTarget, reads_files: bool) -> (r: Option<LoadContent>)
    ensures r == load_content_spec(*request, target, reads_files),
{
    if request.has_crash { return None; }
    if request.has_result {
        return match request.url {
            LoadUrlKind::JavaScript => None,
            _ => if request.has_srcdoc { None } else { Some(LoadContent::Replaced) },
        };
    }
    match request.url {
        LoadUrlKind::JavaScript => None,
        LoadUrlKind::Srcdoc => match target {
            LoadTarget::Child => Some(LoadContent::Parent),
            LoadTarget::Itself => None,
        },
        _ if request.has_srcdoc => None,
        LoadUrlKind::Blank => Some(LoadContent::Creator),
        LoadUrlKind::File if !reads_files => Some(LoadContent::Blocked),
        _ => Some(LoadContent::Requested),
    }
}

/// Text that an event loop sent never passes for the response of a server, or for that of a
/// document that the sender does not host.
pub proof fn lemma_sent_content_is_authored(request: LoadRequest, target: LoadTarget, reads_files: bool)
    ensures ({
        let content = load_content_spec(request, target, reads_files);
        &&& request.has_crash ==> content is None
        &&& request.has_result || request.has_srcdoc ==>
            content is None || content->0 is Replaced || content->0 is Parent
        &&& content is Some && content->0 is Requested ==>
            !request.has_crash && !request.has_result && !request.has_srcdoc
            && (request.url is File ==> reads_files)
        &&& content is Some && content->0 is Parent ==> target is Child
    }),
{
}

/// How the site that a document's channels are granted follows from the site of its URL.
pub enum DocumentGrant<S> {
    /// The site of its URL.
    Url,
    /// Not requested: that of the document that wrote it.
    Inherited(Option<S>),
    /// Sandboxed: none.
    Opaque,
}

/// Site of the one document that a pipeline was made for. The constellation keeps it with the
/// pipeline: the channels are granted [`Self::granted`], and the event loop may later claim
/// only URLs that [`Self::admits_url`] accepts.
pub struct DocumentSite<S> {
    /// Site of the URL that the pipeline requests; `None` if it has no host.
    url: Option<S>,
    grant: DocumentGrant<S>,
    /// Its content is not that of its URL.
    authored: bool,
}

/// Why a navigation leaves the pipeline that sent its request, as claimed by the event loop.
pub enum NavigationMove<S> {
    /// The response of a URL of site `from` redirects to one of site `to`, not requested yet.
    Redirect { from: Option<S>, to: Option<S> },
    /// The response of a URL of site `from` sandboxes its document. The loop hands it over.
    SandboxedResponse { from: Option<S> },
}

pub closed spec fn document_site_spec<S>(
    sandboxed: bool, content: DocumentContent<S>, url: Option<S>) -> DocumentSite<S> {
    DocumentSite {
        url,
        grant: if sandboxed { DocumentGrant::Opaque } else {
            match content {
                DocumentContent::Requested => DocumentGrant::Url,
                // The URL is that of the author's document. If not, or if that is sandboxed, the
                // document cannot be granted what its URL suggests.
                DocumentContent::Authored(author) => if url is None || url == author {
                    DocumentGrant::Inherited(author)
                } else { DocumentGrant::Opaque },
            }
        },
        authored: content is Authored,
    }
}

impl<S> DocumentSite<S> {
    pub closed spec fn url_spec(self) -> Option<S> { self.url }

    pub closed spec fn authored_spec(self) -> bool { self.authored }

    pub closed spec fn granted_spec(self) -> Option<S> {
        match self.grant {
            DocumentGrant::Url => self.url,
            DocumentGrant::Inherited(site) => site,
            DocumentGrant::Opaque => None,
        }
    }

    /// The URL's site, or the granted one (about:blank after `document.open()`).
    pub open spec fn admits_url_spec(self, claimed: Option<S>) -> bool {
        claimed == self.url_spec() || (claimed is Some && claimed == self.granted_spec())
    }

    /// Site for the pipeline that takes the navigation over; `None`: refused.
    pub closed spec fn after_move_spec(self, m: NavigationMove<S>) -> Option<DocumentSite<S>> {
        if self.authored { None } else { match m {
            NavigationMove::Redirect { from, to } => if self.admits_url_spec(from) && to is Some {
                Some(document_site_spec(self.grant is Opaque, DocumentContent::Requested, to))
            } else { None },
            NavigationMove::SandboxedResponse { from } => if self.admits_url_spec(from) {
                Some(document_site_spec(true, DocumentContent::Requested, from))
            } else { None },
        } }
    }
}

impl<S: PartialEq> DocumentSite<S> {
    /// `url`: site of the URL that the document has.
    pub fn new(sandboxed: bool, content: DocumentContent<S>, url: Option<S>) -> (r: Self)
        requires obeys_concrete_eq::<S>(),
        ensures r == document_site_spec(sandboxed, content, url),
    {
        let authored = match &content {
            DocumentContent::Requested => false,
            DocumentContent::Authored(_) => true,
        };
        let grant = if sandboxed { DocumentGrant::Opaque } else {
            match content {
                DocumentContent::Requested => DocumentGrant::Url,
                DocumentContent::Authored(author) => if url.is_none() || same_site(&url, &author) {
                    DocumentGrant::Inherited(author)
                } else { DocumentGrant::Opaque },
            }
        };
        DocumentSite { url, grant, authored }
    }

    /// Whether the document is shown with a URL whose site it is not granted, so that its event
    /// loop has to be told that its origin is opaque.
    pub fn is_opaque_for_its_url(&self) -> (r: bool)
        ensures r == (self.url_spec() is Some && self.granted_spec() is None),
    {
        self.url.is_some() && self.granted().is_none()
    }

    /// The site to grant the pipeline's channels; `None` is opaque.
    pub fn granted(&self) -> (r: Option<&S>)
        ensures (match r { Some(s) => Some(*s), None => None }) == self.granted_spec(),
    {
        match &self.grant {
            DocumentGrant::Url => self.url.as_ref(),
            DocumentGrant::Inherited(site) => site.as_ref(),
            DocumentGrant::Opaque => None,
        }
    }

    /// Whether the event loop may say that the document has a URL of site `claimed`.
    pub fn admits_url(&self, claimed: &Option<S>) -> (r: bool)
        requires obeys_concrete_eq::<S>(),
        ensures r == self.admits_url_spec(*claimed),
    {
        if same_site(claimed, &self.url) { return true; }
        proof { reveal(obeys_concrete_eq); }
        match (claimed, self.granted()) {
            (Some(claimed), Some(granted)) => claimed.eq(granted),
            _ => false,
        }
    }

    /// Site for the pipeline that takes the navigation over from this one, which has no
    /// document yet. `None`: this pipeline cannot have got that response, refuse.
    pub fn after_move(&self, m: NavigationMove<S>) -> (r: Option<Self>)
        requires obeys_concrete_eq::<S>(),
        ensures r == self.after_move_spec(m),
    {
        // There was no request, so there is no response.
        if self.authored { return None; }
        match m {
            NavigationMove::Redirect { from, to } => {
                if !self.admits_url(&from) || to.is_none() { return None; }
                let sandboxed = match self.grant { DocumentGrant::Opaque => true, _ => false };
                Some(Self::new(sandboxed, DocumentContent::Requested, to))
            },
            NavigationMove::SandboxedResponse { from } => {
                if !self.admits_url(&from) { return None; }
                Some(Self::new(true, DocumentContent::Requested, from))
            },
        }
    }
}

/// Site of the pipeline that ends up with the navigation after `moves`, whatever the event
/// loops involved claimed; `None` if one was refused.
pub open spec fn navigation_run<S>(start: DocumentSite<S>, moves: Seq<NavigationMove<S>>) -> Option<DocumentSite<S>>
    decreases moves.len(),
{
    if moves.len() == 0 { Some(start) } else {
        match navigation_run(start, moves.drop_last()) {
            Some(site) => site.after_move_spec(moves.last()),
            None => None,
        }
    }
}

/// After any chain of redirects and handovers, a document that is shown with a URL of some
/// site runs with the channels of that very site, or with opaque ones.
pub proof fn lemma_navigation_url_matches_grant<S>(
    sandboxed: bool, content: DocumentContent<S>, url: Option<S>, moves: Seq<NavigationMove<S>>,
    claimed: Option<S>)
    requires
        navigation_run(document_site_spec(sandboxed, content, url), moves) is Some,
        navigation_run(document_site_spec(sandboxed, content, url), moves).unwrap().admits_url_spec(claimed),
    ensures ({
        let site = navigation_run(document_site_spec(sandboxed, content, url), moves).unwrap();
        &&& site.granted_spec() is None || claimed is None || claimed == site.granted_spec()
        &&& sandboxed ==> site.granted_spec() is None
    }),
    decreases moves.len(),
{
    let start = document_site_spec(sandboxed, content, url);
    if moves.len() > 0 {
        if sandboxed { lemma_navigation_sandbox_kept(start, moves); }
    }
}

/// Where the content of a document came from that is granted a site `s`, after any chain of
/// redirects and handovers: either a server of `s` answered a request of this navigation for a
/// URL of `s`, or a document that was itself granted `s` wrote it, and then there were no
/// requests at all. So an event loop cannot have content that it wrote run as another site.
pub proof fn lemma_granted_content_is_of_site<S>(
    sandboxed: bool, content: DocumentContent<S>, url: Option<S>, moves: Seq<NavigationMove<S>>)
    requires
        navigation_run(document_site_spec(sandboxed, content, url), moves) is Some,
        navigation_run(document_site_spec(sandboxed, content, url), moves).unwrap().granted_spec() is Some,
    ensures ({
        let site = navigation_run(document_site_spec(sandboxed, content, url), moves).unwrap();
        match content {
            DocumentContent::Authored(author) => moves.len() == 0 && site.granted_spec() == author,
            DocumentContent::Requested => !site.authored_spec() && site.url_spec() == site.granted_spec()
                && site.url_spec() == (if moves.len() == 0 { url } else { moves.last()->to }),
        }
    }),
    decreases moves.len(),
{
    let start = document_site_spec(sandboxed, content, url);
    if moves.len() > 0 {
        let before = moves.drop_last();
        lemma_navigation_authored_kept(start, before);
        lemma_navigation_authored_kept(start, moves);
    }
}

/// Requests never turn authored content into requested content or the reverse.
proof fn lemma_navigation_authored_kept<S>(start: DocumentSite<S>, moves: Seq<NavigationMove<S>>)
    requires navigation_run(start, moves) is Some,
    ensures
        navigation_run(start, moves).unwrap().authored == start.authored,
        start.authored ==> moves.len() == 0,
        moves.len() > 0 ==> !(navigation_run(start, moves).unwrap().grant is Inherited),
    decreases moves.len(),
{
    if moves.len() > 0 { lemma_navigation_authored_kept(start, moves.drop_last()); }
}

proof fn lemma_navigation_sandbox_kept<S>(start: DocumentSite<S>, moves: Seq<NavigationMove<S>>)
    requires start.grant is Opaque, navigation_run(start, moves) is Some,
    ensures navigation_run(start, moves).unwrap().grant is Opaque,
    decreases moves.len(),
{
    if moves.len() > 0 { lemma_navigation_sandbox_kept(start, moves.drop_last()); }
}

/// Every hop of a redirect chain is requested on channels of its own: for a URL of site `to`,
/// in the network partition (top-level site, `to`), or an opaque one that belongs to that hop.
pub proof fn lemma_navigation_hop_partition<S, L>(
    before: DocumentSite<S>, from: Option<S>, to: Option<S>, scope: L, top: Option<S>)
    requires before.after_move_spec(NavigationMove::Redirect { from, to }) is Some,
    ensures ({
        let after = before.after_move_spec(NavigationMove::Redirect { from, to }).unwrap();
        let key = key_from_grant(scope, top, after.granted_spec());
        &&& after.url_spec() == to && to is Some
        &&& key == PartitionKey::<S, L>::Opaque(scope)
            || (top is Some && key == PartitionKey::<S, L>::Site(top.unwrap(), to.unwrap()))
        &&& before.granted_spec() is Some && top is Some ==> key is Site
    }),
{
}

/// A sandboxed response that an event loop hands over, so could have forged, never runs with the
/// channels of any site. This is only about responses that are handed over in this way: for content
/// in a request to navigate, see `load_content`.
pub proof fn lemma_handed_over_response_is_opaque<S>(before: DocumentSite<S>, from: Option<S>)
    ensures
        before.after_move_spec(NavigationMove::SandboxedResponse { from }) is Some
            <==> !before.authored_spec() && before.admits_url_spec(from),
        before.after_move_spec(NavigationMove::SandboxedResponse { from }) is Some ==>
            before.after_move_spec(NavigationMove::SandboxedResponse { from }).unwrap().granted_spec() is None,
{
}

// ---------------------------------------------------------------------------------------------
// Messages from script to the constellation: who sent it, and what it may name

/// What the constellation knows about one sender: a script event loop, or the shared or service
/// workers of one origin. All their messages arrive on one channel, stamped with its id.
pub struct SenderEntry<P, N, C> {
    /// Workers have no pipelines of their own, only documents that connected to them.
    worker: bool,
    /// Pipelines whose home is this event loop, also after they were closed.
    pipelines: Vec<P>,
    /// Id namespaces that threads of this sender make ids in.
    namespaces: Vec<N>,
    /// For workers: pipelines of the documents that connected, in whose name they speak.
    clients: HashMap<P, C>,
}

/// The event loop that a pipeline lives in, and where (`C`) the pipeline is. Neither changes.
#[derive(Clone, Copy)]
pub struct PipelineHome<L, C> {
    pub event_loop: L,
    pub context: C,
}

/// Which senders may send a message, and whether it has a source pipeline.
#[derive(Clone, Copy)]
pub enum MessageClass {
    /// The message does not act for any pipeline, and its claimed source is ignored.
    Sourceless,
    /// Any sender: an event loop for one of its pipelines, a worker for a connected document.
    AnySender,
    /// Only the event loop of the source pipeline.
    Documents,
}

/// What a message says or names besides its source, in terms of what the constellation knows.
/// The constellation reduces each message to a list of these.
pub enum Claim<L, P, N, S, G, O> {
    /// Speaks for or changes this pipeline.
    Pipeline(P),
    /// Makes this pipeline, with an id in this namespace.
    NewPipeline(P, N),
    /// Speaks for or changes an object of this owner, with an id in this namespace; no owner:
    /// the message makes the object.
    Object(Option<L>, N),
    /// Speaks for or changes another object, which this sender owns; `None`: there is no such.
    Owned(Option<L>),
    /// The sender made up an id in this namespace.
    New(N),
    /// Names a browsing context of this browsing context group without owning it (postMessage,
    /// focus, window proxies); `None`: there is no such.
    Reach(Option<G>),
    /// Site of an origin that the sender says it acts for; `None` is opaque.
    Origin(Option<S>),
    /// The very origin that the sender says it acts for. Opaque ones never pass.
    ExactOrigin(O),
    /// Top-level site that the sender says it is under; `None` is opaque.
    TopSite(Option<S>),
    /// Site of a URL that the sender says its document has (referrers).
    Url(Option<S>),
    /// Any other comparison that the constellation made itself.
    Fact(bool),
}

/// What the constellation knows about the source pipeline.
pub struct SourceFacts<S, G, O> {
    /// The site its channels were granted; `None` is opaque.
    pub granted: Option<S>,
    /// The origin of its document, of that site; `None` is opaque.
    pub origin: Option<O>,
    /// The top-level site its channels were granted; `None` is opaque.
    pub top: Option<S>,
    /// Site of the URL it was made for.
    pub url: Option<S>,
    /// Its browsing context group.
    pub group: Option<G>,
}

/// All senders, their pipelines and id namespaces.
pub struct ScriptSenders<L, P, N, C> {
    senders: HashMap<L, SenderEntry<P, N, C>>,
    homes: HashMap<P, PipelineHome<L, C>>,
    namespaces: HashMap<N, L>,
}

/// Assumption on the id types used by Servo (derived `Eq`/`Hash`).
pub open spec fn lawful_ids<L: PartialEq, P: PartialEq, N: PartialEq>() -> bool {
    &&& obeys_key_model::<L>() && obeys_concrete_eq::<L>()
    &&& obeys_key_model::<P>() && obeys_concrete_eq::<P>()
    &&& obeys_key_model::<N>() && obeys_concrete_eq::<N>()
}

/// The same for the ids of event loops and ports.
pub open spec fn lawful_port_ids<L: PartialEq, P: PartialEq>() -> bool {
    &&& obeys_key_model::<L>() && obeys_concrete_eq::<L>()
    &&& obeys_key_model::<P>() && obeys_concrete_eq::<P>()
}

/// Abstract state of [`ScriptSenders`].
#[cfg(verus_keep_ghost)]
pub ghost struct SendersView<L, P, N, C> {
    pub workers: Map<L, Map<P, C>>,
    pub loops: Set<L>,
    pub homes: Map<P, PipelineHome<L, C>>,
    pub namespaces: Map<N, L>,
}

#[cfg(verus_keep_ghost)]
impl<L, P, N, C> SendersView<L, P, N, C> {
    /// Whether `el` may speak for `pipeline` in a message of this class.
    pub open spec fn source_ok(self, el: L, pipeline: P, class: MessageClass) -> bool {
        let home = self.loops.contains(el) && self.homes.contains_key(pipeline)
            && self.homes[pipeline].event_loop == el;
        let client = self.workers.contains_key(el) && self.workers[el].contains_key(pipeline);
        match class {
            MessageClass::Sourceless => self.loops.contains(el) || self.workers.contains_key(el),
            MessageClass::AnySender => home || client,
            MessageClass::Documents => home,
        }
    }

    pub open spec fn claim_ok<S, G, O>(self, el: L, source: SourceFacts<S, G, O>, claim: Claim<L, P, N, S, G, O>) -> bool {
        match claim {
            Claim::Pipeline(p) => self.homes.contains_key(p) && self.homes[p].event_loop == el,
            Claim::NewPipeline(p, n) => !self.homes.contains_key(p)
                && self.namespaces.contains_key(n) && self.namespaces[n] == el,
            Claim::Object(owner, n) => owner == Some(el)
                || (owner is None && self.namespaces.contains_key(n) && self.namespaces[n] == el),
            Claim::Owned(owner) => owner is None || owner == Some(el),
            Claim::New(n) => self.namespaces.contains_key(n) && self.namespaces[n] == el,
            Claim::Reach(group) => group is None || group == source.group,
            Claim::Origin(site) => site is None || site == source.granted,
            Claim::ExactOrigin(origin) => source.origin == Some(origin),
            Claim::TopSite(site) => site is None || site == source.top,
            Claim::Url(site) => site is None || site == source.granted || site == source.url,
            Claim::Fact(holds) => holds,
        }
    }

    /// Without the sender `el`, its pipelines and its namespaces. Other senders keep everything,
    /// also workers their clients: one may still speak for a document that `el` had.
    pub open spec fn forgotten(self, el: L) -> Self {
        SendersView {
            workers: self.workers.remove(el),
            loops: self.loops.remove(el),
            homes: self.homes.restrict(self.homes.dom().filter(|p: P| self.homes[p].event_loop != el)),
            namespaces: self.namespaces.restrict(self.namespaces.dom().filter(|n: N| self.namespaces[n] != el)),
        }
    }

    pub open spec fn admits<S, G, O>(self, el: L, pipeline: P, class: MessageClass, source: SourceFacts<S, G, O>,
        claims: Seq<Claim<L, P, N, S, G, O>>) -> bool {
        &&& self.source_ok(el, pipeline, class)
        &&& forall|i: int| 0 <= i < claims.len() ==> self.claim_ok(el, source, #[trigger] claims[i])
    }
}

impl<L: Eq + Hash + Copy, P: Eq + Hash + Copy, N: Eq + Hash + Copy, C: Copy> ScriptSenders<L, P, N, C> {
    pub closed spec fn view(&self) -> SendersView<L, P, N, C> {
        SendersView {
            workers: Map::new(
                self.senders@.dom().filter(|el: L| self.senders@[el].worker),
                |el: L| self.senders@[el].clients@),
            loops: self.senders@.dom().filter(|el: L| !self.senders@[el].worker),
            homes: self.homes@,
            namespaces: self.namespaces@,
        }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& hash_map_inv(&self.senders) && hash_map_inv(&self.homes) && hash_map_inv(&self.namespaces)
        &&& forall|el: L| #[trigger] self.senders@.contains_key(el) ==> hash_map_inv(&self.senders@[el].clients)
        // The lists that `forget` goes through name all that belongs to that sender, and only that.
        &&& forall|p: P| #[trigger] self.homes@.contains_key(p) ==>
            self.senders@.contains_key(self.homes@[p].event_loop)
            && self.senders@[self.homes@[p].event_loop].pipelines@.contains(p)
        &&& forall|n: N| #[trigger] self.namespaces@.contains_key(n) ==>
            self.senders@.contains_key(self.namespaces@[n])
            && self.senders@[self.namespaces@[n]].namespaces@.contains(n)
        &&& forall|el: L, i: int| #![trigger self.senders@[el].pipelines@[i]]
            self.senders@.contains_key(el) && 0 <= i < self.senders@[el].pipelines@.len() ==>
                self.homes@.contains_key(self.senders@[el].pipelines@[i])
                && self.homes@[self.senders@[el].pipelines@[i]].event_loop == el
        &&& forall|el: L, i: int| #![trigger self.senders@[el].namespaces@[i]]
            self.senders@.contains_key(el) && 0 <= i < self.senders@[el].namespaces@.len() ==>
                self.namespaces@.contains_key(self.senders@[el].namespaces@[i])
                && self.namespaces@[self.senders@[el].namespaces@[i]] == el
    }

    pub fn new() -> (r: Self)
        ensures
            r.wf(),
            r.view().loops == Set::<L>::empty(), r.view().workers == Map::<L, Map<P, C>>::empty(),
            r.view().homes == Map::<P, PipelineHome<L, C>>::empty(),
            r.view().namespaces == Map::<N, L>::empty(),
    {
        let r = ScriptSenders { senders: HashMap::new(), homes: HashMap::new(), namespaces: HashMap::new() };
        proof {
            assert(r.view().loops =~= Set::<L>::empty());
            assert(r.view().workers =~= Map::<L, Map<P, C>>::empty());
        }
        r
    }

    /// A new sender. False, and nothing changes, if there is one with this id.
    pub fn add_sender(&mut self, el: L, worker: bool) -> (r: bool)
        requires lawful_ids::<L, P, N>(), old(self).wf(),
        ensures
            final(self).wf(),
            r == !(old(self).view().loops.contains(el) || old(self).view().workers.contains_key(el)),
            final(self).view() == (if !r { old(self).view() }
                else if worker { SendersView { workers: old(self).view().workers.insert(el, Map::empty()), ..old(self).view() } }
                else { SendersView { loops: old(self).view().loops.insert(el), ..old(self).view() } }),
    {
        if self.senders.contains_key(&el) { return false; }
        self.senders.insert(el, SenderEntry {
            worker, pipelines: Vec::new(), namespaces: Vec::new(), clients: HashMap::new(),
        });
        proof {
            let now = self.view();
            let then = old(self).view();
            if worker {
                assert(now.workers =~= then.workers.insert(el, Map::empty()));
                assert(now.loops =~= then.loops);
            } else {
                assert(now.workers =~= then.workers);
                assert(now.loops =~= then.loops.insert(el));
            }
        }
        true
    }

    /// `el` is the home of `pipeline`. False, and nothing changes, if that pipeline already has
    /// a home, or if `el` is not an event loop.
    pub fn add_pipeline(&mut self, el: L, pipeline: P, context: C) -> (r: bool)
        requires lawful_ids::<L, P, N>(), old(self).wf(),
        ensures
            final(self).wf(),
            r == (old(self).view().loops.contains(el) && !old(self).view().homes.contains_key(pipeline)),
            final(self).view() == (if !r { old(self).view() } else {
                SendersView {
                    homes: old(self).view().homes.insert(pipeline, PipelineHome { event_loop: el, context }),
                    ..old(self).view()
                } }),
    {
        if self.homes.contains_key(&pipeline) { return false; }
        let Some(mut entry) = self.senders.remove(&el) else { return false };
        let worker = entry.worker;
        if !worker {
            entry.pipelines.push(pipeline);
            self.homes.insert(pipeline, PipelineHome { event_loop: el, context });
        }
        self.senders.insert(el, entry);
        proof {
            let now = self.view();
            let then = old(self).view();
            assert(now.workers =~= then.workers);
            assert(now.loops =~= then.loops);
            assert forall|x: P| #[trigger] self.homes@.contains_key(x) implies
                self.senders@.contains_key(self.homes@[x].event_loop) && self.senders@[self.homes@[x].event_loop].pipelines@.contains(x) by {
                let list = self.senders@[self.homes@[x].event_loop].pipelines@;
                if old(self).homes@.contains_key(x) {
                    let before = old(self).senders@[self.homes@[x].event_loop].pipelines@;
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == x;
                    assert(list[k] == x);
                } else {
                    assert(list[list.len() - 1] == x);
                }
            }
        }
        !worker
    }

    /// Threads of `el` make ids in this namespace. False, and nothing changes, if some sender
    /// already does, or if there is no such sender.
    pub fn add_namespace(&mut self, el: L, namespace: N) -> (r: bool)
        requires lawful_ids::<L, P, N>(), old(self).wf(),
        ensures
            final(self).wf(),
            r == ((old(self).view().loops.contains(el) || old(self).view().workers.contains_key(el))
                && !old(self).view().namespaces.contains_key(namespace)),
            final(self).view() == (if !r { old(self).view() } else {
                SendersView { namespaces: old(self).view().namespaces.insert(namespace, el), ..old(self).view() } }),
    {
        if self.namespaces.contains_key(&namespace) { return false; }
        let Some(mut entry) = self.senders.remove(&el) else { return false };
        entry.namespaces.push(namespace);
        self.namespaces.insert(namespace, el);
        self.senders.insert(el, entry);
        proof {
            let now = self.view();
            let then = old(self).view();
            assert(now.workers =~= then.workers);
            assert(now.loops =~= then.loops);
            assert forall|x: N| #[trigger] self.namespaces@.contains_key(x) implies
                self.senders@.contains_key(self.namespaces@[x]) && self.senders@[self.namespaces@[x]].namespaces@.contains(x) by {
                let list = self.senders@[self.namespaces@[x]].namespaces@;
                if old(self).namespaces@.contains_key(x) {
                    let before = old(self).senders@[self.namespaces@[x]].namespaces@;
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == x;
                    assert(list[k] == x);
                } else {
                    assert(list[list.len() - 1] == x);
                }
            }
        }
        true
    }

    /// The document of `pipeline` connected to the workers `el`, which may now speak for it in
    /// messages of [`MessageClass::AnySender`]. False if these are not workers.
    pub fn add_client(&mut self, el: L, pipeline: P, context: C) -> (r: bool)
        requires lawful_ids::<L, P, N>(), old(self).wf(),
        ensures
            final(self).wf(),
            r == old(self).view().workers.contains_key(el),
            final(self).view() == (if !r { old(self).view() } else {
                SendersView {
                    workers: old(self).view().workers.insert(el,
                        old(self).view().workers[el].insert(pipeline, context)),
                    ..old(self).view()
                } }),
    {
        let Some(mut entry) = self.senders.remove(&el) else { return false };
        let worker = entry.worker;
        if worker { entry.clients.insert(pipeline, context); }
        self.senders.insert(el, entry);
        proof {
            let now = self.view();
            let then = old(self).view();
            assert(now.loops =~= then.loops);
            if worker {
                assert(now.workers =~= then.workers.insert(el, then.workers[el].insert(pipeline, context)));
            } else {
                assert(now.workers =~= then.workers);
            }
        }
        worker
    }

    /// The channel of `el` is closed and empty: no message of it can follow.
    pub fn forget(&mut self, el: L)
        requires lawful_ids::<L, P, N>(), old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().forgotten(el),
    {
        let Some(entry) = self.senders.remove(&el) else {
            proof {
                let now = self.view();
                let then = old(self).view().forgotten(el);
                assert(now.workers =~= then.workers);
                assert(now.loops =~= then.loops);
                assert(now.homes =~= then.homes);
                assert(now.namespaces =~= then.namespaces);
            }
            return;
        };
        let mut i: usize = 0;
        while i < entry.pipelines.len()
            invariant
                lawful_ids::<L, P, N>(),
                0 <= i <= entry.pipelines@.len(),
                old(self).wf(), old(self).senders@.contains_key(el), old(self).senders@[el] == entry,
                self.senders@ == old(self).senders@.remove(el),
                self.namespaces == old(self).namespaces,
                hash_map_inv(&self.senders), hash_map_inv(&self.homes),
                forall|p: P| #![trigger self.homes@.contains_key(p)]
                    old(self).homes@.contains_key(p) && old(self).homes@[p].event_loop != el ==>
                        self.homes@.contains_key(p),
                forall|p: P| #![trigger self.homes@.contains_key(p)]
                    self.homes@.contains_key(p) ==> old(self).homes@.contains_key(p)
                        && self.homes@[p] == old(self).homes@[p],
                forall|p: P| #![trigger self.homes@.contains_key(p)]
                    self.homes@.contains_key(p) && self.homes@[p].event_loop == el ==>
                        exists|k: int| i <= k < entry.pipelines@.len() && entry.pipelines@[k] == p,
            decreases entry.pipelines@.len() - i,
        {
            assert(old(self).senders@[el].pipelines@[i as int] == entry.pipelines@[i as int]);
            self.homes.remove(&entry.pipelines[i]);
            i += 1;
        }
        let ghost homes = self.homes;
        let mut j: usize = 0;
        while j < entry.namespaces.len()
            invariant
                lawful_ids::<L, P, N>(),
                0 <= j <= entry.namespaces@.len(),
                old(self).wf(), old(self).senders@.contains_key(el), old(self).senders@[el] == entry,
                self.senders@ == old(self).senders@.remove(el),
                self.homes == homes,
                forall|p: P| #![trigger homes@.contains_key(p)]
                    old(self).homes@.contains_key(p) && old(self).homes@[p].event_loop != el ==>
                        homes@.contains_key(p),
                forall|p: P| #![trigger homes@.contains_key(p)]
                    homes@.contains_key(p) ==> old(self).homes@.contains_key(p)
                        && homes@[p] == old(self).homes@[p] && homes@[p].event_loop != el,
                hash_map_inv(&self.senders), hash_map_inv(&self.namespaces),
                forall|n: N| #![trigger self.namespaces@.contains_key(n)]
                    old(self).namespaces@.contains_key(n) && old(self).namespaces@[n] != el ==>
                        self.namespaces@.contains_key(n),
                forall|n: N| #![trigger self.namespaces@.contains_key(n)]
                    self.namespaces@.contains_key(n) ==> old(self).namespaces@.contains_key(n)
                        && self.namespaces@[n] == old(self).namespaces@[n],
                forall|n: N| #![trigger self.namespaces@.contains_key(n)]
                    self.namespaces@.contains_key(n) && self.namespaces@[n] == el ==>
                        exists|k: int| j <= k < entry.namespaces@.len() && entry.namespaces@[k] == n,
            decreases entry.namespaces@.len() - j,
        {
            assert(old(self).senders@[el].namespaces@[j as int] == entry.namespaces@[j as int]);
            self.namespaces.remove(&entry.namespaces[j]);
            j += 1;
        }
        proof {
            assert forall|o: L, k: int| self.senders@.contains_key(o) && 0 <= k < self.senders@[o].pipelines@.len()
                implies self.homes@.contains_key(#[trigger] self.senders@[o].pipelines@[k])
                    && self.homes@[self.senders@[o].pipelines@[k]].event_loop == o by {
                assert(o != el && old(self).senders@.contains_key(o));
                assert(old(self).senders@[o].pipelines@[k] == self.senders@[o].pipelines@[k]);
                let p = self.senders@[o].pipelines@[k];
                assert(old(self).homes@.contains_key(p) && old(self).homes@[p].event_loop == o);
                assert(self.homes == homes && homes@.contains_key(p));
            }
            assert forall|o: L, k: int| self.senders@.contains_key(o) && 0 <= k < self.senders@[o].namespaces@.len()
                implies self.namespaces@.contains_key(#[trigger] self.senders@[o].namespaces@[k])
                    && self.namespaces@[self.senders@[o].namespaces@[k]] == o by {
                assert(o != el && old(self).senders@.contains_key(o));
                assert(old(self).senders@[o].namespaces@[k] == self.senders@[o].namespaces@[k]);
                let n = self.senders@[o].namespaces@[k];
                assert(old(self).namespaces@.contains_key(n) && old(self).namespaces@[n] == o);
                assert(self.namespaces@.contains_key(n));
            }
            let now = self.view();
            let then = old(self).view().forgotten(el);
            assert(now.workers =~= then.workers);
            assert(now.loops =~= then.loops);
            assert(now.homes =~= then.homes);
            assert(now.namespaces =~= then.namespaces);
        }
    }

    /// The event loop that `pipeline` lives in, and where the pipeline is.
    pub fn home(&self, pipeline: P) -> (r: Option<&PipelineHome<L, C>>)
        requires lawful_ids::<L, P, N>(), self.wf(),
        ensures r is Some <==> self.view().homes.contains_key(pipeline),
            r is Some ==> *r.unwrap() == self.view().homes[pipeline],
    {
        self.homes.get(&pipeline)
    }

    /// Where the pipeline is that `el` speaks for. This is what the constellation goes by, not
    /// the webview that the message claims. `None`: `el` may not speak for it.
    pub fn source(&self, el: L, pipeline: P, class: MessageClass) -> (r: Option<C>)
        requires lawful_ids::<L, P, N>(), self.wf(),
        ensures
            r is Some ==> self.view().source_ok(el, pipeline, class),
            !(class is Sourceless) && self.view().source_ok(el, pipeline, class) ==> r is Some,
            r is Some && self.view().loops.contains(el) ==> r.unwrap() == self.view().homes[pipeline].context,
            r is Some && self.view().workers.contains_key(el) ==> r.unwrap() == self.view().workers[el][pipeline],
    {
        proof { reveal(obeys_concrete_eq); }
        let entry = self.senders.get(&el)?;
        if entry.worker {
            match class {
                MessageClass::AnySender | MessageClass::Sourceless => match entry.clients.get(&pipeline) {
                    Some(context) => Some(*context),
                    None => None,
                },
                MessageClass::Documents => None,
            }
        } else {
            match self.homes.get(&pipeline) {
                Some(home) => if home.event_loop.eq(&el) { Some(home.context) } else { None },
                None => None,
            }
        }
    }

    fn makes_ids_in(&self, el: L, namespace: &N) -> (r: bool)
        requires lawful_ids::<L, P, N>(), self.wf(),
        ensures r == (self.view().namespaces.contains_key(*namespace) && self.view().namespaces[*namespace] == el),
    {
        proof { reveal(obeys_concrete_eq); }
        match self.namespaces.get(namespace) {
            Some(owner) => owner.eq(&el),
            None => false,
        }
    }

    fn claim_holds<S: PartialEq, G: PartialEq, O: PartialEq>(&self, el: L, source: &SourceFacts<S, G, O>, claim: &Claim<L, P, N, S, G, O>) -> (r: bool)
        requires lawful_ids::<L, P, N>(), obeys_concrete_eq::<S>(), obeys_concrete_eq::<G>(), obeys_concrete_eq::<O>(), self.wf(),
        ensures r == self.view().claim_ok(el, *source, *claim),
    {
        proof { reveal(obeys_concrete_eq); }
        match claim {
            Claim::Pipeline(pipeline) => match self.homes.get(pipeline) {
                Some(home) => home.event_loop.eq(&el),
                None => false,
            },
            Claim::Owned(owner) => match owner {
                Some(owner) => owner.eq(&el),
                None => true,
            },
            Claim::New(namespace) => self.makes_ids_in(el, namespace),
            Claim::NewPipeline(pipeline, namespace) =>
                !self.homes.contains_key(pipeline) && self.makes_ids_in(el, namespace),
            Claim::Object(owner, namespace) => match owner {
                Some(owner) => owner.eq(&el),
                None => self.makes_ids_in(el, namespace),
            },
            Claim::Reach(group) => group.is_none() || same_site(group, &source.group),
            Claim::Origin(site) => site.is_none() || same_site(site, &source.granted),
            Claim::ExactOrigin(origin) => match &source.origin {
                Some(own) => origin.eq(own),
                None => false,
            },
            Claim::TopSite(site) => site.is_none() || same_site(site, &source.top),
            Claim::Url(site) => site.is_none() || same_site(site, &source.granted) || same_site(site, &source.url),
            Claim::Fact(holds) => *holds,
        }
    }

    /// Whether the constellation acts on a message that arrived on the channel of `el` and
    /// claims to come from `pipeline`. All or nothing: one bad claim refuses the message.
    pub fn admits<S: PartialEq, G: PartialEq, O: PartialEq>(&self, el: L, pipeline: P, class: MessageClass,
        source: &SourceFacts<S, G, O>, claims: &Vec<Claim<L, P, N, S, G, O>>) -> (r: bool)
        requires lawful_ids::<L, P, N>(), obeys_concrete_eq::<S>(), obeys_concrete_eq::<G>(), obeys_concrete_eq::<O>(), self.wf(),
        ensures r == self.view().admits(el, pipeline, class, *source, claims@),
    {
        let known = match class {
            MessageClass::Sourceless => self.senders.contains_key(&el),
            _ => self.source(el, pipeline, class).is_some(),
        };
        if !known { return false; }
        let mut i: usize = 0;
        while i < claims.len()
            invariant
                0 <= i <= claims@.len(),
                lawful_ids::<L, P, N>(), obeys_concrete_eq::<S>(), obeys_concrete_eq::<G>(), obeys_concrete_eq::<O>(), self.wf(),
                forall|k: int| 0 <= k < i ==> self.view().claim_ok(el, *source, #[trigger] claims@[k]),
            decreases claims@.len() - i,
        {
            if !self.claim_holds(el, source, &claims[i]) {
                assert(!self.view().claim_ok(el, *source, claims@[i as int]));
                return false;
            }
            i += 1;
        }
        true
    }
}

/// No event loop but its home can speak for a pipeline, whatever it sends: neither as the source
/// nor by naming it. Workers can as a source only if its document connected to them.
pub proof fn lemma_only_home_speaks_for_pipeline<L, P, N, C, S, G, O>(
    s: SendersView<L, P, N, C>, home: L, sender: L, victim: P, pipeline: P, class: MessageClass,
    source: SourceFacts<S, G, O>, claims: Seq<Claim<L, P, N, S, G, O>>, i: int)
    requires
        s.homes.contains_key(victim), s.homes[victim].event_loop == home, sender != home,
        s.admits(sender, pipeline, class, source, claims),
    ensures
        pipeline == victim && !(class is Sourceless) ==>
            class is AnySender && s.workers.contains_key(sender) && s.workers[sender].contains_key(victim),
        0 <= i < claims.len() ==> claims[i] != Claim::<L, P, N, S, G, O>::Pipeline(victim)
            && !(claims[i] is NewPipeline && claims[i]->NewPipeline_0 == victim)
            && !(claims[i] is Object && claims[i]->Object_0 == Some(home))
            && claims[i] != Claim::<L, P, N, S, G, O>::Owned(Some(home)),
{
    if 0 <= i < claims.len() { assert(s.claim_ok(sender, source, claims[i])); }
}

/// Of a forgotten sender, no message is accepted, and nobody can name its pipelines as their own
/// or make ids in its namespaces.
pub proof fn lemma_forgotten_sender_is_gone<L, P, N, C, S, G, O>(
    s: SendersView<L, P, N, C>, gone: L, sender: L, pipeline: P, class: MessageClass,
    source: SourceFacts<S, G, O>, claims: Seq<Claim<L, P, N, S, G, O>>, i: int, theirs: P, namespace: N)
    requires
        s.forgotten(gone).admits(sender, pipeline, class, source, claims),
        s.homes.contains_key(theirs), s.homes[theirs].event_loop == gone,
        s.namespaces.contains_key(namespace), s.namespaces[namespace] == gone,
    ensures
        sender != gone,
        pipeline == theirs && !(class is Sourceless) ==> class is AnySender && s.workers.contains_key(sender),
        0 <= i < claims.len() ==> claims[i] != Claim::<L, P, N, S, G, O>::Pipeline(theirs)
            && !makes_id_in(claims[i], namespace),
{
    if 0 <= i < claims.len() { assert(s.forgotten(gone).claim_ok(sender, source, claims[i])); }
}

/// Forgetting a sender removes its pipelines and namespaces, and nothing of another sender.
pub proof fn lemma_forgetting_changes_no_other_sender<L, P, N, C>(
    s: SendersView<L, P, N, C>, gone: L, other: L, pipeline: P, namespace: N)
    requires other != gone,
    ensures ({
        let after = s.forgotten(gone);
        &&& after.homes.contains_key(pipeline) <==>
            s.homes.contains_key(pipeline) && s.homes[pipeline].event_loop != gone
        &&& after.homes.contains_key(pipeline) ==> after.homes[pipeline] == s.homes[pipeline]
        &&& after.namespaces.contains_key(namespace) <==>
            s.namespaces.contains_key(namespace) && s.namespaces[namespace] != gone
        &&& after.namespaces.contains_key(namespace) ==> after.namespaces[namespace] == s.namespaces[namespace]
        &&& after.loops.contains(other) == s.loops.contains(other)
        &&& after.workers.contains_key(other) == s.workers.contains_key(other)
        &&& after.workers.contains_key(other) ==> after.workers[other] == s.workers[other]
    }),
{
}

/// An accepted origin is opaque or of the site that the source pipeline was granted, or, where
/// that matters, the very origin of its document; a top-level site is the granted one; and a
/// referrer is of the granted site or of that of its own URL.
pub proof fn lemma_admitted_origin_is_granted<L, P, N, C, S, G, O>(
    s: SendersView<L, P, N, C>, sender: L, pipeline: P, class: MessageClass,
    source: SourceFacts<S, G, O>, claims: Seq<Claim<L, P, N, S, G, O>>, i: int)
    requires s.admits(sender, pipeline, class, source, claims), 0 <= i < claims.len(),
    ensures
        claims[i] is Origin && claims[i]->Origin_0 is Some ==> claims[i]->Origin_0 == source.granted,
        claims[i] is ExactOrigin ==> source.origin == Some(claims[i]->ExactOrigin_0),
        claims[i] is TopSite && claims[i]->TopSite_0 is Some ==> claims[i]->TopSite_0 == source.top,
        claims[i] is Url && claims[i]->Url_0 is Some ==>
            claims[i]->Url_0 == source.granted || claims[i]->Url_0 == source.url,
        claims[i] is Reach && claims[i]->Reach_0 is Some ==> claims[i]->Reach_0 == source.group,
{
    assert(s.claim_ok(sender, source, claims[i]));
}

/// Whether a claim says that the sender makes ids in namespace `n`.
pub open spec fn makes_id_in<L, P, N, S, G, O>(claim: Claim<L, P, N, S, G, O>, n: N) -> bool {
    match claim {
        Claim::New(m) => m == n,
        Claim::NewPipeline(_, m) => m == n,
        Claim::Object(owner, m) => owner is None && m == n,
        _ => false,
    }
}

/// Ids that two senders made up are never equal: they are in different namespaces. So one
/// cannot take an id before the other uses it.
pub proof fn lemma_new_ids_are_disjoint<L, P, N, C, S, G, O>(
    s: SendersView<L, P, N, C>, a: L, b: L, n: N, m: N, sa: SourceFacts<S, G, O>, sb: SourceFacts<S, G, O>,
    ca: Claim<L, P, N, S, G, O>, cb: Claim<L, P, N, S, G, O>)
    requires
        a != b,
        s.claim_ok(a, sa, ca), makes_id_in(ca, n),
        s.claim_ok(b, sb, cb), makes_id_in(cb, m),
    ensures n != m,
{
}

/// Whether a message from `postMessage` may be sent to the event loop of the target document.
/// `intended`: the `targetOrigin`, `None` if any; `actual`: the document's origin, `None` if
/// opaque.
pub fn may_post_to<O: PartialEq>(intended: &Option<O>, actual: &Option<O>) -> (r: bool)
    requires obeys_concrete_eq::<O>(),
    ensures r == (intended is None || intended == actual),
{
    intended.is_none() || same_site(intended, actual)
}

// ---------------------------------------------------------------------------------------------
// Message ports: they move between event loops, so the right to use one moves with them

/// Who may use a port.
pub struct PortRecord<L> {
    /// Where the port is: it was made there, or the last message with it was delivered there.
    /// More than one only after a service worker sent it.
    users: HashSet<L>,
    /// Everywhere the port is or was. These forward what still arrives there for the port.
    holders: HashSet<L>,
    /// A user put the port into a message that has not been delivered.
    posted: bool,
}

pub struct PortHolders<L, P> {
    ports: HashMap<P, PortRecord<L>>,
}

/// Abstract state of one port.
#[cfg(verus_keep_ghost)]
pub ghost struct PortView<L> {
    pub users: Set<L>,
    pub holders: Set<L>,
    pub posted: bool,
}

pub open spec fn port_used<L, P>(ports: Map<P, PortView<L>>, el: L, port: P) -> bool {
    ports.contains_key(port) && ports[port].users.contains(el)
}

pub open spec fn port_held<L, P>(ports: Map<P, PortView<L>>, el: L, port: P) -> bool {
    ports.contains_key(port) && ports[port].holders.contains(el)
}

pub open spec fn new_port<L>(el: L) -> PortView<L> {
    PortView { users: Set::empty().insert(el), holders: Set::empty().insert(el), posted: false }
}

pub open spec fn port_create<L, P>(ports: Map<P, PortView<L>>, el: L, port: P) -> Map<P, PortView<L>> {
    if ports.contains_key(port) { ports } else { ports.insert(port, new_port(el)) }
}

pub open spec fn port_post<L, P>(ports: Map<P, PortView<L>>, el: L, port: P) -> Map<P, PortView<L>> {
    if !port_used(ports, el, port) { ports } else {
        ports.insert(port, PortView { posted: true, ..ports[port] })
    }
}

pub open spec fn port_deliver<L, P>(ports: Map<P, PortView<L>>, el: L, port: P, shared: bool) -> Map<P, PortView<L>> {
    if !ports.contains_key(port) || !ports[port].posted { ports } else {
        ports.insert(port, PortView {
            users: (if shared { ports[port].users } else { Set::empty() }).insert(el),
            holders: ports[port].holders.insert(el),
            posted: false,
        })
    }
}

impl<L: Eq + Hash + Copy, P: Eq + Hash + Copy> PortHolders<L, P> {
    pub closed spec fn view(&self) -> Map<P, PortView<L>> {
        self.ports@.map_values(|r: PortRecord<L>|
            PortView { users: r.users@, holders: r.holders@, posted: r.posted })
    }

    pub closed spec fn wf(&self) -> bool {
        &&& hash_map_inv(&self.ports)
        &&& forall|p: P| #[trigger] self.ports@.contains_key(p) ==>
            hash_set_inv(&self.ports@[p].users) && hash_set_inv(&self.ports@[p].holders)
    }

    pub fn new() -> (r: Self)
        ensures r.wf(), r.view() == Map::<P, PortView<L>>::empty(),
    {
        let r = PortHolders { ports: HashMap::new() };
        proof { assert(r.view() =~= Map::<P, PortView<L>>::empty()); }
        r
    }

    /// `el` made `port`. Does nothing if the port exists.
    pub fn create(&mut self, el: L, port: P)
        requires lawful_port_ids::<L, P>(), old(self).wf(),
        ensures final(self).wf(), final(self).view() == port_create(old(self).view(), el, port),
    {
        if !self.ports.contains_key(&port) {
            let mut users = HashSet::new();
            users.insert(el);
            let mut holders = HashSet::new();
            holders.insert(el);
            self.ports.insert(port, PortRecord { users, holders, posted: false });
        }
        proof { assert(self.view() =~= port_create(old(self).view(), el, port)); }
    }

    /// `el` sent a message that contains `port` towards another event loop. It can be delivered
    /// once.
    pub fn post(&mut self, el: L, port: P)
        requires lawful_port_ids::<L, P>(), old(self).wf(),
        ensures final(self).wf(), final(self).view() == port_post(old(self).view(), el, port),
    {
        if let Some(record) = self.ports.remove(&port) {
            let posted = record.posted || record.users.contains(&el);
            self.ports.insert(port, PortRecord { users: record.users, holders: record.holders, posted });
        }
        proof { assert(self.view() =~= port_post(old(self).view(), el, port)); }
    }

    /// A message that contains `port` is about to be delivered to `el`, which gets the port
    /// from its users. `shared`: they may use it, too, since nobody knows which one gets it.
    pub fn deliver(&mut self, el: L, port: P, shared: bool)
        requires lawful_port_ids::<L, P>(), old(self).wf(),
        ensures final(self).wf(), final(self).view() == port_deliver(old(self).view(), el, port, shared),
    {
        if let Some(record) = self.ports.remove(&port) {
            if record.posted {
                let mut users = if shared { record.users } else { HashSet::new() };
                users.insert(el);
                let mut holders = record.holders;
                holders.insert(el);
                self.ports.insert(port, PortRecord { users, holders, posted: false });
            } else {
                self.ports.insert(port, record);
            }
        }
        proof { assert(self.view() =~= port_deliver(old(self).view(), el, port, shared)); }
    }

    pub fn remove(&mut self, port: P)
        requires lawful_port_ids::<L, P>(), old(self).wf(),
        ensures final(self).wf(), final(self).view() == old(self).view().remove(port),
    {
        self.ports.remove(&port);
        proof { assert(self.view() =~= old(self).view().remove(port)); }
    }

    /// Whether `el` may move, close or entangle `port`: it is in that loop. `exists`: whether
    /// the constellation has any other state for this port. If neither, the port was closed; it
    /// may still be named, which has no effect ([`lemma_closed_port_is_inert`]).
    pub fn may_use(&self, el: L, port: P, exists: bool) -> (r: bool)
        requires lawful_port_ids::<L, P>(), self.wf(),
        ensures r == (if self.view().contains_key(port) { port_used(self.view(), el, port) } else { !exists }),
    {
        match self.ports.get(&port) {
            Some(record) => record.users.contains(&el),
            None => !exists,
        }
    }

    /// Whether `el` is or was where `port` is.
    pub fn holds(&self, el: L, port: P) -> (r: bool)
        requires lawful_port_ids::<L, P>(), self.wf(),
        ensures r == port_held(self.view(), el, port),
    {
        match self.ports.get(&port) {
            Some(record) => record.holders.contains(&el),
            None => false,
        }
    }

    /// Whether `el` may send a message to `port`, whose other end is `peer`: it has the other
    /// end, or forwards what others sent to `port` when that was in `el`.
    pub fn may_send_to(&self, el: L, port: P, peer: Option<P>, exists: bool) -> (r: PortSender)
        requires lawful_port_ids::<L, P>(), self.wf(),
        ensures r == port_sender_spec(self.view(), el, port, peer, exists),
    {
        let has_peer = match &peer {
            Some(peer) => match self.ports.get(peer) {
                Some(record) => record.users.contains(&el),
                None => false,
            },
            None => false,
        };
        if has_peer { return PortSender::Itself; }
        match self.ports.get(&port) {
            Some(record) => if record.holders.contains(&el) { PortSender::Forwards } else { PortSender::Nobody },
            None => if exists { PortSender::Nobody } else { PortSender::Forwards },
        }
    }
}

/// In what role an event loop may send to a port.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum PortSender {
    /// It must not.
    Nobody,
    /// In its own name: it has the other end.
    Itself,
    /// Only what others sent; it cannot be checked who.
    Forwards,
}

pub open spec fn port_sender_spec<L, P>(
    ports: Map<P, PortView<L>>, el: L, port: P, peer: Option<P>, exists: bool) -> PortSender {
    if peer is Some && port_used(ports, el, peer.unwrap()) { PortSender::Itself }
    else if port_held(ports, el, port) || (!ports.contains_key(port) && !exists) { PortSender::Forwards }
    else { PortSender::Nobody }
}

/// One step on the ports of the constellation: what an event loop asked for, or a delivery.
#[cfg(verus_keep_ghost)]
pub ghost enum PortStep<L, P> {
    Create(L, P),
    Post(L, P),
    Deliver(L, P, bool),
    Remove(P),
}

pub open spec fn port_step<L, P>(ports: Map<P, PortView<L>>, step: PortStep<L, P>) -> Map<P, PortView<L>> {
    match step {
        PortStep::Create(el, p) => port_create(ports, el, p),
        PortStep::Post(el, p) => port_post(ports, el, p),
        PortStep::Deliver(el, p, shared) => port_deliver(ports, el, p, shared),
        PortStep::Remove(p) => ports.remove(p),
    }
}

pub open spec fn port_run<L, P>(ports: Map<P, PortView<L>>, steps: Seq<PortStep<L, P>>) -> Map<P, PortView<L>>
    decreases steps.len(),
{
    if steps.len() == 0 { ports } else { port_step(port_run(ports, steps.drop_last()), steps.last()) }
}

/// `owner` alone created `port`. This follows from the claims of the messages that create ports:
/// see [`lemma_admitted_ports_have_one_creator`].
pub open spec fn only_created_by<L, P>(steps: Seq<PortStep<L, P>>, owner: L, port: P) -> bool {
    forall|i: int| 0 <= i < steps.len() && (#[trigger] steps[i]) is Create && steps[i]->Create_1 == port
        ==> steps[i]->Create_0 == owner
}

/// A message that the constellation accepted, and what it knew about the senders at that time.
#[cfg(verus_keep_ghost)]
pub ghost struct AdmittedMessage<L, P, N, C, S, G, O> {
    pub senders: SendersView<L, P, N, C>,
    pub sender: L,
    pub pipeline: P,
    pub class: MessageClass,
    pub source: SourceFacts<S, G, O>,
    pub claims: Seq<Claim<L, P, N, S, G, O>>,
}

/// If `step` creates a port, then for the accepted message `m`, whose sender claimed to make ids
/// in the namespace of the port. The constellation does so for `NewMessagePort`, and creates ports
/// for nothing else (by reading, not verified).
pub open spec fn creation_admitted<L, P, N, C, S, G, O, Q>(
    m: AdmittedMessage<L, P, N, C, S, G, O>, step: PortStep<L, Q>, namespace_of: spec_fn(Q) -> N) -> bool {
    step is Create ==> m.sender == step->Create_0
        && m.senders.admits(m.sender, m.pipeline, m.class, m.source, m.claims)
        && m.claims.contains(Claim::New(namespace_of(step->Create_1)))
}

/// Nobody but `owner` makes ids in `namespace`.
pub open spec fn namespace_only_of<L, P, N, C>(s: SendersView<L, P, N, C>, owner: L, namespace: N) -> bool {
    s.namespaces.contains_key(namespace) ==> s.namespaces[namespace] == owner
}

/// A namespace stays with its owner whatever happens to the senders, provided that nobody else is
/// given it after its owner was forgotten. That is assumed: `ScriptSenders` does not remember
/// it, but the constellation counts up to get a new namespace. (Other changes of the senders do
/// not touch the namespaces.)
pub proof fn lemma_namespace_keeps_its_owner<L, P, N, C>(
    s: SendersView<L, P, N, C>, owner: L, namespace: N, el: L, new: N)
    requires
        namespace_only_of(s, owner, namespace),
        new == namespace ==> el == owner,
    ensures
        namespace_only_of(s.forgotten(el), owner, namespace),
        namespace_only_of(SendersView { namespaces: s.namespaces.insert(new, el), ..s }, owner, namespace),
{
}

/// Whatever messages are accepted, only the sender with the namespace of a port created it.
pub proof fn lemma_admitted_ports_have_one_creator<L, P, N, C, S, G, O, Q>(
    messages: Seq<AdmittedMessage<L, P, N, C, S, G, O>>, steps: Seq<PortStep<L, Q>>,
    namespace_of: spec_fn(Q) -> N, owner: L, port: Q)
    requires
        messages.len() == steps.len(),
        forall|i: int| 0 <= i < steps.len() ==> creation_admitted(messages[i], #[trigger] steps[i], namespace_of),
        forall|i: int| 0 <= i < messages.len() ==>
            namespace_only_of((#[trigger] messages[i]).senders, owner, namespace_of(port)),
    ensures only_created_by(steps, owner, port),
{
    assert forall|i: int| 0 <= i < steps.len() && (#[trigger] steps[i]) is Create && steps[i]->Create_1 == port
        implies steps[i]->Create_0 == owner by {
        let m = messages[i];
        assert(creation_admitted(m, steps[i], namespace_of));
        let claim = Claim::<L, P, N, S, G, O>::New(namespace_of(port));
        let k = choose|k: int| 0 <= k < m.claims.len() && m.claims[k] == claim;
        assert(m.senders.claim_ok(m.sender, m.source, m.claims[k]));
    }
}

/// [`lemma_unsent_port_stays_private`] for ports that are created by accepted messages.
pub proof fn lemma_admitted_unsent_port_stays_private<L, P, N, C, S, G, O, Q>(
    messages: Seq<AdmittedMessage<L, P, N, C, S, G, O>>, ports: Map<Q, PortView<L>>, steps: Seq<PortStep<L, Q>>,
    namespace_of: spec_fn(Q) -> N, owner: L, other: L, port: Q)
    requires
        !ports.contains_key(port) || ports[port] == new_port(owner),
        messages.len() == steps.len(),
        forall|i: int| 0 <= i < steps.len() ==> creation_admitted(messages[i], #[trigger] steps[i], namespace_of),
        forall|i: int| 0 <= i < messages.len() ==>
            namespace_only_of((#[trigger] messages[i]).senders, owner, namespace_of(port)),
        forall|i: int| 0 <= i < steps.len() ==> #[trigger] steps[i] != PortStep::Post(owner, port),
        other != owner,
    ensures
        !port_used(port_run(ports, steps), other, port),
        !port_held(port_run(ports, steps), other, port),
{
    lemma_admitted_ports_have_one_creator(messages, steps, namespace_of, owner, port);
    lemma_unsent_port_stays_private(ports, steps, owner, other, port);
}

/// A port that `owner` made and never sends away stays its own, whatever other loops create or
/// post, whatever is delivered to them, and also if ports are closed and made again.
pub proof fn lemma_unsent_port_stays_private<L, P>(
    ports: Map<P, PortView<L>>, steps: Seq<PortStep<L, P>>, owner: L, other: L, port: P)
    requires
        !ports.contains_key(port) || ports[port] == new_port(owner),
        only_created_by(steps, owner, port),
        forall|i: int| 0 <= i < steps.len() ==> #[trigger] steps[i] != PortStep::Post(owner, port),
        other != owner,
    ensures
        port_run(ports, steps).contains_key(port) ==> port_run(ports, steps)[port] == new_port(owner),
        !port_used(port_run(ports, steps), other, port),
        !port_held(port_run(ports, steps), other, port),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let before = steps.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] != PortStep::Post(owner, port) by {
            assert(before[i] == steps[i]);
        }
        assert forall|i: int| 0 <= i < before.len() && (#[trigger] before[i]) is Create && before[i]->Create_1 == port
            implies before[i]->Create_0 == owner by { assert(before[i] == steps[i]); }
        lemma_unsent_port_stays_private(ports, before, owner, other, port);
        assert(steps.last() == steps[steps.len() - 1]);
    }
}

/// A loop uses, or ever held, a port only if it already did, made the port, or got a message
/// with it.
pub proof fn lemma_port_held_only_by_delivery<L, P>(
    ports: Map<P, PortView<L>>, steps: Seq<PortStep<L, P>>, el: L, port: P)
    requires
        !port_held(ports, el, port), !port_used(ports, el, port),
        forall|i: int| 0 <= i < steps.len() ==> #[trigger] steps[i] != PortStep::Create(el, port)
            && steps[i] != PortStep::Deliver(el, port, false) && steps[i] != PortStep::Deliver(el, port, true),
    ensures
        !port_held(port_run(ports, steps), el, port),
        !port_used(port_run(ports, steps), el, port),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let before = steps.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] != PortStep::Create(el, port)
            && before[i] != PortStep::Deliver(el, port, false) && before[i] != PortStep::Deliver(el, port, true) by {
            assert(before[i] == steps[i]);
        }
        lemma_port_held_only_by_delivery(ports, before, el, port);
        assert(steps.last() == steps[steps.len() - 1]);
    }
}

/// Once a posted port was delivered to `el`, no other loop may use it, not even the one that made
/// it or sent it, nor gets it by later deliveries, until `el` itself posts it again or it is
/// closed. After that, [`lemma_unsent_port_stays_private`] applies.
pub proof fn lemma_delivered_port_moved<L, P>(
    ports: Map<P, PortView<L>>, steps: Seq<PortStep<L, P>>, el: L, other: L, port: P)
    requires
        ports.contains_key(port), ports[port].posted, other != el,
        forall|i: int| 0 <= i < steps.len() ==> #[trigger] steps[i] != PortStep::Post(el, port)
            && steps[i] != PortStep::<L, P>::Remove(port),
    ensures ({
        let after = port_run(port_deliver(ports, el, port, false), steps);
        &&& port_used(after, el, port) && !port_used(after, other, port)
        &&& after[port].users == Set::empty().insert(el) && !after[port].posted
    }),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let before = steps.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] != PortStep::Post(el, port)
            && before[i] != PortStep::<L, P>::Remove(port) by { assert(before[i] == steps[i]); }
        lemma_delivered_port_moved(ports, before, el, other, port);
        assert(steps.last() == steps[steps.len() - 1]);
    }
}

/// Naming a port that was closed changes nothing.
pub proof fn lemma_closed_port_is_inert<L, P>(ports: Map<P, PortView<L>>, el: L, port: P, shared: bool)
    requires !ports.contains_key(port),
    ensures
        port_step(ports, PortStep::Post(el, port)) == ports,
        port_step(ports, PortStep::Deliver(el, port, shared)) == ports,
        port_step(ports, PortStep::<L, P>::Remove(port)) == ports,
{
    assert(ports.remove(port) =~= ports);
}


} // verus!

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    /// (private, top-level site, site)
    fn grant(top: &'static str, site: &'static str) -> LoopGrant<&'static str> {
        let host = |name| Some(name).filter(|name: &&str| !name.is_empty());
        (false, host(top), host(site))
    }

    fn bind(binding: &mut LoopBinding<&'static str>, grant: LoopGrant<&'static str>) -> bool {
        let admitted = binding.admits(grant.0, &grant.1, &grant.2);
        assert_eq!(binding.bind(grant.0, grant.1, grant.2), admitted);
        admitted
    }

    #[test]
    fn split_loop_keeps_its_first_key() {
        let mut binding = LoopBinding::new(true, false);
        assert!(bind(&mut binding, grant("b.com", "a.com")));
        // Popup or tab of a.com, a.com under another site, another site, opaque, private.
        assert!(!bind(&mut binding, grant("a.com", "a.com")));
        assert!(!bind(&mut binding, grant("c.com", "a.com")));
        assert!(!bind(&mut binding, grant("b.com", "b.com")));
        assert!(!bind(&mut binding, grant("b.com", "")));
        assert!(!bind(&mut binding, grant("", "a.com")));
        assert!(!bind(&mut binding, (true, Some("b.com"), Some("a.com"))));
        // Refusals did not change the binding.
        assert!(bind(&mut binding, grant("b.com", "a.com")));
    }

    #[test]
    fn split_opaque_loop_stays_opaque() {
        let mut binding = LoopBinding::new(true, false);
        assert!(bind(&mut binding, grant("b.com", "")));
        assert!(bind(&mut binding, grant("b.com", "")));
        assert!(!bind(&mut binding, grant("", "")));
        assert!(!bind(&mut binding, grant("b.com", "a.com")));
    }

    #[test]
    fn unsplit_loop_admits_everything() {
        let mut binding = LoopBinding::new(false, false);
        for (top, site) in [
            ("a.com", "a.com"),
            ("b.com", "a.com"),
            ("", ""),
            ("b.com", ""),
        ] {
            assert!(bind(&mut binding, grant(top, site)));
        }
        assert!(bind(&mut binding, (true, None, None)));
    }

    #[test]
    fn lookup_key() {
        let key = |split, top, site| {
            let (_, top, site) = grant(top, site);
            loop_key(split, top, site)
        };
        assert_eq!(key(false, "a.com", "a.com"), key(false, "b.com", "a.com"));
        assert_eq!(key(false, "", "a.com"), key(false, "b.com", "a.com"));
        assert_ne!(key(false, "a.com", "a.com"), key(false, "a.com", "b.com"));
        assert_eq!(key(false, "a.com", ""), None);
        assert_ne!(key(true, "a.com", "a.com"), key(true, "b.com", "a.com"));
        assert_eq!(key(true, "b.com", "a.com"), key(true, "b.com", "a.com"));
        assert_eq!(key(true, "", "a.com"), None);
        assert_eq!(key(true, "a.com", ""), None);
    }

    fn site(name: &'static str) -> Option<&'static str> {
        Some(name).filter(|name| !name.is_empty())
    }

    #[test]
    fn document_claims_only_its_own_urls() {
        let document = DocumentSite::new(false, DocumentContent::Requested, site("a.com"));
        assert_eq!(document.granted(), Some(&"a.com"));
        assert!(document.admits_url(&site("a.com")));
        assert!(!document.admits_url(&site("c.com")) && !document.admits_url(&None));

        // about:blank, also after `document.open()`.
        let blank = DocumentSite::new(false, DocumentContent::Authored(site("a.com")), None);
        assert_eq!(blank.granted(), Some(&"a.com"));
        assert!(blank.admits_url(&None) && blank.admits_url(&site("a.com")));
        assert!(!blank.admits_url(&site("c.com")));

        let sandboxed = DocumentSite::new(true, DocumentContent::Requested, site("a.com"));
        assert_eq!(sandboxed.granted(), None);
        assert!(sandboxed.admits_url(&site("a.com")) && !sandboxed.admits_url(&site("c.com")));
    }

    #[test]
    fn authored_document_never_gets_another_site() {
        use LoadContent::*;
        let content = |url, has_result, has_srcdoc, has_crash, target| {
            let request = LoadRequest {
                url,
                has_result,
                has_srcdoc,
                has_crash,
            };
            load_content(&request, target, false)
        };
        let (own, child) = (LoadTarget::Itself, LoadTarget::Child);
        assert!(matches!(
            content(LoadUrlKind::Other, false, false, false, own),
            Some(Requested)
        ));
        assert!(matches!(
            content(LoadUrlKind::Other, true, false, false, own),
            Some(Replaced)
        ));
        assert!(matches!(
            content(LoadUrlKind::Blank, false, false, false, child),
            Some(Creator)
        ));
        assert!(matches!(
            content(LoadUrlKind::Srcdoc, false, true, false, child),
            Some(Parent)
        ));
        assert!(matches!(
            content(LoadUrlKind::File, false, false, false, child),
            Some(Blocked)
        ));
        assert!(content(LoadUrlKind::Srcdoc, false, true, false, own).is_none());
        assert!(content(LoadUrlKind::Other, false, true, false, own).is_none());
        assert!(content(LoadUrlKind::Other, false, false, true, own).is_none());
        assert!(content(LoadUrlKind::JavaScript, false, false, false, own).is_none());

        // The result of a `javascript:` URL, with the URL of the document that ran it.
        let authored = |author, url| {
            DocumentSite::new(false, DocumentContent::Authored(site(author)), site(url))
        };
        assert_eq!(authored("a.com", "a.com").granted(), Some(&"a.com"));
        assert!(!authored("a.com", "a.com").is_opaque_for_its_url());
        for author in ["", "b.com"] {
            assert_eq!(authored(author, "a.com").granted(), None);
            assert!(authored(author, "a.com").is_opaque_for_its_url());
        }
        // There was no request that could be redirected.
        let redirect = NavigationMove::Redirect {
            from: site("b.com"),
            to: site("a.com"),
        };
        assert!(authored("b.com", "b.com").after_move(redirect).is_none());
    }

    #[test]
    fn redirect_moves_to_the_next_site() {
        let redirect = |from, to| NavigationMove::Redirect {
            from: site(from),
            to: site(to),
        };
        let first = DocumentSite::new(false, DocumentContent::Requested, site("a.com"));
        assert!(first.after_move(redirect("b.com", "c.com")).is_none());
        assert!(first.after_move(redirect("a.com", "")).is_none());
        let second = first.after_move(redirect("a.com", "b.com")).unwrap();
        let third = second.after_move(redirect("b.com", "c.com")).unwrap();
        assert_eq!(second.granted(), Some(&"b.com"));
        assert_eq!(third.granted(), Some(&"c.com"));
        assert!(!third.admits_url(&site("a.com")));

        let sandboxed = DocumentSite::new(true, DocumentContent::Requested, site("a.com"));
        let sandboxed = sandboxed.after_move(redirect("a.com", "c.com")).unwrap();
        assert_eq!(sandboxed.granted(), None);
        assert!(sandboxed.admits_url(&site("c.com")) && !sandboxed.admits_url(&site("a.com")));
    }

    #[test]
    fn handed_over_response_is_opaque() {
        let response = |from| NavigationMove::SandboxedResponse { from: site(from) };
        let first = DocumentSite::new(false, DocumentContent::Requested, site("a.com"));
        assert!(first.after_move(response("c.com")).is_none());
        let sandboxed = first.after_move(response("a.com")).unwrap();
        assert_eq!(sandboxed.granted(), None);
        assert!(sandboxed.admits_url(&site("a.com")));
    }

    type Senders = ScriptSenders<u8, u32, u16, char>;
    type TestClaim = Claim<u8, u32, u16, &'static str, u8, &'static str>;

    const LOOP: u8 = 1;
    const OTHER: u8 = 2;
    const WORKERS: u8 = 3;

    /// Pipeline 10 lives in LOOP, 20 in OTHER. WORKERS are used by the document of 20.
    fn senders() -> Senders {
        let mut senders = Senders::new();
        assert!(senders.add_sender(LOOP, false) && senders.add_namespace(LOOP, 100));
        assert!(senders.add_sender(OTHER, false) && senders.add_namespace(OTHER, 200));
        assert!(senders.add_sender(WORKERS, true) && senders.add_namespace(WORKERS, 300));
        assert!(senders.add_pipeline(LOOP, 10, 'a') && senders.add_pipeline(OTHER, 20, 'b'));
        assert!(senders.add_client(WORKERS, 20, 'b'));
        senders
    }

    fn admits(
        senders: &Senders,
        sender: u8,
        source: u32,
        class: MessageClass,
        claim: TestClaim,
    ) -> bool {
        let facts = SourceFacts {
            granted: Some("a.com"),
            origin: Some("https://www.a.com"),
            top: Some("c.com"),
            url: Some("b.com"),
            group: Some(7),
        };
        senders.admits(
            sender,
            source,
            class,
            &facts,
            &vec![Claim::Fact(true), claim],
        )
    }

    #[test]
    fn only_the_home_speaks_for_a_pipeline() {
        let senders = senders();
        let allowed =
            |sender, source, class| admits(&senders, sender, source, class, Claim::Fact(true));
        assert!(allowed(LOOP, 10, MessageClass::Documents));
        for class in [MessageClass::Documents, MessageClass::AnySender] {
            assert!(!allowed(LOOP, 20, class));
            assert!(senders.source(LOOP, 20, class).is_none());
            // A pipeline and a sender that do not exist.
            assert!(!allowed(LOOP, 30, class));
            assert!(!allowed(9, 10, class));
        }
        assert!(allowed(LOOP, 20, MessageClass::Sourceless));
        assert!(!allowed(9, 10, MessageClass::Sourceless));

        // Workers speak for connected documents, but not as if they were them.
        assert!(allowed(WORKERS, 20, MessageClass::AnySender));
        assert!(!allowed(WORKERS, 20, MessageClass::Documents));
        assert!(!allowed(WORKERS, 10, MessageClass::AnySender));
        assert_eq!(
            senders.source(WORKERS, 20, MessageClass::AnySender),
            Some('b')
        );
    }

    #[test]
    fn claims_of_messages() {
        let senders = senders();
        let allowed = |claim| admits(&senders, LOOP, 10, MessageClass::Documents, claim);
        assert!(allowed(Claim::Pipeline(10)));
        assert!(!allowed(Claim::Pipeline(20)) && !allowed(Claim::Pipeline(30)));
        assert!(allowed(Claim::Owned(Some(LOOP))) && allowed(Claim::Owned(None)));
        assert!(!allowed(Claim::Owned(Some(OTHER))));
        assert!(allowed(Claim::New(100)));
        assert!(!allowed(Claim::New(200)) && !allowed(Claim::New(400)));
        assert!(allowed(Claim::Reach(Some(7))) && allowed(Claim::Reach(None)));
        assert!(!allowed(Claim::Reach(Some(8))));
        assert!(allowed(Claim::Origin(Some("a.com"))) && allowed(Claim::Origin(None)));
        assert!(!allowed(Claim::Origin(Some("b.com"))));
        assert!(allowed(Claim::ExactOrigin("https://www.a.com")));
        assert!(!allowed(Claim::ExactOrigin("https://a.com")));
        assert!(allowed(Claim::TopSite(Some("c.com"))) && allowed(Claim::TopSite(None)));
        assert!(!allowed(Claim::TopSite(Some("a.com"))));
        assert!(allowed(Claim::NewPipeline(30, 100)));
        // Somebody's, or in another namespace.
        assert!(!allowed(Claim::NewPipeline(10, 100)) && !allowed(Claim::NewPipeline(20, 100)));
        assert!(!allowed(Claim::NewPipeline(30, 200)));
        assert!(allowed(Claim::Object(Some(LOOP), 200)) && allowed(Claim::Object(None, 100)));
        assert!(!allowed(Claim::Object(Some(OTHER), 100)) && !allowed(Claim::Object(None, 200)));
        assert!(allowed(Claim::Url(Some("a.com"))) && allowed(Claim::Url(Some("b.com"))));
        assert!(!allowed(Claim::Url(Some("c.com"))));
        assert!(!allowed(Claim::Fact(false)));
    }

    #[test]
    fn homes_do_not_change() {
        let mut senders = senders();
        assert!(!senders.add_sender(LOOP, true));
        assert!(!senders.add_pipeline(LOOP, 20, 'a'));
        assert!(!senders.add_pipeline(WORKERS, 30, 'a'));
        assert!(!senders.add_namespace(LOOP, 200));
        assert!(!senders.add_client(LOOP, 20, 'a'));
        assert_eq!(senders.home(20).map(|home| home.event_loop), Some(OTHER));

        senders.forget(OTHER);
        assert!(senders.home(20).is_none());
        assert!(!admits(
            &senders,
            OTHER,
            20,
            MessageClass::Documents,
            Claim::Fact(true)
        ));
        assert!(!admits(
            &senders,
            OTHER,
            20,
            MessageClass::Sourceless,
            Claim::Fact(true)
        ));
        assert!(admits(
            &senders,
            LOOP,
            10,
            MessageClass::Documents,
            Claim::New(100)
        ));
    }

    #[test]
    fn ports_move_only_with_messages() {
        let mut ports = PortHolders::<u8, u32>::new();
        ports.create(LOOP, 1);
        ports.create(LOOP, 2);
        assert!(ports.may_use(LOOP, 1, true) && !ports.may_use(OTHER, 1, true));

        // Nobody else can make or send the port, and nothing is delivered that was not sent.
        ports.create(OTHER, 1);
        ports.post(OTHER, 1);
        ports.deliver(OTHER, 1, false);
        assert!(!ports.may_use(OTHER, 1, true));
        assert_eq!(
            ports.may_send_to(OTHER, 1, Some(2), true),
            PortSender::Nobody
        );

        ports.post(LOOP, 2);
        ports.deliver(OTHER, 2, false);
        assert!(ports.may_use(OTHER, 2, true) && !ports.may_use(OTHER, 1, true));
        // It has the other end now.
        assert_eq!(
            ports.may_send_to(OTHER, 1, Some(2), true),
            PortSender::Itself
        );
        assert_eq!(
            ports.may_send_to(WORKERS, 1, Some(2), true),
            PortSender::Nobody
        );
        // The first loop only forwards what was on its way.
        assert!(!ports.may_use(LOOP, 2, true) && ports.holds(LOOP, 2));
        assert_eq!(ports.may_send_to(LOOP, 2, None, true), PortSender::Forwards);

        // One message, one delivery.
        ports.deliver(WORKERS, 2, false);
        assert!(!ports.may_use(WORKERS, 2, true) && ports.may_use(OTHER, 2, true));
        ports.post(LOOP, 2);
        ports.deliver(WORKERS, 2, false);
        assert!(!ports.may_use(WORKERS, 2, true));

        ports.remove(2);
        assert_eq!(
            ports.may_send_to(OTHER, 1, Some(2), true),
            PortSender::Nobody
        );
        assert!(ports.may_use(WORKERS, 2, false) && !ports.may_use(WORKERS, 2, true));
    }

    #[test]
    fn port_from_a_service_worker_has_several_users() {
        let mut ports = PortHolders::<u8, u32>::new();
        ports.create(WORKERS, 1);
        for client in [LOOP, OTHER] {
            ports.post(WORKERS, 1);
            ports.deliver(client, 1, true);
        }
        assert!(ports.may_use(LOOP, 1, true) && ports.may_use(OTHER, 1, true));
        ports.post(LOOP, 1);
        ports.deliver(LOOP, 1, false);
        assert!(!ports.may_use(OTHER, 1, true) && !ports.may_use(WORKERS, 1, true));
    }

    #[test]
    fn target_origin() {
        assert!(may_post_to(&None, &Some("a.com")) && may_post_to(&None::<&str>, &None));
        assert!(may_post_to(&Some("a.com"), &Some("a.com")));
        assert!(
            !may_post_to(&Some("a.com"), &Some("b.com")) && !may_post_to(&Some("a.com"), &None)
        );
    }
}
