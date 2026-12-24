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
            storage_granted(old(self).view(), final(self).view(), el, webview, top, site),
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

/// How a grant for `el` changes the grants: the first one with a site stays.
pub open spec fn storage_granted<L, W, S>(before: Map<L, StorageGrant<W, S>>, after: Map<L, StorageGrant<W, S>>,
    el: L, webview: W, top: Option<S>, site: Option<S>) -> bool {
    let known = before.contains_key(el);
    &&& after.contains_key(el)
    &&& (after[el].top, after[el].site) == (if known && before[el].site is Some { (before[el].top, before[el].site) }
        else { (top, site) })
    &&& after[el].webviews@ == (if known { before[el].webviews@ } else { Set::empty() }).insert(webview)
    &&& forall|o: L| o != el ==> (#[trigger] after.contains_key(o)) == before.contains_key(o)
        && (before.contains_key(o) ==> after[o] == before[o])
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

/// How a grant for `el` changes the grants: the first one stays.
pub open spec fn net_granted<L, S>(before: Map<L, NetGrant<S, L>>, el: L, top: Option<S>, site: Option<S>,
    document: Option<S>, reads_files: bool) -> Map<L, NetGrant<S, L>> {
    if before.contains_key(el) { before } else {
        before.insert(el, NetGrant { key: key_from_grant(el, top, site), document, reads_files })
    }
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
            final(self).view() == net_granted(old(self).view(), el, top, site, document, reads_files),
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

    pub fn url_site(&self) -> (r: Option<S>)
        where S: Clone
        requires clones_are_equal::<S>(),
        ensures r == self.url_spec(),
    {
        copy_site(&self.url)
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

    /// Whether some sender makes ids in this namespace.
    pub fn namespace_exists(&self, namespace: N) -> (r: bool)
        requires lawful_ids::<L, P, N>(), self.wf(),
        ensures r == self.view().namespaces.contains_key(namespace),
    {
        self.namespaces.contains_key(&namespace)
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

proof fn lemma_port_step_gives_nothing<L, P>(ports: Map<P, PortView<L>>, step: PortStep<L, P>, el: L, port: P)
    requires
        !port_held(ports, el, port), !port_used(ports, el, port), step != PortStep::Create(el, port),
        step != PortStep::Deliver(el, port, false), step != PortStep::Deliver(el, port, true),
    ensures !port_held(port_step(ports, step), el, port), !port_used(port_step(ports, step), el, port),
{
    let after = port_step(ports, step);
    match step {
        PortStep::Create(maker, p) => if p == port && !ports.contains_key(p) {
            assert(maker != el);
            assert(after[port] == new_port(maker));
        },
        PortStep::Post(_, p) => if p == port && after != ports {
            assert(after[port].users == ports[port].users && after[port].holders == ports[port].holders);
        },
        PortStep::Deliver(to, p, shared) => if p == port && after != ports {
            assert(to != el) by { assert(shared == true || shared == false); }
            assert(after[port].holders == ports[port].holders.insert(to));
            assert(!ports[port].holders.contains(el) && !ports[port].users.contains(el));
        },
        PortStep::Remove(_) => {},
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
        lemma_port_step_gives_nothing(port_run(ports, before), steps.last(), el, port);
        assert(port_run(ports, steps) == port_step(port_run(ports, before), steps.last()));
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

// ---------------------------------------------------------------------------------------------
// Which channels each document gets: the records of the constellation

/// Assumption on the site type used by Servo (derived `Clone`).
#[verifier::prophetic]
pub open spec fn clones_are_equal<S: Clone>() -> bool {
    forall|a: S, b: S| #[trigger] call_ensures(S::clone, (&a,), b) ==> a == b
}

#[verifier::prophetic]
pub open spec fn lawful_ledger<L: PartialEq, P: PartialEq, N: PartialEq, S: PartialEq + Clone>() -> bool {
    &&& lawful_ids::<L, P, N>()
    &&& obeys_concrete_eq::<S>()
    &&& clones_are_equal::<S>()
}

fn copy_site<S: Clone>(site: &Option<S>) -> (r: Option<S>)
    requires clones_are_equal::<S>(),
    ensures r == *site,
{
    match site {
        Some(site) => Some(site.clone()),
        None => None,
    }
}

/// The partition of one scope. Only [`GrantLedger`] makes these, and the threads that serve all
/// sites are only told partitions in this form. There is one ledger, in the constellation. Nothing
/// enforces that: other code in this process could make a second ledger, which would issue grants
/// too. Apart from that, others cannot write a grant, only deserialize one, which multiprocess mode
/// needs:
/// ```compile_fail,E0451
/// let grant = isolation_core::ScopeGrant::<u8, u8> { scope: 1, private: false, top: None, site: Some(2) };
/// ```
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, serde::Deserialize, serde::Serialize))]
pub struct ScopeGrant<L, S> {
    scope: L,
    /// Private browsing. The threads for this and for public browsing are separate, and the scope
    /// only has channels to these.
    private: bool,
    top: Option<S>,
    site: Option<S>,
}

impl<L: Copy, S> ScopeGrant<L, S> {
    pub closed spec fn scope_spec(self) -> L { self.scope }
    pub closed spec fn private_spec(self) -> bool { self.private }
    pub closed spec fn top_spec(self) -> Option<S> { self.top }
    pub closed spec fn site_spec(self) -> Option<S> { self.site }

    pub fn scope(&self) -> (r: L)
        ensures r == self.scope_spec(),
    {
        self.scope
    }

    pub fn is_private(&self) -> (r: bool)
        ensures r == self.private_spec(),
    {
        self.private
    }

    /// Scope, top-level site and site.
    pub fn into_parts(self) -> (r: (L, Option<S>, Option<S>))
        ensures r == (self.scope_spec(), self.top_spec(), self.site_spec()),
    {
        (self.scope, self.top, self.site)
    }
}

impl<L: Copy, S: PartialEq> ScopeGrant<L, S> {
    /// See [`storage_key_part`].
    pub fn key_part(&self, claimed: &Option<S>) -> (r: Option<Option<&S>>)
        requires obeys_concrete_eq::<S>(),
        ensures
            (match r { None => None, Some(None) => Some(None), Some(Some(t)) => Some(Some(*t)) })
                == storage_key_part_spec(self.top_spec(), self.site_spec(), *claimed),
    {
        storage_key_part(&self.top, &self.site, claimed)
    }
}

/// A webview that a scope may name to web storage. Only [`GrantLedger`] makes these.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, serde::Deserialize, serde::Serialize))]
pub struct WebviewGrant<L, W, S> {
    grant: ScopeGrant<L, S>,
    webview: W,
}

impl<L, W, S> WebviewGrant<L, W, S> {
    pub closed spec fn grant_spec(self) -> ScopeGrant<L, S> { self.grant }
    pub closed spec fn webview_spec(self) -> W { self.webview }

    pub fn into_parts(self) -> (r: (ScopeGrant<L, S>, W))
        ensures r == (self.grant_spec(), self.webview_spec()),
    {
        (self.grant, self.webview)
    }
}

/// The site of the document that wrote another one. Only [`GrantLedger::author`] says that it is
/// a site.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct AuthorSite<S> {
    site: Option<S>,
}

impl<S> AuthorSite<S> {
    pub closed spec fn view(self) -> Option<S> { self.site }

    /// Not a document of this browser.
    pub fn unknown() -> (r: Self)
        ensures r.view() is None,
    {
        AuthorSite { site: None }
    }

    pub fn site(&self) -> (r: &Option<S>)
        ensures *r == self.view(),
    {
        &self.site
    }
}

/// A document that is about to get a pipeline. Used up by [`GrantLedger::open`].
pub struct DocumentPlan<P, S> {
    /// The document around it; `None`: it is a top-level one.
    parent: Option<P>,
    /// Private browsing.
    private: bool,
    document: DocumentSite<S>,
}

/// Some chain of redirects and handovers leads to a document with this site.
pub open spec fn navigation_reaches<S>(site: DocumentSite<S>) -> bool {
    exists|sandboxed: bool, content: DocumentContent<S>, url: Option<S>, moves: Seq<NavigationMove<S>>|
        #[trigger] navigation_run(document_site_spec(sandboxed, content, url), moves) == Some(site)
}

proof fn lemma_navigation_starts<S>(sandboxed: bool, content: DocumentContent<S>, url: Option<S>)
    ensures navigation_reaches(document_site_spec(sandboxed, content, url)),
{
    assert(navigation_run(document_site_spec(sandboxed, content, url), Seq::<NavigationMove<S>>::empty())
        == Some(document_site_spec(sandboxed, content, url)));
}

proof fn lemma_navigation_goes_on<S>(site: DocumentSite<S>, m: NavigationMove<S>)
    requires navigation_reaches(site), site.after_move_spec(m) is Some,
    ensures navigation_reaches(site.after_move_spec(m).unwrap()),
{
    let (sandboxed, content, url, moves) = choose|sandboxed: bool, content: DocumentContent<S>, url: Option<S>,
        moves: Seq<NavigationMove<S>>|
        #[trigger] navigation_run(document_site_spec(sandboxed, content, url), moves) == Some(site);
    assert(moves.push(m).drop_last() =~= moves);
    assert(navigation_run(document_site_spec(sandboxed, content, url), moves.push(m)) == site.after_move_spec(m));
}

impl<P, S> DocumentPlan<P, S> {
    pub closed spec fn parent_spec(self) -> Option<P> { self.parent }
    pub closed spec fn private_spec(self) -> bool { self.private }
    pub closed spec fn document_spec(self) -> DocumentSite<S> { self.document }

    /// Holds for all plans: their fields are private, and the functions that make them ensure it.
    pub open spec fn wf(self) -> bool { navigation_reaches(self.document_spec()) }

    pub fn is_private(&self) -> (r: bool)
        ensures r == self.private_spec(),
    {
        self.private
    }

    /// See [`DocumentSite::is_opaque_for_its_url`].
    pub fn is_opaque_for_its_url(&self) -> (r: bool) where S: PartialEq
        ensures r == (self.document_spec().url_spec() is Some && self.document_spec().granted_spec() is None),
    {
        self.document.is_opaque_for_its_url()
    }

    /// A document to load from the start. `author`: `None` if it is requested from its URL, which
    /// is of site `url`.
    pub fn load(parent: Option<P>, private: bool, sandboxed: bool, author: Option<AuthorSite<S>>, url: Option<S>)
        -> (r: Self) where S: PartialEq
        requires obeys_concrete_eq::<S>(),
        ensures
            r.wf(), r.parent_spec() == parent, r.private_spec() == private,
            r.document_spec() == document_site_spec(sandboxed, match author {
                Some(author) => DocumentContent::Authored(author.view()),
                None => DocumentContent::Requested,
            }, url),
    {
        let content = match author {
            Some(author) => DocumentContent::Authored(author.site),
            None => DocumentContent::Requested,
        };
        proof { lemma_navigation_starts(sandboxed, content, url); }
        DocumentPlan { parent, private, document: DocumentSite::new(sandboxed, content, url) }
    }
}

/// What the constellation granted one pipeline.
pub struct PipelineRecord<L, P, W, S> {
    pub event_loop: L,
    pub webview: W,
    /// The document around it; `None`: it is a top-level one.
    pub parent: Option<P>,
    /// The scope of its channels. The initial document of an iframe or popup can share it with the
    /// one that opened it.
    pub scope: L,
    pub private: bool,
    pub top: Option<S>,
    pub site: Option<S>,
    pub document: DocumentSite<S>,
}

pub struct LoopRecord<S> {
    pub private: bool,
    pub binding: LoopBinding<S>,
}

/// The channels to send for a new pipeline.
pub struct PipelineGrant<L, W, S> {
    event_loop: L,
    grant: ScopeGrant<L, S>,
    /// These channels exist and `event_loop` has them.
    shared: bool,
    webview: W,
    opener_webview: Option<W>,
}

impl<L: Copy, W: Copy, S: Clone> PipelineGrant<L, W, S> {
    pub closed spec fn event_loop_spec(self) -> L { self.event_loop }
    pub closed spec fn grant_spec(self) -> ScopeGrant<L, S> { self.grant }
    pub closed spec fn shared_spec(self) -> bool { self.shared }
    pub closed spec fn webviews_spec(self) -> (W, Option<W>) { (self.webview, self.opener_webview) }

    pub fn is_shared(&self) -> (r: bool)
        ensures r == self.shared_spec(),
    {
        self.shared
    }

    /// To make the channels for `event_loop`. `None`: they are for another one.
    pub fn scope_for(&self, event_loop: L) -> (r: Option<&ScopeGrant<L, S>>) where L: PartialEq
        requires obeys_concrete_eq::<L>(),
        ensures
            r is Some <==> event_loop == self.event_loop_spec(),
            r is Some ==> *r.unwrap() == self.grant_spec(),
    {
        proof { reveal(obeys_concrete_eq); }
        if self.event_loop.eq(&event_loop) { Some(&self.grant) } else { None }
    }

    /// The webviews that the scope may name.
    pub fn webview_grants(&self) -> (r: Vec<WebviewGrant<L, W, S>>)
        requires clones_are_equal::<S>(),
        ensures
            r@.len() == (if self.webviews_spec().1 is Some { 2int } else { 1int }),
            r@[0].webview_spec() == self.webviews_spec().0,
            self.webviews_spec().1 is Some ==> r@[1].webview_spec() == self.webviews_spec().1.unwrap(),
            forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).grant_spec() == self.grant_spec(),
    {
        let mut grants = Vec::new();
        grants.push(WebviewGrant { grant: self.copy_grant(), webview: self.webview });
        if let Some(webview) = self.opener_webview {
            grants.push(WebviewGrant { grant: self.copy_grant(), webview });
        }
        grants
    }

    fn copy_grant(&self) -> (r: ScopeGrant<L, S>)
        requires clones_are_equal::<S>(),
        ensures r == self.grant_spec(),
    {
        ScopeGrant {
            scope: self.grant.scope,
            private: self.grant.private,
            top: copy_site(&self.grant.top),
            site: copy_site(&self.grant.site),
        }
    }
}

/// All pipelines and event loops of the constellation, with what they were granted. All grants
/// are made here, and all changes go through the verified functions.
pub struct GrantLedger<L, P, N, W, B, S> {
    /// See [`loop_key`]. Never changes.
    split: bool,
    senders: ScriptSenders<L, P, N, (W, B)>,
    loops: HashMap<L, LoopRecord<S>>,
    pipelines: HashMap<P, PipelineRecord<L, P, W, S>>,
    /// Every id that was ever given to an event loop, a manager of workers or a scope. None is given
    /// out twice.
    used: HashSet<L>,
}

/// Abstract state of [`GrantLedger`].
#[cfg(verus_keep_ghost)]
pub ghost struct LedgerView<L, P, N, W, B, S> {
    pub split: bool,
    pub senders: SendersView<L, P, N, (W, B)>,
    pub loops: Map<L, LoopRecord<S>>,
    pub pipelines: Map<P, PipelineRecord<L, P, W, S>>,
    pub used: Set<L>,
}

/// Who gets a partition that was issued.
#[cfg(verus_keep_ghost)]
pub ghost enum Holder<L, P> {
    /// The event loop, for its own channels.
    Loop(L),
    /// The event loop, for the channels of this pipeline.
    Document(L, P),
    Worker,
}

#[cfg(verus_keep_ghost)]
pub ghost struct Issued<L, P, S> {
    pub holder: Holder<L, P>,
    pub scope: L,
    /// (private browsing, top-level site, site)
    pub partition: LoopGrant<S>,
}

/// One operation of the constellation on its records.
#[cfg(verus_keep_ghost)]
pub ghost enum LedgerStep<L, P, N, W, B, S> {
    AddLoop { event_loop: L, namespace: N, private: bool },
    AddWorkers { workers: L },
    AddServiceWorkers { workers: L, pipeline: P },
    AddNamespace { sender: L, namespace: N },
    AddClient { workers: L, pipeline: P },
    Open { event_loop: L, pipeline: P, context: (W, B), scope: L, plan: DocumentPlan<P, S> },
    OpenChild { parent: P, pipeline: P, context: (W, B) },
    OpenPopup { opener: P, pipeline: P, context: (W, B), scope: L },
    OpenWorker { pipeline: P, scope: L },
    ClosePipeline { pipeline: P },
    CloseSender { sender: L },
}

/// The site of the initial about:blank of an iframe or popup is that of the document that opened it.
pub closed spec fn blank_document<S>(author: Option<S>) -> DocumentSite<S> {
    document_site_spec(false, DocumentContent::Authored(author), None)
}

/// Opaque if either site is.
pub open spec fn whole_partition<S>(top: Option<S>, site: Option<S>) -> (Option<S>, Option<S>) {
    if top is Some && site is Some { (top, site) } else { (None, None) }
}

#[cfg(verus_keep_ghost)]
impl<L, P, N, W, B, S> LedgerView<L, P, N, W, B, S> {
    /// (private browsing, top-level site, site) for a planned document.
    pub open spec fn place(self, plan: DocumentPlan<P, S>) -> LoopGrant<S> {
        let site = plan.document_spec().granted_spec();
        let top = match plan.parent_spec() {
            None => site,
            Some(parent) => if self.pipelines.contains_key(parent) { self.pipelines[parent].top } else { None },
        };
        (plan.private_spec(), top, site)
    }

    pub open spec fn admits_place(self, el: L, place: LoopGrant<S>) -> bool {
        self.loops.contains_key(el) && loop_admits_spec(self.loops[el].binding, place)
    }

    pub open spec fn is_new_pipeline(self, pipeline: P) -> bool {
        !self.pipelines.contains_key(pipeline) && !self.senders.homes.contains_key(pipeline)
    }

    pub open spec fn with_pipeline(self, pipeline: P, context: (W, B), record: PipelineRecord<L, P, W, S>) -> Self {
        LedgerView {
            senders: SendersView {
                homes: self.senders.homes.insert(pipeline, PipelineHome { event_loop: record.event_loop, context }),
                ..self.senders
            },
            pipelines: self.pipelines.insert(pipeline, record),
            ..self
        }
    }

    /// `el` gets a new scope for a pipeline.
    pub open spec fn with_scope(self, el: L, scope: L, place: LoopGrant<S>) -> Self {
        LedgerView {
            loops: self.loops.insert(el, LoopRecord {
                private: self.loops[el].private,
                binding: loop_bind_spec(self.loops[el].binding, place),
            }),
            used: self.used.insert(scope),
            ..self
        }
    }

    pub open spec fn open_ok(self, el: L, pipeline: P, scope: L, plan: DocumentPlan<P, S>) -> bool {
        !self.used.contains(scope) && self.is_new_pipeline(pipeline) && self.admits_place(el, self.place(plan))
    }

    pub open spec fn opened(self, el: L, pipeline: P, context: (W, B), scope: L, plan: DocumentPlan<P, S>) -> Self {
        let place = self.place(plan);
        self.with_scope(el, scope, place).with_pipeline(pipeline, context, PipelineRecord {
            event_loop: el, webview: context.0, parent: plan.parent_spec(), scope, private: place.0, top: place.1,
            site: place.2, document: plan.document_spec(),
        })
    }

    pub open spec fn child_ok(self, parent: P, pipeline: P) -> bool {
        self.pipelines.contains_key(parent) && self.is_new_pipeline(pipeline)
            && self.loops.contains_key(self.pipelines[parent].event_loop)
    }

    /// Of a document that uses the channels of `by`.
    pub open spec fn sharing(self, by: P, webview: W, parent: Option<P>) -> PipelineRecord<L, P, W, S> {
        PipelineRecord { webview, parent, document: blank_document(self.pipelines[by].site), ..self.pipelines[by] }
    }

    pub open spec fn popup_place(self, opener: P) -> LoopGrant<S> {
        (self.pipelines[opener].private, self.pipelines[opener].site, self.pipelines[opener].site)
    }

    pub open spec fn may_open_popup(self, opener: P) -> bool {
        self.pipelines.contains_key(opener)
            && self.admits_place(self.pipelines[opener].event_loop, self.popup_place(opener))
    }

    pub open spec fn popup_ok(self, opener: P, pipeline: P, scope: L) -> bool {
        !self.used.contains(scope) && self.is_new_pipeline(pipeline) && self.may_open_popup(opener)
    }

    pub open spec fn popup_opened(self, opener: P, pipeline: P, context: (W, B), scope: L) -> Self {
        let place = self.popup_place(opener);
        let el = self.pipelines[opener].event_loop;
        if self.split { self.with_pipeline(pipeline, context, self.sharing(opener, context.0, None)) } else {
            self.with_scope(el, scope, place).with_pipeline(pipeline, context, PipelineRecord {
                event_loop: el, webview: context.0, parent: None, scope, private: place.0, top: place.1,
                site: place.2, document: blank_document(place.2),
            })
        }
    }

    /// Partition of a worker that a document uses.
    pub open spec fn worker_place(self, pipeline: P) -> LoopGrant<S> {
        let record = self.pipelines[pipeline];
        let (top, site) = whole_partition(record.top, record.site);
        (record.private, top, site)
    }

    /// State after an operation. A refused one changes nothing.
    pub open spec fn after(self, step: LedgerStep<L, P, N, W, B, S>) -> Self {
        match step {
            LedgerStep::AddLoop { event_loop, namespace, private } =>
                if self.used.contains(event_loop) || self.senders.namespaces.contains_key(namespace) { self } else {
                    LedgerView {
                        senders: SendersView {
                            loops: self.senders.loops.insert(event_loop),
                            namespaces: self.senders.namespaces.insert(namespace, event_loop),
                            ..self.senders
                        },
                        loops: self.loops.insert(event_loop,
                            LoopRecord { private, binding: new_binding(self.split, private) }),
                        used: self.used.insert(event_loop),
                        ..self
                    }
                },
            LedgerStep::AddWorkers { workers } =>
                if self.used.contains(workers) { self } else { self.with_workers(workers) },
            LedgerStep::AddServiceWorkers { workers, pipeline } =>
                if self.service_workers_ok(workers, pipeline) { self.with_workers(workers) } else { self },
            LedgerStep::AddNamespace { sender, namespace } =>
                if self.senders.namespaces.contains_key(namespace)
                    || !(self.senders.loops.contains(sender) || self.senders.workers.contains_key(sender)) { self }
                else {
                    LedgerView {
                        senders: SendersView {
                            namespaces: self.senders.namespaces.insert(namespace, sender), ..self.senders
                        },
                        ..self
                    }
                },
            LedgerStep::AddClient { workers, pipeline } =>
                if !self.senders.homes.contains_key(pipeline) || !self.senders.workers.contains_key(workers) { self }
                else {
                    LedgerView {
                        senders: SendersView {
                            workers: self.senders.workers.insert(workers, self.senders.workers[workers].insert(
                                pipeline, self.senders.homes[pipeline].context)),
                            ..self.senders
                        },
                        ..self
                    }
                },
            LedgerStep::Open { event_loop, pipeline, context, scope, plan } =>
                if self.open_ok(event_loop, pipeline, scope, plan) {
                    self.opened(event_loop, pipeline, context, scope, plan)
                } else { self },
            LedgerStep::OpenChild { parent, pipeline, context } => if self.child_ok(parent, pipeline) {
                self.with_pipeline(pipeline, context, self.sharing(parent, context.0, Some(parent)))
            } else { self },
            LedgerStep::OpenPopup { opener, pipeline, context, scope } => if self.popup_ok(opener, pipeline, scope) {
                self.popup_opened(opener, pipeline, context, scope)
            } else { self },
            LedgerStep::OpenWorker { pipeline, scope } => if self.worker_ok(pipeline, scope) {
                LedgerView { used: self.used.insert(scope), ..self }
            } else { self },
            LedgerStep::ClosePipeline { pipeline } => LedgerView { pipelines: self.pipelines.remove(pipeline), ..self },
            LedgerStep::CloseSender { sender } => LedgerView {
                senders: self.senders.forgotten(sender), loops: self.loops.remove(sender), ..self
            },
        }
    }

    pub open spec fn with_workers(self, workers: L) -> Self {
        LedgerView {
            senders: SendersView { workers: self.senders.workers.insert(workers, Map::empty()), ..self.senders },
            used: self.used.insert(workers),
            ..self
        }
    }

    pub open spec fn worker_ok(self, pipeline: P, scope: L) -> bool {
        self.pipelines.contains_key(pipeline) && !self.used.contains(scope)
    }

    pub open spec fn service_workers_ok(self, workers: L, pipeline: P) -> bool {
        self.worker_ok(pipeline, workers) && !self.pipelines[pipeline].private
    }

    /// What an operation issues. There is nothing else that the constellation could send.
    pub open spec fn issued(self, step: LedgerStep<L, P, N, W, B, S>) -> Seq<Issued<L, P, S>> {
        match step {
            LedgerStep::AddLoop { event_loop, namespace, private } =>
                if self.used.contains(event_loop) || self.senders.namespaces.contains_key(namespace) { Seq::empty() }
                else { seq![self.own_channels(event_loop, private)] },
            LedgerStep::AddServiceWorkers { workers, pipeline } => if self.service_workers_ok(workers, pipeline) {
                let site = self.pipelines[pipeline].site;
                seq![Issued { holder: Holder::Worker, scope: workers, partition: (false, site, site) }]
            } else { Seq::empty() },
            LedgerStep::Open { event_loop, pipeline, context, scope, plan } =>
                if self.open_ok(event_loop, pipeline, scope, plan) {
                    let holder = Holder::Document(event_loop, pipeline);
                    seq![Issued { holder, scope, partition: self.place(plan) }]
                } else { Seq::empty() },
            LedgerStep::OpenPopup { opener, pipeline, context, scope } => if self.popup_ok(opener, pipeline, scope) {
                let record = self.popup_opened(opener, pipeline, context, scope).pipelines[pipeline];
                let holder = Holder::Document(record.event_loop, pipeline);
                seq![Issued { holder, scope: record.scope, partition: (record.private, record.top, record.site) }]
            } else { Seq::empty() },
            LedgerStep::OpenWorker { pipeline, scope } => if self.worker_ok(pipeline, scope) {
                seq![Issued { holder: Holder::Worker, scope, partition: self.worker_place(pipeline) }]
            } else { Seq::empty() },
            _ => Seq::empty(),
        }
    }

    pub open spec fn own_channels(self, el: L, private: bool) -> Issued<L, P, S> {
        Issued { holder: Holder::Loop(el), scope: el, partition: (private, None, None) }
    }

    /// Holds in every state that the operations lead to.
    pub open spec fn inv(self) -> bool {
        &&& forall|el: L| #[trigger] self.loops.contains_key(el) <==> self.senders.loops.contains(el)
        &&& forall|el: L| #[trigger] self.loops.contains_key(el) ==> self.used.contains(el)
            && binding_split(self.loops[el].binding) == self.split
        &&& forall|el: L| #[trigger] self.senders.workers.contains_key(el) ==> self.used.contains(el)
        &&& forall|p: P| #[trigger] self.pipelines.contains_key(p) ==> self.record_inv(p)
        // Documents that share a scope are in one partition.
        &&& forall|p: P, q: P| #[trigger] self.pipelines.contains_key(p) && #[trigger] self.pipelines.contains_key(q)
            && self.pipelines[p].scope == self.pipelines[q].scope ==>
                self.pipelines[p].private == self.pipelines[q].private
                && self.pipelines[p].top == self.pipelines[q].top && self.pipelines[p].site == self.pipelines[q].site
    }

    pub open spec fn record_inv(self, p: P) -> bool {
        let record = self.pipelines[p];
        &&& self.used.contains(record.scope) && !self.loops.contains_key(record.scope)
        &&& self.used.contains(record.event_loop)
        // The channels are those of the document, and the messages come from where they were sent.
        &&& record.site == record.document.granted_spec() && navigation_reaches(record.document)
        &&& self.senders.homes.contains_key(p) ==> self.senders.homes[p].event_loop == record.event_loop
        &&& self.loops.contains_key(record.event_loop) ==> self.senders.homes.contains_key(p)
        &&& self.split && self.loops.contains_key(record.event_loop) ==>
            binding_holds(self.loops[record.event_loop].binding, (record.private, record.top, record.site))
    }
}

pub closed spec fn binding_split<S>(b: LoopBinding<S>) -> bool { b.split }

/// With `split`, the loop is bound to this partition.
pub closed spec fn binding_holds<S>(b: LoopBinding<S>, g: LoopGrant<S>) -> bool {
    b.private == g.0 && b.key == Some((g.1, g.2))
}

impl<L: Eq + Hash + Copy, P: Eq + Hash + Copy, N: Eq + Hash + Copy, W: Copy, B: Copy, S: PartialEq + Clone>
    GrantLedger<L, P, N, W, B, S>
{
    pub closed spec fn view(&self) -> LedgerView<L, P, N, W, B, S> {
        LedgerView {
            split: self.split,
            senders: self.senders.view(),
            loops: self.loops@,
            pipelines: self.pipelines@,
            used: self.used@,
        }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.senders.wf() && hash_map_inv(&self.loops) && hash_map_inv(&self.pipelines) && hash_set_inv(&self.used)
        &&& self.view().inv()
    }

    /// `split`: see [`loop_key`].
    pub fn new(split: bool) -> (r: Self)
        ensures r.wf(), r.view() == empty_ledger::<L, P, N, W, B, S>(split),
    {
        let r = GrantLedger {
            split,
            senders: ScriptSenders::new(),
            loops: HashMap::new(),
            pipelines: HashMap::new(),
            used: HashSet::new(),
        };
        proof { assert(r.view() == empty_ledger::<L, P, N, W, B, S>(split)); }
        r
    }

    /// A new event loop, whose main thread makes ids in `namespace`, and the grant for its own
    /// channels. `None`, and nothing changes, if one of the ids was used before.
    pub fn add_loop(&mut self, event_loop: L, namespace: N, private: bool) -> (r: Option<ScopeGrant<L, S>>)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures ({
            let step = LedgerStep::AddLoop { event_loop, namespace, private };
            &&& final(self).wf() && final(self).view() == old(self).view().after(step)
            &&& r is Some <==> old(self).view().issued(step).len() == 1
            &&& r is Some ==> grant_is(r.unwrap(), old(self).view().issued(step)[0])
        }),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::AddLoop { event_loop, namespace, private }); }
        if self.used.contains(&event_loop) || self.senders.namespace_exists(namespace) { return None; }
        self.senders.add_sender(event_loop, false);
        self.senders.add_namespace(event_loop, namespace);
        self.loops.insert(event_loop, LoopRecord { private, binding: LoopBinding::new(self.split, private) });
        self.used.insert(event_loop);
        Some(ScopeGrant { scope: event_loop, private, top: None, site: None })
    }

    /// The shared workers of one manager. False, and nothing changes, if the id was used before.
    pub fn add_workers(&mut self, workers: L) -> (r: bool)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures
            final(self).wf(), final(self).view() == old(self).view().after(LedgerStep::AddWorkers { workers }),
            r == !old(self).view().used.contains(workers),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::AddWorkers { workers }); }
        if self.used.contains(&workers) { return false; }
        proof { assert(!old(self).view().loops.contains_key(workers)); }
        self.senders.add_sender(workers, true);
        self.used.insert(workers);
        true
    }

    /// The service workers of the origin of the document of `pipeline`, with their grant. They
    /// have public, first-party channels, so documents in private browsing get none.
    pub fn add_service_workers(&mut self, workers: L, pipeline: P) -> (r: Option<ScopeGrant<L, S>>)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures ({
            let step = LedgerStep::AddServiceWorkers { workers, pipeline };
            &&& final(self).wf() && final(self).view() == old(self).view().after(step)
            &&& r is Some <==> old(self).view().issued(step).len() == 1
            &&& r is Some ==> grant_is(r.unwrap(), old(self).view().issued(step)[0])
        }),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::AddServiceWorkers { workers, pipeline }); }
        let Some(record) = self.pipelines.get(&pipeline) else { return None };
        if record.private || self.used.contains(&workers) { return None; }
        let grant = ScopeGrant {
            scope: workers, private: false, top: copy_site(&record.site), site: copy_site(&record.site),
        };
        proof { assert(!old(self).view().loops.contains_key(workers)); }
        self.senders.add_sender(workers, true);
        self.used.insert(workers);
        Some(grant)
    }

    /// See [`ScriptSenders::add_namespace`].
    pub fn add_namespace(&mut self, sender: L, namespace: N) -> (r: bool)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().after(LedgerStep::AddNamespace { sender, namespace }),
            r == (!old(self).view().senders.namespaces.contains_key(namespace)
                && (old(self).view().senders.loops.contains(sender)
                    || old(self).view().senders.workers.contains_key(sender))),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::AddNamespace { sender, namespace }); }
        self.senders.add_namespace(sender, namespace)
    }

    /// The document of `pipeline` connected to `workers`. Returns where that document is. `None`,
    /// and nothing changes, only if one of the two is not known.
    pub fn add_client(&mut self, workers: L, pipeline: P) -> (r: Option<PipelineHome<L, (W, B)>>)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().after(LedgerStep::AddClient { workers, pipeline }),
            r == (if old(self).view().senders.homes.contains_key(pipeline)
                && old(self).view().senders.workers.contains_key(workers) {
                Some(old(self).view().senders.homes[pipeline])
            } else { None }),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::AddClient { workers, pipeline }); }
        let home = match self.senders.home(pipeline) {
            Some(home) => PipelineHome { event_loop: home.event_loop, context: home.context },
            None => return None,
        };
        if self.senders.add_client(workers, pipeline, home.context) { Some(home) } else { None }
    }

    /// For the pipeline that takes over the navigation of `from`, which has no document yet: in the
    /// same frame, and for the site that the response leads to. `None`:
    /// see [`DocumentSite::after_move`].
    pub fn plan_move(&self, from: P, m: NavigationMove<S>) -> (r: Option<DocumentPlan<P, S>>)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures
            r is Some <==> self.view().pipelines.contains_key(from)
                && self.view().pipelines[from].document.after_move_spec(m) is Some,
            r is Some ==> {
                &&& r.unwrap().wf() && r.unwrap().parent_spec() == self.view().pipelines[from].parent
                &&& r.unwrap().private_spec() == self.view().pipelines[from].private
                &&& Some(r.unwrap().document_spec()) == self.view().pipelines[from].document.after_move_spec(m)
            },
    {
        let record = self.pipelines.get(&from)?;
        proof {
            assert(self.view().record_inv(from));
            if record.document.after_move_spec(m) is Some { lemma_navigation_goes_on(record.document, m); }
        }
        match record.document.after_move(m) {
            Some(document) => Some(DocumentPlan { parent: record.parent, private: record.private, document }),
            None => None,
        }
    }

    /// (top-level site, site) for a planned document.
    fn place(&self, plan: &DocumentPlan<P, S>) -> (r: (Option<S>, Option<S>))
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures (plan.private_spec(), r.0, r.1) == self.view().place(*plan),
    {
        let site = match plan.document.granted() {
            Some(site) => Some(site.clone()),
            None => None,
        };
        let top = match &plan.parent {
            None => copy_site(&site),
            Some(parent) => match self.pipelines.get(parent) {
                Some(record) => copy_site(&record.top),
                None => None,
            },
        };
        (top, site)
    }

    /// Under which key to look for an event loop, see [`loop_key`].
    pub fn loop_key(&self, plan: &DocumentPlan<P, S>) -> (r: Option<LoopKey<S>>)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r == loop_key_spec(self.view().split, self.view().place(*plan).1, self.view().place(*plan).2),
    {
        let (top, site) = self.place(plan);
        loop_key(self.split, top, site)
    }

    /// Under which key the event loop of this pipeline would be found.
    pub fn loop_key_of(&self, pipeline: P) -> (r: Option<LoopKey<S>>)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r == (if self.view().pipelines.contains_key(pipeline) {
            loop_key_spec(self.view().split, self.view().pipelines[pipeline].top, self.view().pipelines[pipeline].site)
        } else { None }),
    {
        match self.pipelines.get(&pipeline) {
            Some(record) => loop_key(self.split, copy_site(&record.top), copy_site(&record.site)),
            None => None,
        }
    }

    /// Whether `event_loop` may host a planned document: it exists, and with `split` it is not
    /// bound to another partition.
    pub fn admits_plan(&self, event_loop: L, plan: &DocumentPlan<P, S>) -> (r: bool)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r == self.view().admits_place(event_loop, self.view().place(*plan)),
    {
        let (top, site) = self.place(plan);
        self.loop_admits(event_loop, plan.private, &top, &site)
    }

    fn loop_admits(&self, event_loop: L, private: bool, top: &Option<S>, site: &Option<S>) -> (r: bool)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r == self.view().admits_place(event_loop, (private, *top, *site)),
    {
        match self.loops.get(&event_loop) {
            Some(record) => record.binding.admits(private, top, site),
            None => false,
        }
    }

    /// `el` gets a new scope for (private, top, site).
    fn bind_scope(&mut self, el: L, scope: L, private: bool, top: Option<S>, site: Option<S>)
        requires
            lawful_ledger::<L, P, N, S>(), old(self).wf(), !old(self).view().used.contains(scope),
            old(self).view().admits_place(el, (private, top, site)),
        ensures
            final(self).view() == old(self).view().with_scope(el, scope, (private, top, site)),
            final(self).senders == old(self).senders, final(self).pipelines == old(self).pipelines,
            hash_map_inv(&final(self).loops), hash_set_inv(&final(self).used),
    {
        if let Some(mut record) = self.loops.remove(&el) {
            record.binding.bind(private, top, site);
            self.loops.insert(el, record);
        }
        self.used.insert(scope);
        proof { assert(self.loops@ =~= old(self).view().with_scope(el, scope, (private, top, site)).loops); }
    }

    fn is_new_pipeline(&self, pipeline: P) -> (r: bool)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r == self.view().is_new_pipeline(pipeline),
    {
        !self.pipelines.contains_key(&pipeline) && self.senders.home(pipeline).is_none()
    }

    /// Give a planned document its pipeline, in `event_loop`, with a new scope for its channels.
    /// `None`, and nothing changes, if the event loop may not host it or an id was used before.
    pub fn open(&mut self, event_loop: L, pipeline: P, context: (W, B), scope: L, plan: DocumentPlan<P, S>)
        -> (r: Option<PipelineGrant<L, W, S>>)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(), plan.wf(),
        ensures ({
            let step = LedgerStep::Open { event_loop, pipeline, context, scope, plan };
            &&& final(self).wf() && final(self).view() == old(self).view().after(step)
            &&& r is Some <==> old(self).view().issued(step).len() == 1
            &&& r is Some ==> !r.unwrap().shared_spec() && r.unwrap().webviews_spec() == (context.0, None::<W>)
                && pipeline_grant_is(r.unwrap(), pipeline, old(self).view().issued(step))
        }),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::Open { event_loop, pipeline, context, scope, plan }); }
        let (top, site) = self.place(&plan);
        let private = plan.private;
        if self.used.contains(&scope) || !self.is_new_pipeline(pipeline)
            || !self.loop_admits(event_loop, private, &top, &site) { return None; }
        let grant = ScopeGrant { scope, private, top: copy_site(&top), site: copy_site(&site) };
        self.bind_scope(event_loop, scope, private, copy_site(&top), copy_site(&site));
        self.senders.add_pipeline(event_loop, pipeline, context);
        self.pipelines.insert(pipeline, PipelineRecord {
            event_loop, webview: context.0, parent: plan.parent, scope, private, top, site, document: plan.document,
        });
        Some(PipelineGrant { event_loop, grant, shared: false, webview: context.0, opener_webview: None })
    }

    /// The record of a new document that uses the channels of `by`.
    fn sharing(&self, by: P, webview: W, parent: Option<P>) -> (r: Option<PipelineRecord<L, P, W, S>>)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures
            r is Some <==> self.view().pipelines.contains_key(by),
            r is Some ==> r.unwrap() == self.view().sharing(by, webview, parent),
    {
        let record = self.pipelines.get(&by)?;
        Some(PipelineRecord {
            event_loop: record.event_loop,
            webview,
            parent,
            scope: record.scope,
            private: record.private,
            top: copy_site(&record.top),
            site: copy_site(&record.site),
            document: DocumentSite::new(false, DocumentContent::Authored(copy_site(&record.site)), None),
        })
    }

    /// The initial about:blank of an iframe of `parent`, which uses the channels of `parent`.
    /// False, and nothing changes, if `parent` is closed or the id was used before.
    pub fn open_child(&mut self, parent: P, pipeline: P, context: (W, B)) -> (r: bool)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().after(LedgerStep::OpenChild { parent, pipeline, context }),
            r == old(self).view().child_ok(parent, pipeline),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::OpenChild { parent, pipeline, context }); }
        let Some(record) = self.sharing(parent, context.0, Some(parent)) else { return false };
        if !self.is_new_pipeline(pipeline) || !self.loops.contains_key(&record.event_loop) { return false; }
        self.senders.add_pipeline(record.event_loop, pipeline, context);
        self.pipelines.insert(pipeline, record);
        true
    }

    /// Whether the event loop of `opener` may host the initial document of a popup of it, which is
    /// a top-level one of the same site.
    pub fn may_open_popup(&self, opener: P) -> (r: bool)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r == self.view().may_open_popup(opener),
    {
        match self.pipelines.get(&opener) {
            Some(record) => self.loop_admits(record.event_loop, record.private, &record.site, &record.site),
            None => false,
        }
    }

    /// The initial about:blank of a popup of `opener`. With `split` it uses the channels of
    /// `opener`, else `scope`. `None`, and nothing changes, if the popup is not allowed.
    pub fn open_popup(&mut self, opener: P, pipeline: P, context: (W, B), scope: L)
        -> (r: Option<PipelineGrant<L, W, S>>)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures ({
            let step = LedgerStep::OpenPopup { opener, pipeline, context, scope };
            &&& final(self).wf() && final(self).view() == old(self).view().after(step)
            &&& r is Some <==> old(self).view().issued(step).len() == 1
            &&& r is Some ==> r.unwrap().shared_spec() == old(self).view().split
                && r.unwrap().webviews_spec() == (context.0, if old(self).view().split { None } else {
                    Some(old(self).view().pipelines[opener].webview) })
                && pipeline_grant_is(r.unwrap(), pipeline, old(self).view().issued(step))
        }),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::OpenPopup { opener, pipeline, context, scope }); }
        if self.used.contains(&scope) || !self.is_new_pipeline(pipeline) || !self.may_open_popup(opener) {
            return None;
        }
        let opener_webview = self.pipelines.get(&opener)?.webview;
        let mut record = self.sharing(opener, context.0, None)?;
        let (event_loop, private) = (record.event_loop, record.private);
        if !self.split {
            record.scope = scope;
            record.top = copy_site(&record.site);
            self.bind_scope(event_loop, scope, private, copy_site(&record.top), copy_site(&record.site));
        }
        let grant = ScopeGrant {
            scope: record.scope, private, top: copy_site(&record.top), site: copy_site(&record.site),
        };
        self.senders.add_pipeline(event_loop, pipeline, context);
        self.pipelines.insert(pipeline, record);
        Some(PipelineGrant {
            event_loop, grant, shared: self.split, webview: context.0,
            opener_webview: if self.split { None } else { Some(opener_webview) },
        })
    }

    /// The grant for a shared worker that the document of `pipeline` connects to, in the partition
    /// of that document.
    pub fn open_worker(&mut self, pipeline: P, scope: L) -> (r: Option<ScopeGrant<L, S>>)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures ({
            let step = LedgerStep::OpenWorker { pipeline, scope };
            &&& final(self).wf() && final(self).view() == old(self).view().after(step)
            &&& r is Some <==> old(self).view().issued(step).len() == 1
            &&& r is Some ==> grant_is(r.unwrap(), old(self).view().issued(step)[0])
        }),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::OpenWorker { pipeline, scope }); }
        let Some(record) = self.pipelines.get(&pipeline) else { return None };
        if self.used.contains(&scope) { return None; }
        let (top, site) = if record.top.is_some() && record.site.is_some() {
            (copy_site(&record.top), copy_site(&record.site))
        } else {
            (None, None)
        };
        let private = record.private;
        self.used.insert(scope);
        Some(ScopeGrant { scope, private, top, site })
    }

    /// The pipeline is gone. Its event loop can still have messages of it under way.
    pub fn close_pipeline(&mut self, pipeline: P)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures
            final(self).wf(), final(self).view() == old(self).view().after(LedgerStep::ClosePipeline { pipeline }),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::ClosePipeline { pipeline }); }
        self.pipelines.remove(&pipeline);
    }

    /// The channel of an event loop or of workers is closed and empty: no message can follow.
    pub fn close_sender(&mut self, sender: L)
        requires lawful_ledger::<L, P, N, S>(), old(self).wf(),
        ensures final(self).wf(), final(self).view() == old(self).view().after(LedgerStep::CloseSender { sender }),
    {
        proof { lemma_ledger_step_keeps_inv(old(self).view(), LedgerStep::CloseSender { sender }); }
        self.senders.forget(sender);
        self.loops.remove(&sender);
    }

    /// What is known about an open pipeline.
    pub fn record(&self, pipeline: P) -> (r: Option<&PipelineRecord<L, P, W, S>>)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures
            r is Some <==> self.view().pipelines.contains_key(pipeline),
            r is Some ==> *r.unwrap() == self.view().pipelines[pipeline],
    {
        self.pipelines.get(&pipeline)
    }

    /// The site that the channels of `pipeline` were granted, for documents that this one writes.
    pub fn author(&self, pipeline: P) -> (r: AuthorSite<S>)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r.view() == (if self.view().pipelines.contains_key(pipeline) {
            self.view().pipelines[pipeline].site
        } else { None }),
    {
        match self.pipelines.get(&pipeline) {
            Some(record) => AuthorSite { site: copy_site(&record.site) },
            None => AuthorSite { site: None },
        }
    }

    /// Which partition a pipeline is in; an opaque one is its own.
    pub fn partition_key(&self, pipeline: P) -> (r: PartitionKey<S, P>)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r == (if self.view().pipelines.contains_key(pipeline) {
            key_from_grant(pipeline, self.view().pipelines[pipeline].top, self.view().pipelines[pipeline].site)
        } else { PartitionKey::Opaque(pipeline) }),
    {
        if let Some(record) = self.pipelines.get(&pipeline) {
            if let (Some(top), Some(site)) = (copy_site(&record.top), copy_site(&record.site)) {
                return PartitionKey::Site(top, site);
            }
        }
        PartitionKey::Opaque(pipeline)
    }

    /// Whether the event loop of `pipeline` may say that its document has a URL of site `claimed`.
    pub fn admits_url(&self, pipeline: P, claimed: &Option<S>) -> (r: bool)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r == (self.view().pipelines.contains_key(pipeline)
            && self.view().pipelines[pipeline].document.admits_url_spec(*claimed)),
    {
        match self.pipelines.get(&pipeline) {
            Some(record) => record.document.admits_url(claimed),
            None => false,
        }
    }

    /// See [`ScriptSenders::home`].
    pub fn home(&self, pipeline: P) -> (r: Option<&PipelineHome<L, (W, B)>>)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures r is Some <==> self.view().senders.homes.contains_key(pipeline),
            r is Some ==> *r.unwrap() == self.view().senders.homes[pipeline],
    {
        self.senders.home(pipeline)
    }

    /// See [`ScriptSenders::source`].
    pub fn source(&self, el: L, pipeline: P, class: MessageClass) -> (r: Option<(W, B)>)
        requires lawful_ledger::<L, P, N, S>(), self.wf(),
        ensures
            r is Some ==> self.view().senders.source_ok(el, pipeline, class),
            !(class is Sourceless) && self.view().senders.source_ok(el, pipeline, class) ==> r is Some,
            r is Some && self.view().senders.loops.contains(el) ==>
                r.unwrap() == self.view().senders.homes[pipeline].context,
            r is Some && self.view().senders.workers.contains_key(el) ==>
                r.unwrap() == self.view().senders.workers[el][pipeline],
    {
        self.senders.source(el, pipeline, class)
    }

    /// Whether the constellation acts on a message, see [`ScriptSenders::admits`]. For the messages
    /// of event loops, the sites in `source` are ignored and taken from the records.
    pub fn admits<G: PartialEq, O: PartialEq>(&self, el: L, pipeline: P, class: MessageClass,
        source: SourceFacts<S, G, O>, claims: &Vec<Claim<L, P, N, S, G, O>>) -> (r: bool)
        requires
            lawful_ledger::<L, P, N, S>(), obeys_concrete_eq::<G>(), obeys_concrete_eq::<O>(), self.wf(),
        ensures r == self.view().senders.admits(el, pipeline, class, self.view().facts(el, pipeline, source), claims@),
    {
        let mut source = source;
        if self.loops.contains_key(&el) {
            match self.pipelines.get(&pipeline) {
                Some(record) => {
                    source.granted = copy_site(&record.site);
                    source.top = copy_site(&record.top);
                    source.url = record.document.url_site();
                },
                None => {
                    source.granted = None;
                    source.top = None;
                    source.url = None;
                },
            }
        }
        self.senders.admits(el, pipeline, class, &source, claims)
    }
}

pub open spec fn empty_ledger<L, P, N, W, B, S>(split: bool) -> LedgerView<L, P, N, W, B, S> {
    LedgerView {
        split,
        senders: SendersView {
            workers: Map::empty(), loops: Set::empty(), homes: Map::empty(), namespaces: Map::empty(),
        },
        loops: Map::empty(),
        pipelines: Map::empty(),
        used: Set::empty(),
    }
}

#[cfg(verus_keep_ghost)]
impl<L, P, N, W, B, S> LedgerView<L, P, N, W, B, S> {
    pub open spec fn facts<G, O>(self, el: L, pipeline: P, source: SourceFacts<S, G, O>) -> SourceFacts<S, G, O> {
        if !self.loops.contains_key(el) { source } else if self.pipelines.contains_key(pipeline) {
            let record = self.pipelines[pipeline];
            SourceFacts { granted: record.site, top: record.top, url: record.document.url_spec(), ..source }
        } else { SourceFacts { granted: None, top: None, url: None, ..source } }
    }
}

/// The code gives out exactly what the specification says is issued.
pub open spec fn grant_is<L: Copy, P, S>(grant: ScopeGrant<L, S>, issued: Issued<L, P, S>) -> bool {
    grant.scope_spec() == issued.scope
        && (grant.private_spec(), grant.top_spec(), grant.site_spec()) == issued.partition
}

pub open spec fn pipeline_grant_is<L: Copy, P, W: Copy, S: Clone>(
    grant: PipelineGrant<L, W, S>, pipeline: P, issued: Seq<Issued<L, P, S>>) -> bool {
    &&& issued.len() == 1 && grant_is(grant.grant_spec(), issued[0])
    &&& issued[0].holder == Holder::Document(grant.event_loop_spec(), pipeline)
}

/// Every operation leads from a good state to a good state.
proof fn lemma_ledger_step_keeps_inv<L, P, N, W, B, S>(s: LedgerView<L, P, N, W, B, S>, step: LedgerStep<L, P, N, W, B, S>)
    requires s.inv(), step_is_wf(step),
    ensures s.after(step).inv(),
{
    let t = s.after(step);
    match step {
        LedgerStep::OpenChild { parent, .. } => {
            if s.pipelines.contains_key(parent) {
                lemma_navigation_starts(false, DocumentContent::Authored(s.pipelines[parent].site), None::<S>);
            }
        },
        LedgerStep::OpenPopup { opener, .. } => {
            if s.pipelines.contains_key(opener) {
                lemma_navigation_starts(false, DocumentContent::Authored(s.pipelines[opener].site), None::<S>);
            }
        },
        _ => {},
    }
    assert forall|p: P| #[trigger] t.pipelines.contains_key(p) implies t.record_inv(p) by {
        if s.pipelines.contains_key(p) { assert(s.record_inv(p)); }
        match step {
            LedgerStep::OpenChild { parent, .. } => { if s.pipelines.contains_key(parent) { assert(s.record_inv(parent)); } },
            LedgerStep::OpenPopup { opener, .. } => { if s.pipelines.contains_key(opener) { assert(s.record_inv(opener)); } },
            _ => {},
        }
    }
}

/// Plans have private fields, and all functions that make them ensure this.
pub open spec fn step_is_wf<L, P, N, W, B, S>(step: LedgerStep<L, P, N, W, B, S>) -> bool {
    step is Open ==> step->Open_plan.wf()
}

/// The records after any sequence of operations.
pub open spec fn ledger_run<L, P, N, W, B, S>(split: bool, steps: Seq<LedgerStep<L, P, N, W, B, S>>)
    -> LedgerView<L, P, N, W, B, S>
    decreases steps.len(),
{
    if steps.len() == 0 { empty_ledger(split) } else { ledger_run(split, steps.drop_last()).after(steps.last()) }
}

/// Everything that was issued during it, in this order.
pub open spec fn ledger_issued<L, P, N, W, B, S>(split: bool, steps: Seq<LedgerStep<L, P, N, W, B, S>>)
    -> Seq<Issued<L, P, S>>
    decreases steps.len(),
{
    if steps.len() == 0 { Seq::empty() } else {
        ledger_issued(split, steps.drop_last()) + ledger_run(split, steps.drop_last()).issued(steps.last())
    }
}

pub open spec fn steps_are_wf<L, P, N, W, B, S>(steps: Seq<LedgerStep<L, P, N, W, B, S>>) -> bool {
    forall|i: int| 0 <= i < steps.len() ==> step_is_wf(#[trigger] steps[i])
}

/// How the records relate to one partition that was issued at any time.
closed spec fn issued_agrees<L, P, N, W, B, S>(s: LedgerView<L, P, N, W, B, S>, i: Issued<L, P, S>) -> bool {
    &&& s.used.contains(i.scope)
    &&& i.holder is Loop ==> i.holder->Loop_0 == i.scope
    &&& forall|p: P| #[trigger] s.pipelines.contains_key(p) && s.pipelines[p].scope == i.scope ==>
        i.partition == (s.pipelines[p].private, s.pipelines[p].top, s.pipelines[p].site) && !(i.holder is Loop)
    &&& s.loops.contains_key(i.scope) ==> i.partition == (s.loops[i.scope].private, None::<S>, None::<S>)
    &&& i.holder is Document ==> {
        let el = i.holder->Document_0;
        s.used.contains(el) && (s.split && s.loops.contains_key(el) ==> binding_holds(s.loops[el].binding, i.partition))
    }
}

/// Two issued partitions never disagree.
pub open spec fn issued_consistent<L, P, S>(split: bool, a: Issued<L, P, S>, b: Issued<L, P, S>) -> bool {
    &&& a.scope == b.scope ==> a.partition == b.partition
    &&& split && a.holder is Document && b.holder is Document && a.holder->Document_0 == b.holder->Document_0 ==>
        a.partition == b.partition
}

proof fn lemma_issued_step<L, P, N, W, B, S>(s: LedgerView<L, P, N, W, B, S>, step: LedgerStep<L, P, N, W, B, S>, old: Issued<L, P, S>)
    requires s.inv(), step_is_wf(step),
    ensures
        issued_agrees(s, old) ==> issued_agrees(s.after(step), old),
        forall|k: int| 0 <= k < s.issued(step).len() ==> issued_agrees(s.after(step), #[trigger] s.issued(step)[k]),
        issued_agrees(s, old) ==> forall|k: int| 0 <= k < s.issued(step).len() ==>
            issued_consistent(s.split, old, #[trigger] s.issued(step)[k]),
        forall|k: int, l: int| 0 <= k < s.issued(step).len() && 0 <= l < s.issued(step).len() ==>
            issued_consistent(s.split, #[trigger] s.issued(step)[k], #[trigger] s.issued(step)[l]),
{
    lemma_ledger_step_keeps_inv(s, step);
    let t = s.after(step);
    match step {
        LedgerStep::OpenChild { parent, .. } => { if s.pipelines.contains_key(parent) { assert(s.record_inv(parent)); } },
        LedgerStep::OpenPopup { opener, pipeline, scope, .. } => {
            if s.pipelines.contains_key(opener) { assert(s.record_inv(opener)); }
            if s.popup_ok(opener, pipeline, scope) { assert(t.pipelines.contains_key(pipeline)); }
        },
        LedgerStep::Open { event_loop, pipeline, scope, plan, .. } => {
            if s.open_ok(event_loop, pipeline, scope, plan) { assert(t.pipelines.contains_key(pipeline)); }
        },
        _ => {},
    }
    assert(forall|p: P| #[trigger] s.pipelines.contains_key(p) ==> s.record_inv(p));
    assert(forall|p: P| #[trigger] t.pipelines.contains_key(p) ==> t.record_inv(p));
}

proof fn lemma_ledger_run<L, P, N, W, B, S>(split: bool, steps: Seq<LedgerStep<L, P, N, W, B, S>>)
    requires steps_are_wf(steps),
    ensures
        ledger_run(split, steps).inv(), ledger_run(split, steps).split == split,
        forall|i: int| 0 <= i < ledger_issued(split, steps).len() ==>
            issued_agrees(ledger_run(split, steps), #[trigger] ledger_issued(split, steps)[i]),
        forall|i: int, j: int| 0 <= i < ledger_issued(split, steps).len() && 0 <= j < ledger_issued(split, steps).len() ==>
            issued_consistent(split, #[trigger] ledger_issued(split, steps)[i], #[trigger] ledger_issued(split, steps)[j]),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let before = steps.drop_last();
        let step = steps.last();
        assert(steps[steps.len() - 1] == step);
        assert forall|i: int| 0 <= i < before.len() implies step_is_wf(#[trigger] before[i]) by { assert(before[i] == steps[i]); }
        lemma_ledger_run(split, before);
        let s = ledger_run(split, before);
        let old = ledger_issued(split, before);
        let new = s.issued(step);
        let all = ledger_issued(split, steps);
        assert(all == old + new);
        lemma_ledger_step_keeps_inv(s, step);
        assert forall|i: int| 0 <= i < all.len() implies issued_agrees(s.after(step), #[trigger] all[i]) by {
            lemma_issued_step(s, step, all[i]);
            if i >= old.len() { assert(all[i] == new[i - old.len()]); } else { assert(all[i] == old[i]); }
        }
        assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() implies
            issued_consistent(split, #[trigger] all[i], #[trigger] all[j]) by {
            lemma_issued_step(s, step, all[i]);
            lemma_issued_step(s, step, all[j]);
            if i < old.len() { assert(all[i] == old[i]); } else { assert(all[i] == new[i - old.len()]); }
            if j < old.len() { assert(all[j] == old[j]); } else { assert(all[j] == new[j - old.len()]); }
        }
    }
}

/// A scope is only ever given one partition, whatever the constellation does and in whatever
/// order, also to event loops and workers and after closing.
pub proof fn lemma_scope_keeps_its_partition<L, P, N, W, B, S>(
    split: bool, steps: Seq<LedgerStep<L, P, N, W, B, S>>, i: int, j: int)
    requires
        steps_are_wf(steps),
        0 <= i < ledger_issued(split, steps).len(), 0 <= j < ledger_issued(split, steps).len(),
        ledger_issued(split, steps)[i].scope == ledger_issued(split, steps)[j].scope,
    ensures ledger_issued(split, steps)[i].partition == ledger_issued(split, steps)[j].partition,
{
    lemma_ledger_run(split, steps);
    assert(issued_consistent(split, ledger_issued(split, steps)[i], ledger_issued(split, steps)[j]));
}

/// With `split`, all pipeline channels that one event loop is ever given are of one partition,
/// also those of pipelines that were closed in between.
pub proof fn lemma_event_loop_keeps_one_partition<L, P, N, W, B, S>(
    steps: Seq<LedgerStep<L, P, N, W, B, S>>, i: int, j: int, el: L, p: P, q: P)
    requires
        steps_are_wf(steps),
        0 <= i < ledger_issued(true, steps).len(), 0 <= j < ledger_issued(true, steps).len(),
        ledger_issued(true, steps)[i].holder == Holder::Document(el, p),
        ledger_issued(true, steps)[j].holder == Holder::Document(el, q),
    ensures ledger_issued(true, steps)[i].partition == ledger_issued(true, steps)[j].partition,
{
    lemma_ledger_run(true, steps);
    assert(issued_consistent(true, ledger_issued(true, steps)[i], ledger_issued(true, steps)[j]));
}

/// What an open pipeline is recorded with was issued: to its event loop, for this document or
/// the one whose channels it shares.
pub open spec fn was_issued<L, P, W, S>(issued: Seq<Issued<L, P, S>>, record: PipelineRecord<L, P, W, S>) -> bool {
    exists|i: int| 0 <= i < issued.len() && #[trigger] is_grant_of(issued[i], record)
}

pub open spec fn is_grant_of<L, P, W, S>(issued: Issued<L, P, S>, record: PipelineRecord<L, P, W, S>) -> bool {
    &&& issued.scope == record.scope && issued.partition == (record.private, record.top, record.site)
    &&& issued.holder is Document && issued.holder->Document_0 == record.event_loop
}

proof fn lemma_open_pipeline_was_issued<L, P, N, W, B, S>(
    split: bool, steps: Seq<LedgerStep<L, P, N, W, B, S>>, p: P)
    requires steps_are_wf(steps), ledger_run(split, steps).pipelines.contains_key(p),
    ensures was_issued(ledger_issued(split, steps), ledger_run(split, steps).pipelines[p]),
    decreases steps.len(),
{
    let before = steps.drop_last();
    let step = steps.last();
    assert(steps[steps.len() - 1] == step);
    assert forall|i: int| 0 <= i < before.len() implies step_is_wf(#[trigger] before[i]) by { assert(before[i] == steps[i]); }
    let s = ledger_run(split, before);
    let old = ledger_issued(split, before);
    let all = ledger_issued(split, steps);
    let record = s.after(step).pipelines[p];
    assert(all == old + s.issued(step));
    // Whose channels it uses, if they are older than this step.
    let from = match step {
        LedgerStep::OpenChild { parent, pipeline, .. } => if s.pipelines.contains_key(p) { p } else { parent },
        _ => p,
    };
    if s.pipelines.contains_key(from) && (from != p || s.pipelines[p] == record) {
        lemma_open_pipeline_was_issued(split, before, from);
        let i = choose|i: int| 0 <= i < old.len() && #[trigger] is_grant_of(old[i], s.pipelines[from]);
        assert(all[i] == old[i]);
        assert(is_grant_of(all[i], record));
    } else {
        assert(all[old.len() as int] == s.issued(step)[0]);
        assert(is_grant_of(all[old.len() as int], record));
    }
}

/// An open pipeline is recorded with the partition that was issued for its scope, and that is of
/// the site of the document that it was made for. So whatever URL its event loop may claim
/// (`claimed`) after any redirects is of the granted site, or the grant is opaque, or the URL
/// has no site. A message that names it as its document comes from its event loop.
pub proof fn lemma_pipeline_record_matches_document<L, P, N, W, B, S>(
    split: bool, steps: Seq<LedgerStep<L, P, N, W, B, S>>, p: P, i: int, claimed: Option<S>)
    requires steps_are_wf(steps), ledger_run(split, steps).pipelines.contains_key(p),
    ensures ({
        let s = ledger_run(split, steps);
        let record = s.pipelines[p];
        &&& record.site == record.document.granted_spec()
        &&& record.document.admits_url_spec(claimed) ==>
            record.site is None || claimed is None || claimed == record.site
        &&& was_issued(ledger_issued(split, steps), record)
        &&& 0 <= i < ledger_issued(split, steps).len() && ledger_issued(split, steps)[i].scope == record.scope ==>
            ledger_issued(split, steps)[i].partition == (record.private, record.top, record.site)
        &&& forall|el: L| #[trigger] s.senders.source_ok(el, p, MessageClass::Documents) ==> el == record.event_loop
    }),
{
    lemma_ledger_run(split, steps);
    lemma_open_pipeline_was_issued(split, steps, p);
    let s = ledger_run(split, steps);
    assert(s.record_inv(p));
    let site = s.pipelines[p].document;
    let (sandboxed, content, url, moves) = choose|sandboxed: bool, content: DocumentContent<S>, url: Option<S>,
        moves: Seq<NavigationMove<S>>|
        #[trigger] navigation_run(document_site_spec(sandboxed, content, url), moves) == Some(site);
    if site.admits_url_spec(claimed) {
        lemma_navigation_url_matches_grant(sandboxed, content, url, moves, claimed);
    }
    if 0 <= i < ledger_issued(split, steps).len() {
        assert(issued_agrees(s, ledger_issued(split, steps)[i]));
    }
}

/// What is issued for a pipeline is for the site of its document: the planned one, or for the
/// initial document of a popup that of its opener. In an iframe, the top-level site is that of
/// the document around it, or opaque if that is closed already.
pub proof fn lemma_grant_is_for_the_document<L, P, N, W, B, S>(
    s: LedgerView<L, P, N, W, B, S>, step: LedgerStep<L, P, N, W, B, S>, el: L, p: P, k: int)
    requires
        s.inv(), step_is_wf(step),
        0 <= k < s.issued(step).len(), s.issued(step)[k].holder == Holder::Document(el, p),
    ensures ({
        let (private, top, site) = s.issued(step)[k].partition;
        &&& site == s.after(step).pipelines[p].document.granted_spec()
        &&& s.after(step).pipelines[p].event_loop == el && s.after(step).senders.homes[p].event_loop == el
        &&& match step {
            LedgerStep::Open { plan, .. } => {
                &&& s.after(step).pipelines[p].parent == plan.parent_spec()
                &&& s.after(step).pipelines[p].document == plan.document_spec()
                &&& private == plan.private_spec()
                &&& plan.parent_spec() is None ==> top == site
                &&& plan.parent_spec() is Some && s.pipelines.contains_key(plan.parent_spec().unwrap()) ==>
                    top == s.pipelines[plan.parent_spec().unwrap()].top
                &&& plan.parent_spec() is Some && !s.pipelines.contains_key(plan.parent_spec().unwrap()) ==>
                    top is None
            },
            LedgerStep::OpenPopup { opener, .. } => s.pipelines.contains_key(opener) && top == site
                && site == s.pipelines[opener].site && private == s.pipelines[opener].private,
            _ => false,
        }
    }),
{
    lemma_ledger_step_keeps_inv(s, step);
    assert(s.after(step).pipelines.contains_key(p));
    assert(s.after(step).record_inv(p));
    if let LedgerStep::OpenPopup { opener, .. } = step { assert(s.record_inv(opener)); }
}

/// No open document uses this scope any more; for one of a worker or an event loop's own channels:
/// always.
pub open spec fn scope_is_closed<L, P, N, W, B, S>(s: LedgerView<L, P, N, W, B, S>, scope: L) -> bool {
    &&& s.used.contains(scope)
    &&& forall|p: P| #[trigger] s.pipelines.contains_key(p) ==> s.pipelines[p].scope != scope
}

/// Closing the only document of a scope closes the scope. That of an event loop's own channels
/// counts as closed from the start: it is granted once, when the event loop is made.
pub proof fn lemma_closing_closes_scope<L, P, N, W, B, S>(s: LedgerView<L, P, N, W, B, S>, p: P, el: L)
    requires s.inv(),
    ensures
        s.pipelines.contains_key(p) && (forall|q: P| #[trigger] s.pipelines.contains_key(q) && q != p ==>
            s.pipelines[q].scope != s.pipelines[p].scope) ==>
            scope_is_closed(s.after(LedgerStep::ClosePipeline { pipeline: p }), s.pipelines[p].scope),
        s.loops.contains_key(el) ==> scope_is_closed(s, el),
{
    if s.pipelines.contains_key(p) { assert(s.record_inv(p)); }
    assert(forall|q: P| #[trigger] s.pipelines.contains_key(q) ==> s.record_inv(q));
}

/// After that, nothing is ever issued for the scope again.
pub proof fn lemma_closed_scope_gets_nothing<L, P, N, W, B, S>(
    split: bool, before: Seq<LedgerStep<L, P, N, W, B, S>>, after: Seq<LedgerStep<L, P, N, W, B, S>>, scope: L)
    requires steps_are_wf(before), steps_are_wf(after), scope_is_closed(ledger_run(split, before), scope),
    ensures
        scope_is_closed(ledger_run(split, before + after), scope),
        ledger_issued(split, before + after).len() >= ledger_issued(split, before).len(),
        forall|i: int| ledger_issued(split, before).len() <= i < ledger_issued(split, before + after).len() ==>
            (#[trigger] ledger_issued(split, before + after)[i]).scope != scope,
    decreases after.len(),
{
    if after.len() == 0 {
        assert(before + after =~= before);
    } else {
        let earlier = after.drop_last();
        let step = after.last();
        assert(after[after.len() - 1] == step);
        assert forall|i: int| 0 <= i < earlier.len() implies step_is_wf(#[trigger] earlier[i]) by { assert(earlier[i] == after[i]); }
        lemma_closed_scope_gets_nothing(split, before, earlier, scope);
        assert((before + after).drop_last() =~= before + earlier);
        assert((before + after).last() == step);
        assert(steps_are_wf(before + earlier));
        lemma_ledger_run(split, before + earlier);
        let s = ledger_run(split, before + earlier);
        assert(forall|p: P| #[trigger] s.pipelines.contains_key(p) ==> s.record_inv(p));
        let old = ledger_issued(split, before + earlier);
        let all = ledger_issued(split, before + after);
        assert(all == old + s.issued(step));
        assert forall|i: int| ledger_issued(split, before).len() <= i < all.len() implies
            (#[trigger] all[i]).scope != scope by {
            if i < old.len() { assert(all[i] == old[i]); } else { assert(all[i] == s.issued(step)[i - old.len()]); }
        }
    }
}

pub open spec fn is_for_pipeline<L, P, S>(issued: Issued<L, P, S>, p: P) -> bool {
    issued.holder is Document && issued.holder->Document_1 == p
}

/// After an open pipeline is closed, nothing is ever issued in its name again, and it does not open
/// again, at least while its event loop lives: until then its id is taken.
pub proof fn lemma_closed_pipeline_gets_nothing<L, P, N, W, B, S>(
    split: bool, before: Seq<LedgerStep<L, P, N, W, B, S>>, after: Seq<LedgerStep<L, P, N, W, B, S>>, p: P)
    requires
        steps_are_wf(before), steps_are_wf(after),
        ledger_run(split, before).pipelines.contains_key(p),
        ledger_run(split, before).loops.contains_key(ledger_run(split, before).pipelines[p].event_loop),
        forall|i: int| 0 <= i < after.len() ==>
            #[trigger] after[i] != (LedgerStep::CloseSender { sender: ledger_run(split, before).pipelines[p].event_loop }),
    ensures ({
        let steps = before.push(LedgerStep::ClosePipeline { pipeline: p }) + after;
        &&& !ledger_run(split, steps).pipelines.contains_key(p)
        &&& ledger_run(split, steps).senders.homes.contains_key(p)
        &&& ledger_run(split, steps).senders.homes[p].event_loop == ledger_run(split, before).pipelines[p].event_loop
        &&& ledger_issued(split, steps).len() >= ledger_issued(split, before).len()
        &&& forall|i: int| ledger_issued(split, before).len() <= i < ledger_issued(split, steps).len() ==>
            !is_for_pipeline(#[trigger] ledger_issued(split, steps)[i], p)
    }),
    decreases after.len(),
{
    let close = LedgerStep::ClosePipeline { pipeline: p };
    let closed = before.push(close);
    let steps = closed + after;
    if after.len() == 0 {
        assert(steps =~= closed);
        assert(closed.drop_last() =~= before && closed.last() == close);
        lemma_ledger_run(split, before);
        assert(ledger_run(split, before).record_inv(p));
        assert(ledger_issued(split, steps) =~= ledger_issued(split, before));
    } else {
        let earlier = after.drop_last();
        let step = after.last();
        assert(after[after.len() - 1] == step);
        assert forall|i: int| 0 <= i < earlier.len() implies step_is_wf(#[trigger] earlier[i]) && earlier[i] == after[i] by {
            assert(earlier[i] == after[i]);
        }
        lemma_closed_pipeline_gets_nothing(split, before, earlier, p);
        assert(steps.drop_last() =~= closed + earlier && steps.last() == step);
        let s = ledger_run(split, closed + earlier);
        let old = ledger_issued(split, closed + earlier);
        let all = ledger_issued(split, steps);
        assert(all == old + s.issued(step));
        assert forall|i: int| ledger_issued(split, before).len() <= i < all.len() implies
            !is_for_pipeline(#[trigger] all[i], p) by {
            if i < old.len() { assert(all[i] == old[i]); } else { assert(all[i] == s.issued(step)[i - old.len()]); }
        }
    }
}

/// What the network and storage threads do on a message about scopes. Only the constellation sends
/// these, and a grant that it sends is one that was issued.
#[cfg(verus_keep_ghost)]
pub ghost enum ScopeMessage<L, P, W, S> {
    /// With the URL and file access of the document for the network, the webview for storage.
    Grant { issued: Issued<L, P, S>, webview: W, document: Option<S>, reads_files: bool },
    /// See [`NetGrants::forget`] and [`StorageGrants::forget`].
    Closed(L),
}

/// What [`NetGrants`] holds after these messages.
pub open spec fn net_run<L, P, W, S>(messages: Seq<ScopeMessage<L, P, W, S>>) -> Map<L, NetGrant<S, L>>
    decreases messages.len(),
{
    if messages.len() == 0 { Map::empty() } else {
        let before = net_run(messages.drop_last());
        match messages.last() {
            ScopeMessage::Grant { issued, document, reads_files, .. } => net_granted(before, issued.scope,
                issued.partition.1, issued.partition.2, document, reads_files),
            ScopeMessage::Closed(scope) => before.remove(scope),
        }
    }
}

/// `states` are what [`StorageGrants`] can hold before and after each of these messages.
pub open spec fn storage_runs<L, P, W, S>(
    messages: Seq<ScopeMessage<L, P, W, S>>, states: Seq<Map<L, StorageGrant<W, S>>>) -> bool {
    &&& states.len() == messages.len() + 1 && states[0] == Map::<L, StorageGrant<W, S>>::empty()
    &&& forall|k: int| 0 <= k < messages.len() ==> match #[trigger] messages[k] {
        ScopeMessage::Grant { issued, webview, .. } => storage_granted(states[k], states[k + 1], issued.scope,
            webview, issued.partition.1, issued.partition.2),
        ScopeMessage::Closed(scope) => states[k + 1] == states[k].remove(scope),
    }
}

/// The constellation only sends what its ledger issued: the messages contain a [`ScopeGrant`],
/// which only a ledger can make, and nobody else has one. They can be late, repeated or lost.
pub open spec fn only_issued<L, P, N, W, B, S>(
    split: bool, steps: Seq<LedgerStep<L, P, N, W, B, S>>, messages: Seq<ScopeMessage<L, P, W, S>>) -> bool {
    forall|k: int| 0 <= k < messages.len() && (#[trigger] messages[k]) is Grant ==>
        ledger_issued(split, steps).contains(messages[k]->issued)
}

/// Whatever partition the network and storage threads have for a scope is the one that was issued
/// for it, in whatever order the messages arrive. (Without a grant, they refuse everything.)
pub proof fn lemma_threads_hold_what_was_issued<L, P, N, W, B, S>(
    split: bool, steps: Seq<LedgerStep<L, P, N, W, B, S>>, messages: Seq<ScopeMessage<L, P, W, S>>,
    states: Seq<Map<L, StorageGrant<W, S>>>, i: int)
    requires
        steps_are_wf(steps), only_issued(split, steps, messages), storage_runs(messages, states),
        0 <= i < ledger_issued(split, steps).len(),
    ensures threads_agree(net_run(messages), states.last(), ledger_issued(split, steps)[i]),
    decreases messages.len(),
{
    if messages.len() > 0 {
        let before = messages.drop_last();
        let earlier = states.drop_last();
        let last = messages.len() - 1;
        assert forall|k: int| 0 <= k < before.len() implies #[trigger] before[k] == messages[k]
            && earlier[k] == states[k] && earlier[k + 1] == states[k + 1] by {}
        assert(only_issued(split, steps, before)) by {
            assert forall|k: int| 0 <= k < before.len() && (#[trigger] before[k]) is Grant implies
                ledger_issued(split, steps).contains(before[k]->issued) by { assert(before[k] == messages[k]); }
        }
        assert(storage_runs(before, earlier)) by {
            assert forall|k: int| 0 <= k < before.len() implies match #[trigger] before[k] {
                ScopeMessage::Grant { issued, webview, .. } => storage_granted(earlier[k], earlier[k + 1],
                    issued.scope, webview, issued.partition.1, issued.partition.2),
                ScopeMessage::Closed(scope) => earlier[k + 1] == earlier[k].remove(scope),
            } by { assert(before[k] == messages[k]); }
        }
        lemma_threads_hold_what_was_issued(split, steps, before, earlier, i);
        assert(messages[last] == messages.last());
        if let ScopeMessage::Grant { issued, .. } = messages.last() {
            let j = choose|j: int| 0 <= j < ledger_issued(split, steps).len() && ledger_issued(split, steps)[j] == issued;
            if issued.scope == ledger_issued(split, steps)[i].scope { lemma_scope_keeps_its_partition(split, steps, i, j); }
        }
    }
}

/// If the threads have a grant for the scope, it is this one.
pub open spec fn threads_agree<L, P, W, S>(
    net: Map<L, NetGrant<S, L>>, storage: Map<L, StorageGrant<W, S>>, issued: Issued<L, P, S>) -> bool {
    &&& net.contains_key(issued.scope) ==>
        net[issued.scope].key == key_from_grant(issued.scope, issued.partition.1, issued.partition.2)
    &&& storage.contains_key(issued.scope) ==>
        storage[issued.scope].top == issued.partition.1 && storage[issued.scope].site == issued.partition.2
}

/// What an event loop can reach, with nothing assumed about the grants: `steps` are any operations
/// of the constellation on its records, `messages` what the network and storage threads got of
/// the grants, and `e1` and `e2` the scopes of any two pipeline channels that `el` was given. With
/// `split`, whatever it sends on them goes to one partition, or to an opaque one of that very scope.
pub proof fn lemma_event_loop_reaches_one_partition<L, P, N, W, B, S>(
    steps: Seq<LedgerStep<L, P, N, W, B, S>>, messages: Seq<ScopeMessage<L, P, W, S>>,
    states: Seq<Map<L, StorageGrant<W, S>>>, i: int, j: int, el: L, p: P, q: P,
    r1: NetRequest<S>, r2: NetRequest<S>, q1: StorageRequest<W, S>, q2: StorageRequest<W, S>)
    requires
        steps_are_wf(steps), only_issued(true, steps, messages), storage_runs(messages, states),
        0 <= i < ledger_issued(true, steps).len(), 0 <= j < ledger_issued(true, steps).len(),
        ledger_issued(true, steps)[i].holder == Holder::Document(el, p),
        ledger_issued(true, steps)[j].holder == Holder::Document(el, q),
    ensures ({
        let (e1, e2) = (ledger_issued(true, steps)[i].scope, ledger_issued(true, steps)[j].scope);
        let (net, storage) = (net_run(messages), states.last());
        &&& net_route_spec(net, e1, r1) is Partition && net_route_spec(net, e2, r2) is Partition ==> {
            let (k1, k2) = (net_route_spec(net, e1, r1)->Partition_0, net_route_spec(net, e2, r2)->Partition_0);
            k1 == k2 || (k1 == PartitionKey::<S, L>::Opaque(e1) && k2 == PartitionKey::<S, L>::Opaque(e2))
        }
        &&& q1 is Data && q2 is Data && storage_may_send_spec(storage, e1, q1) && storage_may_send_spec(storage, e2, q2)
            ==> storage_partition(storage[e1]) == storage_partition(storage[e2])
    }),
{
    lemma_event_loop_keeps_one_partition(steps, i, j, el, p, q);
    lemma_threads_hold_what_was_issued(true, steps, messages, states, i);
    lemma_threads_hold_what_was_issued(true, steps, messages, states, j);
}

// ---------------------------------------------------------------------------------------------
// What others cannot change for one partition, over any sequence of events. Only specification and
// proof: a build without Verus has nothing of this module.

/// B is one partition. A run is any sequence of ledger operations, grant messages and requests, from
/// the start of the browser, with `split` on. Between two events of B, others change nothing that
/// decides what B gets.
///
/// Limits: [`is_bs`] counts it as an event of B if others navigate to B or close a document of B.
/// The stored data is modelled as one table. Session storage is not copied to popups. Messages
/// between documents (postMessage, ports, broadcasts, storage events) are not in the model, nor
/// what a service worker does for the documents that use it, nor the user or the embedder clearing
/// or setting stored data. An opaque partition cannot be B.
#[cfg(verus_keep_ghost)]
pub mod others {
    use super::*;

    /// Who causes an event.
    pub ghost enum Actor<L> {
        /// Any code in this event loop, also if it is compromised.
        Script(L),
        /// Shared or service workers, with the channels of this scope.
        Worker(L),
        /// User, embedder, the end of a page, or the constellation by itself.
        Constellation,
    }

    /// Reading or changing one entry of the stored data. `K`: which store, origin, webview for session
    /// storage, name. `V`: the data.
    pub ghost enum TableOp<K, V> { Read(K), Write(K, V), Remove(K) }

    /// A message on a channel, with what its access rule looks at.
    pub ghost enum Ask<W, S> {
        /// Cookies, HTTP cache, ...: [`net_route_spec`].
        Net(NetRequest<S>),
        /// localStorage and sessionStorage: [`storage_may_send_spec`].
        Web(StorageRequest<W, S>),
        /// IndexedDB, Cache API, storage buckets: [`storage_key_part_spec`].
        Keyed(Option<S>),
    }

    pub ghost enum Act<L, P, N, W, B, S, K, V> {
        Ledger(LedgerStep<L, P, N, W, B, S>),
        /// The network and storage threads get a message about scopes, maybe late, twice or never.
        Told(ScopeMessage<L, P, W, S>),
        /// `stamp`: what the channel was made from.
        Ask { stamp: Issued<L, P, S>, ask: Ask<W, S>, op: TableOp<K, V> },
    }

    pub ghost struct Event<L, P, N, W, B, S, K, V> { pub by: Actor<L>, pub act: Act<L, P, N, W, B, S, K, V> }

    /// Under what an entry is stored.
    pub ghost enum Drawer<S, L> { Net(PartitionKey<S, L>), Web(Option<S>, Option<S>), Keyed(Option<S>, Option<S>) }

    /// The threads for private, or those for public browsing.
    pub ghost struct Threads<L, W, S, K, V> {
        pub net: Map<L, NetGrant<S, L>>,
        pub web: Map<L, StorageGrant<W, S>>,
        pub table: Map<(Drawer<S, L>, K), V>,
    }

    pub ghost struct World<L, P, N, W, B, S, K, V> {
        pub ledger: LedgerView<L, P, N, W, B, S>,
        pub issued: Seq<Issued<L, P, S>>,
        pub private: Threads<L, W, S, K, V>,
        pub public: Threads<L, W, S, K, V>,
    }

    /// `states[i]` is before and `states[i + 1]` after `events[i]`.
    pub ghost struct Run<L, P, N, W, B, S, K, V> {
        pub events: Seq<Event<L, P, N, W, B, S, K, V>>,
        pub states: Seq<World<L, P, N, W, B, S, K, V>>,
    }

    /// What the actor of an event gets back.
    pub ghost enum Out<L, P, S, V> {
        /// Of a ledger operation; empty if it is refused or issues nothing. `done`: whether it changed the records.
        Issued { grants: Seq<Issued<L, P, S>>, done: bool },
        Refused,
        /// `None`: no such entry, or the reply to a change.
        Value(Option<V>),
        Nothing,
    }

    // --- the access rules, as functions of the state

    /// Where a message acts; `None`: it is refused.
    pub open spec fn drawer<L, P, W, S, K, V>(t: Threads<L, W, S, K, V>, stamp: Issued<L, P, S>, ask: Ask<W, S>)
        -> Option<Drawer<S, L>> {
        match ask {
            Ask::Net(req) => match net_route_spec(t.net, stamp.scope, req) {
                RouteSpec::Partition(key) => Some(Drawer::Net(key)),
                RouteSpec::Drop => None,
            },
            // `Clone` copies the session storage of all sites of a webview: see `run_ok`.
            Ask::Web(req) => if req is Data && storage_may_send_spec(t.web, stamp.scope, req) {
                let (top, site) = storage_partition(t.web[stamp.scope]);
                Some(Drawer::Web(top, site))
            } else { None },
            Ask::Keyed(claimed) => match storage_key_part_spec(stamp.partition.1, stamp.partition.2, claimed) {
                Some(top) => Some(Drawer::Keyed(top, claimed)),
                None => None,
            },
        }
    }

    pub open spec fn table_after<L, S, K, V>(t: Map<(Drawer<S, L>, K), V>, d: Drawer<S, L>, op: TableOp<K, V>)
        -> Map<(Drawer<S, L>, K), V> {
        match op {
            TableOp::Read(_) => t,
            TableOp::Write(k, v) => t.insert((d, k), v),
            TableOp::Remove(k) => t.remove((d, k)),
        }
    }

    pub open spec fn table_reply<L, S, K, V>(t: Map<(Drawer<S, L>, K), V>, d: Drawer<S, L>, op: TableOp<K, V>) -> Option<V> {
        match op { TableOp::Read(k) => if t.contains_key((d, k)) { Some(t[(d, k)]) } else { None }, _ => None }
    }

    pub open spec fn threads_of<L, P, N, W, B, S, K, V>(w: World<L, P, N, W, B, S, K, V>, private: bool) -> Threads<L, W, S, K, V> {
        if private { w.private } else { w.public }
    }

    /// The threads for the other kind of browsing do not change.
    pub open spec fn only_threads<L, P, N, W, B, S, K, V>(a: World<L, P, N, W, B, S, K, V>, b: World<L, P, N, W, B, S, K, V>, private: bool)
        -> bool {
        a.ledger == b.ledger && a.issued == b.issued && threads_of(a, !private) == threads_of(b, !private)
    }

    pub open spec fn next<L, P, N, W, B, S, K, V>(a: World<L, P, N, W, B, S, K, V>, e: Event<L, P, N, W, B, S, K, V>,
        b: World<L, P, N, W, B, S, K, V>) -> bool {
        match e.act {
            Act::Ledger(step) => b == (World { ledger: a.ledger.after(step), issued: a.issued + a.ledger.issued(step), ..a }),
            Act::Told(ScopeMessage::Grant { issued, webview, document, reads_files }) => {
                let private = issued.partition.0;
                let (old, new) = (threads_of(a, private), threads_of(b, private));
                &&& only_threads(a, b, private) && new.table == old.table
                &&& new.net == net_granted(old.net, issued.scope, issued.partition.1, issued.partition.2, document, reads_files)
                &&& storage_granted(old.web, new.web, issued.scope, webview, issued.partition.1, issued.partition.2)
            },
            // Both kinds of threads: a scope only has channels to one.
            Act::Told(ScopeMessage::Closed(scope)) => b == (World {
                private: Threads { net: a.private.net.remove(scope), web: a.private.web.remove(scope), ..a.private },
                public: Threads { net: a.public.net.remove(scope), web: a.public.web.remove(scope), ..a.public },
                ..a
            }),
            Act::Ask { stamp, ask, op } => {
                let private = stamp.partition.0;
                let (old, new) = (threads_of(a, private), threads_of(b, private));
                &&& only_threads(a, b, private) && new.net == old.net && new.web == old.web
                &&& new.table == (match drawer(old, stamp, ask) { Some(d) => table_after(old.table, d, op), None => old.table })
            },
        }
    }

    pub open spec fn out<L, P, N, W, B, S, K, V>(w: World<L, P, N, W, B, S, K, V>, e: Event<L, P, N, W, B, S, K, V>) -> Out<L, P, S, V> {
        match e.act {
            Act::Ledger(step) => Out::Issued { grants: w.ledger.issued(step), done: w.ledger.after(step) != w.ledger },
            Act::Told(_) => Out::Nothing,
            Act::Ask { stamp, ask, op } => {
                let t = threads_of(w, stamp.partition.0);
                match drawer(t, stamp, ask) { Some(d) => Out::Value(table_reply(t.table, d, op)), None => Out::Refused }
            },
        }
    }

    // --- which events can happen

    /// What the sender may cause. For scripts, the ids in the message are only claims; the ledger's own
    /// check of them is used here. `ns`: the namespace that a pipeline id is in.
    pub open spec fn actor_ok<L, P, N, W, B, S, K, V>(w: World<L, P, N, W, B, S, K, V>, e: Event<L, P, N, W, B, S, K, V>,
        ns: spec_fn(P) -> N) -> bool {
        match (e.by, e.act) {
            (Actor::Script(el), Act::Ledger(step)) => match step {
                LedgerStep::OpenChild { parent, pipeline, .. } => {
                    &&& w.ledger.senders.source_ok(el, parent, MessageClass::Documents)
                    &&& !w.ledger.senders.homes.contains_key(pipeline)
                    &&& w.ledger.senders.namespaces.contains_key(ns(pipeline)) && w.ledger.senders.namespaces[ns(pipeline)] == el
                },
                LedgerStep::OpenPopup { opener, .. } => w.ledger.senders.source_ok(el, opener, MessageClass::Documents),
                LedgerStep::OpenWorker { pipeline, .. } => w.ledger.senders.source_ok(el, pipeline, MessageClass::Documents),
                LedgerStep::AddServiceWorkers { pipeline, .. } => w.ledger.senders.source_ok(el, pipeline, MessageClass::Documents),
                // For an iframe the script makes the id, in one of its namespaces. For a navigation the
                // constellation does, in a namespace of its own. Looser than the code: any target.
                LedgerStep::Open { pipeline, plan, .. } => w.ledger.senders.namespaces.contains_key(ns(pipeline)) ==> {
                    &&& w.ledger.senders.namespaces[ns(pipeline)] == el && !w.ledger.senders.homes.contains_key(pipeline)
                    &&& plan.parent_spec() is Some
                    &&& w.ledger.senders.source_ok(el, plan.parent_spec().unwrap(), MessageClass::Documents)
                },
                // Looser than the code: any document.
                LedgerStep::ClosePipeline { .. } => true,
                _ => false,
            },
            (Actor::Script(el), Act::Ask { stamp, .. }) => w.issued.contains(stamp)
                && (stamp.holder == Holder::<L, P>::Loop(el) || (stamp.holder is Document && stamp.holder->Document_0 == el)),
            (Actor::Worker(scope), Act::Ask { stamp, .. }) => w.issued.contains(stamp) && stamp.holder is Worker && stamp.scope == scope,
            // Only scripts open the initial document of an iframe, or use an id in their namespaces.
            (Actor::Constellation, Act::Ledger(step)) => match step {
                LedgerStep::OpenChild { .. } => false,
                LedgerStep::Open { pipeline, .. } => !w.ledger.senders.namespaces.contains_key(ns(pipeline)),
                _ => true,
            },
            (Actor::Constellation, Act::Told(message)) => message is Grant ==> w.issued.contains(message->issued),
            _ => false,
        }
    }

    /// Ids that the constellation makes were never used. Those of pipelines are in namespaces that no
    /// event loop has.
    pub open spec fn new_ids<L, P, N, W, B, S>(s: LedgerView<L, P, N, W, B, S>, step: LedgerStep<L, P, N, W, B, S>, ns: spec_fn(P) -> N) -> bool {
        match step {
            LedgerStep::AddLoop { event_loop, namespace, .. } => !s.used.contains(event_loop) && !s.senders.namespaces.contains_key(namespace),
            LedgerStep::AddNamespace { namespace, .. } => !s.senders.namespaces.contains_key(namespace),
            LedgerStep::AddWorkers { workers } => !s.used.contains(workers),
            LedgerStep::AddServiceWorkers { workers, .. } => !s.used.contains(workers),
            LedgerStep::OpenWorker { scope, .. } => !s.used.contains(scope),
            LedgerStep::Open { pipeline, scope, .. } => !s.used.contains(scope)
                && (!s.senders.namespaces.contains_key(ns(pipeline)) ==> s.is_new_pipeline(pipeline)),
            LedgerStep::OpenPopup { pipeline, scope, .. } => !s.used.contains(scope) && s.is_new_pipeline(pipeline)
                && !s.senders.namespaces.contains_key(ns(pipeline)),
            _ => true,
        }
    }

    /// A possible history from the start of the browser, with the split setting on.
    pub open spec fn run_ok<L, P, N, W, B, S, K, V>(r: Run<L, P, N, W, B, S, K, V>, ns: spec_fn(P) -> N) -> bool {
        let nothing = Threads::<L, W, S, K, V> { net: Map::empty(), web: Map::empty(), table: Map::empty() };
        &&& r.states.len() == r.events.len() + 1
        &&& r.states[0] == (World { ledger: empty_ledger::<L, P, N, W, B, S>(true), issued: Seq::empty(), private: nothing, public: nothing })
        &&& forall|i: int| 0 <= i < r.events.len() ==> {
            &&& next(r.states[i], #[trigger] r.events[i], r.states[i + 1])
            &&& actor_ok(r.states[i], r.events[i], ns)
            &&& r.events[i].act is Ledger ==> step_is_wf(r.events[i].act->Ledger_0) && new_ids(r.states[i].ledger, r.events[i].act->Ledger_0, ns)
            // EXCLUDED: copying session storage to a popup, which copies that of all sites.
            &&& r.events[i].act is Ask && r.events[i].act->Ask_ask is Web ==> !(r.events[i].act->Ask_ask->Web_0 is Clone)
        }
    }

    // --- what is B's

    /// B is one partition: (private browsing, top-level site, site), neither opaque. Everything else is "A".
    pub open spec fn is_partition<S>(b: LoopGrant<S>) -> bool { b.1 is Some && b.2 is Some }

    pub open spec fn in_b<L, P, N, W, B, S>(s: LedgerView<L, P, N, W, B, S>, p: P, b: LoopGrant<S>) -> bool {
        s.pipelines.contains_key(p) && (s.pipelines[p].private, s.pipelines[p].top, s.pipelines[p].site) == b
    }

    /// The event loop is given a channel of B at some time in the run.
    pub open spec fn hosts_b<L, P, N, W, B, S, K, V>(r: Run<L, P, N, W, B, S, K, V>, el: L, b: LoopGrant<S>) -> bool {
        exists|i: int| 0 <= i < r.states.last().issued.len() && (#[trigger] r.states.last().issued[i]).partition == b
            && r.states.last().issued[i].holder is Document && r.states.last().issued[i].holder->Document_0 == el
    }

    /// The `i`-th event is one of B's: an event loop of B causes it, or it acts on a document, event loop
    /// or channel of B, or opens a document or worker in B, WHOEVER CAUSES IT. So if others navigate to
    /// B or close a document of B, that counts as B's and the theorems say nothing about it.
    pub open spec fn is_bs<L, P, N, W, B, S, K, V>(r: Run<L, P, N, W, B, S, K, V>, i: int, b: LoopGrant<S>) -> bool {
        let s = r.states[i].ledger;
        r.events[i].by is Script && hosts_b(r, r.events[i].by->Script_0, b) || match r.events[i].act {
            Act::Ledger(step) => match step {
                LedgerStep::AddLoop { event_loop, .. } => hosts_b(r, event_loop, b),
                LedgerStep::CloseSender { sender } => hosts_b(r, sender, b),
                LedgerStep::Open { plan, .. } => s.place(plan) == b,
                LedgerStep::OpenChild { parent, .. } => in_b(s, parent, b),
                LedgerStep::OpenPopup { opener, .. } => in_b(s, opener, b),
                LedgerStep::OpenWorker { pipeline, .. } => in_b(s, pipeline, b),
                // These are first-party, also for a frame of B's site in a page of A.
                LedgerStep::AddServiceWorkers { pipeline, .. } => s.pipelines.contains_key(pipeline)
                    && !s.pipelines[pipeline].private && (false, s.pipelines[pipeline].site, s.pipelines[pipeline].site) == b,
                LedgerStep::ClosePipeline { pipeline } => in_b(s, pipeline, b),
                _ => false,
            },
            Act::Told(ScopeMessage::Grant { issued, .. }) => issued.partition == b,
            Act::Told(ScopeMessage::Closed(scope)) => exists|k: int| 0 <= k < r.states[i].issued.len()
                && (#[trigger] r.states[i].issued[k]).scope == scope && r.states[i].issued[k].partition == b,
            Act::Ask { stamp, .. } => stamp.partition == b,
        }
    }

    /// The entry is in both maps and the same, or in neither.
    pub open spec fn same_at<X, Y>(m: Map<X, Y>, n: Map<X, Y>, x: X) -> bool {
        m.contains_key(x) == n.contains_key(x) && (m.contains_key(x) ==> m[x] == n[x])
    }

    /// B's documents, event loops, grants and stored entries are the same in both states.
    /// `r`: only says which event loops are B's.
    pub open spec fn same_for_b<L, P, N, W, B, S, K, V>(r: Run<L, P, N, W, B, S, K, V>, b: LoopGrant<S>,
        x: World<L, P, N, W, B, S, K, V>, y: World<L, P, N, W, B, S, K, V>) -> bool {
        let s = x.ledger;
        let t = y.ledger;
        let old = threads_of(x, b.0);
        let new = threads_of(y, b.0);
        // B's documents: none is added, lost or changed.
        &&& forall|p: P| (#[trigger] in_b(t, p, b)) == in_b(s, p, b)
        &&& forall|p: P| #[trigger] in_b(s, p, b) ==> t.pipelines[p] == s.pipelines[p] && same_at(s.senders.homes, t.senders.homes, p)
        // B's event loops, what they are bound to, and the namespaces of their ids.
        &&& forall|el: L| #[trigger] hosts_b(r, el, b) ==> same_at(s.loops, t.loops, el)
            && s.senders.loops.contains(el) == t.senders.loops.contains(el)
        &&& forall|n: N| #[trigger] s.senders.namespaces.contains_key(n) && hosts_b(r, s.senders.namespaces[n], b) ==>
            same_at(s.senders.namespaces, t.senders.namespaces, n)
        // The grants for B's scopes, at the threads.
        &&& forall|k: int| 0 <= k < x.issued.len() && (#[trigger] x.issued[k]).partition == b ==>
            same_at(old.net, new.net, x.issued[k].scope) && same_at(old.web, new.web, x.issued[k].scope)
        // B's stored entries.
        &&& forall|d: Drawer<S, L>, k: K| #[trigger] is_bs_entry(d, k, b) ==> same_at(old.table, new.table, (d, k))
    }

    pub open spec fn is_bs_entry<S, L, K>(d: Drawer<S, L>, k: K, b: LoopGrant<S>) -> bool { is_bs_drawer(d, b) }

    pub open spec fn is_bs_drawer<S, L>(d: Drawer<S, L>, b: LoopGrant<S>) -> bool {
        let top = canon_top(b.1.unwrap(), b.2.unwrap());
        d == Drawer::<S, L>::Net(PartitionKey::Site(b.1.unwrap(), b.2.unwrap())) || d == Drawer::<S, L>::Web(top, b.2)
            || d == Drawer::<S, L>::Keyed(top, b.2)
    }

    /// Whether the ledger does this, instead of refusing.
    pub open spec fn succeeds<L, P, N, W, B, S>(s: LedgerView<L, P, N, W, B, S>, step: LedgerStep<L, P, N, W, B, S>) -> bool {
        match step {
            LedgerStep::Open { event_loop, pipeline, scope, plan, .. } => s.open_ok(event_loop, pipeline, scope, plan),
            LedgerStep::OpenChild { parent, pipeline, .. } => s.child_ok(parent, pipeline),
            LedgerStep::OpenPopup { opener, pipeline, scope, .. } => s.popup_ok(opener, pipeline, scope),
            LedgerStep::OpenWorker { pipeline, scope } => s.worker_ok(pipeline, scope),
            LedgerStep::AddServiceWorkers { workers, pipeline } => s.service_workers_ok(workers, pipeline),
            _ => true,
        }
    }

    /// An operation by which B gets something: from one of its documents, or a new document in one of
    /// its event loops.
    pub open spec fn asks_for_b<L, P, N, W, B, S, K, V>(r: Run<L, P, N, W, B, S, K, V>, s: LedgerView<L, P, N, W, B, S>,
        step: LedgerStep<L, P, N, W, B, S>, ns: spec_fn(P) -> N, b: LoopGrant<S>) -> bool {
        match step {
            // If a script chooses the id, it is one of B's.
            LedgerStep::Open { event_loop, plan, pipeline, .. } => s.place(plan) == b && hosts_b(r, event_loop, b)
                && (s.senders.namespaces.contains_key(ns(pipeline)) ==> hosts_b(r, s.senders.namespaces[ns(pipeline)], b)),
            // Script chooses the id, in a namespace of its event loop.
            LedgerStep::OpenChild { parent, pipeline, .. } => in_b(s, parent, b) && s.senders.namespaces.contains_key(ns(pipeline))
                && s.senders.namespaces[ns(pipeline)] == s.pipelines[parent].event_loop,
            LedgerStep::OpenPopup { opener, .. } => in_b(s, opener, b),
            LedgerStep::OpenWorker { pipeline, .. } => in_b(s, pipeline, b),
            LedgerStep::AddServiceWorkers { pipeline, .. } => in_b(s, pipeline, b),
            _ => false,
        }
    }


    // --- a run seen as operations of the ledger

    pub open spec fn ledger_steps<L, P, N, W, B, S, K, V>(r: Run<L, P, N, W, B, S, K, V>, n: nat) -> Seq<LedgerStep<L, P, N, W, B, S>>
        decreases n,
    {
        if n == 0 { Seq::empty() } else {
            match r.events[n - 1].act {
                Act::Ledger(step) => ledger_steps(r, (n - 1) as nat).push(step),
                _ => ledger_steps(r, (n - 1) as nat),
            }
        }
    }

    proof fn lemma_run_is_ledger_run<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>, n: nat)
        requires run_ok(r, ns), n <= r.events.len(),
        ensures
            steps_are_wf(ledger_steps(r, n)),
            r.states[n as int].ledger == ledger_run(true, ledger_steps(r, n)),
            r.states[n as int].issued == ledger_issued(true, ledger_steps(r, n)),
            r.states[n as int].ledger.inv(), r.states[n as int].ledger.split,
        decreases n,
    {
        if n > 0 {
            let i = n - 1;
            lemma_run_is_ledger_run(ns, r, i as nat);
            assert(next(r.states[i], r.events[i], r.states[i + 1]));
            if let Act::Ledger(step) = r.events[i].act {
                let before = ledger_steps(r, i as nat);
                assert(step_is_wf(step));
                assert(before.push(step).drop_last() =~= before && before.push(step).last() == step);
                assert forall|k: int| 0 <= k < before.push(step).len() implies step_is_wf(#[trigger] before.push(step)[k]) by {
                    if k < before.len() { assert(before.push(step)[k] == before[k]); }
                }
            }
        }
        lemma_ledger_run(true, ledger_steps(r, n));
    }

    /// What was issued stays issued.
    proof fn lemma_issued_grows<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>, i: int, j: int)
        requires run_ok(r, ns), 0 <= i <= j <= r.events.len(),
        ensures
            r.states[i].issued.len() <= r.states[j].issued.len(),
            forall|k: int| 0 <= k < r.states[i].issued.len() ==> #[trigger] r.states[i].issued[k] == r.states[j].issued[k],
        decreases j - i,
    {
        if i < j {
            lemma_issued_grows(ns, r, i, j - 1);
            assert(next(r.states[j - 1], r.events[j - 1], r.states[j - 1 + 1]));
        }
    }

    /// Two grants that were issued at any time do not disagree.
    proof fn lemma_issued_agree<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>, i: int, j: int, k: int, l: int)
        requires
            run_ok(r, ns), 0 <= i <= r.events.len(), 0 <= j <= r.events.len(),
            0 <= k < r.states[i].issued.len(), 0 <= l < r.states[j].issued.len(),
        ensures issued_consistent(true, r.states[i].issued[k], r.states[j].issued[l]),
    {
        let n = r.events.len();
        lemma_issued_grows(ns, r, i, n as int);
        lemma_issued_grows(ns, r, j, n as int);
        lemma_run_is_ledger_run(ns, r, n);
        lemma_ledger_run(true, ledger_steps(r, n));
        let all = ledger_issued(true, ledger_steps(r, n));
        assert(all[k] == r.states[i].issued[k] && all[l] == r.states[j].issued[l]);
    }

    /// The event loop of a document of B is one of B's.
    proof fn lemma_bs_document_is_in_bs_loop<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>,
        b: LoopGrant<S>, i: int, p: P)
        requires run_ok(r, ns), 0 <= i <= r.events.len(), in_b(r.states[i].ledger, p, b),
        ensures hosts_b(r, r.states[i].ledger.pipelines[p].event_loop, b),
    {
        lemma_run_is_ledger_run(ns, r, i as nat);
        lemma_open_pipeline_was_issued(true, ledger_steps(r, i as nat), p);
        let issued = r.states[i].issued;
        let record = r.states[i].ledger.pipelines[p];
        let k = choose|k: int| 0 <= k < issued.len() && #[trigger] is_grant_of(issued[k], record);
        lemma_issued_grows(ns, r, i, r.events.len() as int);
        assert(r.states.last().issued[k] == issued[k]);
    }

    // --- what the threads hold

    pub open spec fn issued_for<L, P, S>(issued: Seq<Issued<L, P, S>>, scope: L, partition: LoopGrant<S>) -> bool {
        exists|k: int| 0 <= k < issued.len() && (#[trigger] issued[k]).scope == scope && issued[k].partition == partition
    }

    pub open spec fn key_issued_for<L, P, S>(issued: Seq<Issued<L, P, S>>, scope: L, private: bool, key: PartitionKey<S, L>) -> bool {
        exists|k: int| 0 <= k < issued.len() && (#[trigger] issued[k]).scope == scope && issued[k].partition.0 == private
            && key == key_from_grant(scope, issued[k].partition.1, issued[k].partition.2)
    }

    /// The threads only have grants that were issued for this kind of browsing.
    pub open spec fn threads_hold_issued<L, P, N, W, B, S, K, V>(w: World<L, P, N, W, B, S, K, V>, private: bool) -> bool {
        let t = threads_of(w, private);
        &&& forall|scope: L| #[trigger] t.net.contains_key(scope) ==> key_issued_for(w.issued, scope, private, t.net[scope].key)
        &&& forall|scope: L| #[trigger] t.web.contains_key(scope) ==>
            issued_for(w.issued, scope, (private, t.web[scope].top, t.web[scope].site))
    }

    proof fn lemma_issued_for_stays<L, P, S>(old: Seq<Issued<L, P, S>>, new: Seq<Issued<L, P, S>>, scope: L, partition: LoopGrant<S>)
        requires issued_for(old, scope, partition),
        ensures issued_for(old + new, scope, partition),
    {
        let k = choose|k: int| 0 <= k < old.len() && (#[trigger] old[k]).scope == scope && old[k].partition == partition;
        assert((old + new)[k] == old[k]);
    }

    proof fn lemma_threads_hold_issued<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>, n: nat, private: bool)
        requires run_ok(r, ns), n <= r.events.len(),
        ensures threads_hold_issued(r.states[n as int], private),
        decreases n,
    {
        if n > 0 {
            let i = n - 1;
            lemma_threads_hold_issued(ns, r, i as nat, private);
            let (x, y, e) = (r.states[i], r.states[i + 1], r.events[i]);
            assert(next(x, e, y) && actor_ok(x, e, ns));
            let (old, new) = (threads_of(x, private), threads_of(y, private));
            match e.act {
                Act::Ledger(step) => {
                    assert(new == old);
                    assert forall|scope: L| #[trigger] new.net.contains_key(scope) implies
                            key_issued_for(y.issued, scope, private, new.net[scope].key) by {
                        let k = choose|k: int| 0 <= k < x.issued.len() && (#[trigger] x.issued[k]).scope == scope
                            && x.issued[k].partition.0 == private
                            && old.net[scope].key == key_from_grant(scope, x.issued[k].partition.1, x.issued[k].partition.2);
                        assert(y.issued[k] == x.issued[k]);
                    }
                    assert forall|scope: L| #[trigger] new.web.contains_key(scope) implies
                        issued_for(y.issued, scope, (private, new.web[scope].top, new.web[scope].site)) by {
                        lemma_issued_for_stays(x.issued, x.ledger.issued(step), scope, (private, old.web[scope].top, old.web[scope].site));
                    }
                },
                Act::Told(ScopeMessage::Grant { issued, .. }) => {
                    if issued.partition.0 == private {
                        let k = choose|k: int| 0 <= k < x.issued.len() && x.issued[k] == issued;
                        assert(x.issued[k].scope == issued.scope);
                        assert(issued_for(y.issued, issued.scope, (private, issued.partition.1, issued.partition.2)));
                        assert forall|scope: L| #[trigger] new.net.contains_key(scope) implies
                            key_issued_for(y.issued, scope, private, new.net[scope].key) by {
                            if old.net.contains_key(scope) {
                                assert(new.net[scope] == old.net[scope]);
                            } else {
                                assert(scope == issued.scope);
                            }
                        }
                        assert forall|scope: L| #[trigger] new.web.contains_key(scope) implies
                            issued_for(y.issued, scope, (private, new.web[scope].top, new.web[scope].site)) by {
                            if scope != issued.scope { assert(old.web.contains_key(scope)); }
                        }
                    } else {
                        assert(new == old);
                    }
                },
                Act::Told(ScopeMessage::Closed(_)) => {
                    assert forall|scope: L| #[trigger] new.net.contains_key(scope) implies
                            key_issued_for(y.issued, scope, private, new.net[scope].key) by {
                        assert(old.net.contains_key(scope));
                    }
                    assert forall|scope: L| #[trigger] new.web.contains_key(scope) implies
                        issued_for(y.issued, scope, (private, new.web[scope].top, new.web[scope].site)) by {
                        assert(old.web.contains_key(scope));
                    }
                },
                Act::Ask { stamp, .. } => {
                    assert(new.net == old.net && new.web == old.web);
                    assert forall|scope: L| #[trigger] new.net.contains_key(scope) implies
                            key_issued_for(y.issued, scope, private, new.net[scope].key) by {
                        assert(old.net.contains_key(scope));
                    }
                },
            }
        }
    }

    /// A request acts on B's entries only if its channel is of B's partition.
    proof fn lemma_drawer_is_own<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>,
        b: LoopGrant<S>, i: int, stamp: Issued<L, P, S>, ask: Ask<W, S>)
        requires
            is_partition(b), run_ok(r, ns), 0 <= i <= r.events.len(), r.states[i].issued.contains(stamp),
            stamp.partition.0 == b.0, drawer(threads_of(r.states[i], b.0), stamp, ask) is Some,
        ensures is_bs_drawer(drawer(threads_of(r.states[i], b.0), stamp, ask).unwrap(), b) <==> stamp.partition == b,
    {
        let w = r.states[i];
        let t = threads_of(w, b.0);
        lemma_threads_hold_issued(ns, r, i as nat, b.0);
        let k = choose|k: int| 0 <= k < w.issued.len() && w.issued[k] == stamp;
        match ask {
            Ask::Net(_) => {
                assert(t.net.contains_key(stamp.scope));
                let l = choose|l: int| 0 <= l < w.issued.len() && (#[trigger] w.issued[l]).scope == stamp.scope
                    && w.issued[l].partition.0 == b.0
                    && t.net[stamp.scope].key == key_from_grant(stamp.scope, w.issued[l].partition.1, w.issued[l].partition.2);
                lemma_issued_agree(ns, r, i, i, k, l);
            },
            Ask::Web(_) => {
                assert(t.web.contains_key(stamp.scope));
                let g = t.web[stamp.scope];
                let l = choose|l: int| 0 <= l < w.issued.len() && (#[trigger] w.issued[l]).scope == stamp.scope
                    && w.issued[l].partition == (b.0, g.top, g.site);
                lemma_issued_agree(ns, r, i, i, k, l);
            },
            Ask::Keyed(_) => {},
        }
    }

    // --- one event

    /// The records of B, after an operation that is not one of B's.
    proof fn lemma_ledger_step_of_others<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>,
        b: LoopGrant<S>, i: int)
        requires is_partition(b), run_ok(r, ns), 0 <= i < r.events.len(), !is_bs(r, i, b), r.events[i].act is Ledger,
        ensures same_for_b(r, b, r.states[i], r.states[i + 1]),
    {
        let (x, y, e) = (r.states[i], r.states[i + 1], r.events[i]);
        let step = e.act->Ledger_0;
        let (s, t) = (x.ledger, y.ledger);
        assert(next(x, e, y) && actor_ok(x, e, ns) && step_is_wf(step) && new_ids(s, step, ns));
        lemma_run_is_ledger_run(ns, r, i as nat);
        lemma_run_is_ledger_run(ns, r, (i + 1) as nat);
        assert(forall|p: P| #[trigger] s.pipelines.contains_key(p) ==> s.record_inv(p));
        assert forall|p: P| #[trigger] in_b(s, p, b) implies hosts_b(r, s.pipelines[p].event_loop, b) by {
            lemma_bs_document_is_in_bs_loop(ns, r, b, i, p);
        }
        // An event loop of B gets no other document.
        if step is Open && s.issued(step).len() > 0 {
            let el = step->Open_event_loop;
            if hosts_b(r, el, b) {
                let all = r.states.last().issued;
                let l = choose|l: int| 0 <= l < all.len() && (#[trigger] all[l]).partition == b && all[l].holder is Document
                    && all[l].holder->Document_0 == el;
                let k = x.issued.len() as int;
                assert(y.issued[k] == s.issued(step)[0]);
                lemma_issued_agree(ns, r, i + 1, r.events.len() as int, k, l);
                assert(false);
            }
        }
        if step is OpenPopup && s.issued(step).len() > 0 {
            assert(s.record_inv(step->OpenPopup_opener));
        }
    }

    /// An event that is not one of B's changes nothing for B.
    proof fn lemma_event_of_others<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>,
        b: LoopGrant<S>, i: int)
        requires is_partition(b), run_ok(r, ns), 0 <= i < r.events.len(), !is_bs(r, i, b),
        ensures same_for_b(r, b, r.states[i], r.states[i + 1]),
    {
        let (x, y, e) = (r.states[i], r.states[i + 1], r.events[i]);
        assert(next(x, e, y) && actor_ok(x, e, ns));
        let (old, new) = (threads_of(x, b.0), threads_of(y, b.0));
        match e.act {
            Act::Ledger(_) => { lemma_ledger_step_of_others(ns, r, b, i); },
            Act::Told(ScopeMessage::Grant { issued, .. }) => {
                let k = choose|k: int| 0 <= k < x.issued.len() && x.issued[k] == issued;
                assert forall|l: int| 0 <= l < x.issued.len() && (#[trigger] x.issued[l]).partition == b implies
                    same_at(old.net, new.net, x.issued[l].scope) && same_at(old.web, new.web, x.issued[l].scope) by {
                    lemma_issued_agree(ns, r, i, i, k, l);
                    assert(x.issued[l].scope != issued.scope);
                    if issued.partition.0 == b.0 {
                        assert(old.web.contains_key(x.issued[l].scope) == new.web.contains_key(x.issued[l].scope));
                    }
                }
            },
            Act::Told(ScopeMessage::Closed(_)) => {},
            Act::Ask { stamp, ask, op } => {
                if stamp.partition.0 == b.0 && drawer(old, stamp, ask) is Some { lemma_drawer_is_own(ns, r, b, i, stamp, ask); }
            },
        }
    }

    proof fn lemma_same_for_b_chains<L, P, N, W, B, S, K, V>(r: Run<L, P, N, W, B, S, K, V>, b: LoopGrant<S>,
        x: World<L, P, N, W, B, S, K, V>, y: World<L, P, N, W, B, S, K, V>, z: World<L, P, N, W, B, S, K, V>)
        requires
            same_for_b(r, b, x, y), same_for_b(r, b, y, z), x.issued.len() <= y.issued.len(),
            forall|k: int| 0 <= k < x.issued.len() ==> #[trigger] x.issued[k] == y.issued[k],
        ensures same_for_b(r, b, x, z),
    {
        assert forall|p: P| #[trigger] in_b(x.ledger, p, b) implies z.ledger.pipelines[p] == x.ledger.pipelines[p]
            && same_at(x.ledger.senders.homes, z.ledger.senders.homes, p) by {
            assert(in_b(y.ledger, p, b) == in_b(x.ledger, p, b));
        }
        assert forall|p: P| #[trigger] in_b(z.ledger, p, b) == in_b(x.ledger, p, b) by { assert(in_b(y.ledger, p, b) == in_b(x.ledger, p, b)); }
        assert forall|n: N| #[trigger] x.ledger.senders.namespaces.contains_key(n) && hosts_b(r, x.ledger.senders.namespaces[n], b) implies
            same_at(x.ledger.senders.namespaces, z.ledger.senders.namespaces, n) by { assert(y.ledger.senders.namespaces.contains_key(n)); }
        assert forall|k: int| 0 <= k < x.issued.len() && (#[trigger] x.issued[k]).partition == b implies
            same_at(threads_of(x, b.0).net, threads_of(z, b.0).net, x.issued[k].scope)
                && same_at(threads_of(x, b.0).web, threads_of(z, b.0).web, x.issued[k].scope) by { assert(y.issued[k] == x.issued[k]); }
    }

    // --- the theorems

    /// Between two events of B (`i` to `j`), whatever others do, in any number of events, changes
    /// nothing for B.
    pub proof fn theorem_others_change_nothing<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>,
        b: LoopGrant<S>, i: int, j: int)
        requires
            is_partition(b), run_ok(r, ns), 0 <= i <= j <= r.events.len(),
            forall|k: int| i <= k < j ==> !#[trigger] is_bs(r, k, b),
        ensures same_for_b(r, b, r.states[i], r.states[j]),
        decreases j - i,
    {
        if i < j {
            theorem_others_change_nothing(ns, r, b, i, j - 1);
            assert(!is_bs(r, j - 1, b));
            lemma_event_of_others(ns, r, b, j - 1);
            lemma_issued_grows(ns, r, i, j - 1);
            lemma_same_for_b_chains(r, b, r.states[i], r.states[j - 1], r.states[j]);
        }
    }

    /// So every request of B gets the same answer after them as before.
    pub proof fn theorem_b_gets_the_same_answers<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>,
        b: LoopGrant<S>, i: int, j: int, e: Event<L, P, N, W, B, S, K, V>)
        requires
            is_partition(b), run_ok(r, ns), 0 <= i <= j <= r.events.len(),
            forall|k: int| i <= k < j ==> !#[trigger] is_bs(r, k, b),
            e.act is Ask, e.act->Ask_stamp.partition == b, r.states[i].issued.contains(e.act->Ask_stamp),
        ensures out(r.states[j], e) == out(r.states[i], e),
    {
        theorem_others_change_nothing(ns, r, b, i, j);
        let (stamp, ask) = (e.act->Ask_stamp, e.act->Ask_ask);
        let issued = r.states[i].issued;
        let k = choose|k: int| 0 <= k < issued.len() && issued[k] == stamp;
        assert(issued[k].partition == b);
        let (old, new) = (threads_of(r.states[i], b.0), threads_of(r.states[j], b.0));
        assert(same_at(old.net, new.net, stamp.scope) && same_at(old.web, new.web, stamp.scope));
        assert(drawer(new, stamp, ask) == drawer(old, stamp, ask));
        if let Some(d) = drawer(old, stamp, ask) {
            lemma_drawer_is_own(ns, r, b, i, stamp, ask);
            let k = match e.act->Ask_op { TableOp::Read(k) => k, TableOp::Write(k, _) => k, TableOp::Remove(k) => k };
            assert(is_bs_entry(d, k, b));
        }
    }

    /// An id that only B's script can use stays free.
    proof fn lemma_bs_ids_stay_free<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>,
        b: LoopGrant<S>, i: int, j: int, p: P)
        requires
            is_partition(b), run_ok(r, ns), 0 <= i <= j <= r.events.len(),
            forall|k: int| i <= k < j ==> !#[trigger] is_bs(r, k, b),
            r.states[i].ledger.is_new_pipeline(p), r.states[i].ledger.senders.namespaces.contains_key(ns(p)),
            hosts_b(r, r.states[i].ledger.senders.namespaces[ns(p)], b),
        ensures r.states[j].ledger.is_new_pipeline(p),
        decreases j - i,
    {
        if i < j {
            lemma_bs_ids_stay_free(ns, r, b, i, j - 1, p);
            theorem_others_change_nothing(ns, r, b, i, j - 1);
            let (x, y, e) = (r.states[j - 1], r.states[j - 1 + 1], r.events[j - 1]);
            assert(next(x, e, y) && actor_ok(x, e, ns) && !is_bs(r, j - 1, b));
            assert(same_at(r.states[i].ledger.senders.namespaces, x.ledger.senders.namespaces, ns(p)));
            if let Act::Ledger(step) = e.act {
                assert(new_ids(x.ledger, step, ns));
                lemma_run_is_ledger_run(ns, r, (j - 1) as nat);
            }
        }
    }

    /// The ids that the constellation makes for an operation at `s` are still new at `t`.
    pub open spec fn made_ids_are_new<L, P, N, W, B, S>(s: LedgerView<L, P, N, W, B, S>, t: LedgerView<L, P, N, W, B, S>,
        step: LedgerStep<L, P, N, W, B, S>, ns: spec_fn(P) -> N) -> bool {
        match step {
            LedgerStep::Open { pipeline, scope, .. } => !t.used.contains(scope)
                && (!s.senders.namespaces.contains_key(ns(pipeline)) ==> t.is_new_pipeline(pipeline)),
            LedgerStep::OpenPopup { pipeline, scope, .. } => !t.used.contains(scope) && t.is_new_pipeline(pipeline),
            LedgerStep::OpenWorker { scope, .. } => !t.used.contains(scope),
            LedgerStep::AddServiceWorkers { workers, .. } => !t.used.contains(workers),
            _ => true,
        }
    }

    /// And they cannot make an operation of B refuse, or issue something else. Ids that the
    /// constellation makes are assumed to be new, but those that B's script makes are proved to be
    /// still free. Exception, for `Open`: if the page around the new document is not B's, closing it
    /// makes the new document opaque, so the operation is no longer one for B (`place`).
    pub proof fn theorem_others_cannot_make_b_refuse<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>,
        b: LoopGrant<S>, i: int, j: int, step: LedgerStep<L, P, N, W, B, S>)
        requires
            is_partition(b), run_ok(r, ns), 0 <= i <= j <= r.events.len(),
            forall|k: int| i <= k < j ==> !#[trigger] is_bs(r, k, b),
            asks_for_b(r, r.states[i].ledger, step, ns, b), succeeds(r.states[i].ledger, step),
            made_ids_are_new(r.states[i].ledger, r.states[j].ledger, step, ns),
        ensures
            step is Open && (step->Open_plan.parent_spec() is None || in_b(r.states[i].ledger, step->Open_plan.parent_spec().unwrap(), b))
                ==> r.states[j].ledger.place(step->Open_plan) == b,
            (step is Open ==> r.states[j].ledger.place(step->Open_plan) == b) ==> {
                &&& succeeds(r.states[j].ledger, step)
                &&& r.states[j].ledger.issued(step) == r.states[i].ledger.issued(step)
            },
    {
        theorem_others_change_nothing(ns, r, b, i, j);
        let (s, t) = (r.states[i].ledger, r.states[j].ledger);
        lemma_run_is_ledger_run(ns, r, i as nat);
        lemma_run_is_ledger_run(ns, r, j as nat);
        match step {
            LedgerStep::Open { event_loop, plan, pipeline, .. } => {
                if s.senders.namespaces.contains_key(ns(pipeline)) {
                    lemma_bs_ids_stay_free(ns, r, b, i, j, pipeline);
                }
                assert(same_at(s.loops, t.loops, event_loop));
                if let Some(parent) = plan.parent_spec() { if in_b(s, parent, b) { assert(in_b(t, parent, b)); } }
            },
            LedgerStep::OpenChild { parent, pipeline, .. } => {
                assert(in_b(t, parent, b));
                lemma_bs_document_is_in_bs_loop(ns, r, b, i, parent);
                assert(same_at(s.loops, t.loops, s.pipelines[parent].event_loop));
                lemma_bs_ids_stay_free(ns, r, b, i, j, pipeline);
            },
            LedgerStep::OpenPopup { opener, .. } => {
                assert(in_b(t, opener, b));
                lemma_bs_document_is_in_bs_loop(ns, r, b, i, opener);
                assert(same_at(s.loops, t.loops, s.pipelines[opener].event_loop));
            },
            LedgerStep::OpenWorker { pipeline, .. } => { assert(in_b(t, pipeline, b)); },
            LedgerStep::AddServiceWorkers { pipeline, .. } => { assert(in_b(t, pipeline, b)); },
            _ => {},
        }
    }

    /// The own channels of an event loop are never of B.
    proof fn lemma_own_channels_have_no_site<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>, n: nat, k: int)
        requires run_ok(r, ns), n <= r.events.len(), 0 <= k < r.states[n as int].issued.len(), r.states[n as int].issued[k].holder is Loop,
        ensures r.states[n as int].issued[k].partition.1 is None,
        decreases n,
    {
        if n > 0 {
            assert(next(r.states[n - 1], r.events[n - 1], r.states[n - 1 + 1]));
            if k < r.states[n - 1].issued.len() { lemma_own_channels_have_no_site(ns, r, (n - 1) as nat, k); }
        }
    }

    /// Nearly a restatement of `actor_ok`: which events of an event loop without channels of B count as
    /// B's.
    proof fn lemma_others_stay_out<L, P, N, W, B, S, K, V>(ns: spec_fn(P) -> N, r: Run<L, P, N, W, B, S, K, V>,
        b: LoopGrant<S>, i: int, el: L)
        requires
            is_partition(b), run_ok(r, ns), 0 <= i < r.events.len(), r.events[i].by == Actor::<L>::Script(el), !hosts_b(r, el, b),
            is_bs(r, i, b),
        ensures
            r.events[i].act is Ledger,
            r.events[i].act->Ledger_0 is Open || r.events[i].act->Ledger_0 is ClosePipeline || r.events[i].act->Ledger_0 is AddServiceWorkers,
    {
        let (x, e) = (r.states[i], r.events[i]);
        assert(next(x, e, r.states[i + 1]) && actor_ok(x, e, ns));
        lemma_run_is_ledger_run(ns, r, i as nat);
        match e.act {
            Act::Ledger(step) => {
                let from = match step {
                    LedgerStep::OpenChild { parent, .. } => Some(parent),
                    LedgerStep::OpenPopup { opener, .. } => Some(opener),
                    LedgerStep::OpenWorker { pipeline, .. } => Some(pipeline),
                    _ => None,
                };
                if let Some(p) = from {
                    assert(x.ledger.record_inv(p));
                    lemma_bs_document_is_in_bs_loop(ns, r, b, i, p);
                }
            },
            Act::Told(_) => {},
            Act::Ask { stamp, .. } => {
                let k = choose|k: int| 0 <= k < x.issued.len() && x.issued[k] == stamp;
                lemma_issued_grows(ns, r, i, r.events.len() as int);
                if stamp.holder is Loop { lemma_own_channels_have_no_site(ns, r, i as nat, k); }
                assert(r.states.last().issued[k] == stamp);
                assert(stamp.holder is Document);
            },
        }
    }

    // --- the theorems are not empty

    type WitnessRun = Run<int, int, int, u8, (), u8, int, int>;
    type WitnessWorld = World<int, int, int, u8, (), u8, int, int>;
    type WitnessEvent = Event<int, int, int, u8, (), u8, int, int>;

    spec fn does(w: WitnessWorld, step: LedgerStep<int, int, int, u8, (), u8>) -> WitnessWorld {
        World { ledger: w.ledger.after(step), issued: w.issued + w.ledger.issued(step), ..w }
    }

    /// The threads get the first grant for a scope, in webview 7.
    spec fn told(w: WitnessWorld, issued: Issued<int, int, u8>, webviews: HashSet<u8>) -> WitnessWorld {
        let (top, site) = (issued.partition.1, issued.partition.2);
        World { public: Threads {
            net: net_granted(w.public.net, issued.scope, top, site, site, false),
            web: w.public.web.insert(issued.scope, StorageGrant { top, site, webviews }),
            ..w.public
        }, ..w }
    }

    spec fn wrote(w: WitnessWorld, site: u8, name: int, value: int) -> WitnessWorld {
        let top = canon_top(2u8, site);
        World { public: Threads { table: w.public.table.insert((Drawer::Web(top, Some(site)), name), value), ..w.public }, ..w }
    }

    spec fn load(parent: Option<int>, site: u8) -> DocumentPlan<int, u8> {
        DocumentPlan { parent, private: false, document: document_site_spec(false, DocumentContent::Requested, Some(site)) }
    }

    spec fn issued_to(el: int, pipeline: int, scope: int, site: u8) -> Issued<int, int, u8> {
        Issued { holder: Holder::Document(el, pipeline), scope, partition: (false, Some(2u8), Some(site)) }
    }

    spec fn ask(by: int, stamp: Issued<int, int, u8>, claimed: u8, op: TableOp<int, int>) -> WitnessEvent {
        let request = StorageRequest::Data { webview: 7u8, claimed_site: Some(claimed) };
        Event { by: Actor::Script(by), act: Act::Ask { stamp, ask: Ask::Web(request), op } }
    }

    spec fn tell(issued: Issued<int, int, u8>) -> WitnessEvent {
        let message = ScopeMessage::Grant { issued, webview: 7u8, document: issued.partition.2, reads_files: false };
        Event { by: Actor::Constellation, act: Act::Told(message) }
    }

    /// Namespace 0 is that of the constellation, 1 and 2 those of the event loops 1 and 2.
    spec fn witness_namespace(pipeline: int) -> int { if pipeline < 101 { 0 } else if pipeline < 200 { 1 } else { 2 } }

    /// A page of site 2 (B) in event loop 1 writes 9 to its localStorage, and its script loads an iframe
    /// of site 1 (A), in event loop 2. A asks for B's entry, writes an entry of its own of the same name
    /// and opens an iframe. Then B reads its entry.
    spec fn witness_events() -> Seq<WitnessEvent> {
        let (page, frame) = (issued_to(1, 100, 10, 2), issued_to(2, 101, 11, 1));
        let by = Actor::Constellation::<int>;
        seq![
            Event { by, act: Act::Ledger(LedgerStep::AddLoop { event_loop: 1, namespace: 1, private: false }) },
            Event { by, act: Act::Ledger(LedgerStep::Open { event_loop: 1, pipeline: 100, context: (7u8, ()), scope: 10, plan: load(None, 2) }) },
            tell(page),
            ask(1, page, 2, TableOp::Write(5, 9)),
            Event { by, act: Act::Ledger(LedgerStep::AddLoop { event_loop: 2, namespace: 2, private: false }) },
            Event { by: Actor::Script(1), act: Act::Ledger(LedgerStep::Open {
                event_loop: 2, pipeline: 101, context: (7u8, ()), scope: 11, plan: load(Some(100), 1) }) },
            tell(frame),
            ask(2, frame, 2, TableOp::Write(5, 0)),
            ask(2, frame, 1, TableOp::Write(5, 1)),
            Event { by: Actor::Script(2), act: Act::Ledger(LedgerStep::OpenChild { parent: 101, pipeline: 201, context: (7u8, ()) }) },
            ask(1, page, 2, TableOp::Read(5)),
        ]
    }

    spec fn witness_states(webviews: HashSet<u8>) -> Seq<WitnessWorld> {
        let e = witness_events();
        let nothing = Threads { net: Map::empty(), web: Map::empty(), table: Map::empty() };
        let w0 = World { ledger: empty_ledger(true), issued: Seq::empty(), private: nothing, public: nothing };
        let w1 = does(w0, e[0].act->Ledger_0);
        let w2 = does(w1, e[1].act->Ledger_0);
        let w3 = told(w2, issued_to(1, 100, 10, 2), webviews);
        let w4 = wrote(w3, 2, 5, 9);
        let w5 = does(w4, e[4].act->Ledger_0);
        let w6 = does(w5, e[5].act->Ledger_0);
        let w7 = told(w6, issued_to(2, 101, 11, 1), webviews);
        let w9 = wrote(w7, 1, 5, 1);
        let w10 = does(w9, e[9].act->Ledger_0);
        seq![w0, w1, w2, w3, w4, w5, w6, w7, w7, w9, w10, w10]
    }

    /// The run is possible, the events 6 to 9 are of others, B has an operation that succeeds, and B
    /// reads what it wrote.
    proof fn lemma_witness(webviews: HashSet<u8>)
        requires webviews@ == Set::<u8>::empty().insert(7u8),
        ensures ({
            let r = Run { events: witness_events(), states: witness_states(webviews) };
            let b = (false, Some(2u8), Some(2u8));
            let ns = |p: int| witness_namespace(p);
            let step = LedgerStep::OpenChild { parent: 100, pipeline: 102, context: (7u8, ()) };
            &&& is_partition(b) && run_ok(r, ns) && r.events.len() == 11
            &&& forall|k: int| 6 <= k < 10 ==> !#[trigger] is_bs(r, k, b)
            &&& is_bs(r, 10, b) && out(r.states[10], r.events[10]) == Out::<int, int, u8, int>::Value(Some(9))
            &&& out(r.states[7], r.events[7]) == Out::<int, int, u8, int>::Refused
            &&& asks_for_b(r, r.states[6].ledger, step, ns, b) && succeeds(r.states[6].ledger, step)
            &&& made_ids_are_new(r.states[6].ledger, r.states[10].ledger, step, ns)
        }),
    {
        let r = Run { events: witness_events(), states: witness_states(webviews) };
        let (e, w) = (r.events, r.states);
        let b = (false, Some(2u8), Some(2u8));
        let ns = |p: int| witness_namespace(p);
        let (page, frame) = (issued_to(1, 100, 10, 2), issued_to(2, 101, 11, 1));
        lemma_navigation_starts(false, DocumentContent::Requested, Some(2u8));
        lemma_navigation_starts(false, DocumentContent::Requested, Some(1u8));
        // What each operation issues.
        assert(w[1].issued =~= seq![w[0].ledger.own_channels(1, false)]);
        assert(w[1].ledger.admits_place(1, (false, Some(2u8), Some(2u8))));
        assert(w[2].issued =~= w[1].issued.push(page));
        assert(w[5].issued =~= w[2].issued.push(w[0].ledger.own_channels(2, false)));
        assert(w[5].ledger.admits_place(2, (false, Some(2u8), Some(1u8))));
        assert(w[6].issued =~= w[5].issued.push(frame));
        assert(w[9].ledger.child_ok(101, 201));
        assert(w[10].issued =~= w[6].issued);
        assert(w[2].issued[1] == page && w[6].issued[1] == page && w[6].issued[3] == frame);
        assert(w[11].issued =~= seq![w[0].ledger.own_channels(1, false), page, w[0].ledger.own_channels(2, false), frame]);
        assert(hosts_b(r, 1, b)) by { assert(r.states.last().issued[1].partition == b); }
        assert(!hosts_b(r, 2, b));
        // What the threads answer.
        assert(w[3].public.web[10].webviews@.contains(7u8));
        assert(w[7].public.web[11].webviews@.contains(7u8));
        assert(storage_granted(w[2].public.web, w[3].public.web, 10, 7u8, Some(2u8), Some(2u8)));
        assert(storage_granted(w[6].public.web, w[7].public.web, 11, 7u8, Some(2u8), Some(1u8)));
        assert forall|i: int| 0 <= i < e.len() implies next(w[i], #[trigger] e[i], w[i + 1]) && actor_ok(w[i], e[i], ns) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {} else if i == 5 {}
            else if i == 6 {} else if i == 7 {} else if i == 8 {} else if i == 9 {} else { assert(i == 10); }
        }
        assert(run_ok(r, ns));
    }

    /// The set above exists.
    fn witness_exists() {
        let mut webviews: HashSet<u8> = HashSet::new();
        webviews.insert(7u8);
        proof { lemma_witness(webviews); }
    }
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
    type Ledger = GrantLedger<u8, u32, u16, char, (), &'static str>;

    fn load(parent: Option<u32>, url: &'static str) -> DocumentPlan<u32, &'static str> {
        DocumentPlan::load(parent, false, false, None, site(url))
    }

    /// Loops 1 and 2. In webview 'w', 1 has pipeline 10 of b.com, 2 has 20 of a.com in an iframe.
    fn ledger(split: bool) -> Ledger {
        let mut ledger = Ledger::new(split);
        assert!(ledger.add_loop(LOOP, 100, false).is_some());
        assert!(ledger.add_loop(OTHER, 200, false).is_some());
        let page = ledger.open(LOOP, 10, ('w', ()), 50, load(None, "b.com"));
        assert_eq!(
            parts(page.unwrap().scope_for(LOOP).unwrap()),
            (50, "b.com", "b.com")
        );
        let frame = ledger.open(OTHER, 20, ('w', ()), 51, load(Some(10), "a.com"));
        assert_eq!(
            parts(frame.unwrap().scope_for(OTHER).unwrap()),
            (51, "b.com", "a.com")
        );
        ledger
    }

    fn parts(grant: &ScopeGrant<u8, &'static str>) -> (u8, &'static str, &'static str) {
        let (scope, top, site) = grant.clone().into_parts();
        (scope, top.unwrap_or(""), site.unwrap_or(""))
    }

    #[test]
    fn ids_are_used_once() {
        let mut ledger = ledger(false);
        assert!(ledger.add_loop(LOOP, 101, false).is_none());
        assert!(ledger.add_loop(50, 101, false).is_none());
        assert!(ledger.add_loop(3, 100, false).is_none());
        assert!(!ledger.add_workers(51));
        for (pipeline, scope) in [(30, 50), (30, LOOP), (10, 52)] {
            let plan = load(None, "c.com");
            assert!(
                ledger
                    .open(LOOP, pipeline, ('w', ()), scope, plan)
                    .is_none()
            );
        }
        // Also after closing.
        ledger.close_pipeline(10);
        ledger.close_sender(OTHER);
        assert!(ledger.add_loop(OTHER, 201, false).is_none());
        for (event_loop, pipeline, scope) in [(LOOP, 30, 50), (LOOP, 10, 52), (OTHER, 30, 52)] {
            let plan = load(None, "b.com");
            assert!(
                ledger
                    .open(event_loop, pipeline, ('w', ()), scope, plan)
                    .is_none()
            );
        }
        assert!(ledger.record(10).is_none() && ledger.home(10).is_some());
        assert!(!ledger.open_child(10, 30, ('w', ())) && !ledger.may_open_popup(10));
        assert!(ledger.open_worker(10, 52).is_none());
    }

    #[test]
    fn split_ledger_keeps_one_partition_per_loop() {
        let mut ledger = ledger(true);
        let (same, other) = (load(Some(10), "a.com"), load(None, "a.com"));
        assert!(ledger.admits_plan(OTHER, &same) && !ledger.admits_plan(OTHER, &other));
        assert!(ledger.open(OTHER, 21, ('w', ()), 60, other).is_none());
        assert!(ledger.open(OTHER, 21, ('w', ()), 60, same).is_some());
        // The iframe is not first-party, so its popup would be in another partition.
        assert!(!ledger.may_open_popup(20));
        assert!(ledger.open_popup(20, 30, ('p', ()), 61).is_none());
        let popup = ledger.open_popup(10, 30, ('p', ()), 61).unwrap();
        assert!(
            popup.is_shared() && parts(popup.scope_for(LOOP).unwrap()) == (50, "b.com", "b.com")
        );
        assert_eq!(popup.webview_grants().len(), 1);
    }

    #[test]
    fn blank_documents_are_of_the_site_that_opened_them() {
        let mut ledger = ledger(false);
        assert!(ledger.open_child(20, 21, ('w', ())));
        assert_eq!(
            ledger.partition_key(21),
            PartitionKey::Site("b.com", "a.com")
        );
        assert_eq!(ledger.record(21).unwrap().scope, 51);
        assert_eq!(ledger.home(21).unwrap().event_loop, OTHER);
        assert!(ledger.admits_url(21, &None) && !ledger.admits_url(21, &site("b.com")));

        let popup = ledger.open_popup(20, 30, ('p', ()), 60).unwrap();
        assert!(!popup.is_shared() && popup.scope_for(LOOP).is_none());
        assert_eq!(
            parts(popup.scope_for(OTHER).unwrap()),
            (60, "a.com", "a.com")
        );
        let grants = popup.webview_grants().into_iter();
        let webviews: Vec<_> = grants.map(|grant| grant.into_parts().1).collect();
        assert_eq!(webviews, ['p', 'w']);
    }

    #[test]
    fn redirect_stays_in_its_frame() {
        let mut ledger = ledger(false);
        let redirect = |from, to| NavigationMove::Redirect {
            from: site(from),
            to: site(to),
        };
        assert!(ledger.plan_move(20, redirect("b.com", "c.com")).is_none());
        assert!(ledger.plan_move(30, redirect("a.com", "c.com")).is_none());
        let plan = ledger.plan_move(20, redirect("a.com", "c.com")).unwrap();
        let hop = ledger.open(LOOP, 21, ('w', ()), 60, plan).unwrap();
        assert_eq!(parts(hop.scope_for(LOOP).unwrap()), (60, "b.com", "c.com"));
        // What the event loop wrote is not what a server sent.
        let author = ledger.author(20);
        assert_eq!(author.site(), &site("a.com"));
        let plan = DocumentPlan::load(Some(10), false, false, Some(author), site("c.com"));
        assert!(plan.is_opaque_for_its_url());
    }

    #[test]
    fn workers_get_the_partition_of_the_document() {
        let mut ledger = ledger(false);
        let grant = ledger.open_worker(20, 60).unwrap();
        assert!(!grant.is_private() && parts(&grant) == (60, "b.com", "a.com"));
        let grant = ledger.add_service_workers(61, 20).unwrap();
        assert_eq!(parts(&grant), (61, "a.com", "a.com"));
        let plan = DocumentPlan::load(None, true, false, None, site("a.com"));
        // Of the document, also if its event loop is public.
        let page = ledger.open(LOOP, 30, ('w', ()), 62, plan).unwrap();
        assert!(page.scope_for(LOOP).unwrap().is_private());
        assert!(ledger.add_service_workers(63, 30).is_none());
        assert!(ledger.open_worker(30, 63).unwrap().is_private());
        // An opaque frame, or one in an opaque page, shares nothing.
        assert!(
            ledger
                .open(LOOP, 31, ('w', ()), 64, load(None, ""))
                .is_some()
        );
        assert!(
            ledger
                .open(LOOP, 32, ('w', ()), 65, load(Some(31), "a.com"))
                .is_some()
        );
        assert_eq!(parts(&ledger.open_worker(32, 66).unwrap()), (66, "", ""));
        assert_eq!(ledger.partition_key(32), PartitionKey::Opaque(32));
    }

    #[test]
    fn messages_are_compared_with_what_was_granted() {
        let ledger = ledger(false);
        let admits = |pipeline, claim: Claim<u8, u32, u16, _, u8, u8>| {
            // The constellation cannot say otherwise.
            let facts = SourceFacts {
                granted: Some("evil.com"),
                origin: None,
                top: Some("evil.com"),
                url: Some("evil.com"),
                group: None,
            };
            ledger.admits(
                OTHER,
                pipeline,
                MessageClass::Documents,
                facts,
                &vec![claim],
            )
        };
        assert!(admits(20, Claim::Origin(site("a.com"))));
        assert!(admits(20, Claim::TopSite(site("b.com"))));
        assert!(!admits(20, Claim::Origin(site("evil.com"))));
        assert!(!admits(20, Claim::Url(site("evil.com"))));
        assert!(!admits(20, Claim::TopSite(site("evil.com"))));
        assert!(!admits(10, Claim::Fact(true)));
    }
}
