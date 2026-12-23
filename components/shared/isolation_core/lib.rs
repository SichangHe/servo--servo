/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Verified isolation core: the single source of truth for which partition a message from a
//! script event loop may reach, for web storage and for network state, and which documents the
//! constellation may place in one event loop, and which URLs their event loop may claim.
//!
//! This file is plain Rust for `cargo` (the `verus!` macro erases specs and proofs when
//! `verus_keep_ghost` is unset) and is checked as is by Verus:
//! `verus --crate-type=lib components/shared/isolation_core/lib.rs`.
//!
//! The callers in `storage` and `net` reduce a message to a [`StorageRequest`] or
//! [`NetRequest`] (a total match on the message enum) and act only on what these functions
//! return. Assumptions (not checked here): the `Eq`/`Hash` impls of the id and site types are
//! lawful (`obeys_key_model`, `obeys_concrete_eq`), and the caller passes the registered domain
//! of the message's own origin as the claimed site.

#![allow(unused_parens)]

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash::obeys_key_model;
#[cfg(verus_keep_ghost)]
use vstd::laws_eq::obeys_concrete_eq;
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

/// Grants of all script event loops, as sent by the constellation.
pub struct StorageGrants<L, W, S> {
    pub grants: HashMap<L, StorageGrant<W, S>>,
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
    pub open spec fn view(&self) -> Map<L, StorageGrant<W, S>> { self.grants@ }

    pub open spec fn wf(&self) -> bool {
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
    /// Fetch, cookies, keep-alive, file manager, ...: acts in the loop's own partition.
    InPartition,
    /// History state messages: base state (entries move between partitions on navigation).
    History,
    /// `NetworkMediator(origin)`: registered domain of that origin.
    Mediator { origin_site: Option<S> },
    /// Exit, list/clear/delete-all, embedder, cache-to-disk, memory report, token, grant,
    /// nested FromScript: never allowed from a script.
    Forbidden,
}

/// Where a script message is processed.
pub enum Route<'a, S, L> {
    Drop,
    Base,
    Partition(&'a PartitionKey<S, L>),
}

pub open spec fn key_from_grant<S, L>(el: L, top: Option<S>, site: Option<S>) -> PartitionKey<S, L> {
    match (top, site) {
        (Some(t), Some(s)) => PartitionKey::Site(t, s),
        _ => PartitionKey::Opaque(el),
    }
}

pub enum RouteSpec<S, L> { Drop, Base, Partition(PartitionKey<S, L>) }

pub open spec fn net_route_spec<S, L>(grants: Map<L, PartitionKey<S, L>>, el: L, req: NetRequest<S>) -> RouteSpec<S, L> {
    if !grants.contains_key(el) { RouteSpec::Drop } else {
        match req {
            NetRequest::Forbidden => RouteSpec::Drop,
            NetRequest::History => RouteSpec::Base,
            NetRequest::InPartition => RouteSpec::Partition(grants[el]),
            NetRequest::Mediator { origin_site } => match grants[el] {
                PartitionKey::Site(_, s) => if origin_site == Some(s) { RouteSpec::Partition(grants[el]) } else { RouteSpec::Drop },
                PartitionKey::Opaque(_) => RouteSpec::Drop,
            },
        }
    }
}

pub open spec fn route_view<'a, S, L>(r: Route<'a, S, L>) -> RouteSpec<S, L> {
    match r { Route::Drop => RouteSpec::Drop, Route::Base => RouteSpec::Base, Route::Partition(k) => RouteSpec::Partition(*k) }
}

/// Partition of each script event loop of one (public or private) group.
pub struct NetGrants<L, S> {
    pub grants: HashMap<L, PartitionKey<S, L>>,
}

impl<L: Eq + Hash + Copy, S: PartialEq> NetGrants<L, S> {
    pub open spec fn view(&self) -> Map<L, PartitionKey<S, L>> { self.grants@ }

    /// An opaque partition belongs to exactly one loop.
    pub open spec fn inv(&self) -> bool {
        &&& hash_map_inv(&self.grants)
        &&&         forall|el: L| #[trigger] self.view().contains_key(el) && self.view()[el] is Opaque
            ==> self.view()[el] == PartitionKey::<S, L>::Opaque(el)
    }

    pub fn new() -> (r: Self)
        ensures r.view() == Map::<L, PartitionKey<S, L>>::empty(), r.inv(),
    {
        NetGrants { grants: HashMap::new() }
    }

    /// `GrantEventLoop`: the first grant for a scope fixes its partition (top, frame); an
    /// opaque top or frame gives a partition of the scope's own.
    pub fn grant(&mut self, el: L, top: Option<S>, site: Option<S>)
        requires lawful::<L, L, S>(), old(self).inv(),
        ensures
            final(self).inv(),
            final(self).view() == (if old(self).view().contains_key(el) { old(self).view() }
                else { old(self).view().insert(el, key_from_grant(el, top, site)) }),
    {
        if !self.grants.contains_key(&el) {
            let key = match (top, site) {
                (Some(t), Some(s)) => PartitionKey::Site(t, s),
                _ => PartitionKey::Opaque(el),
            };
            self.grants.insert(el, key);
        }
    }

    pub fn partition_of(&self, el: L) -> (r: Option<&PartitionKey<S, L>>)
        requires lawful::<L, L, S>(), self.inv(),
        ensures r is Some <==> self.view().contains_key(el),
            r is Some ==> *r.unwrap() == self.view()[el],
    {
        self.grants.get(&el)
    }

    /// Where a script message from `el` is processed, or `Drop`. The partition comes from the
    /// grant only, never from a message field.
    pub fn route(&self, el: L, req: &NetRequest<S>) -> (r: Route<'_, S, L>)
        requires lawful::<L, L, S>(), self.inv(),
        ensures route_view(r) == net_route_spec(self.view(), el, *req),
    {
        if let NetRequest::Forbidden = req { return Route::Drop; }
        let Some(key) = self.grants.get(&el) else { return Route::Drop };
        match req {
            NetRequest::History => Route::Base,
            NetRequest::Mediator { origin_site } => match key {
                PartitionKey::Site(_, s) => {
                    proof { reveal(obeys_concrete_eq); }
                    match origin_site {
                        Some(o) => if o.eq(s) { Route::Partition(key) } else { Route::Drop },
                        None => Route::Drop,
                    }
                },
                PartitionKey::Opaque(_) => Route::Drop,
            },
            _ => Route::Partition(key),
        }
    }
}

/// A routed partition is the loop's own grant; an opaque one is the loop itself; so the state
/// that a script message touches is never another site's or another opaque loop's.
pub proof fn lemma_net_route_own_partition<S, L>(grants: Map<L, PartitionKey<S, L>>, el: L, req: NetRequest<S>)
    requires
        forall|e: L| #[trigger] grants.contains_key(e) && grants[e] is Opaque ==> grants[e] == PartitionKey::<S, L>::Opaque(e),
    ensures
        match net_route_spec(grants, el, req) {
            RouteSpec::Partition(k) => k == grants[el] && (k is Opaque ==> k == PartitionKey::<S, L>::Opaque(el))
                && (req is Mediator ==> k is Site && req->origin_site == Some(k->Site_1)),
            RouteSpec::Base => req is History && grants.contains_key(el),
            RouteSpec::Drop => true,
        },
        (req is Forbidden || !grants.contains_key(el)) ==> net_route_spec(grants, el, req) is Drop,
{
}

/// Granted scopes with different (top, frame) pairs never share network state: in
/// particular an a.com frame under b.com and an a.com tab (or an a.com frame under c.com)
/// are routed to different partitions, whatever they send.
pub proof fn lemma_net_top_level_separation<S, L>(
    grants: Map<L, PartitionKey<S, L>>, e1: L, e2: L, r1: NetRequest<S>, r2: NetRequest<S>,
    t1: Option<S>, s1: Option<S>, t2: Option<S>, s2: Option<S>)
    requires
        forall|e: L| #[trigger] grants.contains_key(e) && grants[e] is Opaque ==> grants[e] == PartitionKey::<S, L>::Opaque(e),
        grants.contains_key(e1), grants[e1] == key_from_grant(e1, t1, s1),
        grants.contains_key(e2), grants[e2] == key_from_grant(e2, t2, s2),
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
    net: Map<L, PartitionKey<S, L>>, storage: Map<L, StorageGrant<W, S>>, e1: L, e2: L,
    r1: NetRequest<S>, r2: NetRequest<S>, q1: StorageRequest<W, S>, q2: StorageRequest<W, S>)
    requires
        loop_holds(new_binding(true, private), attempts, i),
        loop_holds(new_binding(true, private), attempts, j),
        net.contains_key(e1), net[e1] == key_from_grant(e1, attempts[i].1, attempts[i].2),
        net.contains_key(e2), net[e2] == key_from_grant(e2, attempts[j].1, attempts[j].2),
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

/// How the site that a document's channels are granted follows from the site of its URL.
pub enum DocumentGrant<S> {
    /// The site of its URL.
    Url,
    /// about:blank and about:srcdoc: that of the document it inherits its origin from.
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
}

/// Why a navigation leaves the pipeline that sent its request, as claimed by the event loop.
pub enum NavigationMove<S> {
    /// The response of a URL of site `from` redirects to one of site `to`, not requested yet.
    Redirect { from: Option<S>, to: Option<S> },
    /// The response of a URL of site `from` sandboxes its document. The loop hands it over.
    SandboxedResponse { from: Option<S> },
}

pub closed spec fn document_site_spec<S>(
    sandboxed: bool, inherits: bool, creator: Option<S>, url: Option<S>) -> DocumentSite<S> {
    DocumentSite {
        url,
        grant: if sandboxed { DocumentGrant::Opaque }
            else if inherits { DocumentGrant::Inherited(creator) }
            else { DocumentGrant::Url },
    }
}

impl<S> DocumentSite<S> {
    pub closed spec fn url_spec(self) -> Option<S> { self.url }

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
        match m {
            NavigationMove::Redirect { from, to } => if self.admits_url_spec(from) && to is Some {
                Some(document_site_spec(self.grant is Opaque, false, None, to))
            } else { None },
            NavigationMove::SandboxedResponse { from } => if self.admits_url_spec(from) {
                Some(document_site_spec(true, false, None, from))
            } else { None },
        }
    }
}

impl<S: PartialEq> DocumentSite<S> {
    /// `url`: site of the URL to request. `inherits`: the document gets its origin from a
    /// document that was granted `creator`.
    pub fn new(sandboxed: bool, inherits: bool, creator: Option<S>, url: Option<S>) -> (r: Self)
        ensures r == document_site_spec(sandboxed, inherits, creator, url),
    {
        let grant = if sandboxed { DocumentGrant::Opaque }
            else if inherits { DocumentGrant::Inherited(creator) }
            else { DocumentGrant::Url };
        DocumentSite { url, grant }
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
        match m {
            NavigationMove::Redirect { from, to } => {
                if !self.admits_url(&from) || to.is_none() { return None; }
                let sandboxed = match self.grant { DocumentGrant::Opaque => true, _ => false };
                Some(Self::new(sandboxed, false, None, to))
            },
            NavigationMove::SandboxedResponse { from } => {
                if !self.admits_url(&from) { return None; }
                Some(Self::new(true, false, None, from))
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
    sandboxed: bool, inherits: bool, creator: Option<S>, url: Option<S>, moves: Seq<NavigationMove<S>>,
    claimed: Option<S>)
    requires
        inherits ==> url is None,
        navigation_run(document_site_spec(sandboxed, inherits, creator, url), moves) is Some,
        navigation_run(document_site_spec(sandboxed, inherits, creator, url), moves).unwrap().admits_url_spec(claimed),
    ensures ({
        let site = navigation_run(document_site_spec(sandboxed, inherits, creator, url), moves).unwrap();
        &&& site.granted_spec() is None || claimed is None || claimed == site.granted_spec()
        &&& sandboxed ==> site.granted_spec() is None
    }),
    decreases moves.len(),
{
    let start = document_site_spec(sandboxed, inherits, creator, url);
    if moves.len() > 0 {
        if sandboxed { lemma_navigation_sandbox_kept(start, moves); }
    }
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

/// A response that an event loop hands over, so could have forged, never runs with the
/// channels of any site.
pub proof fn lemma_handed_over_response_is_opaque<S>(before: DocumentSite<S>, from: Option<S>)
    ensures
        before.after_move_spec(NavigationMove::SandboxedResponse { from }) is Some <==> before.admits_url_spec(from),
        before.after_move_spec(NavigationMove::SandboxedResponse { from }) is Some ==>
            before.after_move_spec(NavigationMove::SandboxedResponse { from }).unwrap().granted_spec() is None,
{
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
        for (top, site) in [("a.com", "a.com"), ("b.com", "a.com"), ("", ""), ("b.com", "")] {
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
        let document = DocumentSite::new(false, false, None, site("a.com"));
        assert_eq!(document.granted(), Some(&"a.com"));
        assert!(document.admits_url(&site("a.com")));
        assert!(!document.admits_url(&site("c.com")) && !document.admits_url(&None));

        // about:blank, also after `document.open()`.
        let blank = DocumentSite::new(false, true, site("a.com"), None);
        assert_eq!(blank.granted(), Some(&"a.com"));
        assert!(blank.admits_url(&None) && blank.admits_url(&site("a.com")));
        assert!(!blank.admits_url(&site("c.com")));

        let sandboxed = DocumentSite::new(true, false, None, site("a.com"));
        assert_eq!(sandboxed.granted(), None);
        assert!(sandboxed.admits_url(&site("a.com")) && !sandboxed.admits_url(&site("c.com")));
    }

    #[test]
    fn redirect_moves_to_the_next_site() {
        let redirect = |from, to| NavigationMove::Redirect { from: site(from), to: site(to) };
        let first = DocumentSite::new(false, false, None, site("a.com"));
        assert!(first.after_move(redirect("b.com", "c.com")).is_none());
        assert!(first.after_move(redirect("a.com", "")).is_none());
        let second = first.after_move(redirect("a.com", "b.com")).unwrap();
        let third = second.after_move(redirect("b.com", "c.com")).unwrap();
        assert_eq!(second.granted(), Some(&"b.com"));
        assert_eq!(third.granted(), Some(&"c.com"));
        assert!(!third.admits_url(&site("a.com")));

        let sandboxed = DocumentSite::new(true, false, None, site("a.com"));
        let sandboxed = sandboxed.after_move(redirect("a.com", "c.com")).unwrap();
        assert_eq!(sandboxed.granted(), None);
        assert!(sandboxed.admits_url(&site("c.com")) && !sandboxed.admits_url(&site("a.com")));
    }

    #[test]
    fn handed_over_response_is_opaque() {
        let response = |from| NavigationMove::SandboxedResponse { from: site(from) };
        let first = DocumentSite::new(false, false, None, site("a.com"));
        assert!(first.after_move(response("c.com")).is_none());
        let sandboxed = first.after_move(response("a.com")).unwrap();
        assert_eq!(sandboxed.granted(), None);
        assert!(sandboxed.admits_url(&site("a.com")));
    }
}
