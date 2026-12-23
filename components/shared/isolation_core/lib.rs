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
pub enum Claim<L, P, N, S, G> {
    /// Speaks for or changes this pipeline.
    Pipeline(P),
    /// Speaks for or changes another object, which this sender owns; `None`: there is no such.
    Owned(Option<L>),
    /// The sender made up an id in this namespace.
    New(N),
    /// Names a browsing context of this browsing context group without owning it (postMessage,
    /// focus, window proxies); `None`: there is no such.
    Reach(Option<G>),
    /// Site of an origin that the sender says it acts for; `None` is opaque.
    Origin(Option<S>),
    /// Site of a URL that the sender says its document has (referrers).
    Url(Option<S>),
    /// Any other comparison that the constellation made itself.
    Fact(bool),
}

/// What the constellation knows about the source pipeline.
pub struct SourceFacts<S, G> {
    /// The site its channels were granted; `None` is opaque.
    pub granted: Option<S>,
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

    pub open spec fn claim_ok<S, G>(self, el: L, source: SourceFacts<S, G>, claim: Claim<L, P, N, S, G>) -> bool {
        match claim {
            Claim::Pipeline(p) => self.homes.contains_key(p) && self.homes[p].event_loop == el,
            Claim::Owned(owner) => owner is None || owner == Some(el),
            Claim::New(n) => self.namespaces.contains_key(n) && self.namespaces[n] == el,
            Claim::Reach(group) => group is None || group == source.group,
            Claim::Origin(site) => site is None || site == source.granted,
            Claim::Url(site) => site is None || site == source.granted || site == source.url,
            Claim::Fact(holds) => holds,
        }
    }

    pub open spec fn admits<S, G>(self, el: L, pipeline: P, class: MessageClass, source: SourceFacts<S, G>,
        claims: Seq<Claim<L, P, N, S, G>>) -> bool {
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
        // The lists that `forget` goes through name only what belongs to that sender.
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

    /// The channel of `el` is closed and empty: no message of it can follow. What belongs to
    /// other senders does not change.
    pub fn forget(&mut self, el: L)
        requires lawful_ids::<L, P, N>(), old(self).wf(),
        ensures
            final(self).wf(),
            !final(self).view().loops.contains(el), !final(self).view().workers.contains_key(el),
            forall|p: P| #![trigger final(self).view().homes.contains_key(p)]
                old(self).view().homes.contains_key(p) && old(self).view().homes[p].event_loop != el ==>
                    final(self).view().homes.contains_key(p)
                    && final(self).view().homes[p] == old(self).view().homes[p],
            forall|p: P| #![trigger final(self).view().homes.contains_key(p)]
                final(self).view().homes.contains_key(p) ==> old(self).view().homes.contains_key(p)
                    && final(self).view().homes[p] == old(self).view().homes[p],
            forall|n: N| #![trigger final(self).view().namespaces.contains_key(n)]
                old(self).view().namespaces.contains_key(n) && old(self).view().namespaces[n] != el ==>
                    final(self).view().namespaces.contains_key(n)
                    && final(self).view().namespaces[n] == old(self).view().namespaces[n],
            forall|o: L| #![trigger final(self).view().loops.contains(o)]
                o != el ==> final(self).view().loops.contains(o) == old(self).view().loops.contains(o),
    {
        let Some(entry) = self.senders.remove(&el) else { return };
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
                hash_map_inv(&self.senders), hash_map_inv(&self.namespaces),
                forall|n: N| #![trigger self.namespaces@.contains_key(n)]
                    old(self).namespaces@.contains_key(n) && old(self).namespaces@[n] != el ==>
                        self.namespaces@.contains_key(n),
                forall|n: N| #![trigger self.namespaces@.contains_key(n)]
                    self.namespaces@.contains_key(n) ==> old(self).namespaces@.contains_key(n)
                        && self.namespaces@[n] == old(self).namespaces@[n],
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
                assert(old(self).senders@[o].pipelines@[k] == self.senders@[o].pipelines@[k]);
            }
            assert forall|o: L, k: int| self.senders@.contains_key(o) && 0 <= k < self.senders@[o].namespaces@.len()
                implies self.namespaces@.contains_key(#[trigger] self.senders@[o].namespaces@[k])
                    && self.namespaces@[self.senders@[o].namespaces@[k]] == o by {
                assert(old(self).senders@[o].namespaces@[k] == self.senders@[o].namespaces@[k]);
            }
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

    fn claim_holds<S: PartialEq, G: PartialEq>(&self, el: L, source: &SourceFacts<S, G>, claim: &Claim<L, P, N, S, G>) -> (r: bool)
        requires lawful_ids::<L, P, N>(), obeys_concrete_eq::<S>(), obeys_concrete_eq::<G>(), self.wf(),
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
            Claim::New(namespace) => match self.namespaces.get(namespace) {
                Some(owner) => owner.eq(&el),
                None => false,
            },
            Claim::Reach(group) => group.is_none() || same_site(group, &source.group),
            Claim::Origin(site) => site.is_none() || same_site(site, &source.granted),
            Claim::Url(site) => site.is_none() || same_site(site, &source.granted) || same_site(site, &source.url),
            Claim::Fact(holds) => *holds,
        }
    }

    /// Whether the constellation acts on a message that arrived on the channel of `el` and
    /// claims to come from `pipeline`. All or nothing: one bad claim refuses the message.
    pub fn admits<S: PartialEq, G: PartialEq>(&self, el: L, pipeline: P, class: MessageClass,
        source: &SourceFacts<S, G>, claims: &Vec<Claim<L, P, N, S, G>>) -> (r: bool)
        requires lawful_ids::<L, P, N>(), obeys_concrete_eq::<S>(), obeys_concrete_eq::<G>(), self.wf(),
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
                lawful_ids::<L, P, N>(), obeys_concrete_eq::<S>(), obeys_concrete_eq::<G>(), self.wf(),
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
pub proof fn lemma_only_home_speaks_for_pipeline<L, P, N, C, S, G>(
    s: SendersView<L, P, N, C>, home: L, sender: L, victim: P, pipeline: P, class: MessageClass,
    source: SourceFacts<S, G>, claims: Seq<Claim<L, P, N, S, G>>, i: int)
    requires
        s.homes.contains_key(victim), s.homes[victim].event_loop == home, sender != home,
        s.admits(sender, pipeline, class, source, claims),
    ensures
        pipeline == victim && !(class is Sourceless) ==>
            class is AnySender && s.workers.contains_key(sender) && s.workers[sender].contains_key(victim),
        0 <= i < claims.len() ==> claims[i] != Claim::<L, P, N, S, G>::Pipeline(victim)
            && claims[i] != Claim::<L, P, N, S, G>::Owned(Some(home)),
{
    if 0 <= i < claims.len() { assert(s.claim_ok(sender, source, claims[i])); }
}

/// An accepted origin is opaque or of the site that the source pipeline was granted, and a
/// referrer is that or of the site of its own URL.
pub proof fn lemma_admitted_origin_is_granted<L, P, N, C, S, G>(
    s: SendersView<L, P, N, C>, sender: L, pipeline: P, class: MessageClass,
    source: SourceFacts<S, G>, claims: Seq<Claim<L, P, N, S, G>>, i: int)
    requires s.admits(sender, pipeline, class, source, claims), 0 <= i < claims.len(),
    ensures
        claims[i] is Origin && claims[i]->Origin_0 is Some ==> claims[i]->Origin_0 == source.granted,
        claims[i] is Url && claims[i]->Url_0 is Some ==>
            claims[i]->Url_0 == source.granted || claims[i]->Url_0 == source.url,
        claims[i] is Reach && claims[i]->Reach_0 is Some ==> claims[i]->Reach_0 == source.group,
{
    assert(s.claim_ok(sender, source, claims[i]));
}

/// Ids that two senders made up are never equal: they are in different namespaces. So one
/// cannot take an id before the other uses it.
pub proof fn lemma_new_ids_are_disjoint<L, P, N, C, S, G>(
    s: SendersView<L, P, N, C>, a: L, b: L, n: N, m: N, sa: SourceFacts<S, G>, sb: SourceFacts<S, G>)
    requires
        a != b,
        s.claim_ok(a, sa, Claim::<L, P, N, S, G>::New(n)),
        s.claim_ok(b, sb, Claim::<L, P, N, S, G>::New(m)),
    ensures n != m,
{
}

// ---------------------------------------------------------------------------------------------
// Message ports: they move between event loops, so the right to use one moves with them

/// Who may use a port.
pub struct PortRecord<L> {
    /// Made the port, or was sent it.
    holders: HashSet<L>,
    /// Whether a holder put the port into a message to another event loop.
    posted: bool,
}

pub struct PortHolders<L, P> {
    ports: HashMap<P, PortRecord<L>>,
}

/// Abstract state of one port.
#[cfg(verus_keep_ghost)]
pub ghost struct PortView<L> {
    pub holders: Set<L>,
    pub posted: bool,
}

pub open spec fn port_held<L, P>(ports: Map<P, PortView<L>>, el: L, port: P) -> bool {
    ports.contains_key(port) && ports[port].holders.contains(el)
}

pub open spec fn port_create<L, P>(ports: Map<P, PortView<L>>, el: L, port: P) -> Map<P, PortView<L>> {
    if ports.contains_key(port) { ports } else {
        ports.insert(port, PortView { holders: Set::empty().insert(el), posted: false })
    }
}

pub open spec fn port_post<L, P>(ports: Map<P, PortView<L>>, el: L, port: P) -> Map<P, PortView<L>> {
    if !port_held(ports, el, port) { ports } else {
        ports.insert(port, PortView { posted: true, ..ports[port] })
    }
}

pub open spec fn port_deliver<L, P>(ports: Map<P, PortView<L>>, el: L, port: P) -> Map<P, PortView<L>> {
    if !ports.contains_key(port) || !ports[port].posted { ports } else {
        ports.insert(port, PortView { holders: ports[port].holders.insert(el), ..ports[port] })
    }
}

impl<L: Eq + Hash + Copy, P: Eq + Hash + Copy> PortHolders<L, P> {
    pub closed spec fn view(&self) -> Map<P, PortView<L>> {
        self.ports@.map_values(|r: PortRecord<L>| PortView { holders: r.holders@, posted: r.posted })
    }

    pub closed spec fn wf(&self) -> bool {
        &&& hash_map_inv(&self.ports)
        &&& forall|p: P| #[trigger] self.ports@.contains_key(p) ==> hash_set_inv(&self.ports@[p].holders)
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
            let mut holders = HashSet::new();
            holders.insert(el);
            self.ports.insert(port, PortRecord { holders, posted: false });
        }
        proof { assert(self.view() =~= port_create(old(self).view(), el, port)); }
    }

    /// `el` sent a message that contains `port` towards another event loop.
    pub fn post(&mut self, el: L, port: P)
        requires lawful_port_ids::<L, P>(), old(self).wf(),
        ensures final(self).wf(), final(self).view() == port_post(old(self).view(), el, port),
    {
        if let Some(record) = self.ports.remove(&port) {
            let posted = record.posted || record.holders.contains(&el);
            self.ports.insert(port, PortRecord { holders: record.holders, posted });
        }
        proof { assert(self.view() =~= port_post(old(self).view(), el, port)); }
    }

    /// A message that contains `port` is about to be delivered to `el`.
    pub fn deliver(&mut self, el: L, port: P)
        requires lawful_port_ids::<L, P>(), old(self).wf(),
        ensures final(self).wf(), final(self).view() == port_deliver(old(self).view(), el, port),
    {
        if let Some(record) = self.ports.remove(&port) {
            let posted = record.posted;
            let mut holders = record.holders;
            if posted { holders.insert(el); }
            self.ports.insert(port, PortRecord { holders, posted });
        }
        proof { assert(self.view() =~= port_deliver(old(self).view(), el, port)); }
    }

    pub fn remove(&mut self, port: P)
        requires lawful_port_ids::<L, P>(), old(self).wf(),
        ensures final(self).wf(), final(self).view() == old(self).view().remove(port),
    {
        self.ports.remove(&port);
        proof { assert(self.view() =~= old(self).view().remove(port)); }
    }

    fn holds(&self, el: L, port: P) -> (r: bool)
        requires lawful_port_ids::<L, P>(), self.wf(),
        ensures r == port_held(self.view(), el, port),
    {
        match self.ports.get(&port) {
            Some(record) => record.holders.contains(&el),
            None => false,
        }
    }

    /// Whether `el` may move, close or entangle `port`: it is or was in that loop. A port that
    /// does not exist (any more) may be named, that has no effect.
    pub fn may_use(&self, el: L, port: P) -> (r: bool)
        requires lawful_port_ids::<L, P>(), self.wf(),
        ensures r == (!self.view().contains_key(port) || port_held(self.view(), el, port)),
    {
        !self.ports.contains_key(&port) || self.holds(el, port)
    }

    /// Whether `el` may send a message to `port`, whose other end is `peer`.
    pub fn may_send_to(&self, el: L, port: P, peer: Option<P>) -> (r: bool)
        requires lawful_port_ids::<L, P>(), self.wf(),
        ensures r == (!self.view().contains_key(port) || port_held(self.view(), el, port)
            || (peer is Some && port_held(self.view(), el, peer.unwrap()))),
    {
        self.may_use(el, port) || match peer {
            Some(peer) => self.holds(el, peer),
            None => false,
        }
    }
}

/// One step on the ports of the constellation: what an event loop asked for, or a delivery.
#[cfg(verus_keep_ghost)]
pub ghost enum PortStep<L, P> {
    Create(L, P),
    Post(L, P),
    Deliver(L, P),
}

pub open spec fn port_run<L, P>(ports: Map<P, PortView<L>>, steps: Seq<PortStep<L, P>>) -> Map<P, PortView<L>>
    decreases steps.len(),
{
    if steps.len() == 0 { ports } else {
        let before = port_run(ports, steps.drop_last());
        match steps.last() {
            PortStep::Create(el, p) => port_create(before, el, p),
            PortStep::Post(el, p) => port_post(before, el, p),
            PortStep::Deliver(el, p) => port_deliver(before, el, p),
        }
    }
}

/// A port that `owner` alone holds and never sends away stays its own, whatever other loops
/// create or post and whatever is delivered to them.
pub proof fn lemma_unsent_port_stays_private<L, P>(
    ports: Map<P, PortView<L>>, steps: Seq<PortStep<L, P>>, owner: L, other: L, port: P)
    requires
        ports.contains_key(port),
        ports[port] == (PortView { holders: Set::empty().insert(owner), posted: false }),
        forall|i: int| 0 <= i < steps.len() ==> #[trigger] steps[i] != PortStep::Post(owner, port),
        other != owner,
    ensures
        port_run(ports, steps).contains_key(port),
        port_run(ports, steps)[port] == ports[port],
        !port_held(port_run(ports, steps), other, port),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let before = steps.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] != PortStep::Post(owner, port) by {
            assert(before[i] == steps[i]);
        }
        lemma_unsent_port_stays_private(ports, before, owner, other, port);
        assert(steps.last() == steps[steps.len() - 1]);
    }
}

/// A loop holds an existing port only if it already did, or if a message with it was delivered
/// to that loop.
pub proof fn lemma_port_held_only_by_delivery<L, P>(
    ports: Map<P, PortView<L>>, steps: Seq<PortStep<L, P>>, el: L, port: P)
    requires
        ports.contains_key(port), !port_held(ports, el, port),
        forall|i: int| 0 <= i < steps.len() ==> #[trigger] steps[i] != PortStep::Deliver(el, port),
    ensures port_run(ports, steps).contains_key(port), !port_held(port_run(ports, steps), el, port),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let before = steps.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] != PortStep::Deliver(el, port) by {
            assert(before[i] == steps[i]);
        }
        lemma_port_held_only_by_delivery(ports, before, el, port);
        assert(steps.last() == steps[steps.len() - 1]);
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

    type Senders = ScriptSenders<u8, u32, u16, char>;
    type TestClaim = Claim<u8, u32, u16, &'static str, u8>;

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

    fn admits(senders: &Senders, sender: u8, source: u32, class: MessageClass, claim: TestClaim) -> bool {
        let facts = SourceFacts { granted: Some("a.com"), url: Some("b.com"), group: Some(7) };
        senders.admits(sender, source, class, &facts, &vec![Claim::Fact(true), claim])
    }

    #[test]
    fn only_the_home_speaks_for_a_pipeline() {
        let senders = senders();
        let allowed = |sender, source, class| admits(&senders, sender, source, class, Claim::Fact(true));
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
        assert_eq!(senders.source(WORKERS, 20, MessageClass::AnySender), Some('b'));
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
        assert!(!admits(&senders, OTHER, 20, MessageClass::Documents, Claim::Fact(true)));
        assert!(!admits(&senders, OTHER, 20, MessageClass::Sourceless, Claim::Fact(true)));
        assert!(admits(&senders, LOOP, 10, MessageClass::Documents, Claim::New(100)));
    }

    #[test]
    fn ports_move_only_with_messages() {
        let mut ports = PortHolders::<u8, u32>::new();
        ports.create(LOOP, 1);
        ports.create(LOOP, 2);
        assert!(ports.may_use(LOOP, 1) && !ports.may_use(OTHER, 1));

        // Nobody else can make or send the port, and nothing is delivered that was not sent.
        ports.create(OTHER, 1);
        ports.post(OTHER, 1);
        ports.deliver(OTHER, 1);
        assert!(!ports.may_use(OTHER, 1));
        assert!(!ports.may_send_to(OTHER, 1, Some(2)));

        ports.post(LOOP, 2);
        ports.deliver(OTHER, 2);
        assert!(ports.may_use(OTHER, 2) && !ports.may_use(OTHER, 1));
        // It has the other end now.
        assert!(ports.may_send_to(OTHER, 1, Some(2)) && !ports.may_send_to(WORKERS, 1, Some(2)));

        ports.remove(2);
        assert!(!ports.may_send_to(OTHER, 1, Some(2)));
        assert!(ports.may_use(WORKERS, 2));
    }
}
