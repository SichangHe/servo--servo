/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Cookies and the HTTP cache are partitioned by the site the constellation granted to the
//! event loop; the request cannot choose its partition. (authored by agents)

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use content_security_policy::Destination;
use http::{Method, header};
use net::test_util::{make_body, make_server};
use net_traits::blob_url_store::UrlWithBlobClaim;
use net_traits::request::{Referrer, RequestBuilder};
use net_traits::{FetchChannels, FetchResponseMsg};
use servo_base::generic_channel::GenericCallback;
use servo_base::id::TEST_PIPELINE_ID;

use cookie::Cookie;
use hyper_serde::Serde;
use net::connector::CACertificates;
use net::partition::{PartitionKey, file_stem, script_may_send};
use net::protocols::ProtocolRegistry;
use net::resource_thread::new_core_resource_thread;
use net_traits::{CookieSource, CoreResourceMsg, ResourceThreads};
use profile_traits::mem::ProfilerChan as MemProfilerChan;
use profile_traits::time::ProfilerChan;
use servo_base::generic_channel::{self, GenericSender};
use servo_base::id::ScriptEventLoopId;
use servo_url::{Host, ServoUrl};
use tempfile::TempDir;

use crate::create_generic_embedder_proxy;

fn start(dir: &TempDir) -> ResourceThreads {
    let (tx, _rx) = generic_channel::channel().unwrap();
    let (mtx, _mrx) = generic_channel::channel().unwrap();
    let (public, _private) = new_core_resource_thread(
        None,
        ProfilerChan(Some(tx)),
        MemProfilerChan(mtx),
        create_generic_embedder_proxy(),
        dir.path().to_owned(),
        dir.path().to_owned(),
        CACertificates::Default,
        false,
        Arc::new(ProtocolRegistry::default()),
    );
    ResourceThreads::new(public)
}

fn host(s: &str) -> Option<Host> {
    Some(Host::Domain(s.to_owned()))
}

fn set(t: &ResourceThreads, url: &ServoUrl, c: &str) {
    let (s, r) = generic_channel::channel::<()>().unwrap();
    let cookie = Cookie::parse(c.to_owned()).unwrap();
    t.core_thread
        .send(CoreResourceMsg::SetCookieForUrl(
            url.clone(),
            Serde(cookie),
            CookieSource::HTTP,
            Some(s),
        ))
        .unwrap();
    // answered once processed, or dropped (Err) when the message was refused
    let _: Result<(), _> = r.recv();
}

/// `Some(cookie string)` or `None` when the message was dropped (reply sender dropped).
fn get(t: &ResourceThreads, url: &ServoUrl) -> Option<Option<String>> {
    let (s, r): (GenericSender<Option<String>>, _) = generic_channel::channel().unwrap();
    t.core_thread
        .send(CoreResourceMsg::GetCookieStringForUrl(
            url.clone(),
            s,
            CookieSource::HTTP,
        ))
        .unwrap();
    r.recv().ok()
}

#[test]
fn cookies_are_partitioned_by_granted_site() {
    let dir = TempDir::new().unwrap();
    let base = start(&dir);
    let (a, b, a2, ungranted) = (
        ScriptEventLoopId::new(),
        ScriptEventLoopId::new(),
        ScriptEventLoopId::new(),
        ScriptEventLoopId::new(),
    );
    base.grant_event_loop(a, host("a.test"));
    base.grant_event_loop(b, host("b.test"));
    base.grant_event_loop(a2, host("a.test"));
    let (ta, tb, ta2, tu) = (
        base.scoped_to(a),
        base.scoped_to(b),
        base.scoped_to(a2),
        base.scoped_to(ungranted),
    );
    let url = ServoUrl::parse("http://a.test/").unwrap();

    set(&ta, &url, "k=v");
    assert_eq!(get(&ta, &url), Some(Some("k=v".to_owned())));
    // another loop of the same site shares the partition
    assert_eq!(get(&ta2, &url), Some(Some("k=v".to_owned())));
    // another site, even asking about a.test's URL, sees nothing
    assert_eq!(get(&tb, &url), Some(None));
    // the unscoped base state is a different partition too
    assert_eq!(get(&base, &url), Some(None));
    // a loop without grant gets no answer at all and cannot write
    assert_eq!(get(&tu, &url), None);
    set(&tu, &url, "x=y");
    assert_eq!(get(&ta, &url), Some(Some("k=v".to_owned())));
    // b cannot overwrite or delete a's cookies, only its own partition
    set(&tb, &url, "k=evil");
    let (s, _r) = generic_channel::channel().unwrap();
    tb.core_thread
        .send(CoreResourceMsg::DeleteCookies(None, Some(s)))
        .unwrap();
    assert_eq!(get(&ta, &url), Some(Some("k=v".to_owned())));
}

#[test]
fn grant_is_fixed_by_first_grant_and_unscoped_clear_covers_partitions() {
    let dir = TempDir::new().unwrap();
    let base = start(&dir);
    let a = ScriptEventLoopId::new();
    base.grant_event_loop(a, host("a.test"));
    base.grant_event_loop(a, host("b.test")); // ignored
    let ta = base.scoped_to(a);
    let url_a = ServoUrl::parse("http://a.test/").unwrap();
    let url_b = ServoUrl::parse("http://b.test/").unwrap();
    set(&ta, &url_a, "k=v");
    set(&ta, &url_b, "k=w"); // lands in a's partition, not in a "b.test" one
    let b = ScriptEventLoopId::new();
    base.grant_event_loop(b, host("b.test"));
    assert_eq!(get(&base.scoped_to(b), &url_b), Some(None));
    // embedder-level clear reaches every partition
    let (s, r) = generic_channel::channel().unwrap();
    base.core_thread
        .send(CoreResourceMsg::DeleteCookies(None, Some(s)))
        .unwrap();
    r.recv().unwrap();
    assert_eq!(get(&ta, &url_a), Some(None));
}

#[test]
fn script_cannot_send_global_operations() {
    let (s, _r) = generic_channel::oneshot().unwrap();
    assert!(!script_may_send(&CoreResourceMsg::Exit(s)));
    let (s, _r) = generic_channel::channel().unwrap();
    assert!(!script_may_send(&CoreResourceMsg::ClearCache(Some(s))));
    let (s, _r) = generic_channel::channel().unwrap();
    assert!(!script_may_send(&CoreResourceMsg::ListCookies(s)));
    let (s, _r) = generic_channel::channel().unwrap();
    assert!(!script_may_send(&CoreResourceMsg::GetCacheEntries(s)));
    let (s, _r) = generic_channel::channel().unwrap();
    assert!(!script_may_send(&CoreResourceMsg::DeleteCookiesForSites(
        vec![],
        s
    )));
    assert!(!script_may_send(&CoreResourceMsg::GrantEventLoop {
        event_loop: ScriptEventLoopId::new(),
        top_site: None,
        site: None
    }));
    assert!(script_may_send(&CoreResourceMsg::Cancel(vec![])));
}

#[test]
fn file_stem_is_injective_and_safe() {
    let h = |s: &str| Host::Domain(s.to_owned());
    let stem = |s: &str| file_stem(&PartitionKey::Site(h(s), h(s))).unwrap();
    let stem2 = |t: &str, s: &str| file_stem(&PartitionKey::Site(h(t), h(s))).unwrap();
    // first-party keeps the pre-top-level name; third-party keys are distinct
    assert_eq!(stem2("b.com", "a.com"), "b.com+a.com");
    assert_ne!(stem2("b.com", "a.com"), stem2("a.com", "b.com"));
    assert_ne!(stem2("b+c", "a"), stem2("b", "c+a"));
    assert_ne!(stem("b.com+a.com"), stem2("b.com", "a.com"));
    assert_eq!(stem("example.com"), "example.com");
    assert_ne!(stem("a_b"), stem("a/b"));
    assert!(!stem("../x").contains('/'));
    assert!(!stem("..").starts_with('.'));
    assert!(
        file_stem(&PartitionKey::Opaque(ScriptEventLoopId::new())).is_none()
    );
}

fn fetch_to_end(t: &ResourceThreads, url: &UrlWithBlobClaim) {
    let request = RequestBuilder::new(None, url.clone(), Referrer::NoReferrer)
        .method(Method::GET)
        .destination(Destination::None)
        .origin(url.clone().origin())
        .pipeline_id(Some(TEST_PIPELINE_ID))
        .policy_container(Default::default());
    let (cb, rx) = GenericCallback::new_blocking().unwrap();
    t.core_thread
        .send(CoreResourceMsg::Fetch(
            request,
            FetchChannels::ResponseMsg(cb),
        ))
        .unwrap();
    loop {
        if let FetchResponseMsg::ProcessResponseEOF(..) = rx.recv().unwrap() {
            return;
        }
    }
}

#[test]
fn http_cache_is_partitioned_by_granted_site() {
    let hits = Arc::new(AtomicUsize::new(0));
    let counter = hits.clone();
    let (_server, url) = make_server(move |_, res| {
        counter.fetch_add(1, Ordering::SeqCst);
        res.headers_mut().insert(
            header::CACHE_CONTROL,
            header::HeaderValue::from_static("max-age=1000"),
        );
        *res.body_mut() = make_body(b"cached".to_vec());
    });
    let dir = TempDir::new().unwrap();
    let base = start(&dir);
    let (a, a2, b) = (
        ScriptEventLoopId::new(),
        ScriptEventLoopId::new(),
        ScriptEventLoopId::new(),
    );
    base.grant_event_loop(a, host("a.test"));
    base.grant_event_loop(a2, host("a.test"));
    base.grant_event_loop(b, host("b.test"));

    fetch_to_end(&base.scoped_to(a), &url);
    assert_eq!(hits.load(Ordering::SeqCst), 1);
    // same partition: served from cache
    fetch_to_end(&base.scoped_to(a2), &url);
    assert_eq!(hits.load(Ordering::SeqCst), 1);
    // other partition: must go to the network
    fetch_to_end(&base.scoped_to(b), &url);
    assert_eq!(hits.load(Ordering::SeqCst), 2);
    // the unscoped state is a partition of its own
    fetch_to_end(&base, &url);
    assert_eq!(hits.load(Ordering::SeqCst), 3);
}

/// An a.com iframe under b.com and under c.com and an a.com tab: three cookie jars and
/// three HTTP caches, whatever the request says. Two a.com frames under b.com share.
#[test]
fn iframe_in_two_top_level_sites_is_partitioned() {
    let hits = Arc::new(AtomicUsize::new(0));
    let counter = hits.clone();
    let (_server, cache_url) = make_server(move |_, res| {
        counter.fetch_add(1, Ordering::SeqCst);
        res.headers_mut().insert(
            header::CACHE_CONTROL,
            header::HeaderValue::from_static("max-age=1000"),
        );
        *res.body_mut() = make_body(b"cached".to_vec());
    });
    let dir = TempDir::new().unwrap();
    let base = start(&dir);
    let scope = |top: &str, frame: &str| {
        let scope = ScriptEventLoopId::new();
        base.grant_partition(scope, host(top), host(frame));
        base.scoped_to(scope)
    };
    let tab_a = scope("a.test", "a.test");
    let a_in_b = scope("b.test", "a.test");
    let a_in_b2 = scope("b.test", "a.test");
    let a_in_c = scope("c.test", "a.test");
    let opaque_top = {
        let scope = ScriptEventLoopId::new();
        base.grant_partition(scope, None, host("a.test"));
        base.scoped_to(scope)
    };
    let url = ServoUrl::parse("http://a.test/").unwrap();

    set(&tab_a, &url, "k=tab");
    set(&a_in_b, &url, "k=in_b");
    assert_eq!(get(&tab_a, &url), Some(Some("k=tab".to_owned())));
    assert_eq!(get(&a_in_b, &url), Some(Some("k=in_b".to_owned())));
    assert_eq!(get(&a_in_b2, &url), Some(Some("k=in_b".to_owned())));
    assert_eq!(get(&a_in_c, &url), Some(None));
    assert_eq!(get(&opaque_top, &url), Some(None));
    set(&opaque_top, &url, "k=opaque");
    assert_eq!(get(&a_in_c, &url), Some(None));
    assert_eq!(get(&tab_a, &url), Some(Some("k=tab".to_owned())));

    fetch_to_end(&tab_a, &cache_url);
    assert_eq!(hits.load(Ordering::SeqCst), 1);
    fetch_to_end(&a_in_b, &cache_url);
    assert_eq!(hits.load(Ordering::SeqCst), 2);
    fetch_to_end(&a_in_b2, &cache_url);
    assert_eq!(hits.load(Ordering::SeqCst), 2, "same (top, frame) sites share the cache");
    fetch_to_end(&a_in_c, &cache_url);
    assert_eq!(hits.load(Ordering::SeqCst), 3);
    fetch_to_end(&tab_a, &cache_url);
    assert_eq!(hits.load(Ordering::SeqCst), 3);
}
