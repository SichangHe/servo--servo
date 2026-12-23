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
use net_traits::request::{CredentialsMode, Referrer, RequestBuilder};
use net_traits::{FetchChannels, FetchResponseMsg};
use servo_base::generic_channel::GenericCallback;
use servo_base::id::TEST_PIPELINE_ID;

use cookie::Cookie;
use hyper_serde::Serde;
use net::connector::CACertificates;
use net::cookie::ServoCookie;
use net::cookie_storage::CookieStorage;
use net::partition::{PartitionKey, file_stem, script_may_send};
use net::protocols::ProtocolRegistry;
use net::resource_thread::new_core_resource_thread;
use net_traits::pub_domains::registered_domain_name;
use net_traits::{CookieOperationId, CookieSource, CoreResourceMsg, ResourceThreads};
use profile_traits::mem::ProfilerChan as MemProfilerChan;
use profile_traits::time::ProfilerChan;
use servo_base::generic_channel::{self, GenericSender};
use servo_base::id::ScriptEventLoopId;
use servo_url::{Host, ImmutableOrigin, ServoUrl};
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
    // another site cannot even ask about a.test's URL
    assert_eq!(get(&tb, &url), None);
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
    set(&ta, &url_b, "k=w"); // refused
    let b = ScriptEventLoopId::new();
    base.grant_event_loop(b, host("b.test"));
    let tb = base.scoped_to(b);
    assert_eq!(get(&tb, &url_b), Some(None));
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
        site: None,
        document: None,
        reads_files: false,
    }));
    assert!(!script_may_send(&CoreResourceMsg::ScopeClosed(
        ScriptEventLoopId::new()
    )));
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
    assert!(file_stem(&PartitionKey::Opaque(ScriptEventLoopId::new())).is_none());
}

fn fetch_to_end(t: &ResourceThreads, url: &UrlWithBlobClaim) {
    let request = RequestBuilder::new(None, url.clone(), Referrer::NoReferrer)
        .method(Method::GET)
        .destination(Destination::None)
        // Scopes of any site may act for an opaque origin.
        .origin(ImmutableOrigin::new_opaque())
        .pipeline_id(Some(TEST_PIPELINE_ID))
        .credentials_mode(CredentialsMode::Include)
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
    let (ta2, tb) = (base.scoped_to(a2), base.scoped_to(b));
    fetch_to_end(&ta2, &url);
    assert_eq!(hits.load(Ordering::SeqCst), 1);
    // other partition: must go to the network
    fetch_to_end(&tb, &url);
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
    assert_eq!(get(&opaque_top, &url), None);
    set(&opaque_top, &url, "k=opaque");
    assert_eq!(get(&a_in_c, &url), Some(None));
    assert_eq!(get(&tab_a, &url), Some(Some("k=tab".to_owned())));

    fetch_to_end(&tab_a, &cache_url);
    assert_eq!(hits.load(Ordering::SeqCst), 1);
    fetch_to_end(&a_in_b, &cache_url);
    assert_eq!(hits.load(Ordering::SeqCst), 2);
    fetch_to_end(&a_in_b2, &cache_url);
    assert_eq!(
        hits.load(Ordering::SeqCst),
        2,
        "same (top, frame) sites share the cache"
    );
    fetch_to_end(&a_in_c, &cache_url);
    assert_eq!(hits.load(Ordering::SeqCst), 3);
    fetch_to_end(&tab_a, &cache_url);
    assert_eq!(hits.load(Ordering::SeqCst), 3);
}

fn exit(t: &ResourceThreads) {
    let (s, r) = generic_channel::oneshot().unwrap();
    t.core_thread.send(CoreResourceMsg::Exit(s)).unwrap();
    r.recv().unwrap();
}

fn files(directory: &std::path::Path) -> Vec<String> {
    let entries = std::fs::read_dir(directory).into_iter().flatten();
    entries
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect()
}

/// Clearing after a restart also clears what no page has loaded yet.
#[test]
fn clearing_after_a_restart_covers_partitions_on_disk() {
    let dir = TempDir::new().unwrap();
    let url_a = ServoUrl::parse("http://a.test/").unwrap();
    let url_b = ServoUrl::parse("http://b.test/").unwrap();
    let year = "; max-age=30000000";
    let scope = |base: &ResourceThreads, top: &str, site: &str| {
        let scope = ScriptEventLoopId::new();
        base.grant_partition(scope, host(top), host(site));
        base.scoped_to(scope)
    };
    let store = || {
        let base = start(&dir);
        set(
            &scope(&base, "a.test", "a.test"),
            &url_a,
            &format!("k=a{year}"),
        );
        set(
            &scope(&base, "b.test", "a.test"),
            &url_a,
            &format!("k=a_in_b{year}"),
        );
        set(
            &scope(&base, "b.test", "b.test"),
            &url_b,
            &format!("k=b{year}"),
        );
        exit(&base);
    };
    let check = |clear: &dyn Fn(&ResourceThreads), left: [Option<&str>; 3]| {
        let read = |base: &ResourceThreads| {
            [("a.test", &url_a), ("b.test", &url_a), ("b.test", &url_b)].map(|(top, url)| {
                let site = url.host_str().unwrap();
                get(&scope(base, top, site), url).unwrap()
            })
        };
        let left = left.map(|cookie| cookie.map(str::to_owned));
        store();
        let base = start(&dir);
        clear(&base);
        // Not only in this session: the next one must not find them either, even if this one
        // crashes.
        assert_eq!(read(&start(&dir)), left);
        assert_eq!(read(&base), left);
        exit(&base);
        assert_eq!(read(&start(&dir)), left);
    };

    check(&|_| {}, [Some("k=a"), Some("k=a_in_b"), Some("k=b")]);
    check(
        &|base| {
            assert_eq!(base.cookies().len(), 2);
            base.clear_cookies_for_sites(&["a.test"]);
        },
        [None, None, Some("k=b")],
    );
    check(&|base| base.clear_cookies(), [None, None, None]);

    // Likewise the disk cache.
    let partitions = dir.path().join("partitions");
    assert_eq!(files(&partitions).len(), 3);
    let base = start(&dir);
    base.clear_cache();
    assert_eq!(files(&partitions), Vec::<String>::new());
}

/// A new event loop with a document of `site` under `top`.
fn page(base: &ResourceThreads, top: &str, site: &str) -> ResourceThreads {
    let scope = ScriptEventLoopId::new();
    base.grant_partition(scope, host(top), host(site));
    base.scoped_to(scope)
}

/// A cookie that the embedder sets reaches pages of its site in their own tab, now and after a
/// restart, but not the site's frames in other pages.
#[test]
fn cookies_of_the_embedder_reach_pages() {
    let dir = TempDir::new().unwrap();
    let url = ServoUrl::parse("http://www.a.test/").unwrap();
    let base = start(&dir);
    let tab = page(&base, "a.test", "a.test");
    let cookie = |name: &str| {
        Cookie::build((name.to_owned(), "1"))
            .max_age(cookie::time::Duration::days(1))
            .build()
    };
    base.set_cookie_for_url_sync(url.clone(), cookie("sync"), CookieSource::HTTP);
    let id = CookieOperationId(1);
    base.set_cookie_for_url_async(id, url.clone(), cookie("async"), CookieSource::HTTP);
    base.set_cookie_for_url(url.clone(), cookie("silent"), CookieSource::HTTP);

    let all = Some(Some("sync=1; async=1; silent=1".to_owned()));
    assert_eq!(get(&tab, &url), all);
    assert_eq!(get(&page(&base, "b.test", "a.test"), &url), Some(None));
    let names = |base: &ResourceThreads| {
        let cookies = base.cookies_for_url(url.clone(), CookieSource::HTTP);
        let names = cookies.iter().map(|cookie| cookie.name().to_owned());
        names.collect::<Vec<_>>()
    };
    assert_eq!(names(&base), ["sync", "async", "silent"]);
    exit(&base);

    let base = start(&dir);
    // Also before a page of the site is open.
    assert_eq!(names(&base), ["sync", "async", "silent"]);
    assert_eq!(get(&page(&base, "a.test", "a.test"), &url), all);
    assert_eq!(get(&page(&base, "b.test", "a.test"), &url), Some(None));
}

/// The cookies of a profile from before partitioning go to the first-party partitions, once.
#[test]
fn old_cookies_move_to_first_party_partitions() {
    let dir = TempDir::new().unwrap();
    let old_file = dir.path().join("cookie_jar.json");
    let write_old = |cookies: &[(&str, &str)]| {
        let mut jar = CookieStorage::new(150);
        for (url, cookie) in cookies {
            let url = ServoUrl::parse(url).unwrap();
            let cookie = ServoCookie::from_cookie_string(cookie, &url, CookieSource::HTTP);
            jar.push(cookie.unwrap(), &url, CookieSource::HTTP);
        }
        servo_base::write_json_to_file(&jar, dir.path(), "cookie_jar.json");
    };
    let read = |base: &ResourceThreads, top: &str, url: &str| {
        let url = ServoUrl::parse(url).unwrap();
        let site = registered_domain_name(&url);
        let scope = ScriptEventLoopId::new();
        let top = if top.is_empty() {
            site.clone()
        } else {
            host(top)
        };
        base.grant_partition(scope, top, site);
        get(&base.scoped_to(scope), &url).expect("refused")
    };
    let some = |cookies: &str| Some(cookies.to_owned());

    // One partition has a newer version of a cookie already.
    let base = start(&dir);
    let url_a = ServoUrl::parse("http://www.a.test/").unwrap();
    set(&page(&base, "a.test", "a.test"), &url_a, "login=new");
    exit(&base);
    write_old(&[
        ("http://www.a.test/", "login=old; max-age=1000"),
        ("http://www.a.test/", "theme=dark; domain=a.test"),
        ("http://b.test/", "login=b; max-age=1000"),
        ("http://127.0.0.1/", "login=v4"),
        ("http://[::1]/", "login=v6"),
    ]);

    // The first start moves them, also if nobody shuts down, and the others find them.
    for last in [false, false, true] {
        let base = start(&dir);
        let cookies = read(&base, "", "http://www.a.test/").unwrap();
        assert!(cookies.contains("login=new") && cookies.contains("theme=dark"));
        assert!(!cookies.contains("old"));
        assert_eq!(read(&base, "", "http://a.test/"), some("theme=dark"));
        assert_eq!(read(&base, "", "http://b.test/"), some("login=b"));
        assert_eq!(read(&base, "", "http://127.0.0.1/"), some("login=v4"));
        assert_eq!(read(&base, "", "http://[::1]/"), some("login=v6"));
        // They were not made for frames in other pages.
        assert_eq!(read(&base, "b.test", "http://www.a.test/"), None);
        assert!(!old_file.exists());
        if last {
            base.clear_cookies();
        }
        exit(&base);
        assert!(!old_file.exists());
    }
    // Nothing comes back.
    let base = start(&dir);
    assert_eq!(read(&base, "", "http://www.a.test/"), None);
    assert_eq!(read(&base, "", "http://b.test/"), None);
}

/// The HSTS list and HTTP logins of a partition outlive a restart, and stay in the partition.
#[test]
fn partitions_keep_hsts_and_logins() {
    let dir = TempDir::new().unwrap();
    let base = start(&dir);
    let grant = |base: &ResourceThreads, site: &str| {
        let scope = ScriptEventLoopId::new();
        base.grant_event_loop(scope, host(site));
        base.scoped_to(scope)
    };
    let (hits, seen) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
    let (counter, authorized) = (hits.clone(), seen.clone());
    let (_server, url) = make_server(move |request, response| {
        counter.fetch_add(1, Ordering::SeqCst);
        if request.headers().contains_key(header::AUTHORIZATION) {
            authorized.fetch_add(1, Ordering::SeqCst);
        }
        *response.body_mut() = make_body(b"page".to_vec());
    });
    // Use the partition, so that it is there, and end the session.
    fetch_to_end(&grant(&base, "a.test"), &url);
    exit(&base);
    assert_eq!(
        (hits.load(Ordering::SeqCst), seen.load(Ordering::SeqCst)),
        (1, 0)
    );

    // What a login leaves behind.
    let file = "auth_cache_site_a.test.json";
    assert!(files(dir.path()).contains(&file.to_owned()));
    assert!(files(dir.path()).contains(&"hsts_list_site_a.test.json".to_owned()));
    let login = format!(
        r#"{{"version":1,"entries":{{"{}":{{"user_name":"user","password":"secret"}}}}}}"#,
        url.origin().ascii_serialization()
    );
    std::fs::write(dir.path().join(file), login).unwrap();
    let base = start(&dir);
    fetch_to_end(&grant(&base, "a.test"), &url);
    assert_eq!(seen.load(Ordering::SeqCst), 1, "login forgotten");
    fetch_to_end(&grant(&base, "b.test"), &url);
    assert_eq!(
        seen.load(Ordering::SeqCst),
        1,
        "login of another partition used"
    );
}

/// A sandboxed document has network state of its own, which goes away with it.
#[test]
fn opaque_partitions_are_forgotten() {
    let dir = TempDir::new().unwrap();
    let base = start(&dir);
    let threads = || std::fs::read_dir("/proc/self/task").map(Iterator::count);
    let before = threads();
    let scopes: Vec<_> = (0..200)
        .map(|_| {
            let scope = ScriptEventLoopId::new();
            base.grant_partition(scope, None, None);
            base.scoped_to(scope)
        })
        .collect();
    let url = ServoUrl::parse("http://a.test/").unwrap();
    assert!(scopes.iter().all(|scope| get(scope, &url).is_none()));
    if let (Ok(before), Ok(after)) = (before, threads()) {
        assert!(after < before + 100, "{before} threads, then {after}");
    }
    // A scope whose senders are gone is unknown, also if somebody finds out its id.
    let scope = ScriptEventLoopId::new();
    base.grant_event_loop(scope, host("a.test"));
    let first = base.scoped_to(scope);
    let copy = first.clone();
    drop(first);
    assert_eq!(get(&copy, &url), Some(None));
    drop(copy);
    assert_eq!(get(&base.scoped_to(scope), &url), None);
}
