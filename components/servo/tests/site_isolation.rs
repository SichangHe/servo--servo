/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Page-level tests of site isolation: which event loop, and which cookies and storage, a
//! document gets, with and without `site_isolation_split_event_loops_by_top_level`.
//!
//! Preferences are global, so run these one per process, as `cargo nextest` does.

mod common;

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::rc::Rc;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use http_body_util::combinators::BoxBody;
use hyper::body::{Bytes, Incoming};
use hyper::{Request as HyperRequest, Response as HyperResponse};
use net::test_util::{Server, make_body, make_server, replace_host_table};
use servo::protocol_handler::ProtocolRegistry;
use servo::{
    CreateNewWebViewRequest, JSValue, LoadStatus, RenderingContext, ServoBuilder, WebView,
    WebViewBuilder, WebViewDelegate,
};
use servo_config::prefs::Preferences;
use url::Url;

use crate::common::{ServoTest, evaluate_javascript};

/// Runs the code that another window asks it to run, and reports results back.
const SCRIPT: &str = "
    window.storageEvents = 0;
    addEventListener('storage', () => storageEvents++);
    addEventListener('message', e => {
        if (e.data.run === undefined) {
            window.result = e.data.result;
            return;
        }
        let result;
        try {
            result = String(eval(e.data.run));
        } catch (error) {
            result = 'throws ' + error.name;
        }
        e.source.postMessage({ result }, '*');
    });";

/// For all kinds of workers: send back what arrives.
const WORKER: &str = "
    const reply = (port, e) => port.postMessage('echo ' + e.data, e.ports);
    if (self.registration) {
        onmessage = e => reply(e.source || e.ports[0], e);
    } else {
        onconnect = e => { const port = e.ports[0]; port.onmessage = m => reply(port, m); };
        onmessage = e => {
            for (const port of e.ports) port.onmessage = m => reply(port, m);
            if (!e.ports.length) reply(self, e);
        };
        new BroadcastChannel('channel').onmessage = e => new BroadcastChannel('replies')
            .postMessage('echo ' + e.data);
    }";

struct Delegate {
    rendering_context: Rc<dyn RenderingContext>,
    popups: RefCell<Vec<WebView>>,
    crashes: Cell<usize>,
}

impl WebViewDelegate for Delegate {
    fn request_create_new(&self, parent_webview: WebView, request: CreateNewWebViewRequest) {
        let popup = request
            .builder(self.rendering_context.clone())
            .delegate(parent_webview.delegate())
            .build();
        self.popups.borrow_mut().push(popup);
    }

    fn notify_crashed(&self, _: WebView, _: String, _: Option<String>) {
        self.crashes.set(self.crashes.get() + 1);
    }
}

struct Browser {
    // Dropped before `servo_test`.
    webview: WebView,
    delegate: Rc<Delegate>,
    port: u16,
    /// `METHOD host/path [cookies]` of each request, in order, and the length of the body if
    /// there is one.
    requests: Arc<Mutex<Vec<String>>>,
    _server: Server,
    servo_test: ServoTest,
}

impl Browser {
    /// Open `http://{host}{path}`. What the server does depends on the path:
    /// - `/embed/x.test/path`: a page with an iframe of `x.test/path`
    /// - `/to/302/x.test/path`: a redirect to `x.test/path` with status 302, setting a cookie
    /// - `/bounce`: a redirect to `/bounce` of `b.test`, or of `a.test` if it is `b.test`
    /// - `/sandbox/`: a page with `Content-Security-Policy: sandbox allow-scripts`
    /// - `/worker.js`: [`WORKER`]
    /// - else: a page without subresources
    fn new(split: bool, host: &str, path: &str) -> Self {
        Self::new_with(split, host, path, |builder, preferences| {
            builder.preferences(preferences)
        })
    }

    fn new_with(
        split: bool,
        host: &str,
        path: &str,
        customize: impl FnOnce(ServoBuilder, Preferences) -> ServoBuilder,
    ) -> Self {
        // First: starting the server initializes the global options, which Servo must do.
        let servo_test = ServoTest::new_with_builder(|builder| {
            let mut preferences = Preferences::default();
            preferences.network_http_proxy_uri = String::new();
            preferences.network_https_proxy_uri = String::new();
            preferences.site_isolation_split_event_loops_by_top_level = split;
            customize(builder, preferences)
        });
        if std::env::var_os("RUST_LOG").is_some() {
            servo_test.servo().setup_logging();
        }

        let ip = "127.0.0.1".parse().unwrap();
        replace_host_table(HashMap::from_iter(
            ["a.test", "b.test", "www.b.test", "c.test", "d.test"]
                .map(|host| (host.to_string(), ip)),
        ));
        let requests = Arc::new(Mutex::new(Vec::new()));
        let log = requests.clone();
        let (server, url) = make_server(
            move |request: HyperRequest<Incoming>,
                  response: &mut HyperResponse<BoxBody<Bytes, hyper::Error>>| {
                let host = request.headers()["host"].to_str().unwrap();
                let (host, port) = host.split_once(':').unwrap();
                let path = request.uri().path();
                let cookies = request
                    .headers()
                    .get("cookie")
                    .map_or("", |cookies| cookies.to_str().unwrap());
                if path != "/favicon.ico" {
                    let length = request
                        .headers()
                        .get("content-length")
                        .map_or(String::new(), |length| {
                            format!(" {}", length.to_str().unwrap())
                        });
                    log.lock().unwrap().push(format!(
                        "{} {host}{path} [{cookies}]{length}",
                        request.method()
                    ));
                }
                let absolute = |target: &str| {
                    let (host, path) = target.split_once('/').unwrap_or((target, ""));
                    format!("http://{host}:{port}/{path}")
                };

                let headers = response.headers_mut();
                headers.insert("content-type", "text/html".parse().unwrap());
                if let Some(redirect) = path.strip_prefix("/to/") {
                    let (status, target) = redirect.split_once('/').unwrap();
                    headers.insert("location", absolute(target).parse().unwrap());
                    headers.insert("set-cookie", "hop=1; path=/".parse().unwrap());
                    *response.status_mut() = status.parse().unwrap();
                    return;
                }
                if path == "/bounce" {
                    let target = if host == "b.test" { "a.test" } else { "b.test" };
                    let target = absolute(&format!("{target}/bounce"));
                    headers.insert("location", target.parse().unwrap());
                    *response.status_mut() = "302".parse().unwrap();
                    return;
                }
                if path == "/worker.js" {
                    headers.insert("content-type", "text/javascript".parse().unwrap());
                    *response.body_mut() = make_body(WORKER.as_bytes().to_vec());
                    return;
                }
                let mut text = String::new();
                if path == "/sandbox/" {
                    // More than one chunk.
                    text = "a".repeat(1 << 20);
                    headers.insert(
                        "content-security-policy",
                        "sandbox allow-scripts".parse().unwrap(),
                    );
                }
                let iframe = match path.strip_prefix("/embed/") {
                    Some(frame) => format!("<iframe src='{}'></iframe>", absolute(frame)),
                    None => String::new(),
                };
                *response.body_mut() = make_body(
                    format!(
                        "<!DOCTYPE html><title>page</title><script>{SCRIPT}</script>{iframe}{text}"
                    )
                    .into_bytes(),
                );
            },
        );
        let port = url.port().unwrap();

        let delegate = Rc::new(Delegate {
            rendering_context: servo_test.rendering_context.clone(),
            popups: Default::default(),
            crashes: Default::default(),
        });
        let webview = WebViewBuilder::new(servo_test.servo(), servo_test.rendering_context.clone())
            .delegate(delegate.clone())
            .url(Url::parse(&format!("http://{host}:{port}{path}")).unwrap())
            .build();
        let browser = Self {
            webview,
            delegate,
            port,
            requests,
            _server: server,
            servo_test,
        };
        browser.wait_for("load", || {
            browser.webview.load_status() == LoadStatus::Complete
        });
        browser
    }

    fn wait_for(&self, what: &str, condition: impl Fn() -> bool) {
        let start = Instant::now();
        self.servo_test.spin(|| {
            assert!(
                start.elapsed() < Duration::from_secs(30),
                "timed out waiting for {what}"
            );
            !condition()
        });
    }

    fn eval(&self, webview: &WebView, script: &str) -> String {
        let script = format!("String({script})");
        match evaluate_javascript(&self.servo_test, webview.clone(), script) {
            Ok(JSValue::String(value)) => value,
            other => panic!("unexpected result: {other:?}"),
        }
    }

    /// Have the window that `target` names in `webview` run `script`, by postMessage.
    fn eval_in(&self, webview: &WebView, target: &str, script: &str) -> String {
        let message = format!("{{ run: {script:?} }}");
        self.eval(
            webview,
            &format!("(window.result = 'pending', {target}.postMessage({message}, '*'))"),
        );
        self.wait_for(script, || self.eval(webview, "window.result") != "pending");
        self.eval(webview, "window.result")
    }

    /// Have the page open a popup of `host`.
    fn open_popup(&self, host: &str) -> WebView {
        let url = format!("http://{host}:{}/", self.port);
        assert_ne!(
            self.eval(
                &self.webview,
                &format!("window.popup = window.open('{url}')")
            ),
            "null"
        );
        let popup = self.delegate.popups.borrow().last().cloned().unwrap();
        // The WebView can report the new URL while the initial about:blank is still active.
        self.wait_for("popup", || {
            self.eval(&popup, "document.URL + document.readyState") == format!("{url}complete")
        });
        popup
    }

    /// Go to `http://{url}` and wait until `http://{last}` has loaded.
    fn go(&self, url: &str, last: &str) {
        self.wait_for_page(last, || {
            let (host, path) = url.split_once('/').unwrap();
            let url = format!("http://{host}:{}/{path}", self.port);
            self.webview.load(Url::parse(&url).unwrap());
        });
    }

    /// Do `navigate` and wait until `http://{last}` has loaded.
    fn wait_for_page(&self, last: &str, navigate: impl FnOnce()) {
        self.eval(&self.webview, "window.left = true");
        navigate();
        let (host, path) = last.split_once('/').unwrap();
        let expected = format!("undefinedhttp://{host}:{}/{path}complete", self.port);
        let script = "window.left + document.URL + document.readyState";
        self.wait_for(last, || {
            // There is no document while a discarded one is reloaded.
            let state = evaluate_javascript(&self.servo_test, self.webview.clone(), script);
            matches!(state, Ok(JSValue::String(state)) if state == expected) &&
                self.webview.load_status() == LoadStatus::Complete
        });
    }

    /// The requests since the last call.
    fn requests(&self) -> Vec<String> {
        std::mem::take(&mut *self.requests.lock().unwrap())
    }

    fn finish(self) {
        assert_eq!(self.delegate.crashes.get(), 0);
        self.delegate.popups.borrow_mut().clear();
    }
}

/// b.test has an a.test iframe and opens an a.test popup: same browsing context group, same
/// origin, two top-level sites.
fn iframe_and_popup_of_same_site(split: bool) {
    let browser = Browser::new(split, "b.test", "/embed/a.test");
    let page = &browser.webview;
    let popup = &browser.open_popup("a.test");
    browser.eval(popup, "document.title = 'popup'");

    // Direct access to each other's window: possible only in the same event loop.
    let title = browser.eval(
        popup,
        "(() => { try { return opener[0].document.title } catch (e) { return e.name } })()",
    );
    assert_eq!(title, if split { "SecurityError" } else { "page" });

    // Finding the popup by its name. If it is not found, that would open another popup.
    browser.eval(popup, "window.name = 'pop'");
    assert_eq!(
        browser.eval_in(
            page,
            "frames[0]",
            "(window.open('', 'pop') || {document}).document.title"
        ),
        if split { "page" } else { "popup" }
    );
    assert_eq!(browser.delegate.popups.borrow().len(), 1);

    // Storage is partitioned either way, but only split loops do not hear of the other one's.
    browser.eval_in(page, "frames[0]", "localStorage.setItem('key', 'iframe')");
    assert_eq!(browser.eval(popup, "localStorage.getItem('key')"), "null");
    browser.eval(popup, "localStorage.setItem('key', 'popup')");
    assert_eq!(
        browser.eval_in(
            page,
            "frames[0]",
            "localStorage.getItem('key') + storageEvents"
        ),
        if split { "iframe0" } else { "iframe1" }
    );
    browser.finish();
}

#[test]
fn iframe_and_popup_of_same_site_share_event_loop_by_default() {
    iframe_and_popup_of_same_site(false);
}

#[test]
fn iframe_and_popup_of_same_site_are_split() {
    iframe_and_popup_of_same_site(true);
}

/// The initial about:blank document of a popup is in the opener's event loop but in the
/// partition of its own top-level site, so a third-party iframe cannot have one.
#[test]
fn third_party_popup_is_blocked_when_split() {
    let browser = Browser::new(true, "b.test", "/embed/a.test");
    let page = &browser.webview;
    for script in [
        "window.open('')",
        "window.open(location.href)",
        "window.open('', '', 'noopener')",
    ] {
        assert_eq!(browser.eval_in(page, "frames[0]", script), "null");
    }
    assert!(browser.delegate.popups.borrow().is_empty());
    browser.finish();
}

#[test]
fn third_party_popup_opens_by_default() {
    let browser = Browser::new(false, "b.test", "/embed/a.test");
    assert_ne!(
        browser.eval_in(&browser.webview, "frames[0]", "window.open('')"),
        "null"
    );
    assert_eq!(browser.delegate.popups.borrow().len(), 1);
    browser.finish();
}

/// What works either way: a first-party popup, its storage and opener, and
/// `document.domain` between frames of one page.
fn first_party_access(split: bool) {
    let browser = Browser::new(split, "www.b.test", "/embed/b.test");
    let page = &browser.webview;
    browser.eval(page, "document.cookie = 'c=1; path=/'");
    assert_eq!(browser.eval(page, "document.cookie"), "c=1");
    browser.eval(page, "sessionStorage.setItem('key', 'cloned')");
    browser.eval(page, "window.blank = window.open('')");
    assert_eq!(
        browser.eval(page, "blank.sessionStorage.getItem('key') + blank.origin"),
        format!("clonedhttp://www.b.test:{}", browser.port)
    );
    let popup = &browser.open_popup("www.b.test");
    assert_eq!(
        browser.eval(
            popup,
            "opener.document.title + sessionStorage.getItem('key') + document.cookie"
        ),
        "pageclonedc=1"
    );
    assert_eq!(browser.eval(page, "popup.document.title"), "page");

    browser.eval(page, "document.domain = 'b.test'");
    browser.eval_in(page, "frames[0]", "document.domain = 'b.test'");
    assert_eq!(
        browser.eval_in(page, "frames[0]", "parent.document.title"),
        "page"
    );
    browser.finish();
}

#[test]
fn first_party_access_works_by_default() {
    first_party_access(false);
}

#[test]
fn first_party_access_works_when_split() {
    first_party_access(true);
}

const READ: &str = "[document.cookie, localStorage.getItem('key'), sessionStorage.getItem('key')]";

fn write(value: &str) -> String {
    format!(
        "(document.cookie = 'key={value}; path=/', localStorage.setItem('key', '{value}'), \
         sessionStorage.setItem('key', '{value}'))"
    )
}

/// A page reached by a redirect from another site has the cookies and storage of its own site,
/// and each request on the way has those of the site it goes to.
fn redirected_page(split: bool) {
    // The first load of a new WebView is redirected, too.
    let browser = Browser::new(split, "a.test", "/to/302/c.test/");
    let page = &browser.webview;
    assert_eq!(
        browser.requests(),
        ["GET a.test/to/302/c.test/ []", "GET c.test/ []"]
    );
    browser.eval(page, &write("1"));
    browser.go("c.test/", "c.test/");
    assert_eq!(browser.eval(page, READ), "key=1,1,1");
    browser.eval(page, &write("2"));
    browser.go("b.test/", "b.test/");
    browser.requests();

    browser.go(
        "a.test/to/307/b.test/to/302/a.test/to/301/c.test/",
        "c.test/",
    );
    assert_eq!(
        browser.requests(),
        [
            "GET a.test/to/307/b.test/to/302/a.test/to/301/c.test/ [hop=1]",
            "GET b.test/to/302/a.test/to/301/c.test/ []",
            "GET a.test/to/301/c.test/ [hop=1]",
            "GET c.test/ [key=2]",
        ]
    );
    assert_eq!(browser.eval(page, READ), "key=2,2,2");
    // Within the page's site.
    browser.go("a.test/to/302/www.b.test/to/302/b.test/", "b.test/");
    assert_eq!(browser.eval(page, READ), "hop=1,,");
    browser.finish();
}

#[test]
fn redirected_page_by_default() {
    redirected_page(false);
}

#[test]
fn redirected_page_when_split() {
    redirected_page(true);
}

/// The same for an iframe: it has the storage of its site under the page's site.
fn redirected_iframe(split: bool) {
    let browser = Browser::new(split, "c.test", "/");
    let page = &browser.webview;
    browser.eval(page, &write("top"));
    browser.go("b.test/embed/c.test/", "b.test/embed/c.test/");
    assert_eq!(browser.eval_in(page, "frames[0]", READ), ",,");
    browser.eval_in(page, "frames[0]", &write("frame"));
    browser.requests();

    let embed = "b.test/embed/a.test/to/302/c.test/";
    browser.go(embed, embed);
    assert_eq!(
        browser.requests(),
        [
            "GET b.test/embed/a.test/to/302/c.test/ []",
            "GET a.test/to/302/c.test/ []",
            "GET c.test/ [key=frame]",
        ]
    );
    assert_eq!(
        browser.eval_in(page, "frames[0]", READ),
        "key=frame,frame,frame"
    );

    // The iframe navigates itself, into the site of the page.
    let url = format!("http://a.test:{}/to/302/b.test/", browser.port);
    browser.eval(
        page,
        "(document.title = 'embedder', document.querySelector('iframe').onload = \
         () => window.loaded = frames[0].document.URL)",
    );
    browser.eval_in(page, "frames[0]", &format!("location.href = '{url}'"));
    let expected = format!("http://b.test:{}/", browser.port);
    browser.wait_for("iframe", || browser.eval(page, "window.loaded") == expected);
    assert_eq!(
        browser.requests(),
        ["GET a.test/to/302/b.test/ [hop=1]", "GET b.test/ []"]
    );
    assert_eq!(
        browser.eval(page, "frames[0].parent.document.title"),
        "embedder"
    );
    browser.finish();
}

#[test]
fn redirected_iframe_by_default() {
    redirected_iframe(false);
}

#[test]
fn redirected_iframe_when_split() {
    redirected_iframe(true);
}

/// A redirect to another site neither repeats a `POST` nor loses its body.
fn redirected_post(split: bool) {
    let browser = Browser::new(split, "d.test", "/");
    let page = &browser.webview;
    let post = |url: &str| {
        browser.requests();
        browser.wait_for_page("c.test/", || {
            let (host, path) = url.split_once('/').unwrap();
            let url = format!("http://{host}:{}/{path}", browser.port);
            browser.eval(
                page,
                &format!(
                    "(() => {{ const form = document.createElement('form'); \
                     form.method = 'post'; form.action = '{url}'; \
                     form.innerHTML = '<input name=a value=12345>'; \
                     document.documentElement.append(form); form.submit() }})()"
                ),
            );
        });
        browser.requests()
    };
    assert_eq!(
        post("a.test/to/307/b.test/to/308/c.test/"),
        [
            "POST a.test/to/307/b.test/to/308/c.test/ [] 7",
            "POST b.test/to/308/c.test/ [] 7",
            "POST c.test/ [] 7",
        ]
    );
    // Once a redirect has made it a `GET`, later ones do not bring the body back.
    assert_eq!(
        post("a.test/to/303/b.test/to/307/c.test/"),
        [
            "POST a.test/to/303/b.test/to/307/c.test/ [hop=1] 7",
            "GET b.test/to/307/c.test/ [hop=1]",
            "GET c.test/ []",
        ]
    );
    assert_eq!(
        post("b.test/to/302/www.b.test/to/307/b.test/to/307/c.test/"),
        [
            "POST b.test/to/302/www.b.test/to/307/b.test/to/307/c.test/ [hop=1] 7",
            "GET www.b.test/to/307/b.test/to/307/c.test/ []",
            "GET b.test/to/307/c.test/ [hop=1]",
            "GET c.test/ []",
        ]
    );
    // One history entry each.
    assert_eq!(browser.eval(page, "history.length"), "4");
    browser.finish();
}

#[test]
fn redirected_post_by_default() {
    redirected_post(false);
}

#[test]
fn redirected_post_when_split() {
    redirected_post(true);
}

/// Going back to a discarded document requests the URL that the redirects ended at, without
/// repeating the `POST`.
#[test]
fn history_entry_of_redirected_post() {
    let browser = Browser::new_with(true, "d.test", "/", |builder, mut preferences| {
        // Discard all inactive documents.
        preferences.session_history_max_length = 0;
        builder.preferences(preferences)
    });
    let page = &browser.webview;
    // Followed by another pipeline, and by the same one.
    for host in ["a.test", "c.test"] {
        browser.wait_for_page("c.test/", || {
            let url = format!("http://{host}:{}/to/303/c.test/", browser.port);
            browser.eval(
                page,
                &format!(
                    "(() => {{ const form = document.createElement('form'); \
                     form.method = 'post'; form.action = '{url}'; \
                     document.documentElement.append(form); form.submit() }})()"
                ),
            );
        });
        browser.go("d.test/", "d.test/");
        browser.requests();
        browser.wait_for_page("c.test/", || {
            page.go_back(1);
        });
        let requests = browser.requests();
        assert_eq!(requests.len(), 1, "{requests:?}");
        assert!(requests[0].starts_with("GET c.test/ "), "{requests:?}");
    }
    browser.finish();
}

/// Redirecting forever between two sites stops after 20 requests, as within one site.
#[test]
fn redirects_across_sites_are_limited() {
    let browser = Browser::new(true, "c.test", "/");
    browser.requests();
    let url = format!("http://a.test:{}/bounce", browser.port);
    browser.webview.load(Url::parse(&url).unwrap());
    browser.wait_for("redirects", || browser.requests.lock().unwrap().len() >= 20);
    let start = Instant::now();
    browser.wait_for("more redirects", || {
        start.elapsed() > Duration::from_millis(500)
    });
    assert_eq!(browser.requests().len(), 20);
    browser.finish();
}

/// A page that handles a protocol has the cookies and storage of its own site.
#[test]
fn protocol_handler_page() {
    // The handler's URL must be known before Servo starts, so before its server does.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let handler = format!("http://c.test:{}/", listener.local_addr().unwrap().port());
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let _ = stream.read(&mut [0; 4096]);
            let _ = stream.write_all(
                b"HTTP/1.1 200 OK\r\nContent-Type: text/html\r\nConnection: close\r\n\r\nhandler",
            );
        }
    });

    let browser = Browser::new_with(true, "c.test", "/", |builder, preferences| {
        let mut registry = ProtocolRegistry::with_internal_protocols();
        let url = format!("{handler}%s");
        assert!(
            registry
                .register_page_content_handler("web+test".to_owned(), url)
                .is_ok()
        );
        builder.preferences(preferences).protocol_registry(registry)
    });
    let page = &browser.webview;
    browser.eval(page, "document.cookie = 'key=1; path=/'");
    page.load(Url::parse("web+test:hello").unwrap());
    let expected = format!("{handler}hello,handler");
    browser.wait_for("handler", || {
        browser.eval(page, "[document.URL, document.body.textContent]") == expected
    });
    assert_eq!(browser.eval(page, READ), "key=1,,");
    browser.finish();
}

/// A document sandboxed by its response does not have the cookies of its site, and the
/// response is not requested again to get there.
fn sandboxed_response(split: bool) {
    let browser = Browser::new(split, "c.test", "/");
    let page = &browser.webview;
    browser.eval(page, "document.cookie = 'key=1; path=/'");
    let fetch = "fetch('/image', { mode: 'no-cors', credentials: 'include' }).then(\
                 () => window.fetched = true, () => window.fetched = true)";
    let describe = "[origin, document.URL, document.body.textContent.length]";
    let expected = format!("null,http://c.test:{}/sandbox/,{}", browser.port, 1 << 20);

    for url in ["c.test/sandbox/", "a.test/to/302/c.test/sandbox/"] {
        browser.requests();
        browser.go(url, "c.test/sandbox/");
        assert_eq!(
            browser.requests().last().unwrap(),
            "GET c.test/sandbox/ [key=1]"
        );
        assert_eq!(browser.eval(page, describe), expected);
        browser.eval(page, fetch);
        browser.wait_for("fetch", || browser.eval(page, "window.fetched") == "true");
        assert_eq!(browser.requests(), ["GET c.test/image []"]);
    }

    let embed = "c.test/embed/c.test/sandbox/";
    browser.go(embed, embed);
    assert_eq!(
        browser.requests(),
        [
            "GET c.test/embed/c.test/sandbox/ [key=1]",
            "GET c.test/sandbox/ [key=1]"
        ]
    );
    assert_eq!(browser.eval_in(page, "frames[0]", describe), expected);
    browser.eval_in(page, "frames[0]", fetch);
    browser.wait_for("fetch", || {
        browser.eval_in(page, "frames[0]", "window.fetched") == "true"
    });
    assert_eq!(browser.requests(), ["GET c.test/image []"]);

    // Its site is unaffected.
    browser.go("c.test/", "c.test/");
    assert_eq!(browser.eval(page, "document.cookie"), "key=1");
    browser.finish();
}

#[test]
fn sandboxed_response_by_default() {
    sandboxed_response(false);
}

#[test]
fn sandboxed_response_when_split() {
    sandboxed_response(true);
}

/// What workers and ports do in the name of their documents still works, also between event
/// loops.
fn workers_and_ports(split: bool) {
    let browser = Browser::new(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    browser.eval(
        page,
        "(() => {
            window.replies = [];
            window.listen = (name, target) => target.addEventListener('message', e =>
                replies.push(name + ' ' + e.data));
            new BroadcastChannel('replies').onmessage = e => replies.push('broadcast ' + e.data);

            window.worker = new Worker('/worker.js');
            listen('worker', worker);
            window.shared = new SharedWorker('/worker.js');
            listen('shared', shared.port);
            shared.port.start();

            // Ports to a dedicated and a shared worker, and to an event loop of another site.
            window.toWorker = new MessageChannel();
            listen('worker port', toWorker.port1);
            window.toFrame = new MessageChannel();
            listen('frame port', toFrame.port1);
            toWorker.port1.start();
            toFrame.port1.start();
        })()",
    );
    browser.eval_in(
        page,
        "frames[0]",
        "(() => {
            addEventListener('message', e => {
                if (e.data.port)
                    e.data.port.onmessage = m => e.data.port.postMessage('echo ' + m.data);
            });
        })()",
    );
    browser.eval(
        page,
        "(() => {
            worker.postMessage(1);
            shared.port.postMessage(2);
            worker.postMessage(0, [toWorker.port2]);
            toWorker.port1.postMessage(3);
            frames[0].postMessage({ port: toFrame.port2 }, '*', [toFrame.port2]);
            toFrame.port1.postMessage(4);
        })()",
    );
    let has = |reply: &str| browser.eval(page, &format!("replies.includes('{reply}')")) == "true";
    for reply in [
        "worker echo 1",
        "shared echo 2",
        "worker port echo 3",
        "frame port echo 4",
    ] {
        browser.wait_for(reply, || has(reply));
    }
    // The workers run now, so they listen to the channel.
    browser.eval(page, "new BroadcastChannel('channel').postMessage(5)");
    browser.wait_for("broadcast", || {
        browser.eval(page, "replies.filter(r => r == 'broadcast echo 5').length") == "2"
    });
    // Window proxies of another event loop.
    assert_eq!(
        browser.eval_in(page, "frames[0]", "parent.length + '' + top.length"),
        "11"
    );
    // Session history is about documents, not event loops.
    browser.eval(page, "history.pushState(1, '', '/pushed')");
    browser.eval(page, "history.replaceState(2, '', '/replaced')");
    assert_eq!(browser.eval(page, "history.state + history.length"), "4");
    browser.eval(page, "history.back()");
    browser.wait_for("back", || {
        browser.eval(page, "location.pathname") == "/embed/b.test"
    });
    browser.finish();
}

#[test]
fn workers_and_ports_by_default() {
    workers_and_ports(false);
}

#[test]
fn workers_and_ports_when_split() {
    workers_and_ports(true);
}

/// The iframe of b.test behaves as if its event loop were compromised: it sends messages in the
/// name of the a.test page around it.
fn forged_messages(split: bool, kind: &str) {
    let browser = Browser::new_with(
        split,
        "a.test",
        "/embed/b.test",
        |builder, mut preferences| {
            preferences.dom_testbinding_enabled = true;
            builder.preferences(preferences)
        },
    );
    let page = &browser.webview;
    let forge = |id: &str, host: &str, as_victim: bool| {
        let url = format!("http://{host}:{}/forged", browser.port);
        browser.eval_in(
            page,
            "frames[0]",
            &format!(
                "new TestBinding().forgeConstellationMessages('{kind}', '{id}', '{url}', \
                 {as_victim})"
            ),
        );
    };
    browser.eval(
        page,
        "(() => {
            window.received = [];
            addEventListener('message', e => {
                if (typeof e.data == 'number') received.push(e.data);
            });
            const broadcast = new BroadcastChannel('channel');
            broadcast.onmessage = e => received.push('broadcast ' + e.data);
            window.worker = new Worker('/worker.js');
            window.channel = new MessageChannel();
            channel.port1.onmessage = e => received.push(e.data);
            worker.postMessage(0, [channel.port2]);
            channel.port1.postMessage('before');
        })()",
    );
    browser.wait_for("port", || {
        browser.eval(page, "received.join()") == "echo before"
    });
    browser.requests();

    let victim = browser.eval(page, "new TestBinding().pipelineId");
    let frame = browser.eval_in(page, "frames[0]", "new TestBinding().pipelineId");
    assert_ne!(victim, frame);
    let url = page.url();
    let length = browser.eval(page, "history.length");
    for as_victim in [true, false] {
        forge(&victim, "a.test", as_victim);
    }

    // The page has no part in a new navigation, did not get a message, and works as before.
    browser.eval(page, "channel.port1.postMessage('after')");
    browser.wait_for("port", || {
        browser
            .eval(page, "received.join()")
            .ends_with("echo after")
    });
    assert_eq!(
        browser.eval(page, "received.join()"),
        "echo before,echo after"
    );
    assert_eq!(page.url(), url);
    assert_eq!(browser.eval(page, "history.length"), length);
    assert_eq!(browser.eval_in(page, "frames[0]", "parent.length"), "1");
    assert_eq!(browser.requests(), Vec::<String>::new());

    // The same messages do have an effect if they name the sender's own pipeline.
    match kind {
        "post" => {
            forge(&frame, "b.test", false);
            browser.wait_for("own message", || {
                browser.eval(page, "received.slice(2).join()") == "1,2"
            });
        },
        "navigate" => {
            let navigate = "new TestBinding().forgeConstellationMessages('navigate', \
                            new TestBinding().pipelineId, location.origin + '/own', false)";
            browser.eval_in(page, "frames[0]", navigate);
            browser.wait_for("own navigation", || {
                !browser.requests.lock().unwrap().is_empty()
            });
            assert_eq!(browser.requests(), ["GET b.test/own []"]);
        },
        _ => {},
    }
    browser.finish();
}

#[test]
fn forged_navigations_are_refused() {
    forged_messages(false, "navigate");
}

#[test]
fn forged_navigations_are_refused_when_split() {
    forged_messages(true, "navigate");
}

#[test]
fn forged_document_state_is_refused() {
    forged_messages(false, "state");
}

#[test]
fn forged_document_state_is_refused_when_split() {
    forged_messages(true, "state");
}

#[test]
fn forged_exits_are_refused() {
    forged_messages(false, "exit");
}

#[test]
fn forged_exits_are_refused_when_split() {
    forged_messages(true, "exit");
}

#[test]
fn forged_posts_are_refused() {
    forged_messages(false, "post");
}

#[test]
fn forged_posts_are_refused_when_split() {
    forged_messages(true, "post");
}

#[test]
fn forged_port_messages_are_refused() {
    forged_messages(false, "ports");
}

#[test]
fn forged_port_messages_are_refused_when_split() {
    forged_messages(true, "ports");
}

/// The iframe of another site navigates itself: the constellation passes that on to the event
/// loop of the parent, which then asks for it in the name of the iframe's document.
fn iframe_navigates_itself(split: bool) {
    let browser = Browser::new(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    browser.requests();
    browser.eval_in(page, "frames[0]", "(location.href = '/next', 1)");
    browser.wait_for("navigation", || {
        !browser.requests.lock().unwrap().is_empty()
    });
    assert_eq!(browser.requests(), ["GET b.test/next []"]);
    browser.wait_for("next page", || {
        browser.eval(
            page,
            "(frames[0].postMessage({ run: 'location.pathname' }, '*'), result)",
        ) == "/next"
    });
    browser.finish();
}

#[test]
fn iframe_navigates_itself_by_default() {
    iframe_navigates_itself(false);
}

#[test]
fn iframe_navigates_itself_when_split() {
    iframe_navigates_itself(true);
}

/// Service workers have their own sender, too. They need a trustworthy origin.
#[test]
fn service_worker_messages() {
    let browser = Browser::new_with(true, "127.0.0.1", "/", |builder, mut preferences| {
        preferences.dom_serviceworker_enabled = true;
        // This is how scripts get a storage key.
        preferences.dom_indexeddb_enabled = true;
        builder.preferences(preferences)
    });
    let page = &browser.webview;
    browser.eval(
        page,
        "(() => {
            window.replies = [];
            navigator.serviceWorker.onmessage = e => {
                replies.push(e.data);
                for (const port of e.ports) port.postMessage('through returned port');
            };
            window.channel = new MessageChannel();
            channel.port1.onmessage = e => replies.push(e.data);
            navigator.serviceWorker.register('/worker.js').then(registration => {
                const worker = registration.installing || registration.waiting
                    || registration.active;
                worker.postMessage('hello', [channel.port2]);
            }, error => replies.push(String(error)));
        })()",
    );
    browser.wait_for("service worker", || {
        browser.eval(page, "replies.length") == "2"
    });
    assert_eq!(
        browser.eval(page, "replies.join()"),
        "echo hello,through returned port"
    );
    browser.finish();
}
