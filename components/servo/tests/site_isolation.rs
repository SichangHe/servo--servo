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
    CreateNewWebViewRequest, JSValue, JavaScriptEvaluationError, LoadStatus, RenderingContext,
    ServoBuilder, WebView, WebViewBuilder, WebViewDelegate,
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

    fn notify_new_frame_ready(&self, webview: WebView) {
        webview.paint();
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
    /// - `/embed-sandboxed/x.test/path`: the same, but with `sandbox=allow-scripts`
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
                    None => match path.strip_prefix("/embed-sandboxed/") {
                        Some(frame) => format!(
                            "<iframe sandbox='allow-scripts' src='{}'></iframe>",
                            absolute(frame)
                        ),
                        None => String::new(),
                    },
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
        // In between, there can be no document.
        self.wait_for("popup", || {
            self.evaluate_now(&popup, "document.URL + document.readyState") ==
                Ok(JSValue::String(format!("{url}complete")))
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
        self.evaluate_now(&self.webview, "window.left = true")
            .unwrap();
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

    /// Like [`Self::new`], but with `TestBinding`, which can do what a compromised event loop can.
    fn with_attacks(split: bool, host: &str, path: &str) -> Self {
        Self::new_with(split, host, path, |builder, mut preferences| {
            preferences.dom_testbinding_enabled = true;
            // This is how scripts get a storage key, and the Cache API.
            preferences.dom_indexeddb_enabled = true;
            preferences.dom_serviceworker_enabled = true;
            builder.preferences(preferences)
        })
    }

    /// Script for one of the attacks in `components/script/dom/testing/attacks.rs`.
    fn attack(&self, kind: &str, url: &str, argument: &str) -> String {
        let url = match url.split_once('/') {
            Some((host, path)) if host.contains('.') => {
                format!("http://{host}:{}/{path}", self.port)
            },
            _ => url.to_owned(),
        };
        format!("new TestBinding().attack({kind:?}, {url:?}, {argument:?})")
    }

    /// Give what should not happen some time to happen.
    fn settle(&self) {
        let start = Instant::now();
        self.servo_test
            .spin(|| start.elapsed() < Duration::from_secs(2));
    }

    /// Like `evaluate_javascript`, but does not wait until the page is loaded. If the browser
    /// refuses a navigation whose document already started to load, that never happens.
    fn evaluate_now(
        &self,
        page: &WebView,
        script: &str,
    ) -> Result<JSValue, JavaScriptEvaluationError> {
        let result = Rc::new(RefCell::new(None));
        let callback_result = result.clone();
        page.evaluate_javascript(script, move |value| {
            *callback_result.borrow_mut() = Some(value)
        });
        self.servo_test.spin(|| result.borrow().is_none());
        result.take().expect("no result")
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

/// Tests with the split preference off and on.
macro_rules! by_default_and_split {
    ($function:ident, $by_default:ident, $when_split:ident) => {
        #[test]
        fn $by_default() {
            $function(false);
        }

        #[test]
        fn $when_split() {
            $function(true);
        }
    };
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

    // Storage is partitioned either way, and neither hears of the other one's.
    browser.eval_in(page, "frames[0]", "localStorage.setItem('key', 'iframe')");
    assert_eq!(browser.eval(popup, "localStorage.getItem('key')"), "null");
    browser.eval(popup, "localStorage.setItem('key', 'popup')");
    assert_eq!(
        browser.eval_in(
            page,
            "frames[0]",
            "localStorage.getItem('key') + storageEvents"
        ),
        "iframe0"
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
    // Before the page is loaded, it can have no body.
    browser.wait_for("handler", || {
        let script = "String([document.URL, document.body.textContent])";
        browser.evaluate_now(page, script) == Ok(JSValue::String(expected.clone()))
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
            // Its own pipeline as the creator, but the origin or referrer of the page. Then its
            // own origin, but the page as the creator, and the referrer that goes with it.
            for (kind, creator) in [
                ("navigate", &frame),
                ("navigate-with-referrer", &frame),
                ("navigate-with-referrer", &victim),
            ] {
                let forge = format!(
                    "new TestBinding().forgeConstellationMessages('{kind}', '{creator}', \
                     'http://a.test:{}/forged', false)",
                    browser.port
                );
                browser.eval_in(page, "frames[0]", &forge);
            }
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

/// An event loop of b.test asks for a document of a.test, or of its own site, but with content
/// that it made up. Such a document must not get what belongs to a.test.
fn made_up_documents(split: bool) {
    let browser = Browser::with_attacks(split, "a.test", "/");
    let page = &browser.webview;
    browser.eval(
        page,
        "(document.cookie = 'secret=1; path=/', localStorage.secret = 1)",
    );
    // Such a document may run, but only with the origin of its author.
    let is_stolen =
        |text: &str| text.contains("stolen crash") || text.contains("stolen http://a.test");
    let stolen = || {
        let script = "document.title + ' ' + document.body.textContent";
        match browser.evaluate_now(page, script) {
            Ok(JSValue::String(text)) => is_stolen(&text),
            _ => false,
        }
    };
    let html = "<title>none</title><body><script>document.title = 'stolen ' + self.origin; \
                parent.postMessage('stolen ' + self.origin, '*')</script>";

    let mut failures = Vec::new();
    // The last page is of a.test, but sandboxed by its server.
    for url in ["b.test/", "b.test/embed/b.test", "a.test/sandbox/"] {
        for kind in [
            "javascript-result",
            "javascript-result-redirected",
            "crash-page",
            "srcdoc",
            "javascript-result-in-iframe",
        ] {
            if kind == "javascript-result-in-iframe" && !url.contains("embed") {
                continue;
            }
            browser.go(url, url);
            browser.eval(
                page,
                "(() => { window.received = []; addEventListener('message', e => \
                    received.push(String(e.data))) })()",
            );
            browser.requests();
            let target = if kind == "crash-page" {
                "stolen crash"
            } else {
                html
            };
            browser.eval(page, &browser.attack(kind, "a.test/", target));
            browser.settle();
            if stolen() {
                failures.push(format!("{url}: {kind}"));
                continue;
            }
            let received = browser.evaluate_now(page, "String(window.received)");
            if matches!(&received, Ok(JSValue::String(text)) if is_stolen(text)) {
                failures.push(format!("{url}: {kind}, {received:?}"));
            }
        }
    }
    assert!(failures.is_empty(), "run as another site: {failures:#?}");

    // The result of a `javascript:` URL still replaces the document that ran it.
    browser.go("a.test/embed/a.test", "a.test/embed/a.test");
    for (window, setup) in [("frames[0]", "frames[0].location"), ("window", "location")] {
        browser.eval(
            page,
            &format!(
                "({setup} = 'javascript:\"<title>new</title>\" + (window.x = document.cookie)', 1)"
            ),
        );
        let script = format!(
            "{window}.document.title + {window}.document.body.textContent + \
             {window}.document.cookie + {window}.localStorage.secret"
        );
        browser.wait_for("result of a javascript: URL", || {
            matches!(
                evaluate_javascript(&browser.servo_test, page.clone(), script.clone()),
                Ok(JSValue::String(text)) if text == "newsecret=1secret=11"
            )
        });
    }
    browser.finish();
}

by_default_and_split!(
    made_up_documents,
    made_up_documents_are_refused,
    made_up_documents_are_refused_when_split
);

/// What an event loop of b.test can read from the network thread.
fn fetches_of_other_sites(split: bool) {
    let directory = std::env::temp_dir().join(format!("servo-isolation-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let file = directory.join("local.txt");
    std::fs::write(&file, "local secret").unwrap();
    let file = Url::from_file_path(&file).unwrap().to_string();

    let browser = Browser::with_attacks(split, "b.test", "/");
    let page = &browser.webview;
    let read = |kind: &str, url: &str| browser.eval(page, &browser.attack(kind, url, ""));
    let own = read("fetch-navigate", "b.test/");
    assert!(own.contains("<title>page"), "{own}");
    let mut failures = Vec::new();
    for (kind, url) in [
        ("fetch-navigate", file.as_str()),
        ("fetch-no-cors", &file),
        ("fetch-same-origin", &file),
        ("fetch-navigate", "a.test/"),
        ("fetch-same-origin", "a.test/"),
        ("fetch-websocket", "a.test/"),
        ("fetch-navigate-follow", "b.test/to/302/a.test/"),
        ("select-file", &file),
    ] {
        browser.requests();
        let answer = read(kind, url);
        if answer.contains("local secret") ||
            answer.contains("<title>page") ||
            answer.contains("local.txt")
        {
            failures.push(format!("{kind} {url}"));
        }
        if !browser.requests().is_empty() {
            failures.push(format!("{kind} {url} sent a request"));
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
    std::fs::remove_dir_all(&directory).unwrap();
    browser.finish();
}

by_default_and_split!(
    fetches_of_other_sites,
    fetches_of_other_sites_are_refused,
    fetches_of_other_sites_are_refused_when_split
);

/// IndexedDB, Cache API and client storage of another origin. Only secure contexts have caches.
fn storage_of_other_sites(split: bool) {
    let browser = Browser::with_attacks(split, "127.0.0.1", "/");
    let page = &browser.webview;
    let create = "(() => {
        window.created = 0;
        const request = indexedDB.open('private');
        request.onsuccess = () => { request.result.close(); created++ };
        caches.open('private').then(() => created++);
    })()";
    browser.eval(page, create);
    browser.wait_for("storage", || browser.eval(page, "created") == "2");
    let ask = |kind: &str| browser.eval(page, &browser.attack(kind, "127.0.0.1/", "private"));
    assert_eq!(ask("cache-names"), "private");
    assert_eq!(ask("databases"), "private");

    browser.go("b.test/", "b.test/");
    assert_eq!(ask("cache-names"), "no answer");
    assert_eq!(ask("databases"), "no answer");
    assert_eq!(ask("storage-bottle"), "no answer");
    assert_eq!(ask("database-paths"), "");
    browser.finish();
}

by_default_and_split!(
    storage_of_other_sites,
    storage_of_other_sites_is_refused,
    storage_of_other_sites_is_refused_when_split
);

/// A posted message reaches the event loop of the target only if the target has the origin that
/// the sender asks for.
fn posts_to_another_origin(split: bool) {
    let browser = Browser::with_attacks(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    let notes = || browser.eval_in(page, "frames[0]", &browser.attack("notes", "b.test/", ""));
    let post = |origin: &str| {
        let script = format!("frames[0].postMessage('token for {origin}', '{origin}')");
        browser.eval(page, &script);
    };
    let own = format!("http://b.test:{}", browser.port);
    let others = [
        format!("http://a.test:{}", browser.port),
        "http://b.test:1".to_owned(),
        format!("https://b.test:{}", browser.port),
    ];
    others.iter().for_each(|origin| post(origin));
    post(&own);
    post("*");
    let notes = notes();
    for origin in &others {
        assert!(!notes.contains(&format!("token for {origin}")), "{notes}");
    }
    assert!(notes.contains(&format!("token for {own}")), "{notes}");
    assert!(notes.contains("token for *"), "{notes}");
    browser.finish();
}

by_default_and_split!(
    posts_to_another_origin,
    posts_to_another_origin_are_refused,
    posts_to_another_origin_are_refused_when_split
);

/// The page around an iframe of another site must not learn where the iframe goes.
fn navigations_of_other_sites(split: bool) {
    let browser = Browser::with_attacks(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    browser.requests();
    browser.eval_in(
        page,
        "frames[0]",
        "(() => {
            const form = document.createElement('form');
            form.method = 'post';
            form.action = '/next?token=1';
            document.body.append(form);
            form.submit();
        })()",
    );
    browser.wait_for("navigation", || {
        !browser.requests.lock().unwrap().is_empty()
    });
    assert_eq!(browser.requests(), ["POST b.test/next [] 0"]);
    let notes = browser.eval(page, &browser.attack("notes", "a.test/", ""));
    assert!(!notes.contains("token"), "{notes}");
    browser.finish();
}

by_default_and_split!(
    navigations_of_other_sites,
    navigations_of_other_sites_are_hidden,
    navigations_of_other_sites_are_hidden_when_split
);

/// An iframe of b.test navigates itself to a document that would get its origin from the
/// a.test page around it.
fn srcdoc_from_an_iframe(split: bool) {
    let browser = Browser::with_attacks(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    let own_loop = browser.attack("loop", "a.test/", "");
    let html = format!(
        "<script>onmessage = e => e.source.postMessage({{ result: {own_loop} }}, '*')</script>"
    );
    for kind in ["srcdoc", "srcdoc-without-origin"] {
        let attack = browser.attack(kind, "about:srcdoc", &html);
        browser.eval_in(page, "frames[0]", &attack);
        browser.settle();
        assert_eq!(browser.delegate.crashes.get(), 0);
        let page_loop = browser.eval(page, &own_loop);
        assert_ne!(browser.eval_in(page, "frames[0]", &own_loop), page_loop);
    }
    browser.finish();
}

by_default_and_split!(
    srcdoc_from_an_iframe,
    srcdoc_from_an_iframe_is_refused,
    srcdoc_from_an_iframe_is_refused_when_split
);

/// A sandboxed document has an opaque origin, so it cannot act for that of its URL.
fn sandboxed_document_as_its_url(split: bool) {
    let browser = Browser::with_attacks(split, "a.test", "/embed-sandboxed/a.test");
    let page = &browser.webview;
    browser.eval(
        page,
        "(() => {
            window.received = [];
            new BroadcastChannel('channel').onmessage = e => received.push(e.data);
        })()",
    );
    let frame = browser.eval_in(page, "frames[0]", "new TestBinding().pipelineId");
    let forge = format!(
        "new TestBinding().forgeConstellationMessages('post', '{frame}', 'http://a.test:{}/', false)",
        browser.port
    );
    browser.eval_in(page, "frames[0]", &forge);
    let attack = browser.attack("storage-event", "a.test/embed-sandboxed/a.test", "1");
    browser.eval_in(page, "frames[0]", &attack);
    browser.settle();
    assert_eq!(browser.eval(page, "received.join()"), "");
    assert_eq!(browser.eval(page, "storageEvents"), "0");
    browser.finish();
}

by_default_and_split!(
    sandboxed_document_as_its_url,
    sandboxed_document_cannot_act_as_its_url,
    sandboxed_document_cannot_act_as_its_url_when_split
);

/// Memory reports contain the URLs of all open documents.
fn memory_report(split: bool) {
    let browser = Browser::with_attacks(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    let attack = browser.attack("memory-report", "b.test/", "");
    browser.eval_in(page, "frames[0]", &attack);
    browser.settle();
    let result = browser.attack("memory-report-result", "b.test/", "");
    let report = browser.eval_in(page, "frames[0]", &result);
    assert!(!report.contains("a.test"), "{report}");
    browser.finish();
}

by_default_and_split!(
    memory_report,
    memory_report_is_refused,
    memory_report_is_refused_when_split
);

/// The page around an iframe of another site must not change where the iframe goes, or repeat
/// it. The event loop of that page is asked to pass such navigations on.
fn rewritten_navigations(split: bool) {
    let browser = Browser::with_attacks(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    let victim = browser.eval_in(page, "frames[0]", "new TestBinding().pipelineId");
    let attack = browser.attack("rewrite-next-navigation", "b.test/forged", &victim);
    browser.eval(page, &attack);
    browser.requests();
    browser.eval_in(
        page,
        "frames[0]",
        "(() => {
            const form = document.createElement('form');
            form.method = 'post';
            form.action = '/next';
            document.body.append(form);
            form.submit();
        })()",
    );
    browser.wait_for("navigation", || {
        !browser.requests.lock().unwrap().is_empty()
    });
    browser.settle();
    assert_eq!(browser.requests(), ["POST b.test/next [] 0"]);
    browser.finish();
}

by_default_and_split!(
    rewritten_navigations,
    rewritten_navigations_are_refused,
    rewritten_navigations_are_refused_when_split
);

/// What is drawn on canvases of another site in the same tab.
fn canvases_of_other_sites(split: bool) {
    let browser = Browser::with_attacks(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    let has_webgl = browser.eval(
        page,
        "(() => {
            const context = document.createElement('canvas').getContext('2d');
            context.fillStyle = 'rgb(0, 255, 0)';
            context.fillRect(0, 0, 300, 150);
            const gl = document.createElement('canvas')
                .getContext('webgl', { preserveDrawingBuffer: true });
            if (!gl) return false;
            gl.clearColor(0, 1, 0, 1);
            gl.clear(gl.COLOR_BUFFER_BIT);
            // This also has the commands so far sent.
            context.getImageData(0, 0, 1, 1);
            window.contexts = [context, gl];
            return true;
        })()",
    );
    let green = "[0, 255, 0, 255]";
    let mut kinds = vec!["read-canvases"];
    if has_webgl == "true" {
        kinds.push("read-webgl");
    } else {
        eprintln!("No WebGL here, so that part is not tested");
    }
    let mut failures = Vec::new();
    for kind in kinds {
        let attack = browser.attack(kind, "b.test/", "");
        let own = browser.eval(page, &attack);
        assert!(own.contains(green), "{kind} does not work: {own}");
        if browser.eval_in(page, "frames[0]", &attack).contains(green) {
            failures.push(kind);
        }
    }
    assert!(failures.is_empty(), "read by another site: {failures:?}");
    browser.finish();
}

by_default_and_split!(
    canvases_of_other_sites,
    canvases_of_other_sites_are_hidden,
    canvases_of_other_sites_are_hidden_when_split
);

/// An iframe of another site must not change what the user sees of the page around it.
fn display_of_other_sites(split: bool) {
    let browser = Browser::with_attacks(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    browser.eval(
        page,
        "(() => {
            document.body.style.background = 'rgb(0, 0, 255)';
            const canvas = document.createElement('canvas');
            document.body.prepend(canvas);
            const context = canvas.getContext('2d');
            context.fillStyle = 'rgb(0, 255, 0)';
            context.fillRect(0, 0, 300, 150);
        })()",
    );
    let screenshot = || {
        let result = Rc::new(RefCell::new(None));
        let callback_result = result.clone();
        page.take_screenshot(None, move |image| {
            *callback_result.borrow_mut() = Some(image.expect("no screenshot").into_raw());
        });
        let start = Instant::now();
        browser
            .servo_test
            .spin(|| result.borrow().is_none() && start.elapsed() < Duration::from_secs(10));
        // A document without a display list has none.
        result.take().unwrap_or_default()
    };
    let count = |image: &[u8], color: [u8; 4]| {
        image
            .chunks_exact(4)
            .filter(|pixel| **pixel == color)
            .count()
    };
    let before = screenshot();
    for color in [[0, 0, 255, 255], [0, 255, 0, 255]] {
        assert!(count(&before, color) > 1000, "{color:?} is missing");
    }

    let victim = browser.eval(page, "new TestBinding().pipelineId");
    let mut failures = Vec::new();
    for kind in ["page-title", "delete-images", "blank-document"] {
        let attack = browser.attack(kind, "b.test/", &victim);
        browser.eval_in(page, "frames[0]", &attack);
        browser.settle();
        if page.page_title().as_deref() != Some("page") {
            failures.push(format!("{kind} changed the title"));
        }
        if screenshot() != before {
            failures.push(format!("{kind} changed the picture"));
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
    browser.finish();
}

by_default_and_split!(
    display_of_other_sites,
    display_of_other_sites_is_unchanged,
    display_of_other_sites_is_unchanged_when_split
);

/// What one document of an event loop writes, the next one to ask sees: requests of different
/// documents are not reordered on the way to the network thread.
fn cookies_of_frames_in_order(split: bool) {
    let browser = Browser::new(split, "a.test", "/embed/a.test");
    let missed = browser.eval(
        &browser.webview,
        "(() => {
            let missed = 0;
            for (let i = 0; i < 2000; i++) {
                frames[0].document.cookie = `x=${i}`;
                if (document.cookie !== `x=${i}`) missed++;
            }
            return missed;
        })()",
    );
    assert_eq!(missed, "0");
    browser.finish();
}

by_default_and_split!(
    cookies_of_frames_in_order,
    cookies_of_frames_are_in_order,
    cookies_of_frames_are_in_order_when_split
);

/// Documents need no threads of their own.
#[cfg(target_os = "linux")]
fn threads_of_iframes(split: bool) {
    let browser = Browser::new(split, "a.test", "/");
    let page = &browser.webview;
    let add_iframes = |total: usize| {
        let script = format!(
            "(() => {{
                window.loaded ||= 0;
                for (let i = document.querySelectorAll('iframe').length; i < {total}; i++) {{
                    const iframe = document.createElement('iframe');
                    iframe.src = '/frame';
                    iframe.onload = () => loaded++;
                    document.body.append(iframe);
                }}
            }})()"
        );
        browser.eval(page, &script);
        browser.wait_for("iframes", || {
            browser.evaluate_now(page, "String(window.loaded)") ==
                Ok(JSValue::String(total.to_string()))
        });
        std::fs::read_dir("/proc/self/task").unwrap().count()
    };
    // The first ones can fill thread pools.
    let before = add_iframes(20);
    let after = add_iframes(80);
    assert!(after < before + 30, "from {before} to {after} threads");
    browser.finish();
}

#[cfg(target_os = "linux")]
by_default_and_split!(
    threads_of_iframes,
    iframes_have_no_threads,
    iframes_have_no_threads_when_split
);

/// Popups that a sandboxed iframe opens and navigates, by script or by a link. By the HTML
/// standard, they are sandboxed unless the iframe has `allow-popups-to-escape-sandbox`.
fn popups_of_sandboxed_iframe(sandbox: &str, escapes: bool) {
    let browser = Browser::new(false, "a.test", "/");
    let page = &browser.webview;
    let port = browser.port;
    browser.eval(
        page,
        &format!(
            "(() => {{
                const iframe = document.createElement('iframe');
                iframe.sandbox = '{sandbox}';
                iframe.src = 'http://b.test:{port}/frame';
                iframe.onload = () => window.loaded = true;
                document.body.append(iframe);
            }})()"
        ),
    );
    browser.wait_for("iframe", || browser.eval(page, "window.loaded") == "true");
    assert_eq!(browser.eval_in(page, "frames[0]", "origin"), "null");

    let by_script = "(window.popup = open(), popup.location.href = URL, 1)";
    let by_link = "(() => {
        const link = document.createElement('a');
        link.href = URL;
        link.target = '_blank';
        link.rel = 'opener';
        document.body.append(link);
        link.click();
    })()";
    let mut failures = Vec::new();
    for (kind, script) in [("script", by_script), ("link", by_link)] {
        for host in ["b.test", "c.test"] {
            let url = format!("http://{host}:{port}/{kind}");
            let popups = browser.delegate.popups.borrow().len();
            browser.eval_in(
                page,
                "frames[0]",
                &script.replace("URL", &format!("'{url}'")),
            );
            browser.wait_for("popup", || browser.delegate.popups.borrow().len() > popups);
            let popup = browser.delegate.popups.borrow().last().cloned().unwrap();
            let state = |url: &str| {
                let expected = Ok(JSValue::String(format!("{url}complete")));
                browser.evaluate_now(&popup, "document.URL + document.readyState") == expected
            };
            browser.wait_for(&url, || state(&url));
            let origin = |host: &str| match escapes {
                true => format!("http://{host}:{port}"),
                false => "null".to_string(),
            };
            let describe = "[origin, !!opener]";
            let actual = browser.eval(&popup, describe);
            if actual != format!("{},true", origin(host)) {
                failures.push(format!("{url}: {actual}"));
            }

            // The sandbox is that of the popup, whatever it navigates to.
            let next = format!("http://d.test:{port}/next");
            browser.eval(&popup, &format!("(location.href = '{next}', 1)"));
            browser.wait_for(&next, || state(&next));
            let actual = browser.eval(&popup, describe);
            if actual != format!("{},true", origin("d.test")) {
                failures.push(format!("{url}, then {next}: {actual}"));
            }
        }
    }
    assert!(failures.is_empty(), "wrong origins: {failures:#?}");
    browser.finish();
}

#[test]
fn popups_that_may_escape_sandbox() {
    popups_of_sandboxed_iframe(
        "allow-scripts allow-popups allow-popups-to-escape-sandbox",
        true,
    );
}

#[test]
fn popups_stay_sandboxed() {
    popups_of_sandboxed_iframe("allow-scripts allow-popups", false);
}

/// Only an iframe element can load about:srcdoc. Others get an opaque page, not that of the
/// document around the iframe or their own, and the iframe gets its load event.
fn navigation_to_srcdoc(split: bool) {
    let browser = Browser::new(split, "a.test", "/embed/b.test");
    let page = &browser.webview;
    browser.eval(
        page,
        "(window.loads = 0, document.querySelector('iframe').onload = () => loads++)",
    );
    browser.eval_in(page, "frames[0]", "(location.href = 'about:srcdoc', 1)");
    browser.wait_for("load event", || browser.eval(page, "loads") == "1");
    let access = "(() => { try { return frames[0].document.URL } catch (e) { return e.name } })()";
    assert_eq!(browser.eval(page, access), "SecurityError");

    // The iframe itself still can, also after that.
    browser.eval(
        page,
        "(document.querySelector('iframe').srcdoc = '<title>text</title>', 1)",
    );
    browser.wait_for("srcdoc", || browser.eval(page, "loads") == "2");
    assert_eq!(browser.eval(page, "frames[0].document.title"), "text");
    browser.finish();
}

by_default_and_split!(
    navigation_to_srcdoc,
    navigation_to_srcdoc_is_opaque,
    navigation_to_srcdoc_is_opaque_when_split
);
