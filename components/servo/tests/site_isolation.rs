/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Page-level tests of the preference `site_isolation_split_event_loops_by_top_level`.
//!
//! Preferences are global, so run these one per process, as `cargo nextest` does.

mod common;

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;
use std::time::{Duration, Instant};

use http_body_util::combinators::BoxBody;
use hyper::body::{Bytes, Incoming};
use hyper::{Request as HyperRequest, Response as HyperResponse};
use net::test_util::{Server, make_body, make_server, replace_host_table};
use servo::{
    CreateNewWebViewRequest, JSValue, LoadStatus, RenderingContext, WebView, WebViewBuilder,
    WebViewDelegate,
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
    _server: Server,
    servo_test: ServoTest,
}

impl Browser {
    /// Open `http://{host}{path}`. The path `/embed/x.test` is a page with an iframe of x.test.
    fn new(split: bool, host: &str, path: &str) -> Self {
        // First: starting the server initializes the global options, which Servo must do.
        let servo_test = ServoTest::new_with_builder(|builder| {
            let mut preferences = Preferences::default();
            preferences.network_http_proxy_uri = String::new();
            preferences.network_https_proxy_uri = String::new();
            preferences.site_isolation_split_event_loops_by_top_level = split;
            builder.preferences(preferences)
        });

        let ip = "127.0.0.1".parse().unwrap();
        replace_host_table(HashMap::from_iter(
            ["a.test", "b.test", "www.b.test"].map(|host| (host.to_string(), ip)),
        ));
        let (server, url) = make_server(
            |request: HyperRequest<Incoming>,
             response: &mut HyperResponse<BoxBody<Bytes, hyper::Error>>| {
                let host = request.headers()["host"].to_str().unwrap();
                let (_, port) = host.split_once(':').unwrap();
                let iframe = match request.uri().path().strip_prefix("/embed/") {
                    Some(frame) => format!("<iframe src='http://{frame}:{port}/'></iframe>"),
                    None => String::new(),
                };
                response
                    .headers_mut()
                    .insert("content-type", "text/html".parse().unwrap());
                *response.body_mut() = make_body(
                    format!("<!DOCTYPE html><title>page</title><script>{SCRIPT}</script>{iframe}")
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
