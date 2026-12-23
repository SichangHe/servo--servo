/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

use dom_struct::dom_struct;
use js::context::{JSContext, NoGC};
use profile_traits::generic_channel;
use script_bindings::reflector::{Reflector, reflect_dom_object};
use serde::{Deserialize, Serialize};
use servo_base::generic_channel::{GenericSend, GenericSender};
use servo_base::id::WebViewId;
use servo_constellation_traits::ScriptToConstellationMessage;
use servo_url::{ImmutableOrigin, ServoUrl};
use storage_traits::webstorage_thread::{WebStorageThreadMsg, WebStorageType};

use crate::dom::bindings::codegen::Bindings::StorageBinding::StorageMethods;
use crate::dom::bindings::error::{Error, ErrorResult};
use crate::dom::bindings::inheritance::Castable;
use crate::dom::bindings::refcounted::Trusted;
use crate::dom::bindings::reflector::DomGlobal;
use crate::dom::bindings::root::DomRoot;
use crate::dom::bindings::str::DOMString;
use crate::dom::event::{Event, EventBubbles, EventCancelable};
use crate::dom::storageevent::StorageEvent;
use crate::dom::window::Window;

#[dom_struct]
pub(crate) struct Storage {
    reflector_: Reflector,
    #[no_trace]
    storage_type: WebStorageType,
}

impl Storage {
    fn new_inherited(storage_type: WebStorageType) -> Storage {
        Storage {
            reflector_: Reflector::new(),
            storage_type,
        }
    }

    pub(crate) fn new(
        cx: &mut JSContext,
        global: &Window,
        storage_type: WebStorageType,
    ) -> DomRoot<Storage> {
        reflect_dom_object(cx, Box::new(Storage::new_inherited(storage_type)), global)
    }

    fn webview_id(&self) -> WebViewId {
        self.global().as_window().window_proxy().webview_id()
    }

    fn get_url(&self) -> ServoUrl {
        self.global().get_url()
    }

    fn get_immutable_origin(&self) -> ImmutableOrigin {
        self.global().origin().immutable().clone()
    }

    /// Ask the storage thread. `None` if it refuses because this event loop may not access the
    /// storage, or if it is gone.
    fn request<T: for<'de> Deserialize<'de> + Serialize>(
        &self,
        message: impl FnOnce(
            GenericSender<T>,
            WebStorageType,
            WebViewId,
            ImmutableOrigin,
        ) -> WebStorageThreadMsg,
    ) -> Option<T> {
        let (sender, receiver) =
            generic_channel::channel(self.global().time_profiler_chan().clone())?;
        let message = message(
            sender,
            self.storage_type,
            self.webview_id(),
            self.get_immutable_origin(),
        );
        GenericSend::send(self.global().storage_threads(), message).ok()?;
        receiver.recv().ok()
    }
}

impl StorageMethods<crate::DomTypeHolder> for Storage {
    /// <https://html.spec.whatwg.org/multipage/#dom-storage-length>
    fn Length(&self) -> u32 {
        self.request(WebStorageThreadMsg::Length).unwrap_or(0) as u32
    }

    /// <https://html.spec.whatwg.org/multipage/#dom-storage-key>
    fn Key(&self, index: u32) -> Option<DOMString> {
        self.request(|sender, storage_type, webview_id, origin| {
            WebStorageThreadMsg::Key(sender, storage_type, webview_id, origin, index)
        })?
        .map(DOMString::from)
    }

    /// <https://html.spec.whatwg.org/multipage/#dom-storage-getitem>
    fn GetItem(&self, name: DOMString) -> Option<DOMString> {
        let name = String::from(name);
        self.request(|sender, storage_type, webview_id, origin| {
            WebStorageThreadMsg::GetItem(sender, storage_type, webview_id, origin, name)
        })?
        .map(DOMString::from)
    }

    /// <https://html.spec.whatwg.org/multipage/#dom-storage-setitem>
    fn SetItem(&self, name: DOMString, value: DOMString) -> ErrorResult {
        let name = String::from(name);
        let value = String::from(value);
        let result = self.request(|sender, storage_type, webview_id, origin| {
            WebStorageThreadMsg::SetItem(
                sender,
                storage_type,
                webview_id,
                origin,
                name.clone(),
                value.clone(),
            )
        });
        match result {
            None => Err(Error::Security(Some("Storage is not accessible".into()))),
            Some(Err(_)) => Err(Error::QuotaExceeded {
                quota: None,
                requested: None,
            }),
            Some(Ok((changed, old_value))) => {
                if changed {
                    self.broadcast_change_notification(Some(name), old_value, Some(value));
                }
                Ok(())
            },
        }
    }

    /// <https://html.spec.whatwg.org/multipage/#dom-storage-removeitem>
    fn RemoveItem(&self, name: DOMString) {
        let name = String::from(name);
        let old_value = self.request(|sender, storage_type, webview_id, origin| {
            WebStorageThreadMsg::RemoveItem(sender, storage_type, webview_id, origin, name.clone())
        });
        if let Some(Some(old_value)) = old_value {
            self.broadcast_change_notification(Some(name), Some(old_value), None);
        }
    }

    /// <https://html.spec.whatwg.org/multipage/#dom-storage-clear>
    fn Clear(&self) {
        if self.request(WebStorageThreadMsg::Clear) == Some(true) {
            self.broadcast_change_notification(None, None, None);
        }
    }

    /// <https://html.spec.whatwg.org/multipage/#the-storage-interface:supported-property-names>
    fn SupportedPropertyNames(&self, _: &NoGC) -> Vec<DOMString> {
        self.request(WebStorageThreadMsg::Keys)
            .unwrap_or_default()
            .into_iter()
            .map(DOMString::from)
            .collect()
    }

    // check-tidy: no specs after this line
    fn NamedGetter(&self, name: DOMString) -> Option<DOMString> {
        self.GetItem(name)
    }

    fn NamedSetter(&self, name: DOMString, value: DOMString) -> ErrorResult {
        self.SetItem(name, value)
    }

    fn NamedDeleter(&self, name: DOMString) {
        self.RemoveItem(name);
    }
}

impl Storage {
    /// <https://html.spec.whatwg.org/multipage/#send-a-storage-notification>
    fn broadcast_change_notification(
        &self,
        key: Option<String>,
        old_value: Option<String>,
        new_value: Option<String>,
    ) {
        let storage = self.storage_type;
        let url = self.get_url();
        let msg = ScriptToConstellationMessage::BroadcastStorageEvent(
            storage, url, key, old_value, new_value,
        );
        self.global()
            .script_to_constellation_chan()
            .send(msg)
            .unwrap();
    }

    /// <https://html.spec.whatwg.org/multipage/#send-a-storage-notification>
    pub(crate) fn queue_storage_event(
        &self,
        url: ServoUrl,
        key: Option<String>,
        old_value: Option<String>,
        new_value: Option<String>,
    ) {
        let global = self.global();
        let this = Trusted::new(self);
        global.task_manager().dom_manipulation_task_source().queue(
            task!(send_storage_notification: move |cx| {
                let this = this.root();
                let global = this.global();
                let event = StorageEvent::new(
                    cx,
                    global.as_window(),
                    atom!("storage"),
                    EventBubbles::DoesNotBubble,
                    EventCancelable::NotCancelable,
                    key.map(DOMString::from),
                    old_value.map(DOMString::from),
                    new_value.map(DOMString::from),
                    DOMString::from(url.into_string()),
                    Some(&this),
                );
                event.upcast::<Event>().fire(cx, global.upcast());
            }),
        );
    }
}
