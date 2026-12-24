/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

use isolation_core::WebviewGrant;
use malloc_size_of_derive::MallocSizeOf;
use profile_traits::mem::ReportsChan;
use serde::{Deserialize, Serialize};
use servo_base::generic_channel::GenericSender;
use servo_base::id::{ScriptEventLoopId, WebViewId};
use servo_url::{Host, ImmutableOrigin};

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, MallocSizeOf, Serialize)]
pub enum WebStorageType {
    Session,
    Local,
}

#[derive(Clone, Debug, Deserialize, MallocSizeOf, Serialize)]
pub struct OriginDescriptor {
    pub name: String,
}

impl OriginDescriptor {
    pub fn new(name: String) -> Self {
        OriginDescriptor { name }
    }
}

/// Request operations on the storage data associated with a particular url
#[derive(Debug, Deserialize, Serialize)]
pub enum WebStorageThreadMsg {
    /// gets the number of key/value pairs present in the associated storage data
    Length(
        GenericSender<usize>,
        WebStorageType,
        WebViewId,
        ImmutableOrigin,
    ),

    /// gets the name of the key at the specified index in the associated storage data
    Key(
        GenericSender<Option<String>>,
        WebStorageType,
        WebViewId,
        ImmutableOrigin,
        u32,
    ),

    /// Gets the available keys in the associated storage data
    Keys(
        GenericSender<Vec<String>>,
        WebStorageType,
        WebViewId,
        ImmutableOrigin,
    ),

    /// gets the value associated with the given key in the associated storage data
    GetItem(
        GenericSender<Option<String>>,
        WebStorageType,
        WebViewId,
        ImmutableOrigin,
        String,
    ),

    /// sets the value of the given key in the associated storage data
    SetItem(
        GenericSender<Result<(bool, Option<String>), ()>>,
        WebStorageType,
        WebViewId,
        ImmutableOrigin,
        String,
        String,
    ),

    /// removes the key/value pair for the given key in the associated storage data
    RemoveItem(
        GenericSender<Option<String>>,
        WebStorageType,
        WebViewId,
        ImmutableOrigin,
        String,
    ),

    /// clears the associated storage data by removing all the key/value pairs
    Clear(
        GenericSender<bool>,
        WebStorageType,
        WebViewId,
        ImmutableOrigin,
    ),

    /// clones all storage data of the given top-level browsing context for a new browsing context.
    /// should only be used for sessionStorage.
    Clone {
        sender: GenericSender<()>,
        src: WebViewId,
        dest: WebViewId,
    },

    /// gets the list of origin descriptors for given storage type
    ///
    /// TODO: Consider returning `Vec<SiteDescriptor>`
    ListOrigins(GenericSender<Vec<OriginDescriptor>>, WebStorageType),

    /// clears storage data for given storage type and sites, affecting all matching origins
    ClearDataForSites(GenericSender<()>, WebStorageType, Vec<String>),

    /// send a reply when done cleaning up thread resources and then shut it down
    Exit(GenericSender<()>),

    /// Measure memory used by this thread and send the report over the provided channel.
    CollectMemoryReport(ReportsChan),

    /// Constellation only: a scope (a pipeline's or an event loop's channel) may name a webview
    /// and serves a frame site under a top-level site. Only the verified
    /// [`isolation_core::GrantLedger`] makes a [`WebviewGrant`].
    /// Data is keyed by (top-level site, origin); `None` sites get no data access.
    Grant(WebviewGrant<ScriptEventLoopId, WebViewId, Host>),

    /// A message from a script event loop's own sender, stamped by it.
    /// Only checked data requests within the loop's grant are served.
    FromScript(ScriptEventLoopId, Box<WebStorageThreadMsg>),

    /// The last sender of this script event loop is gone; its grant is forgotten.
    ScopeClosed(ScriptEventLoopId),
}
