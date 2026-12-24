/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at https://mozilla.org/MPL/2.0/. */

//! Documents to load, with where their content comes from.
//!
//! An event loop that asks for a document chooses the whole [`LoadData`]. Some of it stands for
//! what a server or another document would have said, so the constellation works that out by
//! itself when it gets the message, and keeps it for as long as the document can be loaded
//! again from the session history.

use std::ops::{Deref, DerefMut};

use http::Method;
use http::header::CONTENT_TYPE;
use isolation_core::{
    AuthorSite, DocumentPlan, LoadContent, LoadRequest, LoadTarget, LoadUrlKind, load_content,
};
use net_traits::pub_domains::registered_domain_name;
use servo_base::id::PipelineId;
use servo_constellation_traits::{LoadData, TargetSnapshotParams};
use servo_url::{Host, ImmutableOrigin, ServoUrl};

/// What the constellation knows about the document that wrote another one.
#[derive(Clone, Debug)]
pub(crate) struct Author {
    /// `None`: not a document of this browser.
    pub(crate) pipeline_id: Option<PipelineId>,
    /// The site its channels were granted; `None` is opaque.
    pub(crate) site: AuthorSite<Host>,
    /// `None` is opaque.
    pub(crate) origin: Option<ImmutableOrigin>,
    /// Whether it is a local file, or was written by one.
    pub(crate) reads_files: bool,
}

/// A [`LoadData`] whose content the constellation accounts for.
#[derive(Clone, Debug)]
pub struct KnownLoad {
    data: LoadData,
    /// The author of the document. `None`: its content is requested from its URL.
    author: Option<Author>,
    /// Of the first time that this was loaded.
    pub(crate) target_snapshot_params: TargetSnapshotParams,
}

impl Deref for KnownLoad {
    type Target = LoadData;

    fn deref(&self) -> &LoadData {
        &self.data
    }
}

impl DerefMut for KnownLoad {
    fn deref_mut(&mut self) -> &mut LoadData {
        &mut self.data
    }
}

/// Reduce a [`LoadData`] of an event loop. No wildcard: every new field must be considered here.
fn load_request(data: &LoadData) -> LoadRequest {
    let LoadData {
        url,
        js_eval_result,
        srcdoc,
        crash,
        // `Constellation::load_data_claims` checks these.
        load_origin: _,
        creator_pipeline_id: _,
        referrer: _,
        is_initial_about_blank: _,
        // `KnownLoad::from_script` reduces these to what a form can send.
        method: _,
        headers: _,
        data: _,
        // The constellation replaces this.
        inherited_upgrade_insecure_navigations_set: _,
        // The flags that opaque content needs do not depend on this.
        creation_sandboxing_flag_set: _,
        // About the sender's own document, and how it treats the new one, which is not told
        // to servers other than in the headers of its request.
        about_base_url: _,
        reload_navigation: _,
        history_navigation: _,
        referrer_policy: _,
        policy_container: _,
        inherited_secure_context: _,
        inherited_insecure_requests_policy: _,
        has_trustworthy_ancestor_origin: _,
        destination: _,
        container_document_encoding: _,
        has_transient_activation: _,
    } = data;
    LoadRequest {
        url: match (url.as_str(), url.scheme()) {
            ("about:blank", _) => LoadUrlKind::Blank,
            ("about:srcdoc", _) => LoadUrlKind::Srcdoc,
            (_, "javascript") => LoadUrlKind::JavaScript,
            (_, "file") => LoadUrlKind::File,
            _ => LoadUrlKind::Other,
        },
        has_result: js_eval_result.is_some(),
        has_srcdoc: !srcdoc.is_empty(),
        has_crash: crash.is_some(),
    }
}

/// Whose document an event loop asks for. `None`: refuse the message.
pub(crate) fn content_of_script_load(
    data: &LoadData,
    target: LoadTarget,
    reads_files: bool,
) -> Option<LoadContent> {
    let request = load_request(data);
    let is_bare_srcdoc = matches!(request.url, LoadUrlKind::Srcdoc) &&
        !(request.has_srcdoc || request.has_result || request.has_crash);
    if is_bare_srcdoc && matches!(target, LoadTarget::Itself) {
        // A link or script leads to about:srcdoc. Only the iframe element has the text, but the
        // page around it may wait for a load event.
        return Some(LoadContent::Blocked);
    }
    load_content(&request, target, reads_files)
}

impl KnownLoad {
    /// A load that the embedder or the constellation asks for.
    pub(crate) fn from_embedder(data: LoadData) -> Self {
        let is_blank = matches!(data.url.as_str(), "about:blank" | "about:srcdoc");
        Self {
            author: is_blank.then_some(Author {
                pipeline_id: None,
                site: AuthorSite::unknown(),
                origin: None,
                reads_files: false,
            }),
            data,
            target_snapshot_params: TargetSnapshotParams::default(),
        }
    }

    /// A load that an event loop asks for, with the content that [`content_of_script_load`]
    /// found. `author`: the document that it names, if any, and its URL.
    pub(crate) fn from_script(
        mut data: LoadData,
        content: LoadContent,
        author: Option<(Author, ServoUrl)>,
    ) -> Option<Self> {
        // What a link or form can do.
        if data.method != Method::POST {
            data.method = Method::GET;
            data.data = None;
        }
        let content_type = data.headers.remove(CONTENT_TYPE);
        data.headers.clear();
        if let Some(content_type) = content_type {
            data.headers.insert(CONTENT_TYPE, content_type);
        }

        let author = match content {
            LoadContent::Requested => None,
            LoadContent::Creator | LoadContent::Parent => {
                Some(author.map(|(author, _)| author).unwrap_or(Author {
                    pipeline_id: None,
                    site: AuthorSite::unknown(),
                    origin: None,
                    reads_files: false,
                }))
            },
            LoadContent::Replaced => {
                let (author, url) = author?;
                data.url = url;
                Some(author)
            },
            LoadContent::Blocked => {
                data.url = ServoUrl::parse("about:blank#blocked").expect("valid URL");
                data.become_get();
                None
            },
        };
        if let Some(author) = &author {
            // The new document may use the `document.domain` of this one.
            data.creator_pipeline_id = author.pipeline_id;
        }
        Some(Self {
            data,
            author,
            target_snapshot_params: TargetSnapshotParams::default(),
        })
    }

    pub(crate) fn author(&self) -> Option<&Author> {
        self.author.as_ref()
    }

    /// What the ledger needs to know to give the document a pipeline. `parent`: the document
    /// around it, if it is in an iframe.
    pub(crate) fn plan(
        &self,
        parent: Option<PipelineId>,
        is_private: bool,
        sandboxed: bool,
    ) -> DocumentPlan<PipelineId, Host> {
        let author = self.author.as_ref().map(|author| author.site.clone());
        let url_site = registered_domain_name(&self.data.url);
        DocumentPlan::load(parent, is_private, sandboxed, author, url_site)
    }

    /// Whether the document may read local files, if it is not sandboxed.
    pub(crate) fn reads_files(&self) -> bool {
        match &self.author {
            Some(author) => author.reads_files,
            None => self.data.url.scheme() == "file",
        }
    }
}
