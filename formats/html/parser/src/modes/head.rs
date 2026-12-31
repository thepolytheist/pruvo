//! The insertion modes up to the end of the head, and "text": `pruvo_html_spec::head`.

use crate::build::Bld;
#[cfg(verus_only)]
use crate::build::{did, turned};
use crate::chars::is_space;
use crate::modes::body::start_html;
use crate::modes::only_compose;
#[cfg(verus_only)]
use crate::quirks::doctype_size;
use crate::result::{DoctypeX, TagX};
#[cfg(verus_only)]
use crate::result::tag_view;
#[cfg(verus_only)]
use crate::adjust::tag_size;
#[cfg(verus_only)]
use crate::tok::doctype_view;
use crate::token::TokX;
use crate::words::{Set, words};
#[cfg(verus_only)]
use crate::words::short;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::builder::{Builder, among, bare, head_elements, thoroughly_implied};
use pruvo_html_spec::builder::Mode;
#[cfg(verus_only)]
use pruvo_html_spec::head;
use pruvo_html_spec::outcome::Unsupported;
use pruvo_html_spec::quirks::Quirks;
use pruvo_html_spec::tokenizer::State;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Token;
#[cfg(verus_only)]
use pruvo_html_spec::tree::names;
use pruvo_html_spec::tree_errors::Kind;
use vstd::prelude::*;

verus! {

fn initial_doctype(b: &mut Bld, d: &DoctypeX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), head::initial_doctype(old(b).v(), doctype_view(*d)), doctype_size(doctype_view(*d)) + 5int),
{
    let right = b.is_right_doctype(d);
    b.error_if(!right, Kind::WrongDoctype);
    b.insert_doctype(d);
    b.take_quirks(d);
    b.switch(Mode::BeforeHtml);
}

pub fn initial(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), head::initial(old(b).v(), t.v()), 10, t.v()),
{
    match t {
        TokX::Character(c) if is_space(*c) => {},
        TokX::Comment(_) => b.insert_misc_in(t, 0),
        TokX::ProcessingInstruction { .. } => b.insert_misc_in(t, 0),
        TokX::Doctype(d) => initial_doctype(b, d),
        _ => {
            b.error(t.kind());
            b.set_quirks(Quirks::Quirks);
            b.switch(Mode::BeforeHtml);
            b.reprocess(Ghost(t.v()));
        },
    }
}

/// The spec's `insert_root`. Without a tag, the element is bare.
fn insert_root(b: &mut Bld, tag: Option<&TagX>)
    requires
        old(b).inv(),
    ensures
        did(
            *old(b),
            *final(b),
            head::insert_root(
                old(b).v(),
                match tag {
                    Some(t) => tag_view(*t),
                    None => bare("html"),
                },
            ),
            1,
        ),
{
    b.insert_in_document(tag);
    b.switch(Mode::BeforeHead);
}

pub fn before_html(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), head::before_html(old(b).v(), t.v()), 10, t.v()),
{
    match t {
        TokX::Doctype(_) => {
            b.error(t.kind());
            return;
        },
        TokX::Comment(_) => {
            b.insert_misc_in(t, 0);
            return;
        },
        TokX::ProcessingInstruction { .. } => {
            b.insert_misc_in(t, 0);
            return;
        },
        TokX::Character(c) => if is_space(*c) {
            return;
        },
        TokX::StartTag(tag) => if b.named(tag, words!["html"]) {
            insert_root(b, Some(tag));
            return;
        },
        TokX::EndTag(tag) => if !b.among(tag, words!["head", "body", "html", "br"]) {
            b.error(t.kind());
            return;
        },
        TokX::EndOfFile => {},
    }
    insert_root(b, None);
    b.reprocess(Ghost(t.v()));
}

pub fn before_head(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), head::before_head(old(b).v(), t.v()), 20, t.v()),
{
    only_compose!();
    match t {
        TokX::Character(c) => if is_space(*c) {
            return;
        },
        TokX::Comment(_) => {
            b.insert_misc_here(t);
            return;
        },
        TokX::ProcessingInstruction { .. } => {
            b.insert_misc_here(t);
            return;
        },
        TokX::Doctype(_) => {
            b.error(t.kind());
            return;
        },
        TokX::StartTag(tag) => {
            if b.named(tag, words!["html"]) {
                start_html(b, tag);
                return;
            }
            if b.named(tag, words!["head"]) {
                let id = b.next_id();
                b.insert_html(tag);
                b.set_head(id);
                b.switch(Mode::InHead);
                return;
            }
        },
        TokX::EndTag(tag) => if !b.among(tag, words!["head", "body", "html", "br"]) {
            b.error(t.kind());
            return;
        },
        TokX::EndOfFile => {},
    }
    let id = b.next_id();
    b.insert_bare(words!["head"]);
    b.set_head(id);
    b.switch(Mode::InHead);
    b.reprocess(Ghost(t.v()));
}

fn start_template(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), head::start_template(old(b).v(), tag_view(*tag)), tag_size(tag_view(*tag)) + 6int),
{
    let named = b.is_for(tag);
    let patch = named && b.has_marker();
    b.insert_marker();
    b.frameset_not_ok();
    b.switch(Mode::InTemplate);
    b.push_template_mode(Mode::InTemplate);
    b.insert_html(tag);
    if patch {
        b.set_unsupported(Unsupported::Patch);
    }
}

fn end_template(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), head::end_template(old(b).v(), tag_view(*tag)), 20),
{
    if !b.has_template() {
        b.error(Kind::UnexpectedEndTag);
        return;
    }
    b.pop_while(
        words![
            "caption", "colgroup", "dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt",
            "rtc", "tbody", "td", "tfoot", "th", "thead", "tr",
        ],
        &Set::Empty,
    );
    b.expect_current(&Set::Words(words!["template"]));
    b.close_template();
}

/// A start tag in the head. Whether it was one of the head's own.
fn start_tag_in_head(b: &mut Bld, t: &TokX, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        t.v() == Token::StartTag(tag_view(*tag)),
    ensures
        turned(
            *old(b),
            *final(b),
            if done {
                head::in_head(old(b).v(), t.v())
            } else {
                old(b).v()
            },
            30,
            t.v(),
        ),
        !done ==> did(*old(b), *final(b), old(b).v(), 30) && head::in_head(old(b).v(), t.v()) == head::in_head_otherwise(
            old(b).v(),
            t.v(),
        ),
{
    only_compose!();
    if b.named(tag, words!["html"]) {
        start_html(b, tag);
    } else if b.among(tag, words!["base", "basefont", "bgsound", "link", "meta"]) {
        b.insert_void(tag);
    } else if b.named(tag, words!["title"]) {
        b.insert_text_element(tag, State::Rcdata);
    } else if b.among(tag, words!["noframes", "style"]) {
        b.insert_text_element(tag, State::Rawtext);
    } else if b.named(tag, words!["noscript"]) {
        if b.scripting() {
            b.insert_text_element(tag, State::Rawtext);
        } else {
            b.insert_html(tag);
            b.switch(Mode::InHeadNoscript);
        }
    } else if b.named(tag, words!["script"]) {
        b.insert_text_element(tag, State::ScriptData);
    } else if b.named(tag, words!["template"]) {
        start_template(b, tag);
    } else if b.named(tag, words!["head"]) {
        b.error(t.kind());
    } else {
        return false;
    }
    true
}

pub fn in_head(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), head::in_head(old(b).v(), t.v()), 50, t.v()),
{
    only_compose!();
    match t {
        TokX::Character(c) => if is_space(*c) {
            b.insert_character(*c);
            return;
        },
        TokX::Comment(_) => {
            b.insert_misc_here(t);
            return;
        },
        TokX::ProcessingInstruction { .. } => {
            b.insert_misc_here(t);
            return;
        },
        TokX::Doctype(_) => {
            b.error(t.kind());
            return;
        },
        TokX::StartTag(tag) => if start_tag_in_head(b, t, tag) {
            return;
        },
        TokX::EndTag(tag) => {
            if b.named(tag, words!["head"]) {
                b.pop_the(words!["head"]);
                b.switch(Mode::AfterHead);
                return;
            }
            if b.named(tag, words!["template"]) {
                end_template(b, tag);
                return;
            }
            if !b.among(tag, words!["body", "html", "br"]) {
                b.error(t.kind());
                return;
            }
        },
        TokX::EndOfFile => {},
    }
    b.pop_the(words!["head"]);
    b.switch(Mode::AfterHead);
    b.reprocess(Ghost(t.v()));
}

pub fn in_head_noscript(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), head::in_head_noscript(old(b).v(), t.v()), 60, t.v()),
{
    only_compose!();
    match t {
        TokX::Doctype(_) => {
            b.error(t.kind());
            return;
        },
        TokX::StartTag(tag) => {
            if b.named(tag, words!["html"]) {
                start_html(b, tag);
                return;
            }
            if b.among(tag, words!["basefont", "bgsound", "link", "meta", "noframes", "style"]) {
                in_head(b, t);
                return;
            }
            if b.among(tag, words!["head", "noscript"]) {
                b.error(t.kind());
                return;
            }
        },
        TokX::EndTag(tag) => {
            if b.named(tag, words!["noscript"]) {
                b.pop_the(words!["noscript"]);
                b.switch(Mode::InHead);
                return;
            }
            if !b.named(tag, words!["br"]) {
                b.error(t.kind());
                return;
            }
        },
        TokX::Character(c) => if is_space(*c) {
            in_head(b, t);
            return;
        },
        TokX::Comment(_) => {
            in_head(b, t);
            return;
        },
        TokX::ProcessingInstruction { .. } => {
            in_head(b, t);
            return;
        },
        TokX::EndOfFile => {},
    }
    b.error(t.kind());
    b.pop_the(words!["noscript"]);
    b.switch(Mode::InHead);
    b.reprocess(Ghost(t.v()));
}

/// The head element pointer is an element that is not open, so that it can be put on the stack again.
pub open spec fn head_free(b: Builder) -> bool {
    b.head matches Some(h) ==> h < b.nodes.at.len() && !b.open.contains(h)
}

proof fn lemma_still_free(b: Builder, t: Token)
    ensures
        b.unexpected(t).open == b.open,
        b.unexpected(t).nodes == b.nodes,
{
}

fn start_tag_after_head(b: &mut Bld, t: &TokX, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        head_free(old(b).v()),
        t.v() == Token::StartTag(tag_view(*tag)),
    ensures
        done ==> turned(*old(b), *final(b), head::after_head(old(b).v(), t.v()), 70, t.v()),
        !done ==> did(*old(b), *final(b), old(b).v(), 10) && head::after_head(old(b).v(), t.v()) == (Builder {
            frameset_ok: true,
            ..old(b).v().insert_bare("body")
        }).switch(Mode::InBody).reprocess(t.v()),
{
    only_compose!();
    if b.named(tag, words!["html"]) {
        start_html(b, tag);
    } else if b.named(tag, words!["body"]) {
        b.insert_html(tag);
        b.frameset_not_ok();
        b.switch(Mode::InBody);
    } else if b.named(tag, words!["frameset"]) {
        b.insert_html(tag);
        b.switch(Mode::InFrameset);
    } else if b.among(
        tag,
        words![
            "base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template",
            "title",
        ],
    ) {
        match b.head() {
            None => b.fail(),
            Some(head) => {
                b.error(t.kind());
                proof {
                    lemma_still_free(old(b).v(), t.v());
                }
                b.push(head);
                in_head(b, t);
                b.close(head);
            },
        }
    } else if b.named(tag, words!["head"]) {
        b.error(t.kind());
    } else {
        return false;
    }
    true
}

pub fn after_head(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
        head_free(old(b).v()),
    ensures
        turned(*old(b), *final(b), head::after_head(old(b).v(), t.v()), 80, t.v()),
{
    only_compose!();
    match t {
        TokX::Character(c) => if is_space(*c) {
            b.insert_character(*c);
            return;
        },
        TokX::Comment(_) => {
            b.insert_misc_here(t);
            return;
        },
        TokX::ProcessingInstruction { .. } => {
            b.insert_misc_here(t);
            return;
        },
        TokX::Doctype(_) => {
            b.error(t.kind());
            return;
        },
        TokX::StartTag(tag) => if start_tag_after_head(b, t, tag) {
            return;
        },
        TokX::EndTag(tag) => {
            if b.named(tag, words!["template"]) {
                in_head(b, t);
                return;
            }
            if !b.among(tag, words!["body", "html", "br"]) {
                b.error(t.kind());
                return;
            }
        },
        TokX::EndOfFile => {},
    }
    b.insert_bare(words!["body"]);
    b.set_frameset_ok(true);
    b.switch(Mode::InBody);
    b.reprocess(Ghost(t.v()));
}

pub fn text(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), head::text(old(b).v(), t.v()), 10, t.v()),
{
    match t {
        TokX::Character(c) => b.insert_character(*c),
        TokX::EndOfFile => {
            let m = b.original_mode();
            b.error(t.kind());
            b.pop();
            b.switch(m);
            b.reprocess(Ghost(t.v()));
        },
        TokX::EndTag(_) => {
            let m = b.original_mode();
            b.pop();
            b.switch(m);
        },
        _ => b.fail(),
    }
}

} // verus!
