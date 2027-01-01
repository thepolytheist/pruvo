//! The insertion modes after the body, and those of framesets: `pruvo_html_spec::after`.

use crate::build::Bld;
#[cfg(verus_only)]
use crate::build::{did, token_size, turned};
use crate::chars::is_whitespace;
use crate::modes::body::{in_body, start_html};
use crate::modes::head::in_head;
#[cfg(verus_only)]
use crate::modes::only_compose;
use crate::token::TokX;
#[cfg(verus_only)]
use crate::words::short;
use crate::words::{Set, words};
#[cfg(verus_only)]
use pruvo_html_spec::after;
use pruvo_html_spec::builder::Mode;
use vstd::prelude::*;

verus! {

pub fn after_body(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), after::after_body(old(b).v(), t.v()), 410, t.v()),
{
    hide(pruvo_html_spec::body::in_body);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    match t {
        TokX::Character(c) => if is_whitespace(*c) {
            in_body(b, t);
            return;
        },
        TokX::Comment(_) => {
            misc_in_root(b, t);
            return;
        },
        TokX::ProcessingInstruction { .. } => {
            misc_in_root(b, t);
            return;
        },
        TokX::Doctype(_) => {
            b.error(t.kind());
            return;
        },
        TokX::StartTag(tag) => if b.named(tag, words!["html"]) {
            start_html(b, tag);
            return;
        },
        TokX::EndTag(tag) => if b.named(tag, words!["html"]) {
            if b.is_fragment() {
                b.error(t.kind());
            } else {
                b.switch(Mode::AfterAfterBody);
            }
            return;
        },
        TokX::EndOfFile => {
            b.stop();
            return;
        },
    }
    back_to_body(b, t);
}

fn misc_in_root(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
        t.v() is Comment || t.v() is ProcessingInstruction,
    ensures
        did(*old(b), *final(b), after::after_body(old(b).v(), t.v()), 1int + token_size(t.v())),
{
    hide(pruvo_html_spec::body::in_body);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::builder::Builder::insert_misc);
    only_compose!();
    if b.depth() > 0 {
        let id = b.opened(0);
        b.insert_misc_in(t, id);
    } else {
        b.fail();
    }
}

fn back_to_body(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(
            *old(b),
            *final(b),
            old(b).v().unexpected(t.v()).switch(Mode::InBody).reprocess(t.v()),
            1,
            t.v(),
        ),
{
    b.error(t.kind());
    b.switch(Mode::InBody);
    b.reprocess(Ghost(t.v()));
}

pub fn in_frameset(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), after::in_frameset(old(b).v(), t.v()), 70, t.v()),
{
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    only_compose!();
    let at_root = b.depth() == 1;
    match t {
        TokX::Character(c) => if is_whitespace(*c) {
            b.insert_character(*c);
        } else {
            b.error(t.kind());
        },
        TokX::Comment(_) => b.insert_misc_here(t),
        TokX::ProcessingInstruction { .. } => b.insert_misc_here(t),
        TokX::Doctype(_) => b.error(t.kind()),
        TokX::StartTag(tag) => if b.named(tag, words!["html"]) {
            start_html(b, tag);
        } else if b.named(tag, words!["frameset"]) {
            b.insert_html(tag);
        } else if b.named(tag, words!["frame"]) {
            b.insert_void(tag);
        } else if b.named(tag, words!["noframes"]) {
            in_head(b, t);
        } else {
            b.error(t.kind());
        },
        TokX::EndTag(tag) => if b.named(tag, words!["frameset"]) && !at_root {
            b.pop();
            let more = b.is_fragment() || b.current_is(&Set::Words(words!["frameset"]));
            if !more {
                b.switch(Mode::AfterFrameset);
            }
        } else {
            b.error(t.kind());
        },
        TokX::EndOfFile => {
            if !at_root {
                b.error(t.kind());
            }
            b.stop();
        },
    }
}

pub fn after_frameset(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), after::after_frameset(old(b).v(), t.v()), 70, t.v()),
{
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    only_compose!();
    match t {
        TokX::Character(c) => if is_whitespace(*c) {
            b.insert_character(*c);
        } else {
            b.error(t.kind());
        },
        TokX::Comment(_) => b.insert_misc_here(t),
        TokX::ProcessingInstruction { .. } => b.insert_misc_here(t),
        TokX::Doctype(_) => b.error(t.kind()),
        TokX::StartTag(tag) => if b.named(tag, words!["html"]) {
            start_html(b, tag);
        } else if b.named(tag, words!["noframes"]) {
            in_head(b, t);
        } else {
            b.error(t.kind());
        },
        TokX::EndTag(tag) => if b.named(tag, words!["html"]) {
            b.switch(Mode::AfterAfterFrameset);
        } else {
            b.error(t.kind());
        },
        TokX::EndOfFile => b.stop(),
    }
}

pub fn after_after_body(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), after::after_after_body(old(b).v(), t.v()), 410, t.v()),
{
    hide(pruvo_html_spec::body::in_body);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    match t {
        TokX::Comment(_) => {
            b.insert_misc_in(t, 0);
            return;
        },
        TokX::ProcessingInstruction { .. } => {
            b.insert_misc_in(t, 0);
            return;
        },
        TokX::Doctype(_) => {
            in_body(b, t);
            return;
        },
        TokX::Character(c) => if is_whitespace(*c) {
            in_body(b, t);
            return;
        },
        TokX::StartTag(tag) => if b.named(tag, words!["html"]) {
            in_body(b, t);
            return;
        },
        TokX::EndTag(_) => {},
        TokX::EndOfFile => {
            b.stop();
            return;
        },
    }
    back_to_body(b, t);
}

pub fn after_after_frameset(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), after::after_after_frameset(old(b).v(), t.v()), 410, t.v()),
{
    hide(pruvo_html_spec::body::in_body);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    match t {
        TokX::Comment(_) => b.insert_misc_in(t, 0),
        TokX::ProcessingInstruction { .. } => b.insert_misc_in(t, 0),
        TokX::Doctype(_) => in_body(b, t),
        TokX::Character(c) => if is_whitespace(*c) {
            in_body(b, t);
        } else {
            b.error(t.kind());
        },
        TokX::StartTag(tag) => if b.named(tag, words!["html"]) {
            in_body(b, t);
        } else if b.named(tag, words!["noframes"]) {
            in_head(b, t);
        } else {
            b.error(t.kind());
        },
        TokX::EndTag(_) => b.error(t.kind()),
        TokX::EndOfFile => b.stop(),
    }
}

} // verus!
