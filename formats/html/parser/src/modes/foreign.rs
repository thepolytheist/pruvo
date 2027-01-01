//! Foreign content: `pruvo_html_spec::foreign`.

use crate::adjust::element_name;
#[cfg(verus_only)]
use crate::adjust::tag_size;
use crate::build::{Bld, Known, Stop};
#[cfg(verus_only)]
use crate::build::{did, known, turned};
use crate::chars::is_whitespace;
use crate::modes::dispatch::by_mode;
#[cfg(verus_only)]
use crate::modes::dispatch::{may_go, mode_work};
use crate::modes::head::in_head;
#[cfg(verus_only)]
use crate::modes::only_compose;
use crate::result::TagX;
#[cfg(verus_only)]
use crate::result::tag_view;
use crate::token::TokX;
#[cfg(verus_only)]
use crate::words::short;
use crate::words::{Set, copy, words};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::builder::among;
#[cfg(verus_only)]
use pruvo_html_spec::document;
#[cfg(verus_only)]
use pruvo_html_spec::foreign;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Token;
use pruvo_html_spec::tree::Namespace;
use pruvo_html_spec::tree_errors::Kind;
use vstd::prelude::*;

verus! {

fn break_out(b: &mut Bld, t: &TokX, k: Known)
    requires
        known(t.v(), k),
        old(b).inv(),
        may_go(old(b).v()),
    ensures
        turned(*old(b), *final(b), foreign::break_out(old(b).v(), t.v()), mode_work(old(b).v(), t.v()) + 3, t.v()),
{
    hide(document::by_mode);
    b.error_in_foreign(t.kind());
    if b.stops_at_template() {
        return;
    }
    b.pop_foreign();
    by_mode(b, t, k);
}

fn foreign_start_tag(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), foreign::foreign_start_tag(old(b).v(), tag_view(*tag)), tag_size(tag_view(*tag)) + 3int),
{
    let ns = match b.current_namespace() {
        None => {
            b.fail();
            return;
        },
        Some(ns) => ns,
    };
    let (name, c) = match ns {
        Namespace::Svg => element_name(&tag.name),
        _ => copy(&tag.name),
    };
    b.insert_foreign(ns, name, tag, c);
}

fn end_tag_at_template(b: &mut Bld, t: &TokX, tag: &TagX)
    requires
        old(b).inv(),
        t.v() == Token::EndTag(tag_view(*tag)),
    ensures
        turned(*old(b), *final(b), foreign::end_tag_at_template(old(b).v(), tag_view(*tag)), 60, t.v()),
{
    if b.named(tag, words!["template"]) {
        in_head(b, t);
    }
}

fn foreign_end_tag(b: &mut Bld, t: &TokX, tag: &TagX, k: Known)
    requires
        known(t.v(), k),
        old(b).inv(),
        t.v() == Token::EndTag(tag_view(*tag)),
        may_go(old(b).v()),
    ensures
        turned(*old(b), *final(b), foreign::foreign_end_tag(old(b).v(), tag_view(*tag)), mode_work(old(b).v(), t.v()) + 5, t.v()),
{
    hide(foreign::foreign_end_tag_from);
    hide(foreign::end_tag_at_template);
    hide(foreign::same_lowercase);
    hide(document::by_mode);
    only_compose!();
    let n = b.depth();
    if n == 0 {
        b.fail();
        return;
    }
    let last = b.opened(n - 1);
    let same = match b.same_lowercase(last, tag) {
        None => {
            b.fail();
            return;
        },
        Some((same, _)) => same,
    };
    let template = b.current_is(&Set::Words(words!["template"]));
    if !same {
        b.error_in_foreign(Kind::UnexpectedEndTag);
    }
    if template {
        end_tag_at_template(b, t, tag);
        return;
    }
    match b.find_foreign(tag) {
        Stop::Fail => b.fail(),
        Stop::Top => {},
        Stop::Close(n) => b.pop_to(n),
        Stop::Template => end_tag_at_template(b, t, tag),
        Stop::Html => by_mode(b, t, k),
    }
}

proof fn lemma_mode_work(b: pruvo_html_spec::builder::Builder, t: Token)
    ensures
        mode_work(b, t) >= 440,
{
}

#[verifier::rlimit(40)]
pub fn in_foreign_content(b: &mut Bld, t: &TokX, k: Known)
    requires
        known(t.v(), k),
        old(b).inv(),
        may_go(old(b).v()),
    ensures
        turned(*old(b), *final(b), foreign::in_foreign_content(old(b).v(), t.v()), mode_work(old(b).v(), t.v()) + 10, t.v()),
{
    hide(foreign::break_out);
    hide(foreign::foreign_start_tag);
    hide(foreign::foreign_end_tag);
    hide(foreign::breaks_out);
    hide(mode_work);
    hide(crate::quirks::doctype_size);
    only_compose!();
    proof {
        lemma_mode_work(b.v(), t.v());
    }
    match t {
        TokX::Character(c) => {
            if *c == 0 {
                b.error_in_foreign(t.kind());
                b.insert_character(0xFFFD);
                return;
            }
            b.insert_character(*c);
            if !is_whitespace(*c) {
                b.frameset_not_ok();
            }
        },
        TokX::Comment(_) => b.insert_misc_here(t),
        TokX::ProcessingInstruction { .. } => b.insert_misc_here(t),
        TokX::Doctype(_) => b.error_in_foreign(t.kind()),
        TokX::StartTag(tag) => if b.breaks_out(tag, k) {
            break_out(b, t, k);
        } else {
            foreign_start_tag(b, tag);
        },
        TokX::EndTag(tag) => if b.among(tag, words!["br", "p"]) {
            break_out(b, t, k);
        } else {
            foreign_end_tag(b, t, tag, k);
        },
        TokX::EndOfFile => b.fail(),
    }
}

} // verus!
