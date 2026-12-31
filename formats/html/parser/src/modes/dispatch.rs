//! The tree construction dispatcher (§13.2.6): `pruvo_html_spec::document`, up to `dispatch`.

use crate::build::{Bld, Known};
#[cfg(verus_only)]
use crate::build::{did, known, turned};
use crate::modes::after::{
    after_after_body, after_after_frameset, after_body, after_frameset, in_frameset,
};
use crate::modes::body::in_body;
use crate::modes::foreign::in_foreign_content;
#[cfg(verus_only)]
use crate::modes::head::head_free;
use crate::modes::head::{
    after_head, before_head, before_html, in_head, in_head_noscript, initial, text,
};
use crate::modes::table::{
    in_caption, in_cell, in_column_group, in_row, in_table, in_table_body, in_table_text,
};
use crate::modes::template::in_template;
use crate::token::TokX;
#[cfg(verus_only)]
use crate::words::short;
use crate::words::words;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use pruvo_html_spec::builder::Mode;
#[cfg(verus_only)]
use pruvo_html_spec::builder::{Builder, among};
#[cfg(verus_only)]
use pruvo_html_spec::document;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Token;
#[cfg(verus_only)]
use pruvo_html_spec::{after, body, foreign, head, table, template};
use vstd::prelude::*;

verus! {

/// "After head" may put the head on the stack again.
pub open spec fn may_go(b: Builder) -> bool {
    b.mode == Mode::AfterHead ==> head_free(b)
}

/// The operations of a turn: a number, and more for the characters that wait in a table, once another token
/// comes.
pub open spec fn mode_work(b: Builder, t: Token) -> int {
    440int + if b.mode == Mode::InTableText && !(t is Character) {
        20 * b.table_characters.len() + 0int
    } else {
        0
    }
}

pub fn by_mode(b: &mut Bld, t: &TokX, k: Known)
    requires
        known(t.v(), k),
        old(b).inv(),
        may_go(old(b).v()),
    ensures
        turned(*old(b), *final(b), document::by_mode(old(b).v(), t.v()), mode_work(old(b).v(), t.v()), t.v()),
{
    hide(head::initial);
    hide(head::before_html);
    hide(head::before_head);
    hide(head::in_head);
    hide(head::in_head_noscript);
    hide(head::after_head);
    hide(head::text);
    hide(body::in_body);
    hide(table::in_table);
    hide(table::in_table_text);
    hide(table::in_caption);
    hide(table::in_column_group);
    hide(table::in_table_body);
    hide(table::in_row);
    hide(table::in_cell);
    hide(template::in_template);
    hide(after::after_body);
    hide(after::in_frameset);
    hide(after::after_frameset);
    hide(after::after_after_body);
    hide(after::after_after_frameset);
    match b.mode() {
        Mode::Initial => initial(b, t),
        Mode::BeforeHtml => before_html(b, t),
        Mode::BeforeHead => before_head(b, t),
        Mode::InHead => in_head(b, t),
        Mode::InHeadNoscript => in_head_noscript(b, t),
        Mode::AfterHead => after_head(b, t),
        Mode::InBody => in_body(b, t),
        Mode::Text => text(b, t),
        Mode::InTable => in_table(b, t, k),
        Mode::InTableText => in_table_text(b, t),
        Mode::InCaption => in_caption(b, t),
        Mode::InColumnGroup => in_column_group(b, t),
        Mode::InTableBody => in_table_body(b, t, k),
        Mode::InRow => in_row(b, t, k),
        Mode::InCell => in_cell(b, t),
        Mode::InTemplate => in_template(b, t),
        Mode::AfterBody => after_body(b, t),
        Mode::InFrameset => in_frameset(b, t),
        Mode::AfterFrameset => after_frameset(b, t),
        Mode::AfterAfterBody => after_after_body(b, t),
        Mode::AfterAfterFrameset => after_after_frameset(b, t),
    }
}

#[allow(clippy::collapsible_if)]
fn for_html(b: &mut Bld, t: &TokX) -> (r: bool)
    requires
        old(b).inv(),
    ensures
        r == document::for_html(old(b).v(), t.v()),
        did(*old(b), *final(b), old(b).v(), 3),
{
    let (html, text, integration, annotation) = match b.look() {
        None => {
            return true;
        },
        Some(e) => e,
    };
    if html {
        return true;
    }
    match t {
        TokX::StartTag(tag) => {
            if integration {
                return true;
            }
            if text {
                if !b.among(tag, words!["mglyph", "malignmark"]) {
                    return true;
                }
            }
            annotation && b.named(tag, words!["svg"])
        },
        TokX::Character(_) => text || integration,
        TokX::EndOfFile => true,
        _ => false,
    }
}

pub fn dispatch(b: &mut Bld, t: &TokX, k: Known)
    requires
        known(t.v(), k),
        old(b).inv(),
        may_go(old(b).v()),
    ensures
        turned(*old(b), *final(b), document::dispatch(old(b).v(), t.v()), mode_work(old(b).v(), t.v()) + 15, t.v()),
{
    hide(document::by_mode);
    hide(foreign::in_foreign_content);
    hide(document::for_html);
    if for_html(b, t) {
        by_mode(b, t, k);
    } else {
        in_foreign_content(b, t, k);
    }
}

} // verus!
