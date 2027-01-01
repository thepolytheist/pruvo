//! The insertion modes of tables: `pruvo_html_spec::table`.

use crate::build::{Bld, FormX, Known};
#[cfg(verus_only)]
use crate::build::{did, known, turned};
use crate::chars::is_whitespace;
use crate::modes::body::{character_in_body, in_body, start_html};
use crate::modes::head::in_head;
#[cfg(verus_only)]
use crate::modes::only_compose;
use crate::result::TagX;
#[cfg(verus_only)]
use crate::result::tag_view;
use crate::token::TokX;
#[cfg(verus_only)]
use crate::words::short;
use crate::words::{Set, words};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::builder::among;
use pruvo_html_spec::builder::{Mode, Scope};
#[cfg(verus_only)]
use pruvo_html_spec::table;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Token;
#[cfg(verus_only)]
use pruvo_html_spec::tree::names;
use vstd::prelude::*;

verus! {

fn to_table(b: &mut Bld)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), table::to_table(old(b).v()), 1),
{
    b.clear_back_to(&Set::Words(words!["table", "template", "html"]));
}

fn to_table_body(b: &mut Bld)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), table::to_table_body(old(b).v()), 1),
{
    b.clear_back_to(&Set::Words(words!["tbody", "tfoot", "thead", "template", "html"]));
}

fn to_table_row(b: &mut Bld)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), table::to_table_row(old(b).v()), 1),
{
    b.clear_back_to(&Set::Words(words!["tr", "template", "html"]));
}

fn in_table_otherwise(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), table::in_table_otherwise(old(b).v(), t.v()), 401, t.v()),
{
    hide(pruvo_html_spec::body::in_body);
    b.error(t.kind());
    b.set_foster_parenting(true);
    in_body(b, t);
    b.set_foster_parenting(false);
}

/// The start tag "table" in a table.
#[allow(unused_variables)]
fn start_table(b: &mut Bld, t: &TokX, tag: &TagX)
    requires
        old(b).inv(),
        t.v() == Token::StartTag(tag_view(*tag)),
        tag.name@ == str("table"),
        past_rows(tag_view(*tag)),
    ensures
        turned(*old(b), *final(b), table::start_tag_in_table(old(b).v(), tag_view(*tag)), 15, t.v()),
{
    hide(table::in_table_otherwise);
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    only_compose!();
    let has = b.has(&Set::Words(words!["table"]), Scope::Table);
    b.error(t.kind());
    if has {
        b.pop_until(&Set::Words(words!["table"]));
        b.reset_mode();
        b.reprocess(Ghost(t.v()));
    }
}

#[allow(clippy::match_like_matches_macro)]
fn start_form(b: &mut Bld, t: &TokX, tag: &TagX)
    requires
        old(b).inv(),
        t.v() == Token::StartTag(tag_view(*tag)),
        tag.name@ == str("form"),
        past_table(tag_view(*tag)),
    ensures
        did(*old(b), *final(b), table::start_tag_in_table(old(b).v(), tag_view(*tag)), 15),
{
    hide(table::in_table_otherwise);
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    only_compose!();
    let inside = b.in_template_contents();
    let open = match b.form() {
        FormX::Null => false,
        _ => true,
    };
    let id = b.next_id();
    b.error(t.kind());
    if open && !inside {
        return;
    }
    b.insert_html(tag);
    if !inside {
        b.set_form(FormX::Element(id));
    }
    b.pop();
}

spec fn past_rows(tag: pruvo_html_spec::tokenizer::Tag) -> bool {
    &&& tag.name != str("caption")
    &&& tag.name != str("colgroup")
    &&& tag.name != str("col")
    &&& !among(tag, seq!["tbody", "tfoot", "thead"])
    &&& !among(tag, seq!["td", "th", "tr"])
}

spec fn past_table(tag: pruvo_html_spec::tokenizer::Tag) -> bool {
    &&& past_rows(tag)
    &&& tag.name != str("table")
    &&& !among(tag, seq!["style", "script", "template"])
    &&& !(tag.name == str("input") && pruvo_html_spec::body::hidden(tag))
}

/// "caption" to "tr".
#[allow(unused_variables)]
fn start_rows(b: &mut Bld, t: &TokX, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        t.v() == Token::StartTag(tag_view(*tag)),
    ensures
        done ==> turned(*old(b), *final(b), table::start_tag_in_table(old(b).v(), tag_view(*tag)), 15, t.v()),
        !done ==> did(*old(b), *final(b), old(b).v(), 5) && past_rows(tag_view(*tag)),
{
    hide(table::in_table_otherwise);
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    only_compose!();
    if b.named(tag, words!["caption"]) {
        to_table(b);
        b.insert_marker();
        b.insert_html(tag);
        b.switch(Mode::InCaption);
    } else if b.named(tag, words!["colgroup"]) {
        to_table(b);
        b.insert_html(tag);
        b.switch(Mode::InColumnGroup);
    } else if b.named(tag, words!["col"]) {
        to_table(b);
        b.insert_bare(words!["colgroup"]);
        b.switch(Mode::InColumnGroup);
        b.reprocess(Ghost(t.v()));
    } else if b.among(tag, words!["tbody", "tfoot", "thead"]) {
        to_table(b);
        b.insert_html(tag);
        b.switch(Mode::InTableBody);
    } else if b.among(tag, words!["td", "th", "tr"]) {
        to_table(b);
        b.insert_bare(words!["tbody"]);
        b.switch(Mode::InTableBody);
        b.reprocess(Ghost(t.v()));
    } else {
        return false;
    }
    true
}

fn start_tag_in_table(b: &mut Bld, t: &TokX, tag: &TagX, k: Known)
    requires
        known(t.v(), k),
        old(b).inv(),
        t.v() == Token::StartTag(tag_view(*tag)),
    ensures
        turned(*old(b), *final(b), table::start_tag_in_table(old(b).v(), tag_view(*tag)), 420, t.v()),
{
    hide(table::in_table_otherwise);
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    only_compose!();
    if start_rows(b, t, tag) {
        return;
    }
    if b.named(tag, words!["table"]) {
        start_table(b, t, tag);
        return;
    }
    if b.among(tag, words!["style", "script", "template"]) {
        in_head(b, t);
        return;
    }
    if b.named(tag, words!["input"]) && k.hidden {
        b.error(t.kind());
        b.insert_void(tag);
        return;
    }
    if b.named(tag, words!["form"]) {
        start_form(b, t, tag);
        return;
    }
    in_table_otherwise(b, t);
}

pub fn in_table(b: &mut Bld, t: &TokX, k: Known)
    requires
        known(t.v(), k),
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), table::in_table(old(b).v(), t.v()), 430, t.v()),
{
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    hide(table::start_tag_in_table);
    only_compose!();
    match t {
        TokX::Character(_) => if b.current_is(&Set::Words(words!["table", "tbody", "template", "tfoot", "thead", "tr"])) {
            b.clear_table_characters();
            b.switch_for_now(Mode::InTableText);
            b.reprocess(Ghost(t.v()));
        } else {
            in_table_otherwise(b, t);
        },
        TokX::Comment(_) => b.insert_misc_here(t),
        TokX::ProcessingInstruction { .. } => b.insert_misc_here(t),
        TokX::Doctype(_) => b.error(t.kind()),
        TokX::StartTag(tag) => start_tag_in_table(b, t, tag, k),
        TokX::EndTag(tag) => if b.named(tag, words!["table"]) {
            if !b.has(&Set::Words(words!["table"]), Scope::Table) {
                b.error(t.kind());
            } else {
                b.pop_until(&Set::Words(words!["table"]));
                b.reset_mode();
            }
        } else if b.among(
            tag,
            words![
                "body", "caption", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead",
                "tr",
            ],
        ) {
            b.error(t.kind());
        } else if b.named(tag, words!["template"]) {
            in_head(b, t);
        } else {
            in_table_otherwise(b, t);
        },
        TokX::EndOfFile => in_body(b, t),
    }
}

/// The pending characters `s`, as if they were in the body.
#[allow(clippy::ptr_arg)]
fn characters_otherwise(b: &mut Bld, s: &Vec<u32>)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), table::table_characters_otherwise(old(b).v(), s@, s@.len()), 15 * s@.len() + 0int),
{
    hide(table::in_table_otherwise);
    let ghost v = b.v();
    let ghost start = *b;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            did(start, *b, table::table_characters_otherwise(v, s@, i as nat), 15 * i),
        decreases s@.len() - i,
    {
        character_otherwise(b, s[i]);
        i += 1;
    }
}

/// The spec's `in_table_otherwise` for a character.
fn character_otherwise(b: &mut Bld, c: u32)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), table::in_table_otherwise(old(b).v(), Token::Character(c)), 15),
{
    hide(pruvo_html_spec::body::in_body);
    b.error(TokX::Character(c).kind());
    b.set_foster_parenting(true);
    character_in_body(b, c);
    b.set_foster_parenting(false);
}

#[allow(clippy::ptr_arg)]
fn insert_characters(b: &mut Bld, s: &Vec<u32>)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), table::insert_table_characters(old(b).v(), s@, s@.len()), s@.len() as int),
{
    let ghost v = b.v();
    let ghost start = *b;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            did(start, *b, table::insert_table_characters(v, s@, i as nat), i as int),
        decreases s@.len() - i,
    {
        b.insert_character(s[i]);
        i += 1;
    }
}

pub fn in_table_text(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(
            *old(b),
            *final(b),
            table::in_table_text(old(b).v(), t.v()),
            10int + if t.v() is Character {
                0
            } else {
                20 * old(b).v().table_characters.len() + 0int
            },
            t.v(),
        ),
{
    hide(table::in_table_otherwise);
    hide(pruvo_html_spec::body::in_body);
    if let TokX::Character(c) = t {
        if *c == 0 {
            b.error(t.kind());
        } else {
            b.push_table_character(*c);
        }
        return;
    }
    let (s, other) = b.table_characters();
    if other {
        characters_otherwise(b, &s);
    } else {
        insert_characters(b, &s);
    }
    let m = b.original_mode();
    b.switch(m);
    b.reprocess(Ghost(t.v()));
}

fn close_caption(b: &mut Bld)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), table::close_caption(old(b).v()), 6),
{
    b.close_element(&Set::Words(words!["caption"]), &Set::Empty);
    b.clear_formatting();
    b.switch(Mode::InTable);
}

pub fn in_caption(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), table::in_caption(old(b).v(), t.v()), 420, t.v()),
{
    hide(table::close_caption);
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    only_compose!();
    let (closes, again) = match t {
        TokX::StartTag(tag) => (
            b.among(tag, words!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"]),
            true,
        ),
        TokX::EndTag(tag) => if b.named(tag, words!["caption"]) {
            (true, false)
        } else if b.named(tag, words!["table"]) {
            (true, true)
        } else {
            if b.among(
                tag,
                words!["body", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"],
            ) {
                b.error(t.kind());
                return;
            }
            (false, false)
        },
        _ => (false, false),
    };
    if !closes {
        in_body(b, t);
        return;
    }
    if !b.has(&Set::Words(words!["caption"]), Scope::Table) {
        b.error(t.kind());
        return;
    }
    close_caption(b);
    if again {
        b.reprocess(Ghost(t.v()));
    }
}

pub fn in_column_group(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), table::in_column_group(old(b).v(), t.v()), 420, t.v()),
{
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    only_compose!();
    match t {
        TokX::Character(c) => if is_whitespace(*c) {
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
        TokX::StartTag(tag) => {
            if b.named(tag, words!["html"]) {
                start_html(b, tag);
                return;
            }
            if b.named(tag, words!["col"]) {
                b.insert_void(tag);
                return;
            }
            if b.named(tag, words!["template"]) {
                in_head(b, t);
                return;
            }
        },
        TokX::EndTag(tag) => {
            if b.named(tag, words!["colgroup"]) {
                if !b.current_is(&Set::Words(words!["colgroup"])) {
                    b.error(t.kind());
                } else {
                    b.pop();
                    b.switch(Mode::InTable);
                }
                return;
            }
            if b.named(tag, words!["col"]) {
                b.error(t.kind());
                return;
            }
            if b.named(tag, words!["template"]) {
                in_head(b, t);
                return;
            }
        },
        TokX::EndOfFile => {
            in_body(b, t);
            return;
        },
    }
    if !b.current_is(&Set::Words(words!["colgroup"])) {
        b.error(t.kind());
    } else {
        b.pop();
        b.switch(Mode::InTable);
        b.reprocess(Ghost(t.v()));
    }
}

/// Leaves the table body, and the token is for the table.
fn leave_table_body(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(
            *old(b),
            *final(b),
            if !old(b).v().has(names(seq!["tbody", "thead", "tfoot"]), Scope::Table) {
                old(b).v().unexpected(t.v())
            } else {
                table::to_table_body(old(b).v()).pop().switch(Mode::InTable).reprocess(t.v())
            },
            5,
            t.v(),
        ),
{
    only_compose!();
    if !b.has(&Set::Words(words!["tbody", "thead", "tfoot"]), Scope::Table) {
        b.error(t.kind());
    } else {
        to_table_body(b);
        b.pop();
        b.switch(Mode::InTable);
        b.reprocess(Ghost(t.v()));
    }
}

/// Whether the element with the tag's name is in table scope.
fn has_same(b: &mut Bld, tag: &TagX) -> (r: bool)
    requires
        old(b).inv(),
        tag.name@.len() <= 16,
    ensures
        r == old(b).v().has(seq![tag.name@], Scope::Table),
        did(*old(b), *final(b), old(b).v(), 17),
{
    b.has(&Set::Name(&tag.name), Scope::Table)
}

pub fn in_table_body(b: &mut Bld, t: &TokX, k: Known)
    requires
        known(t.v(), k),
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), table::in_table_body(old(b).v(), t.v()), 440, t.v()),
{
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    hide(table::in_table);
    only_compose!();
    match t {
        TokX::StartTag(tag) => {
            if b.named(tag, words!["tr"]) {
                to_table_body(b);
                b.insert_html(tag);
                b.switch(Mode::InRow);
                return;
            }
            if b.among(tag, words!["th", "td"]) {
                b.error(t.kind());
                to_table_body(b);
                b.insert_bare(words!["tr"]);
                b.switch(Mode::InRow);
                b.reprocess(Ghost(t.v()));
                return;
            }
            if b.among(tag, words!["caption", "col", "colgroup", "tbody", "tfoot", "thead"]) {
                leave_table_body(b, t);
                return;
            }
        },
        TokX::EndTag(tag) => {
            if b.among(tag, words!["tbody", "tfoot", "thead"]) {
                if !has_same(b, tag) {
                    b.error(t.kind());
                } else {
                    to_table_body(b);
                    b.pop();
                    b.switch(Mode::InTable);
                }
                return;
            }
            if b.named(tag, words!["table"]) {
                leave_table_body(b, t);
                return;
            }
            if b.among(tag, words!["body", "caption", "col", "colgroup", "html", "td", "th", "tr"]) {
                b.error(t.kind());
                return;
            }
        },
        _ => {},
    }
    in_table(b, t, k);
}

/// The spec's `closed` in "in row".
fn close_row(b: &mut Bld)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), table::to_table_row(old(b).v()).pop_the("tr").switch(Mode::InTableBody), 4),
{
    to_table_row(b);
    b.pop_the(words!["tr"]);
    b.switch(Mode::InTableBody);
}

/// Closes the row, if there is one, and the token is processed `again`.
fn leave_row(b: &mut Bld, t: &TokX, again: bool)
    requires
        old(b).inv(),
    ensures
        turned(
            *old(b),
            *final(b),
            if !old(b).v().has(names(seq!["tr"]), Scope::Table) {
                old(b).v().unexpected(t.v())
            } else {
                let c = table::to_table_row(old(b).v()).pop_the("tr").switch(Mode::InTableBody);
                if again {
                    c.reprocess(t.v())
                } else {
                    c
                }
            },
            5,
            t.v(),
        ),
{
    only_compose!();
    if !b.has(&Set::Words(words!["tr"]), Scope::Table) {
        b.error(t.kind());
        return;
    }
    close_row(b);
    if again {
        b.reprocess(Ghost(t.v()));
    }
}

pub fn in_row(b: &mut Bld, t: &TokX, k: Known)
    requires
        known(t.v(), k),
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), table::in_row(old(b).v(), t.v()), 440, t.v()),
{
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    hide(table::in_table);
    only_compose!();
    match t {
        TokX::StartTag(tag) => {
            if b.among(tag, words!["th", "td"]) {
                to_table_row(b);
                b.insert_html(tag);
                b.switch(Mode::InCell);
                b.insert_marker();
                return;
            }
            if b.among(tag, words!["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"]) {
                leave_row(b, t, true);
                return;
            }
        },
        TokX::EndTag(tag) => {
            if b.named(tag, words!["tr"]) {
                leave_row(b, t, false);
                return;
            }
            if b.named(tag, words!["table"]) {
                leave_row(b, t, true);
                return;
            }
            if b.among(tag, words!["tbody", "tfoot", "thead"]) {
                if !has_same(b, tag) {
                    b.error(t.kind());
                } else if b.has(&Set::Words(words!["tr"]), Scope::Table) {
                    close_row(b);
                    b.reprocess(Ghost(t.v()));
                }
                return;
            }
            if b.among(tag, words!["body", "caption", "col", "colgroup", "html", "td", "th"]) {
                b.error(t.kind());
                return;
            }
        },
        _ => {},
    }
    in_table(b, t, k);
}

fn close_cell(b: &mut Bld)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), table::close_cell(old(b).v()), 6),
{
    b.close_element(&Set::Words(words!["td", "th"]), &Set::Empty);
    b.clear_formatting();
    b.switch(Mode::InRow);
}

pub fn in_cell(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), table::in_cell(old(b).v(), t.v()), 420, t.v()),
{
    hide(table::close_cell);
    hide(pruvo_html_spec::head::in_head);
    hide(pruvo_html_spec::body::start_html);
    hide(pruvo_html_spec::body::in_body);
    only_compose!();
    match t {
        TokX::StartTag(tag) => if b.among(
            tag,
            words!["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"],
        ) {
            if b.has(&Set::Words(words!["td", "th"]), Scope::Table) {
                close_cell(b);
                b.reprocess(Ghost(t.v()));
            } else {
                b.fail();
            }
            return;
        },
        TokX::EndTag(tag) => {
            if b.among(tag, words!["td", "th"]) {
                if !has_same(b, tag) {
                    b.error(t.kind());
                } else {
                    b.close_element(&Set::Name(&tag.name), &Set::Empty);
                    b.clear_formatting();
                    b.switch(Mode::InRow);
                }
                return;
            }
            if b.among(tag, words!["body", "caption", "col", "colgroup", "html"]) {
                b.error(t.kind());
                return;
            }
            if b.among(tag, words!["table", "tbody", "tfoot", "thead", "tr"]) {
                if !has_same(b, tag) {
                    b.error(t.kind());
                } else {
                    close_cell(b);
                    b.reprocess(Ghost(t.v()));
                }
                return;
            }
        },
        _ => {},
    }
    in_body(b, t);
}

} // verus!
