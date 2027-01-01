//! [`super::frame`] for the other modes, foreign content and the step for a token.

#[cfg(verus_only)]
use super::frame::op;
use super::frame::rd;
#[cfg(verus_only)]
use super::frame::*;
#[cfg(verus_only)]
use super::frame_agency::*;
use super::frame_agency::{mode, steady_only};
#[cfg(verus_only)]
use super::frame_body::*;
#[cfg(verus_only)]
use super::frame_build::*;
#[cfg(verus_only)]
use super::frame_select::*;
#[cfg(verus_only)]
use crate::adoption::*;
#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::body::*;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::foreign::*;
#[cfg(verus_only)]
use crate::head::*;
#[cfg(verus_only)]
use crate::interp::compose::{hides, only_compose};
#[cfg(verus_only)]
use crate::patch::*;
#[cfg(verus_only)]
use crate::quirks::{Quirks, quirks};
#[cfg(verus_only)]
use crate::select::*;
#[cfg(verus_only)]
use crate::table::*;
#[cfg(verus_only)]
use crate::template::*;
#[cfg(verus_only)]
use crate::tokenizer::Doctype;
#[cfg(verus_only)]
use crate::tokenizer::{State, Tag, Token, Tokenizer};
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

mode!(
    st_after_body,
    al_after_body,
    li_after_body,
    after_body(b, t: Token),
    hide[crate::body::start_html, crate::body::in_body],
    steady[st_insert_misc, st_fail, st_unexpected, st_switch, st_stop, st_reprocess, st_start_html, st_in_body],
    alike[li_insert_misc, li_fail, li_unexpected, li_switch, li_stop, li_reprocess, li_start_html, li_in_body]
);

mode!(
    st_in_frameset,
    al_in_frameset,
    li_in_frameset,
    in_frameset(b, t: Token),
    hide[crate::body::start_html, crate::head::in_head],
    steady[st_insert_character, st_insert_misc_here, st_unexpected, st_insert_html, st_pop, st_switch, st_insert_void, st_stop, st_start_html, st_in_head],
    alike[li_insert_character, li_insert_misc_here, li_unexpected, li_insert_html, li_pop, re_current_is, li_switch, li_insert_void, li_stop, li_start_html, li_in_head]
);

mode!(
    st_after_frameset,
    al_after_frameset,
    li_after_frameset,
    after_frameset(b, t: Token),
    hide[crate::body::start_html, crate::head::in_head],
    steady[st_insert_character, st_insert_misc_here, st_unexpected, st_switch, st_stop, st_start_html, st_in_head],
    alike[li_insert_character, li_insert_misc_here, li_unexpected, li_switch, li_stop, li_start_html, li_in_head]
);

mode!(
    st_after_after_body,
    al_after_after_body,
    li_after_after_body,
    after_after_body(b, t: Token),
    hide[crate::body::in_body],
    steady[st_insert_misc_in_document, st_stop, st_unexpected, st_switch, st_reprocess, st_in_body],
    alike[li_insert_misc_in_document, li_stop, li_unexpected, li_switch, li_reprocess, li_in_body]
);

mode!(
    st_after_after_frameset,
    al_after_after_frameset,
    li_after_after_frameset,
    after_after_frameset(b, t: Token),
    hide[crate::body::in_body, crate::head::in_head],
    steady[st_insert_misc_in_document, st_stop, st_unexpected, st_in_body, st_in_head],
    alike[li_insert_misc_in_document, li_stop, li_unexpected, li_in_body, li_in_head]
);

steady_only!(
    st_initial_doctype,
    initial_doctype(b, d: Doctype),
    hide[],
    steady[st_error_if, st_insert, st_switch]
);

verus! {

spec fn with_doctype(b: Builder, data: NodeData, quirks: Quirks) -> Builder {
    let children = b.nodes.children(0);
    Builder {
        nodes: if b.nodes.has_element(children, children.len(), true) {
            b.nodes
        } else {
            b.nodes.create(data).insert(b.nodes.at.len(), Location { parent: 0, before: None })
        },
        quirks,
        ..b
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_initial_doctype(b: Builder, c: Builder, d: Doctype)
    requires
        same(b, c),
    ensures
        like(initial_doctype(b, d), initial_doctype(c, d)),
{
    only_compose!();
    broadcast use {st_error_if, st_insert, st_switch, li_error_if, li_insert, li_switch};
    assert(like(b, c));
    let right = d.name == Some(str("html")) && d.public is None && (d.system is None || d.system == Some(
        str("about:legacy-compat"),
    ));
    let (x, y) = (b.error_if(!right, Kind::WrongDoctype), c.error_if(!right, Kind::WrongDoctype));
    let data = NodeData::Doctype { name: or_empty(d.name), public: or_empty(d.public), system: or_empty(d.system) };
    assert(like(with_doctype(x, data, quirks(d)), with_doctype(y, data, quirks(d)))) by {
        reveal(Builder::error_if);
    }
}

pub broadcast proof fn li_initial_doctype(b: Builder, c: Builder, d: Doctype)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] initial_doctype(b, d), #[trigger] initial_doctype(c, d)),
{
    hide(initial_doctype);
    st_initial_doctype(b, d);
    st_initial_doctype(c, d);
    if same(b, c) {
        al_initial_doctype(b, c, d);
    }
}

} // verus!

steady_only!(
    st_initial,
    initial(b, t: Token),
    hide[crate::head::initial_doctype],
    steady[st_insert_misc_in_document, st_unexpected, st_switch, st_reprocess, st_initial_doctype]
);

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_initial(b: Builder, c: Builder, t: Token)
    requires
        same(b, c),
    ensures
        like(initial(b, t), initial(c, t)),
{
    hide(crate::head::initial_doctype);
    only_compose!();
    broadcast use {st_insert_misc_in_document, st_unexpected, st_switch, st_reprocess, st_initial_doctype, li_insert_misc_in_document, li_unexpected, li_switch, li_reprocess, li_initial_doctype};
    assert(like(b, c));
    assert(like(Builder { quirks: Quirks::Quirks, ..b.unexpected(t) }, Builder { quirks: Quirks::Quirks, ..c.unexpected(t) }));
}

pub broadcast proof fn li_initial(b: Builder, c: Builder, t: Token)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] initial(b, t), #[trigger] initial(c, t)),
{
    hide(initial);
    st_initial(b, t);
    st_initial(c, t);
    if same(b, c) {
        al_initial(b, c, t);
    }
}

} // verus!

mode!(
    st_insert_root,
    al_insert_root,
    li_insert_root,
    insert_root(b, tag: Tag),
    hide[],
    steady[st_create_html, st_insert_element, st_push, st_switch],
    alike[li_create_html, li_insert_element, li_push, li_switch]
);

mode!(
    st_before_html,
    al_before_html,
    li_before_html,
    before_html(b, t: Token),
    hide[crate::head::insert_root],
    steady[st_unexpected, st_insert_misc_in_document, st_reprocess, st_insert_root],
    alike[li_unexpected, li_insert_misc_in_document, li_reprocess, li_insert_root]
);

steady_only!(
    st_insert_head,
    insert_head(b, tag: Tag),
    hide[],
    steady[st_insert_html, st_switch]
);

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_insert_head(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(insert_head(b, tag), insert_head(c, tag)),
{
    only_compose!();
    broadcast use {st_insert_html, st_switch, li_insert_html, li_switch};
    assert(like(b, c));
    assert(like(Builder { head: Some(b.nodes.at.len()), ..b.insert_html(tag) }, Builder { head: Some(b.nodes.at.len()), ..c.insert_html(tag) }));
}

pub broadcast proof fn li_insert_head(b: Builder, c: Builder, tag: Tag)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] insert_head(b, tag), #[trigger] insert_head(c, tag)),
{
    hide(insert_head);
    st_insert_head(b, tag);
    st_insert_head(c, tag);
    if same(b, c) {
        al_insert_head(b, c, tag);
    }
}

} // verus!

mode!(
    st_before_head,
    al_before_head,
    li_before_head,
    before_head(b, t: Token),
    hide[crate::body::start_html, crate::head::insert_head],
    steady[st_insert_misc_here, st_unexpected, st_reprocess, st_start_html, st_insert_head],
    alike[li_insert_misc_here, li_unexpected, li_reprocess, li_start_html, li_insert_head]
);

mode!(
    st_in_head_noscript,
    al_in_head_noscript,
    li_in_head_noscript,
    in_head_noscript(b, t: Token),
    hide[crate::body::start_html, crate::head::in_head],
    steady[st_unexpected, st_pop_the, st_switch, st_reprocess, st_start_html, st_in_head],
    alike[li_unexpected, li_pop_the, li_switch, li_reprocess, li_start_html, li_in_head]
);

steady_only!(
    st_after_head,
    after_head(b, t: Token),
    hide[crate::body::start_html, crate::head::in_head],
    steady[st_insert_character, st_insert_misc_here, st_unexpected, st_insert_html, st_frameset_not_ok, st_switch, st_push, st_close, st_fail, st_insert_bare, st_reprocess, st_start_html, st_in_head]
);

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_after_head(b: Builder, c: Builder, t: Token)
    requires
        same(b, c),
    ensures
        like(after_head(b, t), after_head(c, t)),
{
    hide(crate::body::start_html);
    hide(crate::head::in_head);
    only_compose!();
    broadcast use {st_insert_character, st_insert_misc_here, st_unexpected, st_insert_html, st_frameset_not_ok, st_switch, st_push, st_close, st_fail, st_insert_bare, st_reprocess, st_start_html, st_in_head, li_insert_character, li_insert_misc_here, li_unexpected, li_insert_html, li_frameset_not_ok, li_switch, li_push, li_close, li_fail, li_insert_bare, li_reprocess, li_start_html, li_in_head};
    assert(like(b, c));
    assert(like(Builder { frameset_ok: true, ..b.insert_bare("body") }, Builder { frameset_ok: true, ..c.insert_bare("body") }));
}

pub broadcast proof fn li_after_head(b: Builder, c: Builder, t: Token)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] after_head(b, t), #[trigger] after_head(c, t)),
{
    hide(after_head);
    st_after_head(b, t);
    st_after_head(c, t);
    if same(b, c) {
        al_after_head(b, c, t);
    }
}

} // verus!

mode!(
    st_text,
    al_text,
    li_text,
    text(b, t: Token),
    hide[],
    steady[st_insert_character, st_unexpected, st_pop, st_switch, st_reprocess, st_checkpoint, st_fail],
    alike[li_insert_character, li_unexpected, li_pop, li_switch, li_reprocess, li_checkpoint, li_fail]
);

mode!(
    st_to_table,
    al_to_table,
    li_to_table,
    to_table(b),
    hide[],
    steady[st_clear_back_to],
    alike[li_clear_back_to]
);

mode!(
    st_to_table_body,
    al_to_table_body,
    li_to_table_body,
    to_table_body(b),
    hide[],
    steady[st_clear_back_to],
    alike[li_clear_back_to]
);

mode!(
    st_to_table_row,
    al_to_table_row,
    li_to_table_row,
    to_table_row(b),
    hide[],
    steady[st_clear_back_to],
    alike[li_clear_back_to]
);

verus! {

/// Foster parenting is set on or off.
spec fn foster(b: Builder, on: bool) -> Builder {
    Builder { foster_parenting: on, ..b }
}

proof fn li_foster(b: Builder, c: Builder, on: bool)
    requires
        like(b, c),
    ensures
        like(foster(b, on), foster(c, on)),
{
}

proof fn lemma_otherwise(b: Builder, t: Token)
    ensures
        in_table_otherwise(b, t) == foster(in_body(foster(b.unexpected(t), true), t), false),
        steady(b, in_table_otherwise(b, t)),
{
    hide(in_body);
    hide(Builder::unexpected);
    st_unexpected(b, t);
    st_in_body(foster(b.unexpected(t), true), t);
}

pub broadcast proof fn st_in_table_otherwise(b: Builder, t: Token)
    ensures
        steady(b, #[trigger] in_table_otherwise(b, t)),
{
    lemma_otherwise(b, t);
}

pub broadcast proof fn li_in_table_otherwise(b: Builder, c: Builder, t: Token)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] in_table_otherwise(b, t), #[trigger] in_table_otherwise(c, t)),
{
    hide(in_body);
    hide(Builder::unexpected);
    hide(in_table_otherwise);
    hide(like);
    hide(foster);
    if like(b, c) {
        lemma_otherwise(b, t);
        lemma_otherwise(c, t);
        li_unexpected(b, c, t);
        let (u, v) = (b.unexpected(t), c.unexpected(t));
        li_foster(u, v, true);
        li_in_body(foster(u, true), foster(v, true), t);
        li_foster(in_body(foster(u, true), t), in_body(foster(v, true), t), false);
    }
}

} // verus!

steady_only!(
    st_start_tag_in_table,
    start_tag_in_table(b, tag: Tag),
    hide[crate::head::in_head, crate::table::to_table, crate::table::in_table_otherwise],
    steady[st_insert_marker, st_insert_html, st_switch, st_insert_bare, st_reprocess, st_unexpected, st_pop_until, st_reset_mode, st_insert_void, st_pop, st_in_head, st_to_table, st_in_table_otherwise]
);

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_in_table(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_in_table(b, tag), start_tag_in_table(c, tag)),
{
    hide(crate::head::in_head);
    hide(crate::table::to_table);
    hide(crate::table::in_table_otherwise);
    only_compose!();
    broadcast use {st_insert_marker, st_insert_html, st_switch, st_insert_bare, st_reprocess, st_unexpected, st_pop_until, st_reset_mode, st_insert_void, st_pop, st_in_head, st_to_table, st_in_table_otherwise, li_insert_marker, li_insert_html, li_switch, li_insert_bare, li_reprocess, re_has, li_unexpected, li_pop_until, li_reset_mode, li_insert_void, re_in_template_contents, li_pop, li_in_head, li_to_table, li_in_table_otherwise};
    assert(like(b, c));
    let t = Token::StartTag(tag);
    let id = b.nodes.at.len();
    assert(like(Builder { form: Form::Element(id), ..b.unexpected(t).insert_html(tag) }, Builder { form: Form::Element(id), ..c.unexpected(t).insert_html(tag) }));
}

pub broadcast proof fn li_start_tag_in_table(b: Builder, c: Builder, tag: Tag)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] start_tag_in_table(b, tag), #[trigger] start_tag_in_table(c, tag)),
{
    hide(start_tag_in_table);
    st_start_tag_in_table(b, tag);
    st_start_tag_in_table(c, tag);
    if same(b, c) {
        al_start_tag_in_table(b, c, tag);
    }
}

} // verus!

steady_only!(
    st_in_table,
    in_table(b, t: Token),
    hide[crate::body::in_body, crate::head::in_head, crate::table::in_table_otherwise, crate::table::start_tag_in_table],
    steady[st_switch_for_now, st_reprocess, st_insert_misc_here, st_unexpected, st_pop_until, st_reset_mode, st_in_body, st_in_head, st_in_table_otherwise, st_start_tag_in_table]
);

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_in_table(b: Builder, c: Builder, t: Token)
    requires
        same(b, c),
    ensures
        like(in_table(b, t), in_table(c, t)),
{
    hide(crate::body::in_body);
    hide(crate::head::in_head);
    hide(crate::table::in_table_otherwise);
    hide(crate::table::start_tag_in_table);
    only_compose!();
    broadcast use {st_switch_for_now, st_reprocess, st_insert_misc_here, st_unexpected, st_pop_until, st_reset_mode, st_in_body, st_in_head, st_in_table_otherwise, st_start_tag_in_table, re_current_is, li_switch_for_now, li_reprocess, li_insert_misc_here, li_unexpected, re_has, li_pop_until, li_reset_mode, li_in_body, li_in_head, li_in_table_otherwise, li_start_tag_in_table};
    assert(like(b, c));
    assert(like(Builder { table_characters: Seq::empty(), ..b }, Builder { table_characters: Seq::empty(), ..c }));
}

pub broadcast proof fn li_in_table(b: Builder, c: Builder, t: Token)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] in_table(b, t), #[trigger] in_table(c, t)),
{
    hide(in_table);
    st_in_table(b, t);
    st_in_table(c, t);
    if same(b, c) {
        al_in_table(b, c, t);
    }
}

} // verus!

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn st_table_characters_otherwise(b: Builder, s: Seq<u32>, n: nat)
    ensures
        steady(b, #[trigger] table_characters_otherwise(b, s, n)),
    decreases n,
{
    hides!(crate::table::in_table_otherwise);
    only_compose!();
    broadcast use {ops_steady, st_in_table_otherwise};
    if 0 < n <= s.len() {
        st_table_characters_otherwise(b, s, (n - 1) as nat);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_table_characters_otherwise(b: Builder, c: Builder, s: Seq<u32>, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] table_characters_otherwise(b, s, n), #[trigger] table_characters_otherwise(c, s, n)),
    decreases n,
{
    hides!(crate::table::in_table_otherwise);
    only_compose!();
    broadcast use {reads, ops_steady, ops_alike, st_in_table_otherwise, li_in_table_otherwise};
    st_table_characters_otherwise(b, s, n);
    st_table_characters_otherwise(c, s, n);
    if same(b, c) && 0 < n <= s.len() {
        li_table_characters_otherwise(b, c, s, (n - 1) as nat);
    }
}

} // verus!

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn st_insert_table_characters(b: Builder, s: Seq<u32>, n: nat)
    ensures
        steady(b, #[trigger] insert_table_characters(b, s, n)),
    decreases n,
{
    only_compose!();
    broadcast use {ops_steady};
    if 0 < n <= s.len() {
        st_insert_table_characters(b, s, (n - 1) as nat);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_insert_table_characters(b: Builder, c: Builder, s: Seq<u32>, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] insert_table_characters(b, s, n), #[trigger] insert_table_characters(c, s, n)),
    decreases n,
{
    only_compose!();
    broadcast use {reads, ops_steady, ops_alike};
    st_insert_table_characters(b, s, n);
    st_insert_table_characters(c, s, n);
    if same(b, c) && 0 < n <= s.len() {
        li_insert_table_characters(b, c, s, (n - 1) as nat);
    }
}

} // verus!

mode!(
    st_in_table_text,
    al_in_table_text,
    li_in_table_text,
    in_table_text(b, t: Token),
    hide[crate::table::table_characters_otherwise, crate::table::insert_table_characters],
    steady[st_unexpected, st_push, st_switch, st_reprocess, st_table_characters_otherwise, st_insert_table_characters],
    alike[li_unexpected, li_push, li_switch, li_reprocess, li_table_characters_otherwise, li_insert_table_characters]
);

mode!(
    st_close_caption,
    al_close_caption,
    li_close_caption,
    close_caption(b),
    hide[],
    steady[st_close_element, st_clear_formatting, st_switch],
    alike[li_close_element, li_clear_formatting, li_switch]
);

mode!(
    st_in_caption,
    al_in_caption,
    li_in_caption,
    in_caption(b, t: Token),
    hide[crate::body::in_body, crate::table::close_caption],
    steady[st_unexpected, st_reprocess, st_in_body, st_close_caption],
    alike[re_has, li_unexpected, li_reprocess, li_in_body, li_close_caption]
);

mode!(
    st_in_column_group,
    al_in_column_group,
    li_in_column_group,
    in_column_group(b, t: Token),
    hide[crate::body::start_html, crate::body::in_body, crate::head::in_head],
    steady[st_insert_character, st_insert_misc_here, st_unexpected, st_insert_void, st_pop, st_switch, st_reprocess, st_start_html, st_in_body, st_in_head],
    alike[re_current_is, li_insert_character, li_insert_misc_here, li_unexpected, li_insert_void, li_pop, li_switch, li_reprocess, li_start_html, li_in_body, li_in_head]
);

mode!(
    st_in_table_body,
    al_in_table_body,
    li_in_table_body,
    in_table_body(b, t: Token),
    hide[crate::table::to_table_body, crate::table::in_table],
    steady[st_unexpected, st_pop, st_switch, st_reprocess, st_insert_html, st_insert_bare, st_to_table_body, st_in_table],
    alike[re_has, li_unexpected, li_pop, li_switch, li_reprocess, li_insert_html, li_insert_bare, li_to_table_body, li_in_table]
);

mode!(
    st_in_row,
    al_in_row,
    li_in_row,
    in_row(b, t: Token),
    hide[crate::table::to_table_row, crate::table::in_table],
    steady[st_pop_the, st_switch, st_insert_html, st_insert_marker, st_unexpected, st_reprocess, st_to_table_row, st_in_table],
    alike[re_has, li_pop_the, li_switch, li_insert_html, li_insert_marker, li_unexpected, li_reprocess, li_to_table_row, li_in_table]
);

mode!(
    st_close_cell,
    al_close_cell,
    li_close_cell,
    close_cell(b),
    hide[],
    steady[st_close_element, st_clear_formatting, st_switch],
    alike[li_close_element, li_clear_formatting, li_switch]
);

mode!(
    st_in_cell,
    al_in_cell,
    li_in_cell,
    in_cell(b, t: Token),
    hide[crate::body::in_body, crate::table::close_cell],
    steady[st_unexpected, st_close_element, st_clear_formatting, st_switch, st_reprocess, st_fail, st_in_body, st_close_cell],
    alike[re_has, li_unexpected, li_close_element, li_clear_formatting, li_switch, li_reprocess, li_fail, li_in_body, li_close_cell]
);

mode!(
    st_change_template_mode,
    al_change_template_mode,
    li_change_template_mode,
    change_template_mode(b, m: Mode, t: Token),
    hide[],
    steady[st_pop_template_mode, st_push_template_mode, st_switch, st_reprocess],
    alike[li_pop_template_mode, li_push_template_mode, li_switch, li_reprocess]
);

mode!(
    st_in_template,
    al_in_template,
    li_in_template,
    in_template(b, t: Token),
    hide[crate::body::in_body, crate::head::in_head, crate::template::change_template_mode, crate::template::end_of_file_in_template],
    steady[st_unexpected, st_in_body, st_in_head, st_change_template_mode, st_end_of_file_in_template],
    alike[li_unexpected, li_in_body, li_in_head, li_change_template_mode, li_end_of_file_in_template]
);

verus! {

pub broadcast proof fn st_pop_foreign(b: Builder)
    ensures
        steady(b, #[trigger] pop_foreign(b)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    if b.open.len() > 0 {
        lemma_pop_len(b);
        st_pop(b);
        st_pop_foreign(b.pop());
    }
}

pub broadcast proof fn li_pop_foreign(b: Builder, c: Builder)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] pop_foreign(b), #[trigger] pop_foreign(c)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    st_pop_foreign(b);
    st_pop_foreign(c);
    if same(b, c) && b.open.len() > 0 {
        lemma_pop_len(b);
        lemma_pop_len(c);
        li_pop(b, c);
        st_pop(b);
        st_pop(c);
        st_pop_foreign(b.pop());
        st_pop_foreign(c.pop());
        li_pop_foreign(b.pop(), c.pop());
    }
}

} // verus!

verus! {

/// Elements outside HTML have no steps, so leaving them copies nothing.
proof fn sm_pop_foreign(b: Builder, c: Builder)
    requires
        same(b, c),
    ensures
        same(pop_foreign(b), pop_foreign(c)),
    decreases b.open.len(),
{
    if b.open.len() > 0 {
        let id = b.open.last();
        if let Some(e) = b.nodes.element(id) {
            if !takes_html(e) {
                let (x, y) = (Builder { open: b.open.drop_last(), ..b }, Builder { open: b.open.drop_last(), ..c });
                crate::interp::copies::lemma_finish_other(x, id);
                crate::interp::copies::lemma_finish_other(y, id);
                sm_pop_foreign(b.pop(), c.pop());
            }
        }
    }
}

} // verus!

rd!(re_at_foreign_template, at_foreign_template(b), re_patch);

mode!(
    st_by_mode,
    al_by_mode,
    li_by_mode,
    by_mode(b, t: Token),
    hide[crate::after::after_body, crate::after::in_frameset, crate::after::after_frameset, crate::after::after_after_body, crate::after::after_after_frameset, crate::body::in_body, crate::head::initial, crate::head::before_html, crate::head::before_head, crate::head::in_head, crate::head::in_head_noscript, crate::head::after_head, crate::head::text, crate::table::in_table, crate::table::in_table_text, crate::table::in_caption, crate::table::in_column_group, crate::table::in_table_body, crate::table::in_row, crate::table::in_cell, crate::template::in_template],
    steady[st_after_body, st_in_frameset, st_after_frameset, st_after_after_body, st_after_after_frameset, st_in_body, st_initial, st_before_html, st_before_head, st_in_head, st_in_head_noscript, st_after_head, st_text, st_in_table, st_in_table_text, st_in_caption, st_in_column_group, st_in_table_body, st_in_row, st_in_cell, st_in_template],
    alike[li_after_body, li_in_frameset, li_after_frameset, li_after_after_body, li_after_after_frameset, li_in_body, li_initial, li_before_html, li_before_head, li_in_head, li_in_head_noscript, li_after_head, li_text, li_in_table, li_in_table_text, li_in_caption, li_in_column_group, li_in_table_body, li_in_row, li_in_cell, li_in_template]
);

steady_only!(
    st_break_out,
    break_out(b, t: Token),
    hide[crate::foreign::pop_foreign, crate::foreign::at_foreign_template, crate::document::by_mode],
    steady[st_unexpected_in_foreign, st_pop_foreign, st_by_mode]
);

verus! {

proof fn sm_unexpected_in_foreign(b: Builder, c: Builder, t: Token)
    requires
        same(b, c),
    ensures
        same(b.unexpected_in_foreign(t), c.unexpected_in_foreign(t)),
{
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_break_out(b: Builder, c: Builder, t: Token)
    requires
        same(b, c),
    ensures
        like(break_out(b, t), break_out(c, t)),
{
    hide(crate::foreign::pop_foreign);
    hide(crate::foreign::at_foreign_template);
    hide(crate::document::by_mode);
    only_compose!();
    broadcast use {st_unexpected_in_foreign, st_pop_foreign, st_by_mode, li_unexpected_in_foreign, li_pop_foreign, re_at_foreign_template, li_by_mode};
    assert(like(b, c));
    sm_unexpected_in_foreign(b, c, t);
    sm_pop_foreign(b.unexpected_in_foreign(t), c.unexpected_in_foreign(t));
}

pub broadcast proof fn li_break_out(b: Builder, c: Builder, t: Token)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] break_out(b, t), #[trigger] break_out(c, t)),
{
    hide(break_out);
    st_break_out(b, t);
    st_break_out(c, t);
    if same(b, c) {
        al_break_out(b, c, t);
    }
}

} // verus!

mode!(
    st_foreign_start_tag,
    al_foreign_start_tag,
    li_foreign_start_tag,
    foreign_start_tag(b, tag: Tag),
    hide[],
    steady[st_insert_foreign, st_fail],
    alike[re_current_namespace, li_insert_foreign, li_fail]
);

mode!(
    st_end_tag_at_template,
    al_end_tag_at_template,
    li_end_tag_at_template,
    end_tag_at_template(b, tag: Tag),
    hide[crate::head::in_head],
    steady[st_in_head],
    alike[li_in_head]
);

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn st_foreign_end_tag_from(b: Builder, tag: Tag, n: nat)
    ensures
        steady(b, #[trigger] foreign_end_tag_from(b, tag, n)),
    decreases n,
{
    hides!(crate::foreign::end_tag_at_template, crate::document::by_mode);
    only_compose!();
    broadcast use {ops_steady, st_end_tag_at_template, st_by_mode};
    if 0 < n <= b.open.len() {
        st_foreign_end_tag_from(b, tag, (n - 1) as nat);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_foreign_end_tag_from(b: Builder, c: Builder, tag: Tag, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] foreign_end_tag_from(b, tag, n), #[trigger] foreign_end_tag_from(c, tag, n)),
    decreases n,
{
    hides!(crate::foreign::end_tag_at_template, crate::document::by_mode);
    only_compose!();
    broadcast use {reads, ops_steady, ops_alike, st_end_tag_at_template, st_by_mode, li_end_tag_at_template, li_by_mode};
    st_foreign_end_tag_from(b, tag, n);
    st_foreign_end_tag_from(c, tag, n);
    if same(b, c) && 0 < n <= b.open.len() {
        li_foreign_end_tag_from(b, c, tag, (n - 1) as nat);
    }
}

} // verus!

mode!(
    st_foreign_end_tag,
    al_foreign_end_tag,
    li_foreign_end_tag,
    foreign_end_tag(b, tag: Tag),
    hide[crate::foreign::end_tag_at_template, crate::foreign::foreign_end_tag_from],
    steady[st_fail, st_unexpected_in_foreign, st_end_tag_at_template, st_foreign_end_tag_from],
    alike[li_fail, li_unexpected_in_foreign, re_current_is, li_end_tag_at_template, li_foreign_end_tag_from]
);

mode!(
    st_in_foreign_content,
    al_in_foreign_content,
    li_in_foreign_content,
    in_foreign_content(b, t: Token),
    hide[crate::foreign::break_out, crate::foreign::foreign_start_tag, crate::foreign::foreign_end_tag],
    steady[st_unexpected_in_foreign, st_insert_character, st_frameset_not_ok, st_insert_misc_here, st_fail, st_break_out, st_foreign_start_tag, st_foreign_end_tag],
    alike[li_unexpected_in_foreign, li_insert_character, li_frameset_not_ok, li_insert_misc_here, li_fail, li_break_out, li_foreign_start_tag, li_foreign_end_tag]
);

rd!(
    re_for_html,
    for_html(b, t: Token),
    re_adjusted_current,
    re_current_namespace
);

mode!(
    st_dispatch,
    al_dispatch,
    li_dispatch,
    dispatch(b, t: Token),
    hide[crate::foreign::in_foreign_content, crate::document::by_mode, crate::document::for_html],
    steady[st_in_foreign_content, st_by_mode],
    alike[li_in_foreign_content, li_by_mode, re_for_html]
);

mode!(
    st_tell_tokenizer,
    al_tell_tokenizer,
    li_tell_tokenizer,
    tell_tokenizer(b),
    hide[],
    steady[],
    alike[re_current_namespace]
);

verus! {

/// The builder when it takes the first token.
spec fn taken(b: Builder) -> Builder {
    Builder {
        tokenizer: Tokenizer {
            emitted: b.tokenizer.emitted.subrange(1, b.tokenizer.emitted.len() as int),
            ..b.tokenizer
        },
        skip_newline: false,
        acknowledged: false,
        again: None,
        ..b
    }
}

/// What is left to do for the token `t` once a mode has taken it, but for telling the tokenizer.
spec fn handed_on(d: Builder, t: Token) -> Builder {
    match d.again {
        Some(u) => Builder {
            tokenizer: Tokenizer { emitted: seq![u] + d.tokenizer.emitted, ..d.tokenizer },
            ..d
        },
        None => d.error_if(
            t is StartTag && t->StartTag_0.self_closing && !d.acknowledged,
            Kind::NonVoidHtmlElementStartTagWithTrailingSolidus,
        ),
    }
}

proof fn li_handed_on(d: Builder, e: Builder, t: Token)
    requires
        like(d, e),
    ensures
        steady(d, handed_on(d, t)),
        like(handed_on(d, t), handed_on(e, t)),
{
}

proof fn lemma_taken(b: Builder)
    ensures
        ({
            let t = b.tokenizer.emitted[0];
            take_token(b) == if b.skip_newline && t == Token::Character(0xA) {
                taken(b)
            } else {
                tell_tokenizer(handed_on(dispatch(taken(b), t), t))
            }
        }),
        steady(b, taken(b)),
{
    hide(dispatch);
}

pub proof fn li_take_token(b: Builder, c: Builder)
    requires
        same(b, c),
    ensures
        steady(b, take_token(b)),
        steady(c, take_token(c)),
        like(take_token(b), take_token(c)),
{
    hide(dispatch);
    hide(take_token);
    hide(handed_on);
    hide(tell_tokenizer);
    lemma_taken(b);
    lemma_taken(c);
    let t = b.tokenizer.emitted[0];
    assert(same(taken(b), taken(c)));
    li_dispatch(taken(b), taken(c), t);
    let (d, e) = (dispatch(taken(b), t), dispatch(taken(c), t));
    li_handed_on(d, e, t);
    li_tell_tokenizer(handed_on(d, t), handed_on(e, t));
    st_dispatch(taken(b), t);
    st_tell_tokenizer(handed_on(d, t));
    st_dispatch(taken(c), t);
    li_handed_on(e, e, t);
    st_tell_tokenizer(handed_on(e, t));
}

} // verus!

verus! {

pub broadcast proof fn st_pop_all(b: Builder)
    ensures
        steady(b, #[trigger] pop_all(b)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    if b.open.len() > 0 {
        lemma_pop_len(b);
        st_pop(b);
        st_pop_all(b.pop());
    }
}

pub broadcast proof fn li_pop_all(b: Builder, c: Builder)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] pop_all(b), #[trigger] pop_all(c)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    st_pop_all(b);
    st_pop_all(c);
    if same(b, c) && b.open.len() > 0 {
        lemma_pop_len(b);
        lemma_pop_len(c);
        li_pop(b, c);
        st_pop(b);
        st_pop(c);
        st_pop_all(b.pop());
        st_pop_all(c.pop());
        li_pop_all(b.pop(), c.pop());
    }
}

} // verus!

mode!(
    st_the_end,
    al_the_end,
    li_the_end,
    the_end(b),
    hide[crate::document::pop_all],
    steady[st_checkpoint, st_pop_all],
    alike[li_checkpoint, li_pop_all]
);
