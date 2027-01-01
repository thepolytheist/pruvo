//! [`super::frame`] for the rules of "in body", "in head" and "in template".

use super::frame::op;
use super::frame::rd;
#[cfg(verus_only)]
use super::frame::*;
#[cfg(verus_only)]
use super::frame_agency::*;
use super::frame_agency::{mode, steady_only};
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

op!(
    st_add_attributes,
    li_add_attributes,
    add_attributes(b, id: nat, tag: Tag),
    sz_add_attributes
);

mode!(
    st_start_html,
    al_start_html,
    li_start_html,
    start_html(b, tag: Tag),
    hide[crate::body::add_attributes],
    steady[st_unexpected, st_fail, st_add_attributes],
    alike[li_unexpected, re_has_template, li_fail, li_add_attributes]
);

rd!(re_body_is_second, body_is_second(b));

mode!(
    st_start_body,
    al_start_body,
    li_start_body,
    start_body(b, tag: Tag),
    hide[crate::body::add_attributes, crate::body::body_is_second],
    steady[st_unexpected, st_frameset_not_ok, st_add_attributes],
    alike[li_unexpected, re_has_template, li_frameset_not_ok, li_add_attributes, re_body_is_second]
);

mode!(
    st_start_frameset,
    al_start_frameset,
    li_start_frameset,
    start_frameset(b, tag: Tag),
    hide[crate::body::body_is_second],
    steady[st_unexpected, st_remove_node, st_pop_to, st_insert_html, st_switch],
    alike[li_unexpected, li_remove_node, li_pop_to, li_insert_html, li_switch, re_body_is_second]
);

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn st_close_item(b: Builder, n: nat, set: Seq<&'static str>)
    ensures
        steady(b, #[trigger] close_item(b, n, set)),
    decreases n,
{
    only_compose!();
    broadcast use {ops_steady};
    if 0 < n <= b.open.len() {
        st_close_item(b, (n - 1) as nat, set);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_close_item(b: Builder, c: Builder, n: nat, set: Seq<&'static str>)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] close_item(b, n, set), #[trigger] close_item(c, n, set)),
    decreases n,
{
    only_compose!();
    broadcast use {reads, ops_steady, ops_alike};
    st_close_item(b, n, set);
    st_close_item(c, n, set);
    if same(b, c) && 0 < n <= b.open.len() {
        li_close_item(b, c, (n - 1) as nat, set);
    }
}

} // verus!

mode!(
    st_start_item,
    al_start_item,
    li_start_item,
    start_item(b, tag: Tag, set: Seq<&'static str>),
    hide[crate::body::close_item],
    steady[st_frameset_not_ok, st_close_p_in_scope, st_insert_html, st_close_item],
    alike[li_frameset_not_ok, li_close_p_in_scope, li_insert_html, li_close_item]
);

mode!(
    st_start_a,
    al_start_a,
    li_start_a,
    start_a(b, tag: Tag),
    hide[crate::adoption::adoption_agency],
    steady[st_unexpected, st_forget, st_close, st_reconstruct, st_insert_html, st_push_formatting, st_adoption_agency],
    alike[re_formatting_named, li_unexpected, li_forget, li_close, li_reconstruct, li_insert_html, li_push_formatting, li_adoption_agency]
);

mode!(
    st_start_nobr,
    al_start_nobr,
    li_start_nobr,
    start_nobr(b, tag: Tag),
    hide[crate::adoption::adoption_agency],
    steady[st_reconstruct, st_unexpected, st_insert_html, st_push_formatting, st_adoption_agency],
    alike[li_reconstruct, re_has, li_unexpected, li_insert_html, li_push_formatting, li_adoption_agency]
);

mode!(
    st_start_input,
    al_start_input,
    li_start_input,
    start_input(b, tag: Tag),
    hide[],
    steady[st_unexpected, st_pop_until, st_reconstruct, st_insert_void, st_frameset_not_ok],
    alike[re_context_is, li_unexpected, re_has, li_pop_until, li_reconstruct, li_insert_void, li_frameset_not_ok]
);

mode!(
    st_leave_option,
    al_leave_option,
    li_leave_option,
    leave_option(b, except: Seq<&'static str>, set: Seq<&'static str>),
    hide[],
    steady[st_implied_end_tags, st_error_if],
    alike[li_implied_end_tags, li_error_if, re_has]
);

mode!(
    st_start_option,
    al_start_option,
    li_start_option,
    start_option(b, tag: Tag),
    hide[crate::body::leave_option],
    steady[st_pop, st_reconstruct, st_insert_html, st_leave_option],
    alike[re_has, re_current_is, li_pop, li_reconstruct, li_insert_html, li_leave_option]
);

mode!(
    st_start_ruby,
    al_start_ruby,
    li_start_ruby,
    start_ruby(b, tag: Tag),
    hide[],
    steady[st_implied_end_tags, st_expect_current, st_insert_html],
    alike[re_has, li_implied_end_tags, li_expect_current, li_insert_html]
);

mode!(
    st_start_template,
    al_start_template,
    li_start_template,
    start_template(b, tag: Tag),
    hide[crate::patch::patch_scope, crate::patch::prepare_patch],
    steady[st_insert_marker, st_frameset_not_ok, st_switch, st_push_template_mode, st_create_html, st_push, st_insert_element, st_insert_html, st_prepare_patch],
    alike[li_insert_marker, li_frameset_not_ok, li_switch, li_push_template_mode, re_place, li_create_html, li_push, li_insert_element, li_insert_html, re_patch_scope, sm_prepare_patch]
);

mode!(
    st_end_template,
    al_end_template,
    li_end_template,
    end_template(b, tag: Tag),
    hide[crate::patch::end_patch],
    steady[st_unexpected, st_pop_while, st_expect_current, st_close_template, st_end_patch],
    alike[re_has_template, li_unexpected, li_pop_while, li_expect_current, li_close_template, li_end_patch]
);

mode!(
    st_in_head_otherwise,
    al_in_head_otherwise,
    li_in_head_otherwise,
    in_head_otherwise(b, t: Token),
    hide[],
    steady[st_pop_the, st_switch, st_reprocess],
    alike[li_pop_the, li_switch, li_reprocess]
);

mode!(
    st_in_head,
    al_in_head,
    li_in_head,
    in_head(b, t: Token),
    hide[crate::body::start_html, crate::head::start_template, crate::head::end_template, crate::head::in_head_otherwise],
    steady[st_insert_character, st_insert_misc_here, st_unexpected, st_insert_void, st_insert_text_element, st_insert_html, st_switch, st_pop_the, st_start_html, st_start_template, st_end_template, st_in_head_otherwise],
    alike[li_insert_character, li_insert_misc_here, li_unexpected, li_insert_void, li_insert_text_element, li_insert_html, li_switch, li_pop_the, li_start_html, li_start_template, li_end_template, li_in_head_otherwise]
);

steady_only!(
    st_start_tag,
    start_tag(b, tag: Tag),
    hide[crate::body::start_html, crate::body::start_body, crate::body::start_frameset, crate::body::start_item, crate::body::start_a, crate::body::start_nobr, crate::body::start_input, crate::body::leave_option, crate::body::start_option, crate::body::start_ruby, crate::head::in_head],
    steady[st_close_p_in_scope, st_insert_html, st_error, st_pop, st_frameset_not_ok, st_unexpected, st_switch_tokenizer, st_implied_end_tags, st_pop_until, st_reconstruct, st_push_formatting, st_insert_marker, st_switch, st_insert_void, st_reprocess, st_insert_text_element, st_insert_foreign, st_start_html, st_start_body, st_start_frameset, st_start_item, st_start_a, st_start_nobr, st_start_input, st_leave_option, st_start_option, st_start_ruby, st_in_head]
);

verus! {

/// What [`start_tag`] does in its branch 5.
spec fn start_tag_5(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.close_p_in_scope().insert_html(tag)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_5(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_5(b, tag), start_tag_5(c, tag)),
{
    only_compose!();
    broadcast use {st_close_p_in_scope, st_insert_html, li_close_p_in_scope, li_insert_html};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 6.
spec fn start_tag_6(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    let b = b.close_p_in_scope();
        let b = if b.current_is(names(headings())) {
            b.error(Kind::ElementNotClosed).pop()
        } else {
            b
        };
        b.insert_html(tag)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_6(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_6(b, tag), start_tag_6(c, tag)),
{
    only_compose!();
    broadcast use {st_close_p_in_scope, st_error, st_pop, st_insert_html, li_close_p_in_scope, re_current_is, li_error, li_pop, li_insert_html};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 7.
spec fn start_tag_7(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    Builder { skip_newline: true, ..b.close_p_in_scope().insert_html(tag).frameset_not_ok() }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_7(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_7(b, tag), start_tag_7(c, tag)),
{
    only_compose!();
    broadcast use {st_close_p_in_scope, st_insert_html, st_frameset_not_ok, li_close_p_in_scope, li_insert_html, li_frameset_not_ok};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 8.
spec fn start_tag_8(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    if !(b.form is Null) && !b.in_template_contents() {
            b.unexpected(t)
        } else {
            let b = b.close_p_in_scope();
            let id = b.nodes.at.len();
            let c = b.insert_html(tag);
            if b.in_template_contents() {
                c
            } else {
                Builder { form: Form::Element(id), ..c }
            }
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_8(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_8(b, tag), start_tag_8(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_close_p_in_scope, st_insert_html, re_in_template_contents, li_unexpected, li_close_p_in_scope, li_insert_html};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 11.
spec fn start_tag_11(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.close_p_in_scope().insert_html(tag).switch_tokenizer(State::Plaintext)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_11(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_11(b, tag), start_tag_11(c, tag)),
{
    only_compose!();
    broadcast use {st_close_p_in_scope, st_insert_html, st_switch_tokenizer, li_close_p_in_scope, li_insert_html, li_switch_tokenizer};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 12.
spec fn start_tag_12(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    let b = if b.has(names(seq!["button"]), Scope::Default) {
            b.unexpected(t).implied_end_tags(Seq::empty()).pop_until(names(seq!["button"]))
        } else {
            b
        };
        b.reconstruct().insert_html(tag).frameset_not_ok()
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_12(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_12(b, tag), start_tag_12(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_implied_end_tags, st_pop_until, st_reconstruct, st_insert_html, st_frameset_not_ok, re_has, li_unexpected, li_implied_end_tags, li_pop_until, li_reconstruct, li_insert_html, li_frameset_not_ok};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 14.
spec fn start_tag_14(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.reconstruct().insert_html(tag).push_formatting()
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_14(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_14(b, tag), start_tag_14(c, tag)),
{
    only_compose!();
    broadcast use {st_reconstruct, st_insert_html, st_push_formatting, li_reconstruct, li_insert_html, li_push_formatting};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 16.
spec fn start_tag_16(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.reconstruct().insert_html(tag).insert_marker().frameset_not_ok()
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_16(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_16(b, tag), start_tag_16(c, tag)),
{
    only_compose!();
    broadcast use {st_reconstruct, st_insert_html, st_insert_marker, st_frameset_not_ok, li_reconstruct, li_insert_html, li_insert_marker, li_frameset_not_ok};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 17.
spec fn start_tag_17(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    let b = if b.quirks != Quirks::Quirks {
            b.close_p_in_scope()
        } else {
            b
        };
        b.insert_html(tag).frameset_not_ok().switch(Mode::InTable)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_17(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_17(b, tag), start_tag_17(c, tag)),
{
    only_compose!();
    broadcast use {st_close_p_in_scope, st_insert_html, st_frameset_not_ok, st_switch, li_close_p_in_scope, li_insert_html, li_frameset_not_ok, li_switch};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 18.
spec fn start_tag_18(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.reconstruct().insert_void(tag).frameset_not_ok()
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_18(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_18(b, tag), start_tag_18(c, tag)),
{
    only_compose!();
    broadcast use {st_reconstruct, st_insert_void, st_frameset_not_ok, li_reconstruct, li_insert_void, li_frameset_not_ok};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 20.
spec fn start_tag_20(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.insert_void(tag)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_20(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_20(b, tag), start_tag_20(c, tag)),
{
    only_compose!();
    broadcast use {st_insert_void, li_insert_void};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 21.
spec fn start_tag_21(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    let b = b.close_p_in_scope();
        let b = if b.has(names(seq!["select"]), Scope::Default) {
            leave_option(b, seq![], seq!["option", "optgroup"])
        } else {
            b
        };
        b.insert_void(tag).frameset_not_ok()
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_21(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_21(b, tag), start_tag_21(c, tag)),
{
    hide(crate::body::leave_option);
    only_compose!();
    broadcast use {st_close_p_in_scope, st_insert_void, st_frameset_not_ok, st_leave_option, li_close_p_in_scope, re_has, li_insert_void, li_frameset_not_ok, li_leave_option};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 22.
spec fn start_tag_22(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.unexpected(t).reprocess(Token::StartTag(Tag { name: str("img"), ..tag }))
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_22(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_22(b, tag), start_tag_22(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_reprocess, li_unexpected, li_reprocess};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 23.
spec fn start_tag_23(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    Builder {
            skip_newline: true,
            ..b.insert_text_element(tag, State::Rcdata).frameset_not_ok()
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_23(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_23(b, tag), start_tag_23(c, tag)),
{
    only_compose!();
    broadcast use {st_insert_text_element, st_frameset_not_ok, li_insert_text_element, li_frameset_not_ok};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 24.
spec fn start_tag_24(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.close_p_in_scope().reconstruct().frameset_not_ok().insert_text_element(tag, State::Rawtext)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_24(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_24(b, tag), start_tag_24(c, tag)),
{
    only_compose!();
    broadcast use {st_close_p_in_scope, st_reconstruct, st_frameset_not_ok, st_insert_text_element, li_close_p_in_scope, li_reconstruct, li_frameset_not_ok, li_insert_text_element};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 25.
spec fn start_tag_25(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.frameset_not_ok().insert_text_element(tag, State::Rawtext)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_25(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_25(b, tag), start_tag_25(c, tag)),
{
    only_compose!();
    broadcast use {st_frameset_not_ok, st_insert_text_element, li_frameset_not_ok, li_insert_text_element};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 26.
spec fn start_tag_26(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.insert_text_element(tag, State::Rawtext)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_26(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_26(b, tag), start_tag_26(c, tag)),
{
    only_compose!();
    broadcast use {st_insert_text_element, li_insert_text_element};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 27.
spec fn start_tag_27(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    if b.context_is(names(seq!["select"])) {
            b.unexpected(t)
        } else if b.has(names(seq!["select"]), Scope::Default) {
            b.unexpected(t).pop_until(names(seq!["select"]))
        } else {
            b.reconstruct().insert_html(tag).frameset_not_ok()
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_27(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_27(b, tag), start_tag_27(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_pop_until, st_reconstruct, st_insert_html, st_frameset_not_ok, re_context_is, li_unexpected, re_has, li_pop_until, li_reconstruct, li_insert_html, li_frameset_not_ok};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 30.
spec fn start_tag_30(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.reconstruct().insert_foreign(Namespace::MathMl, tag.name, tag)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_30(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_30(b, tag), start_tag_30(c, tag)),
{
    only_compose!();
    broadcast use {st_reconstruct, st_insert_foreign, li_reconstruct, li_insert_foreign};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 31.
spec fn start_tag_31(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.reconstruct().insert_foreign(Namespace::Svg, tag.name, tag)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_31(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_31(b, tag), start_tag_31(c, tag)),
{
    only_compose!();
    broadcast use {st_reconstruct, st_insert_foreign, li_reconstruct, li_insert_foreign};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 32.
spec fn start_tag_32(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.unexpected(t)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_32(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_32(b, tag), start_tag_32(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, li_unexpected};
    assert(like(b, c));
}

/// What [`start_tag`] does in its branch 33.
spec fn start_tag_33(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    b.reconstruct().insert_html(tag)
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag_33(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag_33(b, tag), start_tag_33(c, tag)),
{
    only_compose!();
    broadcast use {st_reconstruct, st_insert_html, li_reconstruct, li_insert_html};
    assert(like(b, c));
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_start_tag(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(start_tag(b, tag), start_tag(c, tag)),
{
    hide(crate::body::start_html);
    hide(crate::body::start_body);
    hide(crate::body::start_frameset);
    hide(crate::body::start_item);
    hide(crate::body::start_a);
    hide(crate::body::start_nobr);
    hide(crate::body::start_input);
    hide(crate::body::leave_option);
    hide(crate::body::start_option);
    hide(crate::body::start_ruby);
    hide(crate::head::in_head);
    only_compose!();
    assert(like(b, c));
    let t = Token::StartTag(tag);
    if tag.name == str("html") {
        st_start_html(b, tag);
        st_start_html(c, tag);
        li_start_html(b, c, tag);
    } else if among(tag, head_elements()) {
        st_in_head(b, t);
        st_in_head(c, t);
        li_in_head(b, c, t);
    } else if tag.name == str("body") {
        st_start_body(b, tag);
        st_start_body(c, tag);
        li_start_body(b, c, tag);
    } else if tag.name == str("frameset") {
        st_start_frameset(b, tag);
        st_start_frameset(c, tag);
        li_start_frameset(b, c, tag);
    } else if among(
        tag,
        seq![
            "address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div",
            "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu",
            "nav", "ol", "p", "search", "section", "summary", "ul",
        ],
    ) {
        al_start_tag_5(b, c, tag);
    } else if among(tag, headings()) {
        al_start_tag_6(b, c, tag);
    } else if among(tag, seq!["pre", "listing"]) {
        al_start_tag_7(b, c, tag);
    } else if tag.name == str("form") {
        al_start_tag_8(b, c, tag);
    } else if tag.name == str("li") {
        st_start_item(b, tag, seq!["li"]);
        st_start_item(c, tag, seq!["li"]);
        li_start_item(b, c, tag, seq!["li"]);
    } else if among(tag, seq!["dd", "dt"]) {
        st_start_item(b, tag, seq!["dd", "dt"]);
        st_start_item(c, tag, seq!["dd", "dt"]);
        li_start_item(b, c, tag, seq!["dd", "dt"]);
    } else if tag.name == str("plaintext") {
        al_start_tag_11(b, c, tag);
    } else if tag.name == str("button") {
        al_start_tag_12(b, c, tag);
    } else if tag.name == str("a") {
        st_start_a(b, tag);
        st_start_a(c, tag);
        li_start_a(b, c, tag);
    } else if among(
        tag,
        seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"],
    ) {
        al_start_tag_14(b, c, tag);
    } else if tag.name == str("nobr") {
        st_start_nobr(b, tag);
        st_start_nobr(c, tag);
        li_start_nobr(b, c, tag);
    } else if among(tag, seq!["applet", "marquee", "object"]) {
        al_start_tag_16(b, c, tag);
    } else if tag.name == str("table") {
        al_start_tag_17(b, c, tag);
    } else if among(tag, seq!["area", "br", "embed", "img", "keygen", "wbr"]) {
        al_start_tag_18(b, c, tag);
    } else if tag.name == str("input") {
        st_start_input(b, tag);
        st_start_input(c, tag);
        li_start_input(b, c, tag);
    } else if among(tag, seq!["param", "source", "track"]) {
        al_start_tag_20(b, c, tag);
    } else if tag.name == str("hr") {
        al_start_tag_21(b, c, tag);
    } else if tag.name == str("image") {
        al_start_tag_22(b, c, tag);
    } else if tag.name == str("textarea") {
        al_start_tag_23(b, c, tag);
    } else if tag.name == str("xmp") {
        al_start_tag_24(b, c, tag);
    } else if tag.name == str("iframe") {
        al_start_tag_25(b, c, tag);
    } else if tag.name == str("noembed") || (b.scripting && tag.name == str("noscript")) {
        al_start_tag_26(b, c, tag);
    } else if tag.name == str("select") {
        al_start_tag_27(b, c, tag);
    } else if among(tag, seq!["option", "optgroup"]) {
        st_start_option(b, tag);
        st_start_option(c, tag);
        li_start_option(b, c, tag);
    } else if among(tag, seq!["rb", "rtc", "rp", "rt"]) {
        st_start_ruby(b, tag);
        st_start_ruby(c, tag);
        li_start_ruby(b, c, tag);
    } else if tag.name == str("math") {
        al_start_tag_30(b, c, tag);
    } else if tag.name == str("svg") {
        al_start_tag_31(b, c, tag);
    } else if among(
        tag,
        seq![
            "caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead",
            "tr",
        ],
    ) {
        al_start_tag_32(b, c, tag);
    } else {
        al_start_tag_33(b, c, tag);
    }
}

pub broadcast proof fn li_start_tag(b: Builder, c: Builder, tag: Tag)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] start_tag(b, tag), #[trigger] start_tag(c, tag)),
{
    hide(start_tag);
    st_start_tag(b, tag);
    st_start_tag(c, tag);
    if same(b, c) {
        al_start_tag(b, c, tag);
    }
}

} // verus!

mode!(
    st_end_body,
    al_end_body,
    li_end_body,
    end_body(b, t: Token),
    hide[],
    steady[st_error_if, st_switch],
    alike[li_error_if, re_other_open, li_switch]
);

steady_only!(
    st_end_form,
    end_form(b, tag: Tag),
    hide[],
    steady[st_unexpected, st_close_element, st_implied_end_tags, st_error_if, st_close]
);

verus! {

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_form(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_form(b, tag), end_form(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_close_element, st_implied_end_tags, st_error_if, st_close, re_in_template_contents, re_has, li_unexpected, li_close_element, re_has_node, li_implied_end_tags, li_error_if, li_close};
    assert(like(b, c));
    assert(like(Builder { form: Form::Null, ..b }, Builder { form: Form::Null, ..c }));
}

pub broadcast proof fn li_end_form(b: Builder, c: Builder, tag: Tag)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] end_form(b, tag), #[trigger] end_form(c, tag)),
{
    hide(end_form);
    st_end_form(b, tag);
    st_end_form(c, tag);
    if same(b, c) {
        al_end_form(b, c, tag);
    }
}

} // verus!

steady_only!(
    st_end_tag,
    end_tag(b, tag: Tag),
    hide[crate::adoption::any_other_end_tag, crate::adoption::adoption_agency, crate::body::end_body, crate::body::end_form, crate::head::in_head],
    steady[st_unexpected, st_reprocess, st_close_element, st_insert_bare, st_close_p, st_implied_end_tags, st_expect_current, st_pop_until, st_clear_formatting, st_reconstruct, st_insert_void, st_frameset_not_ok, st_any_other_end_tag, st_adoption_agency, st_end_body, st_end_form, st_in_head]
);

verus! {

/// What [`end_tag`] does in its branch 2.
spec fn end_tag_2(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    if !b.has(names(seq!["body"]), Scope::Default) {
            b.unexpected(t)
        } else {
            end_body(b, t)
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag_2(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag_2(b, tag), end_tag_2(c, tag)),
{
    hide(crate::body::end_body);
    only_compose!();
    broadcast use {st_unexpected, st_end_body, re_has, li_unexpected, li_end_body};
    assert(like(b, c));
}

/// What [`end_tag`] does in its branch 3.
spec fn end_tag_3(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    if !b.has(names(seq!["body"]), Scope::Default) {
            b.unexpected(t)
        } else {
            end_body(b, t).reprocess(t)
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag_3(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag_3(b, tag), end_tag_3(c, tag)),
{
    hide(crate::body::end_body);
    only_compose!();
    broadcast use {st_unexpected, st_reprocess, st_end_body, re_has, li_unexpected, li_reprocess, li_end_body};
    assert(like(b, c));
}

/// What [`end_tag`] does in its branch 4.
spec fn end_tag_4(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    if !b.has(same, Scope::Default) {
            b.unexpected(t)
        } else {
            b.close_element(same, Seq::empty())
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag_4(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag_4(b, tag), end_tag_4(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_close_element, re_has, li_unexpected, li_close_element};
    assert(like(b, c));
}

/// What [`end_tag`] does in its branch 6.
spec fn end_tag_6(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    if !b.has(names(seq!["p"]), Scope::Button) {
            b.unexpected(t).insert_bare("p").close_p()
        } else {
            b.close_p()
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag_6(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag_6(b, tag), end_tag_6(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_insert_bare, st_close_p, re_has, li_unexpected, li_insert_bare, li_close_p};
    assert(like(b, c));
}

/// What [`end_tag`] does in its branch 7.
spec fn end_tag_7(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    if !b.has(same, Scope::ListItem) {
            b.unexpected(t)
        } else {
            b.close_element(same, same)
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag_7(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag_7(b, tag), end_tag_7(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_close_element, re_has, li_unexpected, li_close_element};
    assert(like(b, c));
}

/// What [`end_tag`] does in its branch 8.
spec fn end_tag_8(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    if !b.has(same, Scope::Default) {
            b.unexpected(t)
        } else {
            b.close_element(same, same)
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag_8(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag_8(b, tag), end_tag_8(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_close_element, re_has, li_unexpected, li_close_element};
    assert(like(b, c));
}

/// What [`end_tag`] does in its branch 9.
spec fn end_tag_9(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    if !b.has(names(headings()), Scope::Default) {
            b.unexpected(t)
        } else {
            b.implied_end_tags(Seq::empty()).expect_current(same).pop_until(names(headings()))
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag_9(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag_9(b, tag), end_tag_9(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_implied_end_tags, st_expect_current, st_pop_until, re_has, li_unexpected, li_implied_end_tags, li_expect_current, li_pop_until};
    assert(like(b, c));
}

/// What [`end_tag`] does in its branch 11.
spec fn end_tag_11(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    if !b.has(same, Scope::Default) {
            b.unexpected(t)
        } else {
            b.close_element(same, Seq::empty()).clear_formatting()
        }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag_11(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag_11(b, tag), end_tag_11(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_close_element, st_clear_formatting, re_has, li_unexpected, li_close_element, li_clear_formatting};
    assert(like(b, c));
}

/// What [`end_tag`] does in its branch 12.
spec fn end_tag_12(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    b.unexpected(t).reconstruct().insert_void(bare("br")).frameset_not_ok()
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag_12(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag_12(b, tag), end_tag_12(c, tag)),
{
    only_compose!();
    broadcast use {st_unexpected, st_reconstruct, st_insert_void, st_frameset_not_ok, li_unexpected, li_reconstruct, li_insert_void, li_frameset_not_ok};
    assert(like(b, c));
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn al_end_tag(b: Builder, c: Builder, tag: Tag)
    requires
        same(b, c),
    ensures
        like(end_tag(b, tag), end_tag(c, tag)),
{
    hide(crate::adoption::any_other_end_tag);
    hide(crate::adoption::adoption_agency);
    hide(crate::body::end_body);
    hide(crate::body::end_form);
    hide(crate::head::in_head);
    only_compose!();
    assert(like(b, c));
    let t = Token::EndTag(tag);
    let same = seq![tag.name];
    if tag.name == str("template") {
        st_in_head(b, t);
        st_in_head(c, t);
        li_in_head(b, c, t);
    } else if tag.name == str("body") {
        al_end_tag_2(b, c, tag);
    } else if tag.name == str("html") {
        al_end_tag_3(b, c, tag);
    } else if among(
        tag,
        seq![
            "address", "article", "aside", "blockquote", "button", "center", "details", "dialog",
            "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup",
            "listing", "main", "menu", "nav", "ol", "pre", "search", "section", "select", "summary",
            "ul",
        ],
    ) {
        al_end_tag_4(b, c, tag);
    } else if tag.name == str("form") {
        st_end_form(b, tag);
        st_end_form(c, tag);
        li_end_form(b, c, tag);
    } else if tag.name == str("p") {
        al_end_tag_6(b, c, tag);
    } else if tag.name == str("li") {
        al_end_tag_7(b, c, tag);
    } else if among(tag, seq!["dd", "dt"]) {
        al_end_tag_8(b, c, tag);
    } else if among(tag, headings()) {
        al_end_tag_9(b, c, tag);
    } else if among(
        tag,
        seq![
            "a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong",
            "tt", "u",
        ],
    ) {
        st_adoption_agency(b, tag);
        st_adoption_agency(c, tag);
        li_adoption_agency(b, c, tag);
    } else if among(tag, seq!["applet", "marquee", "object"]) {
        al_end_tag_11(b, c, tag);
    } else if tag.name == str("br") {
        al_end_tag_12(b, c, tag);
    } else {
        st_any_other_end_tag(b, tag);
        st_any_other_end_tag(c, tag);
        li_any_other_end_tag(b, c, tag);
    }
}

pub broadcast proof fn li_end_tag(b: Builder, c: Builder, tag: Tag)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] end_tag(b, tag), #[trigger] end_tag(c, tag)),
{
    hide(end_tag);
    st_end_tag(b, tag);
    st_end_tag(c, tag);
    if same(b, c) {
        al_end_tag(b, c, tag);
    }
}

} // verus!

mode!(
    st_end_of_file_in_template,
    al_end_of_file_in_template,
    li_end_of_file_in_template,
    end_of_file_in_template(b),
    hide[],
    steady[st_stop, st_unexpected, st_close_template, st_reprocess],
    alike[re_has_template, li_stop, li_unexpected, li_close_template, li_reprocess]
);

mode!(
    st_in_body,
    al_in_body,
    li_in_body,
    in_body(b, t: Token),
    hide[crate::body::start_tag, crate::body::end_tag, crate::template::end_of_file_in_template],
    steady[st_unexpected, st_reconstruct, st_insert_character, st_frameset_not_ok, st_insert_misc_here, st_error_if, st_stop, st_start_tag, st_end_tag, st_end_of_file_in_template],
    alike[li_unexpected, li_reconstruct, li_insert_character, li_frameset_not_ok, li_insert_misc_here, li_error_if, re_other_open, li_stop, li_start_tag, li_end_tag, li_end_of_file_in_template]
);
