//! What each insertion mode does to the shape and the size of the tree.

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
use crate::interp::adopt::{has_entry, lemma_adoption_agency, lemma_error, lemma_formatting_named};
#[cfg(verus_only)]
use crate::interp::compose::only_compose;
#[cfg(verus_only)]
use crate::interp::grown::*;
#[cfg(verus_only)]
use crate::interp::grown_adopt::*;
#[cfg(verus_only)]
use crate::interp::grown_copies::*;
#[cfg(verus_only)]
use crate::interp::grown_patch::*;
#[cfg(verus_only)]
use crate::interp::in_body::*;
#[cfg(verus_only)]
use crate::interp::lengths::*;
#[cfg(verus_only)]
use crate::interp::modes::ready;
#[cfg(verus_only)]
use crate::interp::shape::*;
#[cfg(verus_only)]
use crate::interp::sizes::*;
#[cfg(verus_only)]
use crate::interp::stack::{base, calm, class_of, good, kinds, lemma_open_at, lemma_reconstruct};
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::patch::*;
#[cfg(verus_only)]
use crate::quirks::Quirks;
#[cfg(verus_only)]
use crate::table::*;
#[cfg(verus_only)]
use crate::template::*;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

pub broadcast group steps {
    step_fail,
    step_switch,
    step_switch_for_now,
    step_switch_tokenizer,
    step_reprocess,
    step_stop,
    step_frameset_not_ok,
    step_acknowledge,
    step_error,
    step_error_if,
    step_unexpected,
    step_unexpected_in_foreign,
    step_push_template_mode,
    step_pop_template_mode,
    step_expect_current,
    step_pop,
    step_pop_the,
    step_close,
    step_pop_until,
    step_pop_to,
    step_clear_back_to,
    step_pop_while,
    step_implied,
    step_close_element,
    step_close_p_in_scope,
    step_close_p,
    step_reset_mode,
    step_insert_marker,
    step_clear_formatting,
    step_forget,
    step_insert_html,
    step_insert_bare,
    step_insert_void,
    step_insert_foreign,
    step_insert_text_element,
    step_insert_character,
    step_insert_misc_here,
    step_insert_misc_in_document,
    step_reconstruct,
    step_any_other_end_tag,
}

/// What processing the token `t` can add to the size of the tree.
pub open spec fn growth(b: Builder, t: Token) -> nat {
    45 * (listed_in(b) + token_size(t))
}

/// `t` is to be processed again, and was not before.
pub open spec fn handed(b: Builder, c: Builder) -> bool {
    b.again is None && c.again is Some
}

/// How much longer the list of active formatting elements can be after `t`: only the mode that does not
/// hand on the token puts an element for it into the list.
pub open spec fn more_listed(b: Builder, c: Builder, t: Token) -> nat {
    if handed(b, c) {
        0
    } else {
        token_size(t)
    }
}

/// `c` is `b` after it processed `t`.
pub open spec fn moved(b: Builder, c: Builder, t: Token) -> bool {
    &&& widened(b, c, growth(b, t), more_listed(b, c, t))
    &&& handed(b, c) ==> token_size(c.again->Some_0) <= token_size(t)
}

/// The first open element is `html`.
pub open spec fn rooted(b: Builder) -> bool {
    b.open.len() > 0 ==> class_of(b.nodes, b.open[0]) is Html
}

/// The names of the elements that the tree builder makes without a token.
pub proof fn lemma_bare()
    ensures
        str("html").len() <= 8,
        str("head").len() <= 8,
        str("body").len() <= 8,
        str("p").len() <= 8,
        str("br").len() <= 8,
        str("colgroup").len() <= 8,
        str("tbody").len() <= 8,
        str("tr").len() <= 8,
        tag_size(bare("br")) <= 9,
        tag_size(bare("html")) <= 9,
        tag_size(bare("head")) <= 9,
{
    reveal_strlit("html");
    reveal_strlit("head");
    reveal_strlit("body");
    reveal_strlit("p");
    reveal_strlit("br");
    reveal_strlit("colgroup");
    reveal_strlit("tbody");
    reveal_strlit("tr");
}

/// A formatting element is none of `body`, `option` and `select`.
pub proof fn lemma_formatting_name(name: Seq<u32>)
    requires
        names(seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"]).contains(name),
    ensures
        class(name) is Other,
        unlike(name),
        name != str("template"),
{
    set_a_b_big_14();
    set_template();
    assert(names(seq!["template"])[0] == str("template"));
    reveal_strlit("body");
    reveal_strlit("option");
    reveal_strlit("select");
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("big");
    reveal_strlit("code");
    reveal_strlit("em");
    reveal_strlit("font");
    reveal_strlit("i");
    reveal_strlit("nobr");
    reveal_strlit("s");
    reveal_strlit("small");
    reveal_strlit("strike");
    reveal_strlit("strong");
    reveal_strlit("tt");
    reveal_strlit("u");
    assert(str("code")[0] == 'c' as u32);
    assert(str("body")[0] == 'b' as u32);
    assert(str("font")[0] == 'f' as u32);
    assert(str("nobr")[0] == 'n' as u32);
    assert(str("option")[0] == 'o' as u32);
    assert(str("select")[1] == 'e' as u32);
    assert(str("strike")[1] == 't' as u32);
    assert(str("strong")[1] == 't' as u32);
    assert(str("strike")[0] == 's' as u32);
    assert(str("strong")[0] == 's' as u32);
    let s = seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"];
    let i = choose|i: int| 0 <= i < names(s).len() && names(s)[i] == name;
    assert(name == str(s[i]));
}

// Attributes for `html` and `body`.

proof fn step_attributes(b: Builder, id: nat, tag: Tag)
    requires
        !entry_fine(b.nodes, Entry::Element(id)),
        b.nodes.element(id) is Some,
    ensures
        step(b, add_attributes(b, id, tag), tag_size(tag), 0),
{
    let a = crate::foreign_names::adjusted(Namespace::Html, tag.attributes);
    lemma_adjusted_size(Namespace::Html, tag.attributes);
    assert(a.subrange(0, a.len() as int) =~= a);
    if is_treed(b) {
        lemma_add_attributes(b, id, a, a.len());
    }
}

pub proof fn step_start_html(b: Builder, tag: Tag)
    requires
        rooted(b),
    ensures
        step(b, start_html(b, tag), tag_size(tag), 0),
{
    if b.open.len() > 0 && is_treed(b) {
        lemma_treed(b.nodes, b.open, b.formatting, b.patches);
        assert(b.nodes.element(b.open[0]) is Some);
        step_attributes(b.unexpected(Token::StartTag(tag)), b.open[0], tag);
    }
}

pub proof fn step_start_body(b: Builder, tag: Tag)
    ensures
        step(b, start_body(b, tag), tag_size(tag), 0),
{
    if body_is_second(b) {
        assert(names(seq!["body"])[0] == str("body"));
        step_attributes(b.unexpected(Token::StartTag(tag)).frameset_not_ok(), b.open[1], tag);
    }
}

/// A node leaves its parent.
proof fn step_remove(b: Builder, id: nat)
    ensures
        step(b, b.remove_node(id), 0, 0),
{
    crate::interp::copies::lemma_remove_quiet(b, id);
    crate::interp::stack::lemma_remove_node(b.nodes, id);
    lemma_paid_moves(b.nodes, b.nodes.remove(id));
    reveal(treed);
    if is_treed(b) && id < b.nodes.at.len() {
        let d = choose|d: Seq<nat>| #[trigger] tree_with(b.nodes, b.open, b.formatting, b.patches, d);
        let n = b.nodes.remove(id);
        lemma_remove(b.nodes, id);
        lemma_remove_sized(b.nodes, id);
        assert forall|x: int| 0 <= x < b.nodes.at.len() implies #[trigger] under(n, d, x) by {
            assert(under(b.nodes, d, x));
            assert(n.at[x].data == b.nodes.at[x].data);
            if x != id {
                assert(n.at[x].parent == b.nodes.at[x].parent);
            }
        }
        lemma_moved_with(b, n, d);
    }
}

pub proof fn step_start_frameset(b: Builder, tag: Tag)
    ensures
        step(b, start_frameset(b, tag), tag_size(tag) + 1, 0),
{
    let c = b.unexpected(Token::StartTag(tag));
    let d = c.remove_node(b.open[1]);
    step_remove(c, b.open[1]);
    step_pop_to(d, 1);
    step_insert_html(d.pop_to(1), tag);
}

// "In body".

proof fn step_close_item(b: Builder, n: nat, set: Seq<&'static str>)
    ensures
        step(b, close_item(b, n, set), 0, 0),
    decreases n,
{
    if n > 0 && n <= b.open.len() {
        if let Some(e) = b.nodes.element(b.open[n - 1]) {
            step_close_element(b, seq![e.name], seq![e.name]);
        }
        step_close_item(b, (n - 1) as nat, set);
    }
}

pub proof fn step_start_item(b: Builder, tag: Tag, set: Seq<&'static str>)
    ensures
        step(b, start_item(b, tag, set), tag_size(tag) + 1, 0),
{
    broadcast use steps;
    let c = b.frameset_not_ok();
    step_close_item(c, c.open.len(), set);
}

/// The element for a formatting tag, in the tree and in the list.
proof fn step_format(b: Builder, tag: Tag)
    requires
        class(tag.name) is Other,
        unlike(tag.name),
        tag.name != str("template"),
    ensures
        step(b, b.insert_html(tag).push_formatting(), tag_size(tag) + 1, tag_size(tag)),
{
    let c = b.insert_html(tag);
    step_insert_html(b, tag);
    if !c.broken && is_treed(b) {
        lemma_push_formatting(c, tag_size(tag));
    }
}

pub proof fn step_start_a(b: Builder, tag: Tag)
    requires
        fine(b),
        tag.name == str("a"),
    ensures
        moved(b, start_a(b, tag), Token::StartTag(tag)),
{
    broadcast use steps;
    lemma_tag_a(tag);
    let t = Token::StartTag(tag);
    let c = match b.formatting_named(b.formatting.len(), str("a")) {
        Some(x) => {
            let u = b.unexpected(t);
            lemma_error(b, u);
            step_adoption_agency(u, tag);
            adoption_agency(u, tag).forget(x).close(x)
        },
        None => b,
    };
    step_format(c.reconstruct(), tag);
}

proof fn lemma_tag_a(tag: Tag)
    requires
        tag.name == str("a") || tag.name == str("nobr"),
    ensures
        class(tag.name) is Other,
        unlike(tag.name),
        tag.name != str("template"),
{
    let s = names(seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"]);
    assert(s[0] == str("a"));
    assert(s[7] == str("nobr"));
    lemma_formatting_name(tag.name);
}

#[verifier::spinoff_prover]
pub proof fn step_start_nobr(b: Builder, tag: Tag)
    requires
        fine(b),
        tag.name == str("nobr"),
    ensures
        moved(b, start_nobr(b, tag), Token::StartTag(tag)),
{
    hide(adoption_agency);
    hide(Builder::reconstruct);
    hide(Builder::has);
    broadcast use steps;
    lemma_tag_a(tag);
    let c = b.reconstruct();
    lemma_reconstruct(b);
    let d = if c.has(names(seq!["nobr"]), Scope::Default) {
        let u = c.unexpected(Token::StartTag(tag));
        lemma_error(c, u);
        step_adoption_agency(u, tag);
        adoption_agency(u, tag).reconstruct()
    } else {
        c
    };
    step_format(d, tag);
}

/// A start tag for a formatting element.
proof fn step_start_formatting(b: Builder, tag: Tag)
    requires
        among(tag, seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"]),
    ensures
        moved(b, b.reconstruct().insert_html(tag).push_formatting(), Token::StartTag(tag)),
{
    step_reconstruct(b);
    lemma_is_formatting(tag);
    step_format(b.reconstruct(), tag);
}

proof fn lemma_is_formatting(tag: Tag)
    requires
        among(tag, seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"]),
    ensures
        class(tag.name) is Other,
        unlike(tag.name),
        tag.name != str("template"),
{
    set_b_big_code_12();
    set_a_b_big_14();
    let c = class(tag.name);
    assert(class(tag.name) is Other);
    lemma_formatting_name(tag.name);
}

pub proof fn step_start_input(b: Builder, tag: Tag)
    ensures
        moved(b, start_input(b, tag), Token::StartTag(tag)),
{
    broadcast use steps;
}

proof fn step_leave_option(b: Builder, except: Seq<&'static str>, set: Seq<&'static str>)
    ensures
        step(b, leave_option(b, except, set), 0, 0),
{
    broadcast use steps;
}

pub proof fn step_start_option(b: Builder, tag: Tag)
    ensures
        moved(b, start_option(b, tag), Token::StartTag(tag)),
{
    broadcast use steps;
}

pub proof fn step_start_ruby(b: Builder, tag: Tag)
    ensures
        moved(b, start_ruby(b, tag), Token::StartTag(tag)),
{
    broadcast use steps;
}

pub proof fn step_start_template(b: Builder, tag: Tag)
    requires
        tag.name == str("template"),
    ensures
        step(b, start_template(b, tag), tag_size(tag) + 1, 0),
{
    hide(patch_scope);
    hide(prepare_patch);
    broadcast use steps;
    let m = b.insert_marker().frameset_not_ok().switch(Mode::InTemplate).push_template_mode(
        Mode::InTemplate,
    );
    assert(step(b, m, 0, 0));
    assert(step(m, m.insert_html(tag), tag_size(tag) + 1, 0));
    if let (Some(name), Some(l)) = (token_value(tag, "for"), m.place()) {
        lemma_start_patch(m, tag, l, m.open, name);
    }
}

/// The start tag of a template that could patch the tree, for the stack `open`, which need not be that of `m`.
pub proof fn lemma_start_patch(m: Builder, tag: Tag, l: Location, open: Seq<nat>, name: Seq<u32>)
    requires
        tag.name == str("template"),
    ensures
        ({
            let id = m.nodes.at.len();
            let c = m.create_html(tag);
            prepare_patch(c, id, patch_scope(c, l.parent), name) matches Some(d) ==> {
                &&& m.broken ==> d.broken
                &&& d.again == m.again
                &&& d.open == m.open
                &&& treed(m.nodes, open, m.formatting, m.patches) ==> {
                    &&& treed(d.nodes, open, d.formatting, d.patches)
                    &&& treed(d.nodes, open.push(id), d.formatting, d.patches)
                    &&& d.nodes.size <= m.nodes.size + tag_size(tag) + 1
                    &&& d.selects.copied == m.selects.copied
                    &&& paid(m.nodes, m.selects.copied) ==> paid(d.nodes, d.selects.copied)
                    &&& listed(d.nodes, d.formatting) == listed(m.nodes, m.formatting)
                }
            }
        }),
{
    let a = crate::foreign_names::adjusted(Namespace::Html, tag.attributes);
    let c = m.create_html(tag);
    lemma_adjusted_size(Namespace::Html, tag.attributes);
    lemma_prepare_shape(c, m.nodes.at.len(), patch_scope(c, l.parent), name);
    if treed(m.nodes, open, m.formatting, m.patches) {
        lemma_prepared(m, a, open, patch_scope(c, l.parent), name);
    }
}

#[verifier::rlimit(30)]
pub broadcast proof fn step_close_template(b: Builder)
    ensures
        step(b, #[trigger] b.close_template(), 0, 0),
{
    let c = b.pop_until(names(seq!["template"]));
    step_pop_until(b, names(seq!["template"]));
    step_clear_formatting(c);
    let d = c.clear_formatting();
    assert(step(d, d.pop_template_mode(), 0, 0));
    step_reset_mode(d.pop_template_mode());
}

pub proof fn step_end_template(b: Builder, tag: Tag)
    ensures
        step(b, end_template(b, tag), 0, 0),
{
    hide(end_patch);
    broadcast use steps;
    broadcast use step_close_template;
    broadcast use step_end_patch;
}

/// The "in head" insertion mode.
#[verifier::rlimit(60)]
pub proof fn step_in_head(b: Builder, t: Token)
    requires
        rooted(b),
    ensures
        moved(b, in_head(b, t), t),
{
    hide(start_html);
    hide(start_template);
    hide(end_template);
    only_compose!();
    broadcast use steps;
    match t {
        Token::StartTag(tag) => {
            step_start_html(b, tag);
            if tag.name == str("template") {
                step_start_template(b, tag);
            }
        },
        Token::EndTag(tag) => {
            step_end_template(b, tag);
        },
        _ => {},
    }
}

// The branches of a start tag that have no function of their own.

proof fn step_tag_1(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.close_p_in_scope().insert_html(tag)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_2(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                let b = b.close_p_in_scope();
                let b = if b.current_is(names(headings())) {
                    b.error(Kind::ElementNotClosed).pop()
                } else {
                    b
                };
                b.insert_html(tag)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_3(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                Builder { skip_newline: true, ..b.close_p_in_scope().insert_html(tag).frameset_not_ok() }
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_4(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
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
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_5(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.close_p_in_scope().insert_html(tag).switch_tokenizer(State::Plaintext)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_6(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                let b = if b.has(names(seq!["button"]), Scope::Default) {
                    b.unexpected(t).implied_end_tags(Seq::empty()).pop_until(names(seq!["button"]))
                } else {
                    b
                };
                b.reconstruct().insert_html(tag).frameset_not_ok()
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_7(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.reconstruct().insert_html(tag).insert_marker().frameset_not_ok()
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_8(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                let b = if b.quirks != Quirks::Quirks {
                    b.close_p_in_scope()
                } else {
                    b
                };
                b.insert_html(tag).frameset_not_ok().switch(Mode::InTable)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_9(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.reconstruct().insert_void(tag).frameset_not_ok()
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_10(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.insert_void(tag)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_11(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                let b = b.close_p_in_scope();
                let b = if b.has(names(seq!["select"]), Scope::Default) {
                    leave_option(b, seq![], seq!["option", "optgroup"])
                } else {
                    b
                };
                b.insert_void(tag).frameset_not_ok()
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
    step_leave_option(b.close_p_in_scope(), seq![], seq!["option", "optgroup"]);
}

proof fn step_tag_12(b: Builder, tag: Tag)
    requires
        tag.name == str("image"),
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.unexpected(t).reprocess(Token::StartTag(Tag { name: str("img"), ..tag }))
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
    reveal_strlit("image");
    reveal_strlit("img");
    assert(str("image").len() == 5 && str("img").len() == 3);
}

proof fn step_tag_13(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                Builder {
                    skip_newline: true,
                    ..b.insert_text_element(tag, State::Rcdata).frameset_not_ok()
                }
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_14(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.close_p_in_scope().reconstruct().frameset_not_ok().insert_text_element(tag, State::Rawtext)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_15(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.frameset_not_ok().insert_text_element(tag, State::Rawtext)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_16(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.insert_text_element(tag, State::Rawtext)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_17(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                if b.context_is(names(seq!["select"])) {
                    b.unexpected(t)
                } else if b.has(names(seq!["select"]), Scope::Default) {
                    b.unexpected(t).pop_until(names(seq!["select"]))
                } else {
                    b.reconstruct().insert_html(tag).frameset_not_ok()
                }
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_18(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.reconstruct().insert_foreign(Namespace::MathMl, tag.name, tag)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_19(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.reconstruct().insert_foreign(Namespace::Svg, tag.name, tag)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_20(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.unexpected(t)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

proof fn step_tag_21(b: Builder, tag: Tag)
    ensures
        ({
            let t = Token::StartTag(tag);
            let c = {
                b.reconstruct().insert_html(tag)
            };
            moved(b, c, t)
        }),
{
    broadcast use steps;
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_start_tag(b: Builder, tag: Tag)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, start_tag(b, tag), Token::StartTag(tag)),
{
    hide(start_html);
    hide(start_body);
    hide(start_frameset);
    hide(start_item);
    hide(start_a);
    hide(start_nobr);
    hide(start_input);
    hide(start_option);
    hide(start_ruby);
    hide(leave_option);
    hide(in_head);
    only_compose!();
    let t = Token::StartTag(tag);
    if tag.name == str("html") {
        step_start_html(b, tag);
    } else if among(tag, head_elements()) {
        step_in_head(b, t);
    } else if tag.name == str("body") {
        step_start_body(b, tag);
    } else if tag.name == str("frameset") {
        step_start_frameset(b, tag);
    } else if among(
        tag,
        seq![
            "address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div",
            "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu",
            "nav", "ol", "p", "search", "section", "summary", "ul",
        ],
    ) {
        step_tag_1(b, tag);
    } else if among(tag, headings()) {
        step_tag_2(b, tag);
    } else if among(tag, seq!["pre", "listing"]) {
        step_tag_3(b, tag);
    } else if tag.name == str("form") {
        step_tag_4(b, tag);
    } else if tag.name == str("li") {
        step_start_item(b, tag, seq!["li"]);
    } else if among(tag, seq!["dd", "dt"]) {
        step_start_item(b, tag, seq!["dd", "dt"]);
    } else if tag.name == str("plaintext") {
        step_tag_5(b, tag);
    } else if tag.name == str("button") {
        step_tag_6(b, tag);
    } else if tag.name == str("a") {
        step_start_a(b, tag);
    } else if among(
        tag,
        seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"],
    ) {
        step_start_formatting(b, tag);
    } else if tag.name == str("nobr") {
        step_start_nobr(b, tag);
    } else if among(tag, seq!["applet", "marquee", "object"]) {
        step_tag_7(b, tag);
    } else if tag.name == str("table") {
        step_tag_8(b, tag);
    } else if among(tag, seq!["area", "br", "embed", "img", "keygen", "wbr"]) {
        step_tag_9(b, tag);
    } else if tag.name == str("input") {
        step_start_input(b, tag);
    } else if among(tag, seq!["param", "source", "track"]) {
        step_tag_10(b, tag);
    } else if tag.name == str("hr") {
        step_tag_11(b, tag);
    } else if tag.name == str("image") {
        step_tag_12(b, tag);
    } else if tag.name == str("textarea") {
        step_tag_13(b, tag);
    } else if tag.name == str("xmp") {
        step_tag_14(b, tag);
    } else if tag.name == str("iframe") {
        step_tag_15(b, tag);
    } else if tag.name == str("noembed") || (b.scripting && tag.name == str("noscript")) {
        step_tag_16(b, tag);
    } else if tag.name == str("select") {
        step_tag_17(b, tag);
    } else if among(tag, seq!["option", "optgroup"]) {
        step_start_option(b, tag);
    } else if among(tag, seq!["rb", "rtc", "rp", "rt"]) {
        step_start_ruby(b, tag);
    } else if tag.name == str("math") {
        step_tag_18(b, tag);
    } else if tag.name == str("svg") {
        step_tag_19(b, tag);
    } else if among(
        tag,
        seq![
            "caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead",
            "tr",
        ],
    ) {
        step_tag_20(b, tag);
    } else {
        step_tag_21(b, tag);
    }
}

pub proof fn step_end_form(b: Builder, tag: Tag)
    ensures
        step(b, end_form(b, tag), 0, 0),
{
    broadcast use steps;
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn step_end_tag(b: Builder, tag: Tag)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, end_tag(b, tag), Token::EndTag(tag)),
{
    hide(in_head);
    hide(end_form);
    hide(any_other_end_tag);
    hide(adoption_agency);
    only_compose!();
    broadcast use steps;
    lemma_bare();
    step_in_head(b, Token::EndTag(tag));
    step_end_form(b, tag);
    if among(tag, seq!["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"]) {
        assert(class(tag.name) is Other) by {
            reveal(among);
            lemma_formatting_name(tag.name);
        }
        step_adoption_agency(b, tag);
    }
}

pub proof fn step_end_of_file_in_template(b: Builder)
    ensures
        moved(b, end_of_file_in_template(b), Token::EndOfFile),
{
    broadcast use steps;
    broadcast use step_close_template;
}

/// The "in body" insertion mode, for what is not a tag.
#[verifier::rlimit(60)]
pub proof fn step_in_body_other(b: Builder, t: Token)
    requires
        !(t is StartTag),
        !(t is EndTag),
    ensures
        moved(b, in_body(b, t), t),
        t is Character ==> step(b, in_body(b, t), listed_in(b) + 2, 0),
{
    hide(start_tag);
    hide(end_tag);
    hide(end_of_file_in_template);
    only_compose!();
    broadcast use steps;
    let k = growth(b, t);
    match t {
        Token::Character(0) => {
            assert(step(b, b.unexpected(t), 0, 0));
        },
        Token::Character(c) => {
            assert(step(b, b.reconstruct().insert_character(c), listed_in(b) + 2, 0));
            assert(step(b, b.reconstruct().insert_character(c).frameset_not_ok(), listed_in(b) + 2, 0));
        },
        Token::EndOfFile => {
            step_end_of_file_in_template(b);
        },
        _ => {},
    }
}

/// The "in body" insertion mode.
pub proof fn step_in_body(b: Builder, t: Token)
    requires
        fine(b),
        rooted(b),
    ensures
        moved(b, in_body(b, t), t),
{
    hide(start_tag);
    hide(end_tag);
    hide(end_of_file_in_template);
    hide(good);
    hide(kinds);
    hide(Builder::reconstruct);
    hide(Builder::insert_misc_here);
    hide(Builder::insert_character);
    match t {
        Token::StartTag(tag) => step_start_tag(b, tag),
        Token::EndTag(tag) => step_end_tag(b, tag),
        _ => step_in_body_other(b, t),
    }
}

} // verus!
