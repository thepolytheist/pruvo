//! The "in body" insertion mode: `pruvo_html_spec::body`.
//!
//! The spec has one long list of tags. Here it is in parts, one function each, which say whether they knew
//! the tag. What a part has ruled out is what the next one needs to know: `past_…`.

#[cfg(verus_only)]
use crate::adjust::tag_size;
use crate::build::{Bld, FormX};
#[cfg(verus_only)]
use crate::build::{did, turned};
use crate::chars::is_whitespace;
use crate::modes::head::in_head;
#[cfg(verus_only)]
use crate::modes::only_compose;
use crate::modes::template::end_of_file_in_template;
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
use pruvo_html_spec::adoption::{adoption_agency, any_other_end_tag};
#[cfg(verus_only)]
use pruvo_html_spec::body;
#[cfg(verus_only)]
use pruvo_html_spec::body::{headings, may_stay_open};
use pruvo_html_spec::builder::{Mode, Scope};
#[cfg(verus_only)]
use pruvo_html_spec::builder::{among, head_elements};
use pruvo_html_spec::quirks::Quirks;
use pruvo_html_spec::tokenizer::State;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::{Tag, Token};
use pruvo_html_spec::tree::Namespace;
#[cfg(verus_only)]
use pruvo_html_spec::tree::names;
use pruvo_html_spec::tree_errors::Kind;
use vstd::prelude::*;

verus! {

pub fn start_html(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), body::start_html(old(b).v(), tag_view(*tag)), tag_size(tag_view(*tag)) + 2int),
{
    let inside = b.has_template();
    b.error(Kind::UnexpectedStartTag);
    if inside {
        return;
    }
    if b.depth() == 0 {
        b.fail();
    } else {
        let id = b.opened(0);
        b.add_attributes(id, tag);
    }
}

fn body_is_second(b: &mut Bld) -> (r: bool)
    requires
        old(b).inv(),
    ensures
        r == body::body_is_second(old(b).v()),
        did(*old(b), *final(b), old(b).v(), 1),
{
    if b.depth() > 1 {
        let id = b.opened(1);
        b.is_html(id, &Set::Words(words!["body"]))
    } else {
        false
    }
}

fn start_body(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), body::start_body(old(b).v(), tag_view(*tag)), tag_size(tag_view(*tag)) + 3int),
{
    let second = body_is_second(b);
    let inside = b.has_template();
    b.error(Kind::UnexpectedStartTag);
    if second && !inside {
        let id = b.opened(1);
        b.frameset_not_ok();
        b.add_attributes(id, tag);
    }
}

fn start_frameset(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), body::start_frameset(old(b).v(), tag_view(*tag)), 6),
{
    let second = body_is_second(b);
    b.error(Kind::UnexpectedStartTag);
    if second && b.frameset_ok() {
        let id = b.opened(1);
        b.remove_node(id);
        b.pop_to(1);
        b.insert_html(tag);
        b.switch(Mode::InFrameset);
    }
}

fn start_item(b: &mut Bld, tag: &TagX, set: &'static [&'static str])
    requires
        old(b).inv(),
        short(set@),
    ensures
        did(*old(b), *final(b), body::start_item(old(b).v(), tag_view(*tag), set@), 70),
{
    b.frameset_not_ok();
    b.close_item(set);
    b.close_p_in_scope();
    b.insert_html(tag);
}

proof fn lemma_name_a()
    ensures
        names(seq!["a"]) == seq![str("a")],
{
    assert(names(seq!["a"]) =~= seq![str("a")]);
}

fn start_a(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
        tag.name@ == str("a"),
    ensures
        did(*old(b), *final(b), body::start_a(old(b).v(), tag_view(*tag)), 12 * tag_size(tag_view(*tag)) + 320int),
{
    only_compose!();
    proof {
        lemma_name_a();
        crate::build::lemma_simple_tag(tag_view(*tag));
    }
    if let Some(existing) = b.formatting_named(&Set::Words(words!["a"])) {
        b.error(Kind::UnexpectedStartTag);
        b.adoption_agency(tag);
        b.forget(existing);
        b.close(existing);
    }
    b.reconstruct();
    b.insert_formatting(tag);
}

fn start_nobr(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
        tag.name@ == str("nobr"),
    ensures
        did(*old(b), *final(b), body::start_nobr(old(b).v(), tag_view(*tag)), 12 * tag_size(tag_view(*tag)) + 320int),
{
    only_compose!();
    proof {
        crate::build::lemma_simple_tag(tag_view(*tag));
    }
    b.reconstruct();
    if b.has(&Set::Words(words!["nobr"]), Scope::Default) {
        b.error(Kind::UnexpectedStartTag);
        b.adoption_agency(tag);
        b.reconstruct();
    }
    b.insert_formatting(tag);
}

fn start_input(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), body::start_input(old(b).v(), tag_view(*tag)), tag_size(tag_view(*tag)) + 10int),
{
    if b.context_is(&Set::Words(words!["select"])) {
        b.error(Kind::UnexpectedStartTag);
        return;
    }
    if b.has(&Set::Words(words!["select"]), Scope::Default) {
        b.error(Kind::UnexpectedStartTag);
        b.pop_until(&Set::Words(words!["select"]));
    }
    b.reconstruct();
    b.insert_void(tag);
    if !b.hidden(tag) {
        b.frameset_not_ok();
    }
}

fn leave_option(b: &mut Bld, except: &'static [&'static str], set: &'static [&'static str])
    requires
        old(b).inv(),
        short(except@),
        short(set@),
    ensures
        did(*old(b), *final(b), body::leave_option(old(b).v(), except@, set@), 5),
{
    b.implied_end_tags(&Set::Words(except));
    let still = b.has(&Set::Words(set), Scope::Default);
    b.error_if(still, Kind::ElementNotClosed);
}

fn start_option(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), body::start_option(old(b).v(), tag_view(*tag)), 15),
{
    if b.has(&Set::Words(words!["select"]), Scope::Default) {
        if b.named(tag, words!["option"]) {
            leave_option(b, words!["optgroup"], words!["option"]);
        } else {
            leave_option(b, words![], words!["option", "optgroup"]);
        }
    } else if b.current_is(&Set::Words(words!["option"])) {
        b.pop();
    }
    b.reconstruct();
    b.insert_html(tag);
}

fn start_ruby(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), body::start_ruby(old(b).v(), tag_view(*tag)), 15),
{
    let (except, expected) = if b.among(tag, words!["rb", "rtc"]) {
        (words![], words!["ruby"])
    } else {
        (words!["rtc"], words!["rtc", "ruby"])
    };
    if b.has(&Set::Words(words!["ruby"]), Scope::Default) {
        b.implied_end_tags(&Set::Words(except));
    }
    b.expect_current(&Set::Words(expected));
    b.insert_html(tag);
}

/// The start tag "form".
#[allow(clippy::match_like_matches_macro)]
fn start_form(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
        tag.name@ == str("form"),
        past_sections(tag_view(*tag)),
    ensures
        did(*old(b), *final(b), body::start_tag(old(b).v(), tag_view(*tag)), 15),
{
    hide(body::start_html);
    hide(body::start_body);
    hide(body::start_frameset);
    hide(body::start_item);
    hide(body::start_a);
    hide(body::start_nobr);
    hide(body::start_input);
    hide(body::start_option);
    hide(body::start_ruby);
    hide(body::leave_option);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    let inside = b.in_template_contents();
    let open = match b.form() {
        FormX::Null => false,
        _ => true,
    };
    if open && !inside {
        b.error(Kind::UnexpectedStartTag);
        return;
    }
    b.close_p_in_scope();
    let id = b.next_id();
    let inside = b.in_template_contents();
    b.insert_html(tag);
    if !inside {
        b.set_form(FormX::Element(id));
    }
}

/// The tag is not one of the first part.
spec fn past_blocks(tag: Tag) -> bool {
    &&& tag.name != str("html")
    &&& !among(tag, head_elements())
    &&& tag.name != str("body")
    &&& tag.name != str("frameset")
}

spec fn past_sections(tag: Tag) -> bool {
    &&& past_blocks(tag)
    &&& !among(tag, sections())
    &&& !among(tag, headings())
    &&& !among(tag, seq!["pre", "listing"])
}

spec fn sections() -> Seq<&'static str> {
    seq![
        "address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div",
        "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu",
        "nav", "ol", "p", "search", "section", "summary", "ul",
    ]
}

spec fn past_items(tag: Tag) -> bool {
    &&& past_sections(tag)
    &&& tag.name != str("form")
    &&& tag.name != str("li")
    &&& !among(tag, seq!["dd", "dt"])
    &&& tag.name != str("plaintext")
    &&& tag.name != str("button")
}

spec fn past_formatting(tag: Tag) -> bool {
    &&& past_items(tag)
    &&& tag.name != str("a")
    &&& !among(tag, seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"])
    &&& tag.name != str("nobr")
    &&& !among(tag, seq!["applet", "marquee", "object"])
    &&& tag.name != str("table")
}

spec fn past_voids(tag: Tag) -> bool {
    &&& past_formatting(tag)
    &&& !among(tag, seq!["area", "br", "embed", "img", "keygen", "wbr"])
    &&& tag.name != str("input")
    &&& !among(tag, seq!["param", "source", "track"])
    &&& tag.name != str("hr")
    &&& tag.name != str("image")
}

spec fn past_texts(tag: Tag, scripting: bool) -> bool {
    &&& past_voids(tag)
    &&& tag.name != str("textarea")
    &&& tag.name != str("xmp")
    &&& tag.name != str("iframe")
    &&& tag.name != str("noembed")
    &&& !(scripting && tag.name == str("noscript"))
}

/// "html" to "frameset".
fn start_blocks(b: &mut Bld, t: &TokX, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        t.v() == Token::StartTag(tag_view(*tag)),
    ensures
        done ==> turned(*old(b), *final(b), body::start_tag(old(b).v(), tag_view(*tag)), 70, t.v()),
        !done ==> did(*old(b), *final(b), old(b).v(), 5) && past_blocks(tag_view(*tag)),
{
    hide(body::start_html);
    hide(body::start_body);
    hide(body::start_frameset);
    hide(body::start_item);
    hide(body::start_a);
    hide(body::start_nobr);
    hide(body::start_input);
    hide(body::start_option);
    hide(body::start_ruby);
    hide(body::leave_option);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    if b.named(tag, words!["html"]) {
        start_html(b, tag);
    } else if b.among(
        tag,
        words![
            "base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template",
            "title",
        ],
    ) {
        in_head(b, t);
    } else if b.named(tag, words!["body"]) {
        start_body(b, tag);
    } else if b.named(tag, words!["frameset"]) {
        start_frameset(b, tag);
    } else {
        return false;
    }
    true
}

/// "address" to "listing".
fn start_sections(b: &mut Bld, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        past_blocks(tag_view(*tag)),
    ensures
        done ==> did(*old(b), *final(b), body::start_tag(old(b).v(), tag_view(*tag)), 20),
        !done ==> did(*old(b), *final(b), old(b).v(), 5) && past_sections(tag_view(*tag)),
{
    hide(body::start_html);
    hide(body::start_body);
    hide(body::start_frameset);
    hide(body::start_item);
    hide(body::start_a);
    hide(body::start_nobr);
    hide(body::start_input);
    hide(body::start_option);
    hide(body::start_ruby);
    hide(body::leave_option);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    if b.among(
        tag,
        words![
            "address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div",
            "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu",
            "nav", "ol", "p", "search", "section", "summary", "ul",
        ],
    ) {
        b.close_p_in_scope();
        b.insert_html(tag);
    } else if b.among(tag, words!["h1", "h2", "h3", "h4", "h5", "h6"]) {
        b.close_p_in_scope();
        if b.current_is(&Set::Words(words!["h1", "h2", "h3", "h4", "h5", "h6"])) {
            b.error(Kind::ElementNotClosed);
            b.pop();
        }
        b.insert_html(tag);
    } else if b.among(tag, words!["pre", "listing"]) {
        b.close_p_in_scope();
        b.insert_html(tag);
        b.frameset_not_ok();
        b.set_skip_newline();
    } else {
        return false;
    }
    true
}

/// "form" to "button".
fn start_items(b: &mut Bld, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        past_sections(tag_view(*tag)),
    ensures
        done ==> did(*old(b), *final(b), body::start_tag(old(b).v(), tag_view(*tag)), 80),
        !done ==> did(*old(b), *final(b), old(b).v(), 5) && past_items(tag_view(*tag)),
{
    hide(body::start_html);
    hide(body::start_body);
    hide(body::start_frameset);
    hide(body::start_item);
    hide(body::start_a);
    hide(body::start_nobr);
    hide(body::start_input);
    hide(body::start_option);
    hide(body::start_ruby);
    hide(body::leave_option);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    if b.named(tag, words!["form"]) {
        start_form(b, tag);
    } else if b.named(tag, words!["li"]) {
        start_item(b, tag, words!["li"]);
    } else if b.among(tag, words!["dd", "dt"]) {
        start_item(b, tag, words!["dd", "dt"]);
    } else if b.named(tag, words!["plaintext"]) {
        b.close_p_in_scope();
        b.insert_html(tag);
        b.switch_tokenizer(State::Plaintext);
    } else if b.named(tag, words!["button"]) {
        if b.has(&Set::Words(words!["button"]), Scope::Default) {
            b.error(Kind::UnexpectedStartTag);
            b.implied_end_tags(&Set::Empty);
            b.pop_until(&Set::Words(words!["button"]));
        }
        b.reconstruct();
        b.insert_html(tag);
        b.frameset_not_ok();
    } else {
        return false;
    }
    true
}

/// "a" to "table".
#[allow(clippy::match_like_matches_macro)]
fn start_formatting(b: &mut Bld, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        past_items(tag_view(*tag)),
    ensures
        done ==> did(*old(b), *final(b), body::start_tag(old(b).v(), tag_view(*tag)), 12 * tag_size(tag_view(*tag)) + 330int),
        !done ==> did(*old(b), *final(b), old(b).v(), 5) && past_formatting(tag_view(*tag)),
{
    hide(body::start_html);
    hide(body::start_body);
    hide(body::start_frameset);
    hide(body::start_item);
    hide(body::start_a);
    hide(body::start_nobr);
    hide(body::start_input);
    hide(body::start_option);
    hide(body::start_ruby);
    hide(body::leave_option);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    if b.named(tag, words!["a"]) {
        start_a(b, tag);
    } else if b.among(
        tag,
        words!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"],
    ) {
        proof {
            crate::build::lemma_simple_tag(tag_view(*tag));
        }
        b.reconstruct();
        b.insert_formatting(tag);
    } else if b.named(tag, words!["nobr"]) {
        start_nobr(b, tag);
    } else if b.among(tag, words!["applet", "marquee", "object"]) {
        b.reconstruct();
        b.insert_html(tag);
        b.insert_marker();
        b.frameset_not_ok();
    } else if b.named(tag, words!["table"]) {
        let quirks = match b.quirks() {
            Quirks::Quirks => true,
            _ => false,
        };
        if !quirks {
            b.close_p_in_scope();
        }
        b.insert_html(tag);
        b.frameset_not_ok();
        b.switch(Mode::InTable);
    } else {
        return false;
    }
    true
}

/// "area" to "image".
fn start_voids(b: &mut Bld, t: &TokX, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        t.v() == Token::StartTag(tag_view(*tag)),
        past_formatting(tag_view(*tag)),
    ensures
        done ==> turned(*old(b), *final(b), body::start_tag(old(b).v(), tag_view(*tag)), 30, t.v()),
        !done ==> did(*old(b), *final(b), old(b).v(), 5) && past_voids(tag_view(*tag)),
{
    hide(body::start_html);
    hide(body::start_body);
    hide(body::start_frameset);
    hide(body::start_item);
    hide(body::start_a);
    hide(body::start_nobr);
    hide(body::start_input);
    hide(body::start_option);
    hide(body::start_ruby);
    hide(body::leave_option);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    if b.among(tag, words!["area", "br", "embed", "img", "keygen", "wbr"]) {
        b.reconstruct();
        b.insert_void(tag);
        b.frameset_not_ok();
    } else if b.named(tag, words!["input"]) {
        start_input(b, tag);
    } else if b.among(tag, words!["param", "source", "track"]) {
        b.insert_void(tag);
    } else if b.named(tag, words!["hr"]) {
        b.close_p_in_scope();
        if b.has(&Set::Words(words!["select"]), Scope::Default) {
            leave_option(b, words![], words!["option", "optgroup"]);
        }
        b.insert_void(tag);
        b.frameset_not_ok();
    } else if b.named(tag, words!["image"]) {
        b.error(t.kind());
        b.reprocess_image(Ghost(t.v()));
    } else {
        return false;
    }
    true
}

/// "textarea" to "noscript".
fn start_texts(b: &mut Bld, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        past_voids(tag_view(*tag)),
    ensures
        done ==> did(*old(b), *final(b), body::start_tag(old(b).v(), tag_view(*tag)), 20),
        !done ==> did(*old(b), *final(b), old(b).v(), 5) && past_texts(tag_view(*tag), old(b).v().scripting),
{
    hide(body::start_html);
    hide(body::start_body);
    hide(body::start_frameset);
    hide(body::start_item);
    hide(body::start_a);
    hide(body::start_nobr);
    hide(body::start_input);
    hide(body::start_option);
    hide(body::start_ruby);
    hide(body::leave_option);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    if b.named(tag, words!["textarea"]) {
        b.insert_text_element(tag, State::Rcdata);
        b.frameset_not_ok();
        b.set_skip_newline();
    } else if b.named(tag, words!["xmp"]) {
        b.close_p_in_scope();
        b.reconstruct();
        b.frameset_not_ok();
        b.insert_text_element(tag, State::Rawtext);
    } else if b.named(tag, words!["iframe"]) {
        b.frameset_not_ok();
        b.insert_text_element(tag, State::Rawtext);
    } else if b.named(tag, words!["noembed"]) || (b.scripting() && b.named(tag, words!["noscript"])) {
        b.insert_text_element(tag, State::Rawtext);
    } else {
        return false;
    }
    true
}

/// "select" and all that follows it.
fn start_others(b: &mut Bld, t: &TokX, tag: &TagX)
    requires
        old(b).inv(),
        t.v() == Token::StartTag(tag_view(*tag)),
        past_texts(tag_view(*tag), old(b).v().scripting),
    ensures
        did(*old(b), *final(b), body::start_tag(old(b).v(), tag_view(*tag)), 2 * tag_size(tag_view(*tag)) + 30int),
{
    hide(body::start_html);
    hide(body::start_body);
    hide(body::start_frameset);
    hide(body::start_item);
    hide(body::start_a);
    hide(body::start_nobr);
    hide(body::start_input);
    hide(body::start_option);
    hide(body::start_ruby);
    hide(body::leave_option);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    if b.named(tag, words!["select"]) {
        if b.context_is(&Set::Words(words!["select"])) {
            b.error(t.kind());
        } else if b.has(&Set::Words(words!["select"]), Scope::Default) {
            b.error(t.kind());
            b.pop_until(&Set::Words(words!["select"]));
        } else {
            b.reconstruct();
            b.insert_html(tag);
            b.frameset_not_ok();
        }
    } else if b.among(tag, words!["option", "optgroup"]) {
        start_option(b, tag);
    } else if b.among(tag, words!["rb", "rtc", "rp", "rt"]) {
        start_ruby(b, tag);
    } else if b.named(tag, words!["math"]) {
        b.reconstruct();
        let (name, c) = copy(&tag.name);
        b.insert_foreign(Namespace::MathMl, name, tag, c);
    } else if b.named(tag, words!["svg"]) {
        b.reconstruct();
        let (name, c) = copy(&tag.name);
        b.insert_foreign(Namespace::Svg, name, tag, c);
    } else if b.among(
        tag,
        words![
            "caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead",
            "tr",
        ],
    ) {
        b.error(t.kind());
    } else {
        b.reconstruct();
        b.insert_html(tag);
    }
}

fn start_tag(b: &mut Bld, t: &TokX, tag: &TagX)
    requires
        old(b).inv(),
        t.v() == Token::StartTag(tag_view(*tag)),
    ensures
        turned(*old(b), *final(b), body::start_tag(old(b).v(), tag_view(*tag)), 400, t.v()),
{
    hide(body::start_tag);
    if start_blocks(b, t, tag) {
        return;
    }
    if start_sections(b, tag) {
        return;
    }
    if start_items(b, tag) {
        return;
    }
    if start_formatting(b, tag) {
        return;
    }
    if start_voids(b, t, tag) {
        return;
    }
    if start_texts(b, tag) {
        return;
    }
    start_others(b, t, tag);
}

/// The spec's `other_open` with `may_stay_open`, and its error.
fn check_open(b: &mut Bld)
    requires
        old(b).inv(),
    ensures
        did(
            *old(b),
            *final(b),
            old(b).v().error_if(old(b).v().other_open(old(b).v().open.len(), may_stay_open()), Kind::ElementNotClosed),
            2,
        ),
{
    let other = b.other_open(
        words![
            "dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td",
            "tfoot", "th", "thead", "tr", "body", "html",
        ],
    );
    b.error_if(other, Kind::ElementNotClosed);
}

#[allow(unused_variables)]
fn end_body(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), body::end_body(old(b).v(), t.v()), 2),
{
    check_open(b);
    b.switch(Mode::AfterBody);
}

#[allow(unused_variables)]
fn end_form(b: &mut Bld, tag: &TagX)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), body::end_form(old(b).v(), tag_view(*tag)), 15),
{
    if b.in_template_contents() {
        if !b.has(&Set::Words(words!["form"]), Scope::Default) {
            b.error(Kind::UnexpectedEndTag);
        } else {
            b.close_element(&Set::Words(words!["form"]), &Set::Empty);
        }
        return;
    }
    let node = match b.form() {
        FormX::Element(node) => if b.has_node(node) {
            Some(node)
        } else {
            None
        },
        _ => None,
    };
    b.set_form(FormX::Null);
    match node {
        Some(node) => {
            b.implied_end_tags(&Set::Empty);
            let n = b.depth();
            let other = n == 0 || b.opened(n - 1) != node;
            b.error_if(other, Kind::ElementNotClosed);
            b.close(node);
        },
        None => b.error(Kind::UnexpectedEndTag),
    }
}

/// An end tag for which the element must be in scope: the spec's `close_element` with it.
fn end_element(b: &mut Bld, t: &TokX, tag: &TagX, s: Scope, keep: bool) -> (done: bool)
    requires
        old(b).inv(),
        t.v() == Token::EndTag(tag_view(*tag)),
        tag.name@.len() <= 16,
    ensures
        done == old(b).v().has(seq![tag.name@], s),
        did(
            *old(b),
            *final(b),
            if done {
                old(b).v().close_element(
                    seq![tag.name@],
                    if keep {
                        seq![tag.name@]
                    } else {
                        Seq::empty()
                    },
                )
            } else {
                old(b).v().unexpected(t.v())
            },
            75,
        ),
{
    let same = Set::Name(&tag.name);
    if !b.has(&same, s) {
        b.error(t.kind());
        return false;
    }
    if keep {
        b.close_element(&same, &same);
    } else {
        b.close_element(&same, &Set::Empty);
    }
    true
}

spec fn past_body(tag: Tag) -> bool {
    &&& tag.name != str("template")
    &&& tag.name != str("body")
    &&& tag.name != str("html")
}

spec fn past_ends(tag: Tag) -> bool {
    &&& past_body(tag)
    &&& !among(tag, closing())
    &&& tag.name != str("form")
    &&& tag.name != str("p")
    &&& tag.name != str("li")
    &&& !among(tag, seq!["dd", "dt"])
}

spec fn closing() -> Seq<&'static str> {
    seq![
        "address", "article", "aside", "blockquote", "button", "center", "details", "dialog",
        "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup",
        "listing", "main", "menu", "nav", "ol", "pre", "search", "section", "select", "summary",
        "ul",
    ]
}

/// "template" to "html".
fn end_blocks(b: &mut Bld, t: &TokX, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        t.v() == Token::EndTag(tag_view(*tag)),
    ensures
        done ==> turned(*old(b), *final(b), body::end_tag(old(b).v(), tag_view(*tag)), 70, t.v()),
        !done ==> did(*old(b), *final(b), old(b).v(), 5) && past_body(tag_view(*tag)),
{
    hide(body::end_body);
    hide(body::end_form);
    hide(adoption_agency);
    hide(any_other_end_tag);
    hide(pruvo_html_spec::head::in_head);
    if b.named(tag, words!["template"]) {
        in_head(b, t);
    } else if b.named(tag, words!["body"]) {
        if !b.has(&Set::Words(words!["body"]), Scope::Default) {
            b.error(t.kind());
        } else {
            end_body(b, t);
        }
    } else if b.named(tag, words!["html"]) {
        if !b.has(&Set::Words(words!["body"]), Scope::Default) {
            b.error(t.kind());
        } else {
            end_body(b, t);
            b.reprocess(Ghost(t.v()));
        }
    } else {
        return false;
    }
    true
}

/// "address" to "dt".
fn end_sections(b: &mut Bld, t: &TokX, tag: &TagX) -> (done: bool)
    requires
        old(b).inv(),
        t.v() == Token::EndTag(tag_view(*tag)),
        past_body(tag_view(*tag)),
    ensures
        done ==> did(*old(b), *final(b), body::end_tag(old(b).v(), tag_view(*tag)), 85),
        !done ==> did(*old(b), *final(b), old(b).v(), 5) && past_ends(tag_view(*tag)),
{
    hide(body::end_body);
    hide(body::end_form);
    hide(adoption_agency);
    hide(any_other_end_tag);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    if b.among(
        tag,
        words![
            "address", "article", "aside", "blockquote", "button", "center", "details", "dialog",
            "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup",
            "listing", "main", "menu", "nav", "ol", "pre", "search", "section", "select", "summary",
            "ul",
        ],
    ) {
        end_element(b, t, tag, Scope::Default, false);
    } else if b.named(tag, words!["form"]) {
        end_form(b, tag);
    } else if b.named(tag, words!["p"]) {
        if !b.has(&Set::Words(words!["p"]), Scope::Button) {
            b.error(t.kind());
            b.insert_bare(words!["p"]);
        }
        b.close_p();
    } else if b.named(tag, words!["li"]) {
        end_element(b, t, tag, Scope::ListItem, true);
    } else if b.among(tag, words!["dd", "dt"]) {
        end_element(b, t, tag, Scope::Default, true);
    } else {
        return false;
    }
    true
}

/// "h1" to "br", and any other.
fn end_others(b: &mut Bld, t: &TokX, tag: &TagX)
    requires
        old(b).inv(),
        t.v() == Token::EndTag(tag_view(*tag)),
        past_ends(tag_view(*tag)),
    ensures
        did(*old(b), *final(b), body::end_tag(old(b).v(), tag_view(*tag)), 11 * tag_size(tag_view(*tag)) + 320int),
{
    hide(body::end_body);
    hide(body::end_form);
    hide(adoption_agency);
    hide(any_other_end_tag);
    hide(pruvo_html_spec::head::in_head);
    only_compose!();
    if b.among(tag, words!["h1", "h2", "h3", "h4", "h5", "h6"]) {
        let all = words!["h1", "h2", "h3", "h4", "h5", "h6"];
        if !b.has(&Set::Words(all), Scope::Default) {
            b.error(t.kind());
        } else {
            b.implied_end_tags(&Set::Empty);
            b.expect_current(&Set::Name(&tag.name));
            b.pop_until(&Set::Words(all));
        }
    } else if b.among(
        tag,
        words![
            "a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong",
            "tt", "u",
        ],
    ) {
        b.adoption_agency(tag);
    } else if b.among(tag, words!["applet", "marquee", "object"]) {
        if end_element(b, t, tag, Scope::Default, false) {
            b.clear_formatting();
        }
    } else if b.named(tag, words!["br"]) {
        b.error(t.kind());
        b.reconstruct();
        b.insert_void_bare(words!["br"]);
        b.frameset_not_ok();
    } else {
        b.any_other_end_tag(tag);
    }
}

fn end_tag(b: &mut Bld, t: &TokX, tag: &TagX)
    requires
        old(b).inv(),
        t.v() == Token::EndTag(tag_view(*tag)),
    ensures
        turned(*old(b), *final(b), body::end_tag(old(b).v(), tag_view(*tag)), 400, t.v()),
{
    hide(body::end_tag);
    if end_blocks(b, t, tag) {
        return;
    }
    if end_sections(b, t, tag) {
        return;
    }
    end_others(b, t, tag);
}

/// The part of "in body" for characters, which are never processed again.
pub fn character_in_body(b: &mut Bld, c: u32)
    requires
        old(b).inv(),
    ensures
        did(*old(b), *final(b), body::in_body(old(b).v(), Token::Character(c)), 10),
{
    hide(body::start_tag);
    hide(body::end_tag);
    hide(pruvo_html_spec::template::end_of_file_in_template);
    only_compose!();
    if c == 0 {
        b.error(Kind::UnexpectedNullCharacter);
        return;
    }
    b.reconstruct();
    b.insert_character(c);
    if !is_whitespace(c) {
        b.frameset_not_ok();
    }
}

pub fn in_body(b: &mut Bld, t: &TokX)
    requires
        old(b).inv(),
    ensures
        turned(*old(b), *final(b), body::in_body(old(b).v(), t.v()), 400, t.v()),
{
    hide(body::start_tag);
    hide(body::end_tag);
    match t {
        TokX::Character(c) => character_in_body(b, *c),
        TokX::Comment(_) => b.insert_misc_here(t),
        TokX::ProcessingInstruction { .. } => b.insert_misc_here(t),
        TokX::Doctype(_) => b.error(t.kind()),
        TokX::StartTag(tag) => start_tag(b, t, tag),
        TokX::EndOfFile => if b.template_depth() > 0 {
            end_of_file_in_template(b);
        } else {
            check_open(b);
            b.stop();
        },
        TokX::EndTag(tag) => end_tag(b, t, tag),
    }
}

} // verus!
