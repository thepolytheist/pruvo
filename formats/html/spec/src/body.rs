//! The "in body" insertion mode (§13.2.6.4.7).
//!
//! In both functions for tags, each case is headed by the tag names it is for, in the standard's order.

#[cfg(verus_only)]
use crate::adoption::{adoption_agency, any_other_end_tag};
#[cfg(verus_only)]
use crate::builder::{
    Builder, Form, Mode, Scope, among, bare, head_elements, special, token_value,
};
#[cfg(verus_only)]
use crate::chars::whitespace;
#[cfg(verus_only)]
use crate::foreign_names::adjusted;
#[cfg(verus_only)]
use crate::head::in_head;
#[cfg(verus_only)]
use crate::quirks::{Quirks, same_ignoring_case};
#[cfg(verus_only)]
use crate::template::end_of_file_in_template;
#[cfg(verus_only)]
use crate::tokenizer::{State, Tag, Token};
#[cfg(verus_only)]
use crate::tree::{Namespace, html_in, names};
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The elements that may still be open when the body ends.
pub open spec fn may_stay_open() -> Seq<Seq<u32>> {
    names(
        seq![
            "dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td",
            "tfoot", "th", "thead", "tr", "body", "html",
        ],
    )
}

/// "h1" to "h6".
pub open spec fn headings() -> Seq<&'static str> {
    seq!["h1", "h2", "h3", "h4", "h5", "h6"]
}

/// "For each attribute on the token", adds it to the element `id` unless that has it.
pub open spec fn add_attributes(b: Builder, id: nat, tag: Tag) -> Builder {
    let a = adjusted(Namespace::Html, tag.attributes);
    Builder { nodes: b.nodes.add_attributes(id, a, a.len()), ..b }
}

/// A start tag whose tag name is "html". Other insertion modes use this rule too.
pub open spec fn start_html(b: Builder, tag: Tag) -> Builder {
    let c = b.unexpected(Token::StartTag(tag));
    if b.has_template() {
        c
    } else if b.open.len() == 0 {
        c.fail()
    } else {
        add_attributes(c, b.open[0], tag)
    }
}

/// "The stack of open elements has only one node on it, or … the second element on the stack of open
/// elements is not a body element", the other way round.
pub open spec fn body_is_second(b: Builder) -> bool {
    b.open.len() > 1 && b.nodes.is_html(b.open[1], names(seq!["body"]))
}

/// A start tag whose tag name is "body".
pub open spec fn start_body(b: Builder, tag: Tag) -> Builder {
    let c = b.unexpected(Token::StartTag(tag));
    if !body_is_second(b) || b.has_template() {
        c
    } else {
        add_attributes(c.frameset_not_ok(), b.open[1], tag)
    }
}

/// A start tag whose tag name is "frameset".
pub open spec fn start_frameset(b: Builder, tag: Tag) -> Builder {
    let c = b.unexpected(Token::StartTag(tag));
    if !body_is_second(b) || !b.frameset_ok {
        c
    } else {
        Builder { nodes: c.nodes.remove(b.open[1]), ..c }.pop_to(1).insert_html(tag).switch(
            Mode::InFrameset,
        )
    }
}

/// The loop of the start tags "li", and "dd" and "dt", from the node `n - 1` of the stack down. `set` has
/// the elements that it closes.
pub open spec fn close_item(b: Builder, n: nat, set: Seq<&'static str>) -> Builder
    decreases n,
{
    if n == 0 || n > b.open.len() {
        b.fail()
    } else {
        match b.nodes.element(b.open[n - 1]) {
            None => b.fail(),
            Some(e) => if html_in(e, names(set)) {
                b.close_element(seq![e.name], seq![e.name])
            } else if special(e) && !html_in(e, names(seq!["address", "div", "p"])) {
                b
            } else {
                close_item(b, (n - 1) as nat, set)
            },
        }
    }
}

/// The start tags "li", and "dd" and "dt".
pub open spec fn start_item(b: Builder, tag: Tag, set: Seq<&'static str>) -> Builder {
    let b = b.frameset_not_ok();
    close_item(b, b.open.len(), set).close_p_in_scope().insert_html(tag)
}

/// A start tag whose tag name is "a".
pub open spec fn start_a(b: Builder, tag: Tag) -> Builder {
    let b = match b.formatting_named(b.formatting.len(), str("a")) {
        Some(existing) => adoption_agency(b.unexpected(Token::StartTag(tag)), tag).forget(existing).close(
            existing,
        ),
        None => b,
    };
    b.reconstruct().insert_html(tag).push_formatting()
}

/// A start tag whose tag name is "nobr".
pub open spec fn start_nobr(b: Builder, tag: Tag) -> Builder {
    let b = b.reconstruct();
    let b = if b.has(names(seq!["nobr"]), Scope::Default) {
        adoption_agency(b.unexpected(Token::StartTag(tag)), tag).reconstruct()
    } else {
        b
    };
    b.insert_html(tag).push_formatting()
}

/// A start tag whose tag name is "input".
pub open spec fn start_input(b: Builder, tag: Tag) -> Builder {
    if b.context_is(names(seq!["select"])) {
        b.unexpected(Token::StartTag(tag))
    } else {
        let b = if b.has(names(seq!["select"]), Scope::Default) {
            b.unexpected(Token::StartTag(tag)).pop_until(names(seq!["select"]))
        } else {
            b
        };
        let b = b.reconstruct().insert_void(tag);
        if hidden(tag) {
            b
        } else {
            b.frameset_not_ok()
        }
    }
}

/// The token has "an attribute with the name "type"" whose value is "an ASCII case-insensitive match for
/// "hidden"".
pub open spec fn hidden(tag: Tag) -> bool {
    match token_value(tag, "type") {
        Some(v) => same_ignoring_case(v, str("hidden")),
        None => false,
    }
}

/// What "hr", "option" and "optgroup" do in a `select`: "generate implied end tags", except for `except`,
/// and it is a parse error if one of the elements `set` is still in scope.
pub open spec fn leave_option(b: Builder, except: Seq<&'static str>, set: Seq<&'static str>) -> Builder {
    let b = b.implied_end_tags(names(except));
    b.error_if(b.has(names(set), Scope::Default), Kind::ElementNotClosed)
}

/// The start tags "option" and "optgroup".
pub open spec fn start_option(b: Builder, tag: Tag) -> Builder {
    let b = if b.has(names(seq!["select"]), Scope::Default) {
        if tag.name == str("option") {
            leave_option(b, seq!["optgroup"], seq!["option"])
        } else {
            leave_option(b, seq![], seq!["option", "optgroup"])
        }
    } else if b.current_is(names(seq!["option"])) {
        b.pop()
    } else {
        b
    };
    b.reconstruct().insert_html(tag)
}

/// The start tags "rb" and "rtc", and "rp" and "rt".
pub open spec fn start_ruby(b: Builder, tag: Tag) -> Builder {
    let (except, expected) = if among(tag, seq!["rb", "rtc"]) {
        (names(seq![]), names(seq!["ruby"]))
    } else {
        (names(seq!["rtc"]), names(seq!["rtc", "ruby"]))
    };
    let b = if b.has(names(seq!["ruby"]), Scope::Default) {
        b.implied_end_tags(except)
    } else {
        b
    };
    b.expect_current(expected).insert_html(tag)
}

/// A start tag.
pub open spec fn start_tag(b: Builder, tag: Tag) -> Builder {
    let t = Token::StartTag(tag);
    if tag.name == str("html") {
        // "html"
        start_html(b, tag)
    } else if among(tag, head_elements()) {
        // "base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template",
        // "title"
        in_head(b, t)
    } else if tag.name == str("body") {
        // "body"
        start_body(b, tag)
    } else if tag.name == str("frameset") {
        // "frameset"
        start_frameset(b, tag)
    } else if among(
        tag,
        seq![
            "address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div",
            "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu",
            "nav", "ol", "p", "search", "section", "summary", "ul",
        ],
    ) {
        b.close_p_in_scope().insert_html(tag)
    } else if among(tag, headings()) {
        // "h1", "h2", "h3", "h4", "h5", "h6"
        let b = b.close_p_in_scope();
        let b = if b.current_is(names(headings())) {
            b.error(Kind::ElementNotClosed).pop()
        } else {
            b
        };
        b.insert_html(tag)
    } else if among(tag, seq!["pre", "listing"]) {
        // "pre", "listing"
        Builder { skip_newline: true, ..b.close_p_in_scope().insert_html(tag).frameset_not_ok() }
    } else if tag.name == str("form") {
        // "form"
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
    } else if tag.name == str("li") {
        // "li"
        start_item(b, tag, seq!["li"])
    } else if among(tag, seq!["dd", "dt"]) {
        // "dd", "dt"
        start_item(b, tag, seq!["dd", "dt"])
    } else if tag.name == str("plaintext") {
        // "plaintext"
        b.close_p_in_scope().insert_html(tag).switch_tokenizer(State::Plaintext)
    } else if tag.name == str("button") {
        // "button"
        let b = if b.has(names(seq!["button"]), Scope::Default) {
            b.unexpected(t).implied_end_tags(Seq::empty()).pop_until(names(seq!["button"]))
        } else {
            b
        };
        b.reconstruct().insert_html(tag).frameset_not_ok()
    } else if tag.name == str("a") {
        // "a"
        start_a(b, tag)
    } else if among(
        tag,
        seq!["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"],
    ) {
        b.reconstruct().insert_html(tag).push_formatting()
    } else if tag.name == str("nobr") {
        // "nobr"
        start_nobr(b, tag)
    } else if among(tag, seq!["applet", "marquee", "object"]) {
        // "applet", "marquee", "object"
        b.reconstruct().insert_html(tag).insert_marker().frameset_not_ok()
    } else if tag.name == str("table") {
        // "table"
        let b = if b.quirks != Quirks::Quirks {
            b.close_p_in_scope()
        } else {
            b
        };
        b.insert_html(tag).frameset_not_ok().switch(Mode::InTable)
    } else if among(tag, seq!["area", "br", "embed", "img", "keygen", "wbr"]) {
        // "area", "br", "embed", "img", "keygen", "wbr"
        b.reconstruct().insert_void(tag).frameset_not_ok()
    } else if tag.name == str("input") {
        // "input"
        start_input(b, tag)
    } else if among(tag, seq!["param", "source", "track"]) {
        // "param", "source", "track"
        b.insert_void(tag)
    } else if tag.name == str("hr") {
        // "hr"
        let b = b.close_p_in_scope();
        let b = if b.has(names(seq!["select"]), Scope::Default) {
            leave_option(b, seq![], seq!["option", "optgroup"])
        } else {
            b
        };
        b.insert_void(tag).frameset_not_ok()
    } else if tag.name == str("image") {
        // "image": "Change the token's tag name to "img" and reprocess it. (Don't ask.)"
        b.unexpected(t).reprocess(Token::StartTag(Tag { name: str("img"), ..tag }))
    } else if tag.name == str("textarea") {
        // "textarea"
        Builder {
            skip_newline: true,
            ..b.insert_text_element(tag, State::Rcdata).frameset_not_ok()
        }
    } else if tag.name == str("xmp") {
        // "xmp"
        b.close_p_in_scope().reconstruct().frameset_not_ok().insert_text_element(tag, State::Rawtext)
    } else if tag.name == str("iframe") {
        // "iframe"
        b.frameset_not_ok().insert_text_element(tag, State::Rawtext)
    } else if tag.name == str("noembed") || (b.scripting && tag.name == str("noscript")) {
        // "noembed"; "noscript", if parser scripting disabled is false
        b.insert_text_element(tag, State::Rawtext)
    } else if tag.name == str("select") {
        // "select"
        if b.context_is(names(seq!["select"])) {
            b.unexpected(t)
        } else if b.has(names(seq!["select"]), Scope::Default) {
            b.unexpected(t).pop_until(names(seq!["select"]))
        } else {
            b.reconstruct().insert_html(tag).frameset_not_ok()
        }
    } else if among(tag, seq!["option", "optgroup"]) {
        // "option"; "optgroup"
        start_option(b, tag)
    } else if among(tag, seq!["rb", "rtc", "rp", "rt"]) {
        // "rb", "rtc"; "rp", "rt"
        start_ruby(b, tag)
    } else if tag.name == str("math") {
        // "math"
        b.reconstruct().insert_foreign(Namespace::MathMl, tag.name, tag)
    } else if tag.name == str("svg") {
        // "svg"
        b.reconstruct().insert_foreign(Namespace::Svg, tag.name, tag)
    } else if among(
        tag,
        seq![
            "caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead",
            "tr",
        ],
    ) {
        b.unexpected(t)
    } else {
        // Any other start tag
        b.reconstruct().insert_html(tag)
    }
}

/// The end tags "body" and "html", up to "switch the insertion mode to "after body"".
pub open spec fn end_body(b: Builder, t: Token) -> Builder {
    b.error_if(b.other_open(b.open.len(), may_stay_open()), Kind::ElementNotClosed).switch(
        Mode::AfterBody,
    )
}

/// An end tag whose tag name is "form".
pub open spec fn end_form(b: Builder, tag: Tag) -> Builder {
    if b.in_template_contents() {
        if !b.has(names(seq!["form"]), Scope::Default) {
            b.unexpected(Token::EndTag(tag))
        } else {
            b.close_element(names(seq!["form"]), Seq::empty())
        }
    } else {
        let c = Builder { form: Form::Null, ..b };
        match b.form {
            Form::Element(node) if b.has_node(node) => {
                let c = c.implied_end_tags(Seq::empty());
                c.error_if(
                    c.open.len() == 0 || c.open.last() != node,
                    Kind::ElementNotClosed,
                ).close(node)
            },
            _ => c.unexpected(Token::EndTag(tag)),
        }
    }
}

/// An end tag.
pub open spec fn end_tag(b: Builder, tag: Tag) -> Builder {
    let t = Token::EndTag(tag);
    // "An HTML element with the same tag name as that of the token".
    let same = seq![tag.name];
    if tag.name == str("template") {
        // "template"
        in_head(b, t)
    } else if tag.name == str("body") {
        // "body"
        if !b.has(names(seq!["body"]), Scope::Default) {
            b.unexpected(t)
        } else {
            end_body(b, t)
        }
    } else if tag.name == str("html") {
        // "html"
        if !b.has(names(seq!["body"]), Scope::Default) {
            b.unexpected(t)
        } else {
            end_body(b, t).reprocess(t)
        }
    } else if among(
        tag,
        seq![
            "address", "article", "aside", "blockquote", "button", "center", "details", "dialog",
            "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup",
            "listing", "main", "menu", "nav", "ol", "pre", "search", "section", "select", "summary",
            "ul",
        ],
    ) {
        if !b.has(same, Scope::Default) {
            b.unexpected(t)
        } else {
            b.close_element(same, Seq::empty())
        }
    } else if tag.name == str("form") {
        // "form"
        end_form(b, tag)
    } else if tag.name == str("p") {
        // "p"
        if !b.has(names(seq!["p"]), Scope::Button) {
            b.unexpected(t).insert_bare("p").close_p()
        } else {
            b.close_p()
        }
    } else if tag.name == str("li") {
        // "li"
        if !b.has(same, Scope::ListItem) {
            b.unexpected(t)
        } else {
            b.close_element(same, same)
        }
    } else if among(tag, seq!["dd", "dt"]) {
        // "dd", "dt"
        if !b.has(same, Scope::Default) {
            b.unexpected(t)
        } else {
            b.close_element(same, same)
        }
    } else if among(tag, headings()) {
        // "h1", "h2", "h3", "h4", "h5", "h6"
        if !b.has(names(headings()), Scope::Default) {
            b.unexpected(t)
        } else {
            b.implied_end_tags(Seq::empty()).expect_current(same).pop_until(names(headings()))
        }
    } else if among(
        tag,
        seq![
            "a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong",
            "tt", "u",
        ],
    ) {
        adoption_agency(b, tag)
    } else if among(tag, seq!["applet", "marquee", "object"]) {
        // "applet", "marquee", "object"
        if !b.has(same, Scope::Default) {
            b.unexpected(t)
        } else {
            b.close_element(same, Seq::empty()).clear_formatting()
        }
    } else if tag.name == str("br") {
        // "br": "act as if this was a "br" start tag token with no attributes"
        b.unexpected(t).reconstruct().insert_void(bare("br")).frameset_not_ok()
    } else {
        // Any other end tag
        any_other_end_tag(b, tag)
    }
}

/// §13.2.6.4.7, the "in body" insertion mode.
pub open spec fn in_body(b: Builder, t: Token) -> Builder {
    match t {
        // A character token that is U+0000 NULL
        Token::Character(0) => b.unexpected(t),
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b.reconstruct().insert_character(c),
        // Any other character token
        Token::Character(c) => b.reconstruct().insert_character(c).frameset_not_ok(),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_here(t),
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        Token::StartTag(tag) => start_tag(b, tag),
        // An end-of-file token
        Token::EndOfFile => if b.template_modes.len() > 0 {
            end_of_file_in_template(b)
        } else {
            b.error_if(b.other_open(b.open.len(), may_stay_open()), Kind::ElementNotClosed).stop()
        },
        Token::EndTag(tag) => end_tag(b, tag),
    }
}

} // verus!
