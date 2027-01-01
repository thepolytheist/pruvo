//! "The rules for parsing tokens in foreign content" (§13.2.6.5): in SVG and MathML.

#[cfg(verus_only)]
use crate::builder::{Builder, among, html_integration, mathml_text};
#[cfg(verus_only)]
use crate::chars::{lowercase, whitespace};
#[cfg(verus_only)]
use crate::document::by_mode;
#[cfg(verus_only)]
use crate::foreign_names::svg_element;
#[cfg(verus_only)]
use crate::head::in_head;
#[cfg(verus_only)]
use crate::tokenizer::{Attribute, Tag, Token};
#[cfg(verus_only)]
use crate::tree::{Element, Namespace, names};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// One of the first `n` attributes of `a` is named "color", "face", or "size".
pub open spec fn has_font_attribute(a: Seq<Attribute>, n: nat) -> bool
    decreases n,
{
    n != 0 && n <= a.len() && (names(seq!["color", "face", "size"]).contains(a[n - 1].name)
        || has_font_attribute(a, (n - 1) as nat))
}

/// The start tags of HTML that end foreign content.
pub open spec fn breaks_out(tag: Tag) -> bool {
    among(
        tag,
        seq![
            "b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl", "dt", "em",
            "embed", "h1", "h2", "h3", "h4", "h5", "h6", "head", "hr", "i", "img", "li", "listing",
            "menu", "meta", "nobr", "ol", "p", "pre", "ruby", "s", "small", "span", "strong",
            "strike", "sub", "sup", "table", "tt", "u", "ul", "var",
        ],
    ) || (tag.name == str("font") && has_font_attribute(tag.attributes, tag.attributes.len()))
}

/// `e` "is a MathML text integration point, an HTML integration point, or an element in the HTML
/// namespace".
pub open spec fn takes_html(e: Element) -> bool {
    mathml_text(e) || html_integration(e) || e.namespace == Namespace::Html
}

/// "Let target be the last element in the stack of open elements that" takes HTML. "While the current
/// node is not target, pop the current node off the stack of open elements."
pub open spec fn pop_foreign(b: Builder) -> Builder
    decreases b.open.len() via pop_foreign_ends
{
    if b.open.len() == 0 {
        b.fail()
    } else {
        match b.nodes.element(b.open.last()) {
            Some(e) => if takes_html(e) {
                b
            } else {
                pop_foreign(b.pop())
            },
            None => b.fail(),
        }
    }
}

/// The current node "is a template element whose template content namespace is not the HTML namespace".
pub open spec fn at_foreign_template(b: Builder) -> bool {
    b.open.len() > 0 && match b.patch(b.open.last()) {
        Some(p) => p.namespace != Namespace::Html,
        None => false,
    }
}

/// The tags of HTML that end foreign content. If the target is such a template, "then ignore the token and
/// return".
pub open spec fn break_out(b: Builder, t: Token) -> Builder {
    let b = b.unexpected_in_foreign(t);
    let c = pop_foreign(b);
    if at_foreign_template(c) {
        b
    } else {
        by_mode(c, t)
    }
}

/// Any other start tag.
pub open spec fn foreign_start_tag(b: Builder, tag: Tag) -> Builder {
    match b.current_namespace() {
        // A self-closing SVG `script` is popped like any other element, since no script runs.
        Some(ns) => b.insert_foreign(
            ns,
            if ns == Namespace::Svg {
                svg_element(tag.name)
            } else {
                tag.name
            },
            tag,
        ),
        None => b.fail(),
    }
}

/// `e`'s "tag name, converted to ASCII lowercase, is the same as the tag name of the token".
pub open spec fn same_lowercase(e: Element, tag: Tag) -> bool {
    e.name.map_values(|c: u32| lowercase(c)) == tag.name
}

/// "If node is a template element: if the token's tag name is "template", then process the token using
/// the rules for the "in head" insertion mode. Return."
pub open spec fn end_tag_at_template(b: Builder, tag: Tag) -> Builder {
    if tag.name == str("template") {
        in_head(b, Token::EndTag(tag))
    } else {
        b
    }
}

/// Any other end tag: the loop, where "node" is the node `n - 1` of the stack.
pub open spec fn foreign_end_tag_from(b: Builder, tag: Tag, n: nat) -> Builder
    decreases n,
{
    if n == 0 || n > b.open.len() {
        b.fail()
    } else if n == 1 {
        // "If node is the topmost element in the stack of open elements, then return."
        b
    } else {
        match (b.nodes.element(b.open[n - 1]), b.nodes.element(b.open[n - 2])) {
            (Some(node), Some(previous)) => if same_lowercase(node, tag) {
                // "Repeatedly pop the current node … until node has been popped".
                b.pop_to((n - 1) as nat)
            } else if previous.namespace != Namespace::Html {
                foreign_end_tag_from(b, tag, (n - 1) as nat)
            } else if b.nodes.is_html(b.open[n - 2], names(seq!["template"])) {
                end_tag_at_template(b, tag)
            } else {
                by_mode(b, Token::EndTag(tag))
            },
            _ => b.fail(),
        }
    }
}

/// Any other end tag.
pub open spec fn foreign_end_tag(b: Builder, tag: Tag) -> Builder {
    if b.open.len() == 0 {
        b.fail()
    } else {
        match b.nodes.element(b.open.last()) {
            None => b.fail(),
            Some(node) => {
                let c = if same_lowercase(node, tag) {
                    b
                } else {
                    b.unexpected_in_foreign(Token::EndTag(tag))
                };
                if b.current_is(names(seq!["template"])) {
                    end_tag_at_template(c, tag)
                } else {
                    foreign_end_tag_from(c, tag, c.open.len())
                }
            },
        }
    }
}

/// §13.2.6.5, "The rules for parsing tokens in foreign content".
pub open spec fn in_foreign_content(b: Builder, t: Token) -> Builder {
    match t {
        // A character token that is U+0000 NULL
        Token::Character(0) => b.unexpected_in_foreign(t).insert_character(0xFFFD),
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b.insert_character(c),
        // Any other character token
        Token::Character(c) => b.insert_character(c).frameset_not_ok(),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_here(t),
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected_in_foreign(t),
        Token::StartTag(tag) => if breaks_out(tag) {
            break_out(b, t)
        } else {
            foreign_start_tag(b, tag)
        },
        // An end tag. An SVG `script` closes like any other element, since no script runs.
        Token::EndTag(tag) => if among(tag, seq!["br", "p"]) {
            break_out(b, t)
        } else {
            foreign_end_tag(b, tag)
        },
        // The dispatcher never sends this here.
        Token::EndOfFile => b.fail(),
    }
}

#[via_fn]
proof fn pop_foreign_ends(b: Builder) {
    b.pop_ends();
}

} // verus!
