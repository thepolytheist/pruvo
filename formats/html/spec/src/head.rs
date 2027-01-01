//! The insertion modes before the body: "initial", "before html", "before head", "in head", "in head
//! noscript" and "after head" (§13.2.6.4.1 to §13.2.6.4.6), and "text" (§13.2.6.4.8).
//!
//! In every mode, `t` is the token, and each case is headed by the tokens it is for. The cases that the
//! standard gives for a token come in its order, except that those that "act as described in the
//! "anything else" entry" are left to that entry.

#[cfg(verus_only)]
use crate::body::start_html;
#[cfg(verus_only)]
use crate::builder::{Builder, Mode, among, bare, head_elements, thoroughly_implied, token_value};
#[cfg(verus_only)]
use crate::chars::whitespace;
#[cfg(verus_only)]
use crate::patch::{end_patch, patch_scope, prepare_patch};
#[cfg(verus_only)]
use crate::quirks::{Quirks, quirks, same_ignoring_case};
#[cfg(verus_only)]
use crate::tokenizer::{Doctype, State, Tag, Token};
#[cfg(verus_only)]
use crate::tree::{Location, NodeData, names};
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// "The name given in the DOCTYPE token (or the empty string if the name was missing)", and so on.
pub open spec fn or_empty(s: Option<Seq<u32>>) -> Seq<u32> {
    match s {
        Some(s) => s,
        None => Seq::empty(),
    }
}

/// §13.2.6.4.1, "initial": a DOCTYPE token.
pub open spec fn initial_doctype(b: Builder, d: Doctype) -> Builder {
    let right = d.name == Some(str("html")) && d.public is None && (d.system is None || d.system == Some(
        str("about:legacy-compat"),
    ));
    let b = b.error_if(!right, Kind::WrongDoctype);
    let id = b.nodes.at.len();
    let children = b.nodes.children(0);
    let data = NodeData::Doctype {
        name: or_empty(d.name),
        public: or_empty(d.public),
        system: or_empty(d.system),
    };
    Builder {
        // "If the Document node has neither a DocumentType child nor an element child".
        nodes: if b.nodes.has_element(children, children.len(), true) {
            b.nodes
        } else {
            b.nodes.create(data).insert(id, Location { parent: 0, before: None })
        },
        quirks: quirks(d),
        ..b
    }.switch(Mode::BeforeHtml)
}

/// §13.2.6.4.1, the "initial" insertion mode.
pub open spec fn initial(b: Builder, t: Token) -> Builder {
    match t {
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b,
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_in_document(t),
        // A DOCTYPE token
        Token::Doctype(d) => initial_doctype(b, d),
        // Anything else
        _ => Builder { quirks: Quirks::Quirks, ..b.unexpected(t) }.switch(Mode::BeforeHtml).reprocess(t),
    }
}

/// "Insert an element at the adjusted insertion location with that element and (the Document, null). Put
/// this element in the stack of open elements. Switch the insertion mode to "before head"."
pub open spec fn insert_root(b: Builder, tag: Tag) -> Builder {
    let id = b.nodes.at.len();
    b.create_html(tag).insert_element(id, Some(Location { parent: 0, before: None })).push(id).switch(
        Mode::BeforeHead,
    )
}

/// §13.2.6.4.2, the "before html" insertion mode.
pub open spec fn before_html(b: Builder, t: Token) -> Builder {
    match t {
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_in_document(t),
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b,
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => insert_root(b, tag),
        // Any other end tag than "head", "body", "html" and "br"
        Token::EndTag(tag) if !among(tag, seq!["head", "body", "html", "br"]) => b.unexpected(t),
        // Anything else
        _ => insert_root(b, bare("html")).reprocess(t),
    }
}

/// §13.2.6.4.3, the "before head" insertion mode.
pub open spec fn before_head(b: Builder, t: Token) -> Builder {
    match t {
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b,
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_here(t),
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => start_html(b, tag),
        // A start tag whose tag name is "head"
        Token::StartTag(tag) if tag.name == str("head") => insert_head(b, tag),
        // Any other end tag than "head", "body", "html" and "br"
        Token::EndTag(tag) if !among(tag, seq!["head", "body", "html", "br"]) => b.unexpected(t),
        // Anything else
        _ => insert_head(b, bare("head")).reprocess(t),
    }
}

/// "Insert an HTML element for the token. Set the head element pointer to the newly created head element.
/// Switch the insertion mode to "in head"."
pub open spec fn insert_head(b: Builder, tag: Tag) -> Builder {
    let id = b.nodes.at.len();
    Builder { head: Some(id), ..b.insert_html(tag) }.switch(Mode::InHead)
}

/// "template's shadowrootmode attribute is not in the None state" (§4.12.3): it is "open" or "closed".
pub open spec fn wants_shadow_root(tag: Tag) -> bool {
    match token_value(tag, "shadowrootmode") {
        Some(v) => same_ignoring_case(v, str("open")) || same_ignoring_case(v, str("closed")),
        None => false,
    }
}

/// §13.2.6.4.4, "in head": a start tag whose tag name is "template".
///
/// Declarative shadow roots are out of scope: this is a parser whose "allow declarative shadow roots is
/// false". So a template that asks for one is "inserted as a regular template element", whether or not it
/// has a `for` attribute too. Customized built-in elements need a script, so there are none.
pub open spec fn start_template(b: Builder, tag: Tag) -> Builder {
    let b = b.insert_marker().frameset_not_ok().switch(Mode::InTemplate).push_template_mode(
        Mode::InTemplate,
    );
    match (token_value(tag, "for"), b.place()) {
        (Some(name), Some(l)) if !wants_shadow_root(tag) => {
            let id = b.nodes.at.len();
            // "Let template be the result of creating an element … Push template onto the stack of open
            // elements". A "referenceChild" is always a child of "scope" here, since no script runs.
            let c = b.create_html(tag);
            match prepare_patch(c, id, patch_scope(c, l.parent), name) {
                Some(c) => c.push(id),
                None => c.insert_element(id, Some(l)).push(id),
            }
        },
        _ => b.insert_html(tag),
    }
}

/// §13.2.6.4.4, "in head": an end tag whose tag name is "template".
pub open spec fn end_template(b: Builder, tag: Tag) -> Builder {
    if !b.has_template() {
        b.unexpected(Token::EndTag(tag))
    } else {
        // "Generate all implied end tags thoroughly."
        end_patch(
            b.pop_while(thoroughly_implied(), Seq::empty()).expect_current(names(seq!["template"])),
        ).close_template()
    }
}

/// §13.2.6.4.4, the "in head" insertion mode.
pub open spec fn in_head(b: Builder, t: Token) -> Builder {
    match t {
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b.insert_character(c),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_here(t),
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        Token::StartTag(tag) => if tag.name == str("html") {
            // "html"
            start_html(b, tag)
        } else if among(tag, seq!["base", "basefont", "bgsound", "link", "meta"]) {
            // "base", "basefont", "bgsound", "link"; "meta"
            b.insert_void(tag)
        } else if tag.name == str("title") {
            // "title"
            b.insert_text_element(tag, State::Rcdata)
        } else if among(tag, seq!["noframes", "style"]) || (b.scripting && tag.name == str("noscript")) {
            // "noscript", if parser scripting disabled is false; "noframes", "style"
            b.insert_text_element(tag, State::Rawtext)
        } else if tag.name == str("noscript") {
            // "noscript", if parser scripting disabled is true
            b.insert_html(tag).switch(Mode::InHeadNoscript)
        } else if tag.name == str("script") {
            // "script"
            b.insert_text_element(tag, State::ScriptData)
        } else if tag.name == str("template") {
            // "template"
            start_template(b, tag)
        } else if tag.name == str("head") {
            // "head"
            b.unexpected(t)
        } else {
            in_head_otherwise(b, t)
        },
        Token::EndTag(tag) => if tag.name == str("head") {
            // "head"
            b.pop_the("head").switch(Mode::AfterHead)
        } else if tag.name == str("template") {
            // "template"
            end_template(b, tag)
        } else if !among(tag, seq!["body", "html", "br"]) {
            // Any other end tag
            b.unexpected(t)
        } else {
            in_head_otherwise(b, t)
        },
        _ => in_head_otherwise(b, t),
    }
}

/// §13.2.6.4.4, "in head": anything else.
pub open spec fn in_head_otherwise(b: Builder, t: Token) -> Builder {
    b.pop_the("head").switch(Mode::AfterHead).reprocess(t)
}

/// §13.2.6.4.5, the "in head noscript" insertion mode.
pub open spec fn in_head_noscript(b: Builder, t: Token) -> Builder {
    match t {
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => start_html(b, tag),
        // An end tag whose tag name is "noscript"
        Token::EndTag(tag) if tag.name == str("noscript") => b.pop_the("noscript").switch(Mode::InHead),
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => in_head(b, t),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => in_head(b, t),
        // A start tag whose tag name is one of these
        Token::StartTag(tag) if among(
            tag,
            seq!["basefont", "bgsound", "link", "meta", "noframes", "style"],
        ) => in_head(b, t),
        // A start tag whose tag name is one of "head", "noscript"
        Token::StartTag(tag) if among(tag, seq!["head", "noscript"]) => b.unexpected(t),
        // Any other end tag than "br"
        Token::EndTag(tag) if tag.name != str("br") => b.unexpected(t),
        // Anything else
        _ => b.unexpected(t).pop_the("noscript").switch(Mode::InHead).reprocess(t),
    }
}

/// §13.2.6.4.6, the "after head" insertion mode.
pub open spec fn after_head(b: Builder, t: Token) -> Builder {
    match t {
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b.insert_character(c),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_here(t),
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => start_html(b, tag),
        // A start tag whose tag name is "body"
        Token::StartTag(tag) if tag.name == str("body") => b.insert_html(tag).frameset_not_ok().switch(
            Mode::InBody,
        ),
        // A start tag whose tag name is "frameset"
        Token::StartTag(tag) if tag.name == str("frameset") => b.insert_html(tag).switch(
            Mode::InFrameset,
        ),
        // A start tag whose tag name is one of these
        Token::StartTag(tag) if among(tag, head_elements()) => match b.head {
            Some(head) => in_head(b.unexpected(t).push(head), t).close(head),
            // "The head element pointer cannot be null at this point."
            None => b.fail(),
        },
        // An end tag whose tag name is "template"
        Token::EndTag(tag) if tag.name == str("template") => in_head(b, t),
        // A start tag whose tag name is "head"
        Token::StartTag(tag) if tag.name == str("head") => b.unexpected(t),
        // Any other end tag than "body", "html" and "br"
        Token::EndTag(tag) if !among(tag, seq!["body", "html", "br"]) => b.unexpected(t),
        // Anything else
        _ => Builder { frameset_ok: true, ..b.insert_bare("body") }.switch(Mode::InBody).reprocess(t),
    }
}

/// §13.2.6.4.8, the "text" insertion mode.
pub open spec fn text(b: Builder, t: Token) -> Builder {
    match t {
        // A character token
        Token::Character(c) => b.insert_character(c),
        // An end-of-file token
        Token::EndOfFile => b.unexpected(t).pop().switch(b.original_mode).reprocess(t),
        // An end tag whose tag name is "script". No script runs.
        Token::EndTag(tag) if tag.name == str("script") => b.checkpoint().pop().switch(b.original_mode),
        // Any other end tag
        Token::EndTag(_) => b.pop().switch(b.original_mode),
        // The tokenizer emits nothing else in the states that go with this mode.
        _ => b.fail(),
    }
}

} // verus!
