//! The insertion modes after the body, and those of framesets (§13.2.6.4.17 to §13.2.6.4.21).

#[cfg(verus_only)]
use crate::body::{in_body, start_html};
#[cfg(verus_only)]
use crate::builder::{Builder, Mode};
#[cfg(verus_only)]
use crate::chars::whitespace;
#[cfg(verus_only)]
use crate::head::in_head;
#[cfg(verus_only)]
use crate::tokenizer::Token;
#[cfg(verus_only)]
use crate::tree::{Location, names};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// §13.2.6.4.17, the "after body" insertion mode.
pub open spec fn after_body(b: Builder, t: Token) -> Builder {
    match t {
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => in_body(b, t),
        // A comment token; a processing instruction token: "given (the first element in the stack of
        // open elements (the html element), null)"
        Token::Comment(_) | Token::ProcessingInstruction { .. } => if b.open.len() > 0 {
            b.insert_misc(t, Some(Location { parent: b.open[0], before: None }))
        } else {
            b.fail()
        },
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => start_html(b, tag),
        // An end tag whose tag name is "html"
        Token::EndTag(tag) if tag.name == str("html") => if b.context is Some {
            b.unexpected(t)
        } else {
            b.switch(Mode::AfterAfterBody)
        },
        // An end-of-file token
        Token::EndOfFile => b.stop(),
        // Anything else
        _ => b.unexpected(t).switch(Mode::InBody).reprocess(t),
    }
}

/// §13.2.6.4.18, the "in frameset" insertion mode.
pub open spec fn in_frameset(b: Builder, t: Token) -> Builder {
    // "The current node is the root html element".
    let at_root = b.open.len() == 1;
    match t {
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b.insert_character(c),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_here(t),
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => start_html(b, tag),
        // A start tag whose tag name is "frameset"
        Token::StartTag(tag) if tag.name == str("frameset") => b.insert_html(tag),
        // An end tag whose tag name is "frameset"
        Token::EndTag(tag) if tag.name == str("frameset") => if at_root {
            b.unexpected(t)
        } else {
            let b = b.pop();
            if b.context is None && !b.current_is(names(seq!["frameset"])) {
                b.switch(Mode::AfterFrameset)
            } else {
                b
            }
        },
        // A start tag whose tag name is "frame"
        Token::StartTag(tag) if tag.name == str("frame") => b.insert_void(tag),
        // A start tag whose tag name is "noframes"
        Token::StartTag(tag) if tag.name == str("noframes") => in_head(b, t),
        // An end-of-file token
        Token::EndOfFile => if at_root {
            b.stop()
        } else {
            b.unexpected(t).stop()
        },
        // Anything else
        _ => b.unexpected(t),
    }
}

/// §13.2.6.4.19, the "after frameset" insertion mode.
pub open spec fn after_frameset(b: Builder, t: Token) -> Builder {
    match t {
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => b.insert_character(c),
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_here(t),
        // A DOCTYPE token
        Token::Doctype(_) => b.unexpected(t),
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => start_html(b, tag),
        // An end tag whose tag name is "html"
        Token::EndTag(tag) if tag.name == str("html") => b.switch(Mode::AfterAfterFrameset),
        // A start tag whose tag name is "noframes"
        Token::StartTag(tag) if tag.name == str("noframes") => in_head(b, t),
        // An end-of-file token
        Token::EndOfFile => b.stop(),
        // Anything else
        _ => b.unexpected(t),
    }
}

/// §13.2.6.4.20, the "after after body" insertion mode.
pub open spec fn after_after_body(b: Builder, t: Token) -> Builder {
    match t {
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_in_document(t),
        // A DOCTYPE token
        Token::Doctype(_) => in_body(b, t),
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => in_body(b, t),
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => in_body(b, t),
        // An end-of-file token
        Token::EndOfFile => b.stop(),
        // Anything else
        _ => b.unexpected(t).switch(Mode::InBody).reprocess(t),
    }
}

/// §13.2.6.4.21, the "after after frameset" insertion mode.
pub open spec fn after_after_frameset(b: Builder, t: Token) -> Builder {
    match t {
        // A comment token; a processing instruction token
        Token::Comment(_) | Token::ProcessingInstruction { .. } => b.insert_misc_in_document(t),
        // A DOCTYPE token
        Token::Doctype(_) => in_body(b, t),
        // A character token that is ASCII whitespace
        Token::Character(c) if whitespace(c as int) => in_body(b, t),
        // A start tag whose tag name is "html"
        Token::StartTag(tag) if tag.name == str("html") => in_body(b, t),
        // An end-of-file token
        Token::EndOfFile => b.stop(),
        // A start tag whose tag name is "noframes"
        Token::StartTag(tag) if tag.name == str("noframes") => in_head(b, t),
        // Anything else
        _ => b.unexpected(t),
    }
}

} // verus!
