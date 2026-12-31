//! The "in template" insertion mode (§13.2.6.4.16).

#[cfg(verus_only)]
use crate::body::in_body;
#[cfg(verus_only)]
use crate::builder::{Builder, Mode, among, head_elements};
#[cfg(verus_only)]
use crate::head::in_head;
#[cfg(verus_only)]
use crate::tokenizer::Token;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// "Pop the current template insertion mode off the stack of template insertion modes. Push" `m` "onto the
/// stack of template insertion modes so that it is the new current template insertion mode. Switch the
/// insertion mode to" `m`, "and reprocess the token."
pub open spec fn change_template_mode(b: Builder, m: Mode, t: Token) -> Builder {
    b.pop_template_mode().push_template_mode(m).switch(m).reprocess(t)
}

/// An end-of-file token. The "in body" insertion mode uses this rule too.
pub open spec fn end_of_file_in_template(b: Builder) -> Builder {
    if !b.has_template() {
        b.stop()
    } else {
        b.unexpected(Token::EndOfFile).close_template().reprocess(Token::EndOfFile)
    }
}

/// §13.2.6.4.16, the "in template" insertion mode.
pub open spec fn in_template(b: Builder, t: Token) -> Builder {
    match t {
        // A character token; a comment token; a processing instruction token; a DOCTYPE token
        Token::Character(_) => in_body(b, t),
        Token::Comment(_) => in_body(b, t),
        Token::ProcessingInstruction { .. } => in_body(b, t),
        Token::Doctype(_) => in_body(b, t),
        Token::StartTag(tag) => if among(tag, head_elements()) {
            in_head(b, t)
        } else if among(tag, seq!["caption", "colgroup", "tbody", "tfoot", "thead"]) {
            change_template_mode(b, Mode::InTable, t)
        } else if tag.name == str("col") {
            change_template_mode(b, Mode::InColumnGroup, t)
        } else if tag.name == str("tr") {
            change_template_mode(b, Mode::InTableBody, t)
        } else if among(tag, seq!["td", "th"]) {
            change_template_mode(b, Mode::InRow, t)
        } else {
            // Any other start tag
            change_template_mode(b, Mode::InBody, t)
        },
        Token::EndTag(tag) => if tag.name == str("template") {
            in_head(b, t)
        } else {
            // Any other end tag
            b.unexpected(t)
        },
        // An end-of-file token
        Token::EndOfFile => end_of_file_in_template(b),
    }
}

} // verus!
