//! Comments, what follows `<!`, and CDATA sections (§13.2.5.41 to §13.2.5.52 and §13.2.5.69 to
//! §13.2.5.71).
//!
//! In every state but the markup declaration open state, `k` is the tokenizer once it has consumed the next input character, and `c` is that
//! character: "the current input character". Each case is headed by the characters it is for.

#[cfg(verus_only)]
use crate::chars::matches_ignoring_case;
#[cfg(verus_only)]
use crate::entities::has_at;
#[cfg(verus_only)]
use crate::errors::Error;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// §13.2.5.41, "Bogus comment state".
pub open spec fn bogus_comment(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // EOF
        None => k.emit_current().emit_eof(),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_comment(seq![0xFFFD]),
        // Anything else
        Some(c) => k.append_comment(seq![c]),
    }
}

/// §13.2.5.42, "Markup declaration open state".
///
/// `t` has consumed nothing yet: the state looks at "the next few characters" of `x`.
pub open spec fn markup_declaration_open(t: Tokenizer, x: Seq<u32>) -> Tokenizer {
    if has_at(x, t.pos, str("--")) {
        // Two U+002D HYPHEN-MINUS characters (-)
        t.skip(2).create_comment(Seq::empty()).switch(State::CommentStart)
    } else if 0 <= t.pos && t.pos + 7 <= x.len() && matches_ignoring_case(
        x.subrange(t.pos, t.pos + 7),
        str("doctype"),
    ) {
        // ASCII case-insensitive match for "DOCTYPE"
        t.skip(7).switch(State::Doctype)
    } else if has_at(x, t.pos, str("[CDATA[")) {
        // "[CDATA["
        if t.foreign {
            t.skip(7).switch(State::CdataSection)
        } else {
            t.skip(7).error(Error::CdataInHtmlContent).create_comment(str("[CDATA[")).switch(
                State::BogusComment,
            )
        }
    } else {
        // Anything else. The error of the next character itself comes first (ledger 0001).
        t.check(x).error(Error::IncorrectlyOpenedComment).create_comment(Seq::empty()).switch(
            State::BogusComment,
        )
    }
}

/// §13.2.5.43, "Comment start state".
pub open spec fn comment_start(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::CommentStartDash),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::AbruptClosingOfEmptyComment).switch(State::Data).emit_current(),
        // Anything else
        _ => k.reconsume(State::Comment),
    }
}

/// §13.2.5.44, "Comment start dash state".
pub open spec fn comment_start_dash(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::CommentEnd),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::AbruptClosingOfEmptyComment).switch(State::Data).emit_current(),
        // EOF
        None => k.error(Error::EofInComment).emit_current().emit_eof(),
        // Anything else
        _ => k.append_comment(str("-")).reconsume(State::Comment),
    }
}

/// §13.2.5.45, "Comment state".
pub open spec fn comment(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.append_comment(str("<")).switch(State::CommentLessThanSign),
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::CommentEndDash),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_comment(seq![0xFFFD]),
        // EOF
        None => k.error(Error::EofInComment).emit_current().emit_eof(),
        // Anything else
        Some(c) => k.append_comment(seq![c]),
    }
}

/// §13.2.5.46, "Comment less-than sign state".
pub open spec fn comment_less_than_sign(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0021 EXCLAMATION MARK (!)
        Some(0x21) => k.append_comment(str("!")).switch(State::CommentLessThanSignBang),
        // U+003C LESS-THAN SIGN (<)
        Some(0x3C) => k.append_comment(str("<")),
        // Anything else
        _ => k.reconsume(State::Comment),
    }
}

/// §13.2.5.47, "Comment less-than sign bang state".
pub open spec fn comment_less_than_sign_bang(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::CommentLessThanSignBangDash),
        // Anything else
        _ => k.reconsume(State::Comment),
    }
}

/// §13.2.5.48, "Comment less-than sign bang dash state".
pub open spec fn comment_less_than_sign_bang_dash(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::CommentLessThanSignBangDashDash),
        // Anything else
        _ => k.reconsume(State::CommentEndDash),
    }
}

/// §13.2.5.49, "Comment less-than sign bang dash dash state".
pub open spec fn comment_less_than_sign_bang_dash_dash(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003E GREATER-THAN SIGN (>), EOF
        Some(0x3E) | None => k.reconsume(State::CommentEnd),
        // Anything else
        _ => k.error(Error::NestedComment).reconsume(State::CommentEnd),
    }
}

/// §13.2.5.50, "Comment end dash state".
pub open spec fn comment_end_dash(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.switch(State::CommentEnd),
        // EOF
        None => k.error(Error::EofInComment).emit_current().emit_eof(),
        // Anything else
        _ => k.append_comment(str("-")).reconsume(State::Comment),
    }
}

/// §13.2.5.51, "Comment end state".
pub open spec fn comment_end(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // U+0021 EXCLAMATION MARK (!)
        Some(0x21) => k.switch(State::CommentEndBang),
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.append_comment(str("-")),
        // EOF
        None => k.error(Error::EofInComment).emit_current().emit_eof(),
        // Anything else
        _ => k.append_comment(str("--")).reconsume(State::Comment),
    }
}

/// §13.2.5.52, "Comment end bang state".
pub open spec fn comment_end_bang(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+002D HYPHEN-MINUS (-)
        Some(0x2D) => k.append_comment(str("--!")).switch(State::CommentEndDash),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::IncorrectlyClosedComment).switch(State::Data).emit_current(),
        // EOF
        None => k.error(Error::EofInComment).emit_current().emit_eof(),
        // Anything else
        _ => k.append_comment(str("--!")).reconsume(State::Comment),
    }
}

/// §13.2.5.69, "CDATA section state".
///
/// U+0000 is emitted like any other character, and left to the tree builder.
pub open spec fn cdata_section(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+005D RIGHT SQUARE BRACKET (])
        Some(0x5D) => k.switch(State::CdataSectionBracket),
        // EOF
        None => k.error(Error::EofInCdata).emit_eof(),
        // Anything else
        Some(c) => k.emit_char(c),
    }
}

/// §13.2.5.70, "CDATA section bracket state".
pub open spec fn cdata_section_bracket(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+005D RIGHT SQUARE BRACKET (])
        Some(0x5D) => k.switch(State::CdataSectionEnd),
        // Anything else
        _ => k.emit_char(0x5D).reconsume(State::CdataSection),
    }
}

/// §13.2.5.71, "CDATA section end state".
pub open spec fn cdata_section_end(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+005D RIGHT SQUARE BRACKET (])
        Some(0x5D) => k.emit_char(0x5D),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data),
        // Anything else
        _ => k.emit_char(0x5D).emit_char(0x5D).reconsume(State::CdataSection),
    }
}

} // verus!
