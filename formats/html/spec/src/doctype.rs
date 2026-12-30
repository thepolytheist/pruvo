//! DOCTYPEs (§13.2.5.53 to §13.2.5.68).
//!
//! In every state, `k` is the tokenizer once it has consumed the next input character, and `c` is that
//! character: "the current input character". Each case is headed by the characters it is for.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::errors::Error;
#[cfg(verus_only)]
use crate::tokenizer::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// §13.2.5.53, "DOCTYPE state".
pub open spec fn doctype(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k.switch(State::BeforeDoctypeName),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.reconsume(State::BeforeDoctypeName),
        // EOF
        None => k.error(Error::EofInDoctype).create_doctype().force_quirks().emit_current().emit_eof(),
        // Anything else
        _ => k.error(Error::MissingWhitespaceBeforeDoctypeName).reconsume(State::BeforeDoctypeName),
    }
}

/// §13.2.5.54, "Before DOCTYPE name state".
pub open spec fn before_doctype_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).create_doctype().set_doctype_name(
            0xFFFD,
        ).switch(State::DoctypeName),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::MissingDoctypeName).create_doctype().force_quirks().switch(
            State::Data,
        ).emit_current(),
        // EOF
        None => k.error(Error::EofInDoctype).create_doctype().force_quirks().emit_current().emit_eof(),
        // ASCII upper alpha, and anything else
        Some(c) => k.create_doctype().set_doctype_name(lowercase(c)).switch(State::DoctypeName),
    }
}

/// §13.2.5.55, "DOCTYPE name state".
pub open spec fn doctype_name(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k.switch(State::AfterDoctypeName),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_doctype_name(0xFFFD),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // ASCII upper alpha, and anything else
        Some(c) => k.append_doctype_name(lowercase(c)),
    }
}

/// §13.2.5.56, "After DOCTYPE name state".
///
/// `x` is the input: the state looks at "the six characters starting from the current input character",
/// which is one place before `k`'s. One of the six is consumed already.
pub open spec fn after_doctype_name(k: Tokenizer, c: Option<u32>, x: Seq<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        _ => if six_match(x, k.pos - 1, str("public")) {
            k.skip(5).switch(State::AfterDoctypePublicKeyword)
        } else if six_match(x, k.pos - 1, str("system")) {
            k.skip(5).switch(State::AfterDoctypeSystemKeyword)
        } else {
            k.error(Error::InvalidCharacterSequenceAfterDoctypeName).force_quirks().reconsume(
                State::BogusDoctype,
            )
        },
    }
}

/// The six characters of `x` starting from `i` are an ASCII case-insensitive match for `word`, which is
/// in lower case.
pub open spec fn six_match(x: Seq<u32>, i: int, word: Seq<u32>) -> bool {
    0 <= i && i + 6 <= x.len() && matches_ignoring_case(x.subrange(i, i + 6), word)
}

/// §13.2.5.57, "After DOCTYPE public keyword state".
pub open spec fn after_doctype_public_keyword(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k.switch(State::BeforeDoctypePublicIdentifier),
        // U+0022 QUOTATION MARK (")
        Some(0x22) => k.error(Error::MissingWhitespaceAfterDoctypePublicKeyword).empty_public().switch(
            State::DoctypePublicIdentifierDoubleQuoted,
        ),
        // U+0027 APOSTROPHE (')
        Some(0x27) => k.error(Error::MissingWhitespaceAfterDoctypePublicKeyword).empty_public().switch(
            State::DoctypePublicIdentifierSingleQuoted,
        ),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::MissingDoctypePublicIdentifier).force_quirks().switch(
            State::Data,
        ).emit_current(),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        _ => k.error(Error::MissingQuoteBeforeDoctypePublicIdentifier).force_quirks().reconsume(
            State::BogusDoctype,
        ),
    }
}

/// §13.2.5.58, "Before DOCTYPE public identifier state".
pub open spec fn before_doctype_public_identifier(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // U+0022 QUOTATION MARK (")
        Some(0x22) => k.empty_public().switch(
            State::DoctypePublicIdentifierDoubleQuoted,
        ),
        // U+0027 APOSTROPHE (')
        Some(0x27) => k.empty_public().switch(
            State::DoctypePublicIdentifierSingleQuoted,
        ),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::MissingDoctypePublicIdentifier).force_quirks().switch(
            State::Data,
        ).emit_current(),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        _ => k.error(Error::MissingQuoteBeforeDoctypePublicIdentifier).force_quirks().reconsume(
            State::BogusDoctype,
        ),
    }
}

/// §13.2.5.59, "DOCTYPE public identifier (double-quoted) state".
pub open spec fn doctype_public_identifier_double_quoted(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    doctype_public_identifier(k, c, 0x22)
}

/// §13.2.5.60, "DOCTYPE public identifier (single-quoted) state".
pub open spec fn doctype_public_identifier_single_quoted(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    doctype_public_identifier(k, c, 0x27)
}

/// What the two DOCTYPE public identifier states have in common: `quote` ends the identifier.
pub open spec fn doctype_public_identifier(k: Tokenizer, c: Option<u32>, quote: u32) -> Tokenizer {
    match c {
        // U+0022 QUOTATION MARK ("), or U+0027 APOSTROPHE (')
        Some(c) if c == quote => k.switch(State::AfterDoctypePublicIdentifier),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_public(0xFFFD),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::AbruptDoctypePublicIdentifier).force_quirks().switch(
            State::Data,
        ).emit_current(),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        Some(c) => k.append_public(c),
    }
}

/// §13.2.5.61, "After DOCTYPE public identifier state".
pub open spec fn after_doctype_public_identifier(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k.switch(
            State::BetweenDoctypePublicAndSystemIdentifiers,
        ),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // U+0022 QUOTATION MARK (")
        Some(0x22) => k.error(
            Error::MissingWhitespaceBetweenDoctypePublicAndSystemIdentifiers,
        ).empty_system().switch(State::DoctypeSystemIdentifierDoubleQuoted),
        // U+0027 APOSTROPHE (')
        Some(0x27) => k.error(
            Error::MissingWhitespaceBetweenDoctypePublicAndSystemIdentifiers,
        ).empty_system().switch(State::DoctypeSystemIdentifierSingleQuoted),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        _ => k.error(Error::MissingQuoteBeforeDoctypeSystemIdentifier).force_quirks().reconsume(
            State::BogusDoctype,
        ),
    }
}

/// §13.2.5.62, "Between DOCTYPE public and system identifiers state".
pub open spec fn between_doctype_public_and_system_identifiers(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // U+0022 QUOTATION MARK (")
        Some(0x22) => k.empty_system().switch(State::DoctypeSystemIdentifierDoubleQuoted),
        // U+0027 APOSTROPHE (')
        Some(0x27) => k.empty_system().switch(State::DoctypeSystemIdentifierSingleQuoted),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        _ => k.error(Error::MissingQuoteBeforeDoctypeSystemIdentifier).force_quirks().reconsume(
            State::BogusDoctype,
        ),
    }
}

/// §13.2.5.63, "After DOCTYPE system keyword state".
pub open spec fn after_doctype_system_keyword(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k.switch(State::BeforeDoctypeSystemIdentifier),
        // U+0022 QUOTATION MARK (")
        Some(0x22) => k.error(Error::MissingWhitespaceAfterDoctypeSystemKeyword).empty_system().switch(
            State::DoctypeSystemIdentifierDoubleQuoted,
        ),
        // U+0027 APOSTROPHE (')
        Some(0x27) => k.error(Error::MissingWhitespaceAfterDoctypeSystemKeyword).empty_system().switch(
            State::DoctypeSystemIdentifierSingleQuoted,
        ),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::MissingDoctypeSystemIdentifier).force_quirks().switch(
            State::Data,
        ).emit_current(),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        _ => k.error(Error::MissingQuoteBeforeDoctypeSystemIdentifier).force_quirks().reconsume(
            State::BogusDoctype,
        ),
    }
}

/// §13.2.5.64, "Before DOCTYPE system identifier state".
pub open spec fn before_doctype_system_identifier(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // U+0022 QUOTATION MARK (")
        Some(0x22) => k.empty_system().switch(
            State::DoctypeSystemIdentifierDoubleQuoted,
        ),
        // U+0027 APOSTROPHE (')
        Some(0x27) => k.empty_system().switch(
            State::DoctypeSystemIdentifierSingleQuoted,
        ),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::MissingDoctypeSystemIdentifier).force_quirks().switch(
            State::Data,
        ).emit_current(),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        _ => k.error(Error::MissingQuoteBeforeDoctypeSystemIdentifier).force_quirks().reconsume(
            State::BogusDoctype,
        ),
    }
}

/// §13.2.5.65, "DOCTYPE system identifier (double-quoted) state".
pub open spec fn doctype_system_identifier_double_quoted(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    doctype_system_identifier(k, c, 0x22)
}

/// §13.2.5.66, "DOCTYPE system identifier (single-quoted) state".
pub open spec fn doctype_system_identifier_single_quoted(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    doctype_system_identifier(k, c, 0x27)
}

/// What the two DOCTYPE system identifier states have in common: `quote` ends the identifier.
pub open spec fn doctype_system_identifier(k: Tokenizer, c: Option<u32>, quote: u32) -> Tokenizer {
    match c {
        // U+0022 QUOTATION MARK ("), or U+0027 APOSTROPHE (')
        Some(c) if c == quote => k.switch(State::AfterDoctypeSystemIdentifier),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter).append_system(0xFFFD),
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.error(Error::AbruptDoctypeSystemIdentifier).force_quirks().switch(
            State::Data,
        ).emit_current(),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        Some(c) => k.append_system(c),
    }
}

/// §13.2.5.67, "After DOCTYPE system identifier state".
///
/// "Anything else" does not turn the force-quirks flag on.
pub open spec fn after_doctype_system_identifier(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if space(c) => k,
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // EOF
        None => k.error(Error::EofInDoctype).force_quirks().emit_current().emit_eof(),
        // Anything else
        _ => k.error(Error::UnexpectedCharacterAfterDoctypeSystemIdentifier).reconsume(
            State::BogusDoctype,
        ),
    }
}

/// §13.2.5.68, "Bogus DOCTYPE state".
pub open spec fn bogus_doctype(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => k.switch(State::Data).emit_current(),
        // U+0000 NULL
        Some(0) => k.error(Error::UnexpectedNullCharacter),
        // EOF
        None => k.emit_current().emit_eof(),
        // Anything else
        Some(_) => k,
    }
}

} // verus!
