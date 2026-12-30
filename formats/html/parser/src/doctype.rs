//! DOCTYPEs: `pruvo_html_spec::doctype`.
//!
//! Each function is the spec's of the same name, phrase by phrase, on a [`Tok`]. `k` has consumed the next
//! input character, `c`.

use crate::chars::*;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::doctype as spec;
use pruvo_html_spec::errors::Error;
use pruvo_html_spec::tokenizer::State;
use vstd::prelude::*;

verus! {

/// §13.2.5.53, "DOCTYPE state".
pub fn doctype(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is Doctype,
    ensures
        stepped(*old(k), *final(k), spec::doctype(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
            k.switch(State::BeforeDoctypeName);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.reconsume(State::BeforeDoctypeName);
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.create_doctype();
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::MissingWhitespaceBeforeDoctypeName);
            k.reconsume(State::BeforeDoctypeName);
        },
    }
}

/// §13.2.5.54, "Before DOCTYPE name state".
pub fn before_doctype_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is BeforeDoctypeName,
    ensures
        stepped(*old(k), *final(k), spec::before_doctype_name(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.create_doctype();
            k.set_doctype_name(0xFFFD);
            k.switch(State::DoctypeName);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::MissingDoctypeName);
            k.create_doctype();
            k.force_quirks();
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.create_doctype();
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // ASCII upper alpha, and anything else
        Some(c) => {
            k.create_doctype();
            k.set_doctype_name(to_lowercase(c));
            k.switch(State::DoctypeName);
        },
    }
}

/// §13.2.5.55, "DOCTYPE name state".
pub fn doctype_name(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is DoctypeName,
    ensures
        stepped(*old(k), *final(k), spec::doctype_name(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
            k.switch(State::AfterDoctypeName);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_doctype_name(0xFFFD);
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // ASCII upper alpha, and anything else
        Some(c) => {
            k.append_doctype_name(to_lowercase(c));
        },
    }
}

/// §13.2.5.56, "After DOCTYPE name state". It looks at six characters of the input `x`, of which one is
/// consumed already.
pub fn after_doctype_name(k: &mut Tok, c: Option<u32>, x: &[u32])
    requires
        old(k).ready(),
        1 <= old(k).pos,
        c is Some ==> old(k).pos <= x@.len() <= usize::MAX / 2,
        old(k).state is AfterDoctypeName,
    ensures
        stepped(*old(k), *final(k), spec::after_doctype_name(old(k).v(), c, x@)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {},
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            proof {
                reveal_strlit("public");
                assert(str("public") =~= seq![0x70u32, 0x75u32, 0x62u32, 0x6Cu32, 0x69u32, 0x63u32]);
            }
            proof {
                reveal_strlit("system");
                assert(str("system") =~= seq![0x73u32, 0x79u32, 0x73u32, 0x74u32, 0x65u32, 0x6Du32]);
            }
            if k.sees_ignoring_case(x, k.pos - 1, &[0x70, 0x75, 0x62, 0x6C, 0x69, 0x63]) {
                k.skip(5);
                k.switch(State::AfterDoctypePublicKeyword);
            } else if k.sees_ignoring_case(x, k.pos - 1, &[0x73, 0x79, 0x73, 0x74, 0x65, 0x6D]) {
                k.skip(5);
                k.switch(State::AfterDoctypeSystemKeyword);
            } else {
                k.error(Error::InvalidCharacterSequenceAfterDoctypeName);
                k.force_quirks();
                k.reconsume(State::BogusDoctype);
            }
        },
    }
}

/// §13.2.5.57, "After DOCTYPE public keyword state".
pub fn after_doctype_public_keyword(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AfterDoctypePublicKeyword,
    ensures
        stepped(*old(k), *final(k), spec::after_doctype_public_keyword(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
            k.switch(State::BeforeDoctypePublicIdentifier);
        },
        // U+0022 QUOTATION MARK (")
        Some(0x22) => {
            k.error(Error::MissingWhitespaceAfterDoctypePublicKeyword);
            k.empty_public();
            k.switch(State::DoctypePublicIdentifierDoubleQuoted);
        },
        // U+0027 APOSTROPHE (')
        Some(0x27) => {
            k.error(Error::MissingWhitespaceAfterDoctypePublicKeyword);
            k.empty_public();
            k.switch(State::DoctypePublicIdentifierSingleQuoted);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::MissingDoctypePublicIdentifier);
            k.force_quirks();
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::MissingQuoteBeforeDoctypePublicIdentifier);
            k.force_quirks();
            k.reconsume(State::BogusDoctype);
        },
    }
}

/// §13.2.5.58, "Before DOCTYPE public identifier state".
pub fn before_doctype_public_identifier(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is BeforeDoctypePublicIdentifier,
    ensures
        stepped(*old(k), *final(k), spec::before_doctype_public_identifier(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
        },
        // U+0022 QUOTATION MARK (")
        Some(0x22) => {
            k.empty_public();
            k.switch(State::DoctypePublicIdentifierDoubleQuoted);
        },
        // U+0027 APOSTROPHE (')
        Some(0x27) => {
            k.empty_public();
            k.switch(State::DoctypePublicIdentifierSingleQuoted);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::MissingDoctypePublicIdentifier);
            k.force_quirks();
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::MissingQuoteBeforeDoctypePublicIdentifier);
            k.force_quirks();
            k.reconsume(State::BogusDoctype);
        },
    }
}

/// §13.2.5.59, "DOCTYPE public identifier (double-quoted) state".
pub fn doctype_public_identifier_double_quoted(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is DoctypePublicIdentifierDoubleQuoted,
    ensures
        stepped(*old(k), *final(k), spec::doctype_public_identifier_double_quoted(old(k).v(), c)),
{
    doctype_public_identifier(k, c, 0x22)
}

/// §13.2.5.60, "DOCTYPE public identifier (single-quoted) state".
pub fn doctype_public_identifier_single_quoted(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is DoctypePublicIdentifierSingleQuoted,
    ensures
        stepped(*old(k), *final(k), spec::doctype_public_identifier_single_quoted(old(k).v(), c)),
{
    doctype_public_identifier(k, c, 0x27)
}

/// What the two DOCTYPE public identifier states have in common: `quote` ends the identifier.
pub fn doctype_public_identifier(k: &mut Tok, c: Option<u32>, quote: u32)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is DoctypePublicIdentifierDoubleQuoted || old(k).state is DoctypePublicIdentifierSingleQuoted,
    ensures
        stepped(*old(k), *final(k), spec::doctype_public_identifier(old(k).v(), c, quote)),
{
    match c {
        // U+0022 QUOTATION MARK ("), or U+0027 APOSTROPHE (')
        Some(c) if c == quote => {
            k.switch(State::AfterDoctypePublicIdentifier);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_public(0xFFFD);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::AbruptDoctypePublicIdentifier);
            k.force_quirks();
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.append_public(c);
        },
    }
}

/// §13.2.5.61, "After DOCTYPE public identifier state".
pub fn after_doctype_public_identifier(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AfterDoctypePublicIdentifier,
    ensures
        stepped(*old(k), *final(k), spec::after_doctype_public_identifier(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
            k.switch(State::BetweenDoctypePublicAndSystemIdentifiers);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // U+0022 QUOTATION MARK (")
        Some(0x22) => {
            k.error(Error::MissingWhitespaceBetweenDoctypePublicAndSystemIdentifiers);
            k.empty_system();
            k.switch(State::DoctypeSystemIdentifierDoubleQuoted);
        },
        // U+0027 APOSTROPHE (')
        Some(0x27) => {
            k.error(Error::MissingWhitespaceBetweenDoctypePublicAndSystemIdentifiers);
            k.empty_system();
            k.switch(State::DoctypeSystemIdentifierSingleQuoted);
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::MissingQuoteBeforeDoctypeSystemIdentifier);
            k.force_quirks();
            k.reconsume(State::BogusDoctype);
        },
    }
}

/// §13.2.5.62, "Between DOCTYPE public and system identifiers state".
pub fn between_doctype_public_and_system_identifiers(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is BetweenDoctypePublicAndSystemIdentifiers,
    ensures
        stepped(*old(k), *final(k), spec::between_doctype_public_and_system_identifiers(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // U+0022 QUOTATION MARK (")
        Some(0x22) => {
            k.empty_system();
            k.switch(State::DoctypeSystemIdentifierDoubleQuoted);
        },
        // U+0027 APOSTROPHE (')
        Some(0x27) => {
            k.empty_system();
            k.switch(State::DoctypeSystemIdentifierSingleQuoted);
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::MissingQuoteBeforeDoctypeSystemIdentifier);
            k.force_quirks();
            k.reconsume(State::BogusDoctype);
        },
    }
}

/// §13.2.5.63, "After DOCTYPE system keyword state".
pub fn after_doctype_system_keyword(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AfterDoctypeSystemKeyword,
    ensures
        stepped(*old(k), *final(k), spec::after_doctype_system_keyword(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
            k.switch(State::BeforeDoctypeSystemIdentifier);
        },
        // U+0022 QUOTATION MARK (")
        Some(0x22) => {
            k.error(Error::MissingWhitespaceAfterDoctypeSystemKeyword);
            k.empty_system();
            k.switch(State::DoctypeSystemIdentifierDoubleQuoted);
        },
        // U+0027 APOSTROPHE (')
        Some(0x27) => {
            k.error(Error::MissingWhitespaceAfterDoctypeSystemKeyword);
            k.empty_system();
            k.switch(State::DoctypeSystemIdentifierSingleQuoted);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::MissingDoctypeSystemIdentifier);
            k.force_quirks();
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::MissingQuoteBeforeDoctypeSystemIdentifier);
            k.force_quirks();
            k.reconsume(State::BogusDoctype);
        },
    }
}

/// §13.2.5.64, "Before DOCTYPE system identifier state".
pub fn before_doctype_system_identifier(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is BeforeDoctypeSystemIdentifier,
    ensures
        stepped(*old(k), *final(k), spec::before_doctype_system_identifier(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
        },
        // U+0022 QUOTATION MARK (")
        Some(0x22) => {
            k.empty_system();
            k.switch(State::DoctypeSystemIdentifierDoubleQuoted);
        },
        // U+0027 APOSTROPHE (')
        Some(0x27) => {
            k.empty_system();
            k.switch(State::DoctypeSystemIdentifierSingleQuoted);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::MissingDoctypeSystemIdentifier);
            k.force_quirks();
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::MissingQuoteBeforeDoctypeSystemIdentifier);
            k.force_quirks();
            k.reconsume(State::BogusDoctype);
        },
    }
}

/// §13.2.5.65, "DOCTYPE system identifier (double-quoted) state".
pub fn doctype_system_identifier_double_quoted(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is DoctypeSystemIdentifierDoubleQuoted,
    ensures
        stepped(*old(k), *final(k), spec::doctype_system_identifier_double_quoted(old(k).v(), c)),
{
    doctype_system_identifier(k, c, 0x22)
}

/// §13.2.5.66, "DOCTYPE system identifier (single-quoted) state".
pub fn doctype_system_identifier_single_quoted(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is DoctypeSystemIdentifierSingleQuoted,
    ensures
        stepped(*old(k), *final(k), spec::doctype_system_identifier_single_quoted(old(k).v(), c)),
{
    doctype_system_identifier(k, c, 0x27)
}

/// What the two DOCTYPE system identifier states have in common: `quote` ends the identifier.
pub fn doctype_system_identifier(k: &mut Tok, c: Option<u32>, quote: u32)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is DoctypeSystemIdentifierDoubleQuoted || old(k).state is DoctypeSystemIdentifierSingleQuoted,
    ensures
        stepped(*old(k), *final(k), spec::doctype_system_identifier(old(k).v(), c, quote)),
{
    match c {
        // U+0022 QUOTATION MARK ("), or U+0027 APOSTROPHE (')
        Some(c) if c == quote => {
            k.switch(State::AfterDoctypeSystemIdentifier);
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
            k.append_system(0xFFFD);
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.error(Error::AbruptDoctypeSystemIdentifier);
            k.force_quirks();
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        Some(c) => {
            k.append_system(c);
        },
    }
}

/// §13.2.5.67, "After DOCTYPE system identifier state".
///
/// "Anything else" does not turn the force-quirks flag on.
pub fn after_doctype_system_identifier(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AfterDoctypeSystemIdentifier,
    ensures
        stepped(*old(k), *final(k), spec::after_doctype_system_identifier(old(k).v(), c)),
{
    match c {
        // U+0009 CHARACTER TABULATION (tab), U+000A LINE FEED (LF), U+000C FORM FEED (FF), U+0020 SPACE
        Some(c) if is_space(c) => {
        },
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // EOF
        None => {
            k.error(Error::EofInDoctype);
            k.force_quirks();
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        _ => {
            k.error(Error::UnexpectedCharacterAfterDoctypeSystemIdentifier);
            k.reconsume(State::BogusDoctype);
        },
    }
}

/// §13.2.5.68, "Bogus DOCTYPE state".
pub fn bogus_doctype(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is BogusDoctype,
    ensures
        stepped(*old(k), *final(k), spec::bogus_doctype(old(k).v(), c)),
{
    match c {
        // U+003E GREATER-THAN SIGN (>)
        Some(0x3E) => {
            k.switch(State::Data);
            k.emit_current();
        },
        // U+0000 NULL
        Some(0) => {
            k.error(Error::UnexpectedNullCharacter);
        },
        // EOF
        None => {
            k.emit_current();
            k.emit_eof();
        },
        // Anything else
        Some(_) => {
        },
    }
}

} // verus!
