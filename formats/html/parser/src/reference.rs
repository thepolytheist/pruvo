//! Character references: `pruvo_html_spec::reference`.
//!
//! Each function is the spec's of the same name, phrase by phrase, on a [`Tok`]. `k` has consumed the next
//! input character, `c`.

use crate::chars::*;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use pruvo_html_spec::errors::Error;
#[cfg(verus_only)]
use pruvo_html_spec::reference as spec;
use pruvo_html_spec::tokenizer::State;
#[cfg(verus_only)]
use pruvo_html_spec::tokenizer::Tokenizer;
use vstd::prelude::*;

verus! {

/// §13.2.5.77, "Character reference state".
pub fn character_reference(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is CharacterReference,
    ensures
        stepped(*old(k), *final(k), spec::character_reference(old(k).v(), c)),
{
    k.set_buffer(0x26);
    match c {
        // ASCII alphanumeric
        Some(c) if is_alphanumeric(c) => {
            k.reconsume(State::NamedCharacterReference);
        },
        // U+0023 NUMBER SIGN (#)
        Some(0x23) => {
            k.append_buffer(0x23);
            k.switch(State::NumericCharacterReference);
        },
        // Anything else
        _ => {
            k.flush();
            k.reconsume_in_return_state();
        },
    }
}

/// §13.2.5.78, "Named character reference state". Nothing is consumed yet.
pub fn named_character_reference(k: &mut Tok, x: &[u32])
    requires
        old(k).ready(),
        old(k).pos <= x@.len() <= usize::MAX / 2,
        old(k).state is NamedCharacterReference,
    ensures
        stepped(*old(k), *final(k), spec::named_character_reference(old(k).v(), x@)),
{
    match k.find_name(x) {
        // If there is a match
        Some(row) => {
            let semicolon = k.take_name(row);
            let goes_on = match k.next(x) {
                Some(c) => c == 0x3D || is_alphanumeric(c),
                None => false,
            };
            if !(k.in_attribute() && !semicolon && goes_on) {
                if !semicolon {
                    k.error(Error::MissingSemicolonAfterCharacterReference);
                }
                k.set_buffer_to_meaning(row);
            }
            k.flush();
            k.switch(k.return_state);
        },
        // Otherwise
        None => {
            k.flush();
            k.switch(State::AmbiguousAmpersand);
        },
    }
}

/// §13.2.5.79, "Ambiguous ampersand state".
pub fn ambiguous_ampersand(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is AmbiguousAmpersand,
    ensures
        stepped(*old(k), *final(k), spec::ambiguous_ampersand(old(k).v(), c)),
{
    match c {
        // ASCII alphanumeric
        Some(c) if is_alphanumeric(c) => {
            if k.in_attribute() {
                k.append_value(c);
            } else {
                k.emit_char(c);
            }
        },
        // U+003B SEMICOLON (;)
        Some(0x3B) => {
            k.error(Error::UnknownNamedCharacterReference);
            k.reconsume_in_return_state();
        },
        // Anything else
        _ => {
            k.reconsume_in_return_state();
        },
    }
}

/// §13.2.5.80, "Numeric character reference state".
pub fn numeric_character_reference(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is NumericCharacterReference,
    ensures
        stepped(*old(k), *final(k), spec::numeric_character_reference(old(k).v(), c)),
{
    k.set_code(0);
    match c {
        // U+0078 LATIN SMALL LETTER X, U+0058 LATIN CAPITAL LETTER X
        Some(c) if c == 0x78 || c == 0x58 => {
            k.append_buffer(c);
            k.switch(State::HexadecimalCharacterReferenceStart);
        },
        // ASCII digit
        Some(c) if is_digit(c) => {
            k.reconsume(State::DecimalCharacterReference);
        },
        // Anything else
        _ => {
            k.error(Error::AbsenceOfDigitsInNumericCharacterReference);
            k.flush();
            k.reconsume_in_return_state();
        },
    }
}

/// §13.2.5.81, "Hexadecimal character reference start state".
pub fn hexadecimal_character_reference_start(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is HexadecimalCharacterReferenceStart,
    ensures
        stepped(*old(k), *final(k), spec::hexadecimal_character_reference_start(old(k).v(), c)),
{
    match c {
        // ASCII hex digit
        Some(c) if is_digit(c) || is_upper_hex(c) || is_lower_hex(c) => {
            k.reconsume(State::HexadecimalCharacterReference);
        },
        // Anything else
        _ => {
            k.error(Error::AbsenceOfDigitsInNumericCharacterReference);
            k.flush();
            k.reconsume_in_return_state();
        },
    }
}

/// §13.2.5.82, "Hexadecimal character reference state".
pub fn hexadecimal_character_reference(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is HexadecimalCharacterReference,
    ensures
        stepped(*old(k), *final(k), spec::hexadecimal_character_reference(old(k).v(), c)),
{
    match c {
        // ASCII digit
        Some(c) if is_digit(c) => {
            k.add_digit(16, c - 0x30);
        },
        // ASCII upper hex digit
        Some(c) if is_upper_hex(c) => {
            k.add_digit(16, c - 0x37);
        },
        // ASCII lower hex digit
        Some(c) if is_lower_hex(c) => {
            k.add_digit(16, c - 0x57);
        },
        // U+003B SEMICOLON (;)
        Some(0x3B) => {
            k.switch(State::NumericCharacterReferenceEnd);
        },
        // Anything else
        _ => {
            k.error(Error::MissingSemicolonAfterCharacterReference);
            k.reconsume(State::NumericCharacterReferenceEnd);
        },
    }
}

/// §13.2.5.83, "Decimal character reference state".
pub fn decimal_character_reference(k: &mut Tok, c: Option<u32>)
    requires
        old(k).ready(),
        old(k).pos >= 1,
        old(k).state is DecimalCharacterReference,
    ensures
        stepped(*old(k), *final(k), spec::decimal_character_reference(old(k).v(), c)),
{
    match c {
        // ASCII digit
        Some(c) if is_digit(c) => {
            k.add_digit(10, c - 0x30);
        },
        // U+003B SEMICOLON (;)
        Some(0x3B) => {
            k.switch(State::NumericCharacterReferenceEnd);
        },
        // Anything else
        _ => {
            k.error(Error::MissingSemicolonAfterCharacterReference);
            k.reconsume(State::NumericCharacterReferenceEnd);
        },
    }
}

/// §13.2.5.84, "Numeric character reference end state". It consumes nothing.
pub fn numeric_character_reference_end(k: &mut Tok)
    requires
        old(k).ready(),
        old(k).state is NumericCharacterReferenceEnd,
    ensures
        stepped(*old(k), *final(k), spec::numeric_character_reference_end(old(k).v())),
{
    let n = k.code;
    let code = if n == 0 {
        k.error(Error::NullCharacterReference);
        0xFFFD
    } else if n > 0x10FFFF {
        k.error(Error::CharacterReferenceOutsideUnicodeRange);
        0xFFFD
    } else if is_surrogate(n) {
        k.error(Error::SurrogateCharacterReference);
        0xFFFD
    } else if is_noncharacter(n) {
        k.error(Error::NoncharacterCharacterReference);
        n
    } else if n == 0xD || is_odd_control(n) {
        k.error(Error::ControlCharacterReference);
        replacement(n)
    } else {
        n
    };
    k.set_code(code);
    k.set_buffer(code);
    k.flush();
    k.switch(k.return_state);
}

/// What a control from U+0080 on stands for.
fn replacement(n: u32) -> (r: u32)
    ensures
        r == spec::replacement(n),
{
    match n {
        0x80 => 0x20AC,
        0x82 => 0x201A,
        0x83 => 0x0192,
        0x84 => 0x201E,
        0x85 => 0x2026,
        0x86 => 0x2020,
        0x87 => 0x2021,
        0x88 => 0x02C6,
        0x89 => 0x2030,
        0x8A => 0x0160,
        0x8B => 0x2039,
        0x8C => 0x0152,
        0x8E => 0x017D,
        0x91 => 0x2018,
        0x92 => 0x2019,
        0x93 => 0x201C,
        0x94 => 0x201D,
        0x95 => 0x2022,
        0x96 => 0x2013,
        0x97 => 0x2014,
        0x98 => 0x02DC,
        0x99 => 0x2122,
        0x9A => 0x0161,
        0x9B => 0x203A,
        0x9C => 0x0153,
        0x9E => 0x017E,
        0x9F => 0x0178,
        _ => n,
    }
}

} // verus!
