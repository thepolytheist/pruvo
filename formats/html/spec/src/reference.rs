//! Character references (§13.2.5.77 to §13.2.5.84).
//!
//! In every state that consumes a character first, `k` is the tokenizer once it has consumed the next input character, and `c` is that
//! character: "the current input character". Each case is headed by the characters it is for.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::entities::{longest, name, rows, stands_for};
#[cfg(verus_only)]
use crate::errors::Error;
#[cfg(verus_only)]
use crate::tokenizer::*;
use vstd::prelude::*;

verus! {

/// The return state, as a state to go to.
pub open spec fn reconsume_in_return_state(k: Tokenizer) -> Tokenizer {
    k.reconsume(k.return_state)
}

/// §13.2.5.77, "Character reference state".
///
/// The temporary buffer is set before the character is consumed, which comes to the same.
pub open spec fn character_reference(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    let k = k.set_buffer(seq![0x26u32]);
    match c {
        // ASCII alphanumeric
        Some(c) if alphanumeric(c) => k.reconsume(State::NamedCharacterReference),
        // U+0023 NUMBER SIGN (#)
        Some(0x23) => k.append_buffer(0x23).switch(State::NumericCharacterReference),
        // Anything else
        _ => reconsume_in_return_state(k.flush()),
    }
}

/// §13.2.5.78, "Named character reference state".
///
/// `t` has consumed nothing yet: the state consumes the longest name there is in the input `x`.
pub open spec fn named_character_reference(t: Tokenizer, x: Seq<u32>) -> Tokenizer {
    match longest(x, t.pos, rows()) {
        // If there is a match
        Some(row) => {
            let n = name(row);
            let k = t.skip(n.len() as int).set_buffer(t.temporary_buffer + n);
            let semicolon = n.len() > 0 && n.last() == 0x3B;
            let goes_on = match k.next(x) {
                Some(c) => c == 0x3D || alphanumeric(c),
                None => false,
            };
            if k.in_attribute() && !semicolon && goes_on {
                k.flush().switch(k.return_state)
            } else {
                k.error_if(!semicolon, Error::MissingSemicolonAfterCharacterReference).set_buffer(
                    stands_for(row),
                ).flush().switch(k.return_state)
            }
        },
        // Otherwise. No character is consumed.
        None => t.flush().switch(State::AmbiguousAmpersand),
    }
}

/// §13.2.5.79, "Ambiguous ampersand state".
pub open spec fn ambiguous_ampersand(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // ASCII alphanumeric
        Some(c) if alphanumeric(c) => if k.in_attribute() {
            k.append_attribute_value(seq![c])
        } else {
            k.emit_char(c)
        },
        // U+003B SEMICOLON (;)
        Some(0x3B) => reconsume_in_return_state(k.error(Error::UnknownNamedCharacterReference)),
        // Anything else
        _ => reconsume_in_return_state(k),
    }
}

/// §13.2.5.80, "Numeric character reference state".
pub open spec fn numeric_character_reference(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    let k = k.set_code(0);
    match c {
        // U+0078 LATIN SMALL LETTER X, U+0058 LATIN CAPITAL LETTER X
        Some(c) if c == 0x78 || c == 0x58 => k.append_buffer(c).switch(
            State::HexadecimalCharacterReferenceStart,
        ),
        // ASCII digit
        Some(c) if digit(c) => k.reconsume(State::DecimalCharacterReference),
        // Anything else
        _ => reconsume_in_return_state(
            k.error(Error::AbsenceOfDigitsInNumericCharacterReference).flush(),
        ),
    }
}

/// §13.2.5.81, "Hexadecimal character reference start state".
pub open spec fn hexadecimal_character_reference_start(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // ASCII hex digit
        Some(c) if digit(c) || upper_hex(c) || lower_hex(c) => k.reconsume(
            State::HexadecimalCharacterReference,
        ),
        // Anything else
        _ => reconsume_in_return_state(
            k.error(Error::AbsenceOfDigitsInNumericCharacterReference).flush(),
        ),
    }
}

/// "Multiply the character reference code by" `base`, and add `value`.
pub open spec fn add_digit(k: Tokenizer, base: nat, value: int) -> Tokenizer {
    k.set_code((k.character_reference_code * base + value) as nat)
}

/// §13.2.5.82, "Hexadecimal character reference state".
pub open spec fn hexadecimal_character_reference(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // ASCII digit
        Some(c) if digit(c) => add_digit(k, 16, c - 0x30),
        // ASCII upper hex digit
        Some(c) if upper_hex(c) => add_digit(k, 16, c - 0x37),
        // ASCII lower hex digit
        Some(c) if lower_hex(c) => add_digit(k, 16, c - 0x57),
        // U+003B SEMICOLON (;)
        Some(0x3B) => k.switch(State::NumericCharacterReferenceEnd),
        // Anything else
        _ => k.error(Error::MissingSemicolonAfterCharacterReference).reconsume(
            State::NumericCharacterReferenceEnd,
        ),
    }
}

/// §13.2.5.83, "Decimal character reference state".
pub open spec fn decimal_character_reference(k: Tokenizer, c: Option<u32>) -> Tokenizer {
    match c {
        // ASCII digit
        Some(c) if digit(c) => add_digit(k, 10, c - 0x30),
        // U+003B SEMICOLON (;)
        Some(0x3B) => k.switch(State::NumericCharacterReferenceEnd),
        // Anything else
        _ => k.error(Error::MissingSemicolonAfterCharacterReference).reconsume(
            State::NumericCharacterReferenceEnd,
        ),
    }
}

/// §13.2.5.84, "Numeric character reference end state".
///
/// `t` consumes nothing in this state.
pub open spec fn numeric_character_reference_end(t: Tokenizer) -> Tokenizer {
    let n = t.character_reference_code as int;
    let (k, code) = if n == 0 {
        (t.error(Error::NullCharacterReference), 0xFFFDu32)
    } else if n > 0x10FFFF {
        (t.error(Error::CharacterReferenceOutsideUnicodeRange), 0xFFFDu32)
    } else if surrogate(n) {
        (t.error(Error::SurrogateCharacterReference), 0xFFFDu32)
    } else if noncharacter(n) {
        (t.error(Error::NoncharacterCharacterReference), n as u32)
    } else if n == 0xD || (control(n) && !whitespace(n)) {
        (t.error(Error::ControlCharacterReference), replacement(n as u32))
    } else {
        (t, n as u32)
    };
    k.set_code(code as nat).set_buffer(seq![code]).flush().switch(k.return_state)
}

/// The table of the numeric character reference end state: what a control from U+0080 on stands for.
/// The numbers are those of windows-1252. A number that is not in the table stands for itself.
pub open spec fn replacement(n: u32) -> u32 {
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
