//! XML 1.0 (Fifth Edition) §4.1 Character and Entity References.
//!
//! The constraints on entity references depend on the document's entity declarations and
//! belong to the entity layer, `entities.rs`. So far it specifies WFC Entity Declared on the
//! references in the document element; the rest of Entity Declared, and Parsed Entity, No
//! Recursion and In DTD, follow in the steps of decision 0005. WFC Legal Character depends
//! only on the reference itself and is specified here.

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::prolog::digit;
#[cfg(verus_only)]
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;

verus! {

/// `[0-9a-fA-F]`.
pub open spec fn hex_digit() -> spec_fn(u32) -> bool {
    |c: u32| (0x30 <= c && c <= 0x39) || (0x61 <= c && c <= 0x66) || (0x41 <= c && c <= 0x46)
}

/// Production [66] `CharRef`, XML 1.0 (Fifth Edition) §4.1.
///
/// `CharRef ::= '&#' [0-9]+ ';' | '&#x' [0-9a-fA-F]+ ';'`
pub open spec fn p_char_ref() -> Lang {
    alt(
        cat(lit(str("&#")), cat(plus(class(digit())), lit(str(";")))),
        cat(lit(str("&#x")), cat(plus(class(hex_digit())), lit(str(";")))),
    )
}

/// Production [68] `EntityRef`, XML 1.0 (Fifth Edition) §4.1.
///
/// `EntityRef ::= '&' Name ';'`
pub open spec fn p_entity_ref() -> Lang {
    cat(lit(str("&")), cat(p_name_grammar(), lit(str(";"))))
}

/// Production [67] `Reference`, XML 1.0 (Fifth Edition) §4.1.
///
/// `Reference ::= EntityRef | CharRef`
pub open spec fn p_reference() -> Lang {
    alt(p_entity_ref(), p_char_ref())
}

/// Production [69] `PEReference`, XML 1.0 (Fifth Edition) §4.1.
///
/// `PEReference ::= '%' Name ';'`
pub open spec fn p_pe_reference() -> Lang {
    cat(lit(str("%")), cat(p_name_grammar(), lit(str(";"))))
}

// --- The value of a character reference ---------------------------------------------------

/// The value of a decimal digit `0`-`9`.
pub open spec fn decimal_digit_value(c: u32) -> int {
    c - 0x30
}

/// The value of a hexadecimal digit `0`-`9`, `a`-`f`, `A`-`F`.
pub open spec fn hex_digit_value(c: u32) -> int {
    if c <= 0x39 {
        c - 0x30
    } else if c <= 0x46 {
        c - 0x41 + 10
    } else {
        c - 0x61 + 10
    }
}

/// The number written by a sequence of decimal digits, most significant first.
pub open spec fn decimal_value(ds: Seq<u32>) -> int
    decreases ds.len(),
{
    if ds.len() == 0 {
        0
    } else {
        decimal_value(ds.drop_last()) * 10 + decimal_digit_value(ds.last())
    }
}

/// The number written by a sequence of hexadecimal digits, most significant first.
pub open spec fn hex_value(ds: Seq<u32>) -> int
    decreases ds.len(),
{
    if ds.len() == 0 {
        0
    } else {
        hex_value(ds.drop_last()) * 16 + hex_digit_value(ds.last())
    }
}

/// The code point a character reference `s` (a string matching [66]) refers to, per §4.1:
/// "If the character reference begins with `&#x`, the digits and letters up to the
/// terminating `;` provide a hexadecimal representation [...]. If it begins just with `&#`,
/// the digits up to the terminating `;` provide a decimal representation."
pub open spec fn char_ref_value(s: Seq<u32>) -> int {
    if s.len() >= 3 && s[2] == 0x78 {
        hex_value(s.subrange(3, s.len() - 1))
    } else {
        decimal_value(s.subrange(2, s.len() - 1))
    }
}

/// Well-formedness constraint: Legal Character, XML 1.0 (Fifth Edition) §4.1.
///
/// "Characters referred to using character references MUST match the production for Char."
pub open spec fn wfc_legal_character(s: Seq<u32>) -> bool {
    let v = char_ref_value(s);
    0 <= v <= 0x10FFFF && p_char(v as u32)
}

/// The spec's verdict on a character reference: grammar first, then the constraint.
pub open spec fn spec_char_ref_result(s: Seq<u32>) -> WfResult {
    if !p_char_ref()(s) {
        WfResult::NotWellFormed(Rule::P66CharRef)
    } else if !wfc_legal_character(s) {
        WfResult::NotWellFormed(Rule::WfcLegalCharacter)
    } else {
        WfResult::WellFormed
    }
}

} // verus!
