//! XML 1.0 (Fifth Edition) §2.3 Common Syntactic Constructs (except names, in
//! [`crate::names`]), written with the grammar combinators in [`crate::grammar`].

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::{name_char, x20};
#[cfg(verus_only)]
use crate::references::{p_pe_reference, p_reference};
use vstd::prelude::*;

verus! {

/// `#x20 | #x9 | #xD | #xA`, the alternatives of production [3].
pub open spec fn space() -> spec_fn(u32) -> bool {
    |c: u32| c == 0x20 || c == 0x9 || c == 0xD || c == 0xA
}

/// Production [3] `S`, XML 1.0 (Fifth Edition) §2.3.
///
/// `S ::= (#x20 | #x9 | #xD | #xA)+`
pub open spec fn p_s() -> Lang {
    plus(class(space()))
}

/// Production [7] `Nmtoken`, XML 1.0 (Fifth Edition) §2.3.
///
/// `Nmtoken ::= (NameChar)+`
pub open spec fn p_nmtoken() -> Lang {
    plus(class(name_char()))
}

/// `[^"]`: any `Char` except `"` (§6).
pub open spec fn not_dquote() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x22
}

/// `[^']`: any `Char` except `'` (§6).
pub open spec fn not_squote() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x27
}

/// Production [11] `SystemLiteral`, XML 1.0 (Fifth Edition) §2.3.
///
/// `SystemLiteral ::= ('"' [^"]* '"') | ("'" [^']* "'")`
pub open spec fn p_system_literal() -> Lang {
    alt(
        cat(lit(str("\"")), cat(star(class(not_dquote())), lit(str("\"")))),
        cat(lit(str("'")), cat(star(class(not_squote())), lit(str("'")))),
    )
}

/// The alternatives of production [13] `PubidChar`.
pub open spec fn pubid_char() -> spec_fn(u32) -> bool {
    |c: u32|
        c == 0x20 || c == 0xD || c == 0xA
            || (0x61 <= c && c <= 0x7A) // a-z
            || (0x41 <= c && c <= 0x5A) // A-Z
            || (0x30 <= c && c <= 0x39) // 0-9
            // - ' ( ) + , . / : = ? ; ! * # @ $ _ %
            || c == 0x2D || c == 0x27 || c == 0x28 || c == 0x29 || c == 0x2B || c == 0x2C
            || c == 0x2E || c == 0x2F || c == 0x3A || c == 0x3D || c == 0x3F || c == 0x3B
            || c == 0x21 || c == 0x2A || c == 0x23 || c == 0x40 || c == 0x24 || c == 0x5F
            || c == 0x25
}

/// Production [13] `PubidChar`, XML 1.0 (Fifth Edition) §2.3.
///
/// `PubidChar ::= #x20 | #xD | #xA | [a-zA-Z0-9] | [-'()+,./:=?;!*#@$_%]`
pub open spec fn p_pubid_char() -> Lang {
    class(pubid_char())
}

/// Production [12] `PubidLiteral`, XML 1.0 (Fifth Edition) §2.3.
///
/// `PubidLiteral ::= '"' PubidChar* '"' | "'" (PubidChar - "'")* "'"`
pub open spec fn p_pubid_literal() -> Lang {
    alt(
        cat(lit(str("\"")), cat(star(p_pubid_char()), lit(str("\"")))),
        cat(lit(str("'")), cat(star(minus(p_pubid_char(), lit(str("'")))), lit(str("'")))),
    )
}

/// `[^%&"]`: any `Char` except `%`, `&` and `"` (§6).
pub open spec fn entity_value_char_dquote() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x25 && c != 0x26 && c != 0x22
}

/// `[^%&']`: any `Char` except `%`, `&` and `'` (§6).
pub open spec fn entity_value_char_squote() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x25 && c != 0x26 && c != 0x27
}

/// Production [9] `EntityValue`, XML 1.0 (Fifth Edition) §2.3.
///
/// `EntityValue ::= '"' ([^%&"] | PEReference | Reference)* '"'`
/// `             |  "'" ([^%&'] | PEReference | Reference)* "'"`
pub open spec fn p_entity_value() -> Lang {
    alt(
        cat(
            lit(str("\"")),
            cat(
                star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()))),
                lit(str("\"")),
            ),
        ),
        cat(
            lit(str("'")),
            cat(
                star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()))),
                lit(str("'")),
            ),
        ),
    )
}

/// `[^<&"]`: any `Char` except `<`, `&` and `"` (§6).
pub open spec fn att_value_char_dquote() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x3C && c != 0x26 && c != 0x22
}

/// `[^<&']`: any `Char` except `<`, `&` and `'` (§6).
pub open spec fn att_value_char_squote() -> spec_fn(u32) -> bool {
    |c: u32| p_char(c) && c != 0x3C && c != 0x26 && c != 0x27
}

/// Production [10] `AttValue`, XML 1.0 (Fifth Edition) §2.3.
///
/// `AttValue ::= '"' ([^<&"] | Reference)* '"'`
/// `          |  "'" ([^<&'] | Reference)* "'"`
pub open spec fn p_att_value() -> Lang {
    alt(
        cat(
            lit(str("\"")),
            cat(star(alt(class(att_value_char_dquote()), p_reference())), lit(str("\""))),
        ),
        cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), p_reference())), lit(str("'")))),
    )
}

/// Production [8] `Nmtokens`, XML 1.0 (Fifth Edition) §2.3.
///
/// `Nmtokens ::= Nmtoken (#x20 Nmtoken)*`
pub open spec fn p_nmtokens() -> Lang {
    cat(p_nmtoken(), star(cat(class(x20()), p_nmtoken())))
}

} // verus!
