//! XML 1.0 (Fifth Edition) §2.3 Common Syntactic Constructs: names.

#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

/// Production [4] `NameStartChar`, XML 1.0 (Fifth Edition) §2.3.
///
/// `":" | [A-Z] | "_" | [a-z] | [#xC0-#xD6] | [#xD8-#xF6] | [#xF8-#x2FF] | [#x370-#x37D]
///  | [#x37F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] | [#x2C00-#x2FEF] | [#x3001-#xD7FF]
///  | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF]`
pub open spec fn p_name_start_char(c: u32) -> bool {
    c == 0x3A // ':'
        || (0x41 <= c && c <= 0x5A) // A-Z
        || c == 0x5F // '_'
        || (0x61 <= c && c <= 0x7A) // a-z
        || (0xC0 <= c && c <= 0xD6)
        || (0xD8 <= c && c <= 0xF6)
        || (0xF8 <= c && c <= 0x2FF)
        || (0x370 <= c && c <= 0x37D)
        || (0x37F <= c && c <= 0x1FFF)
        || (0x200C <= c && c <= 0x200D)
        || (0x2070 <= c && c <= 0x218F)
        || (0x2C00 <= c && c <= 0x2FEF)
        || (0x3001 <= c && c <= 0xD7FF)
        || (0xF900 <= c && c <= 0xFDCF)
        || (0xFDF0 <= c && c <= 0xFFFD)
        || (0x10000 <= c && c <= 0xEFFFF)
}

/// Production [4a] `NameChar`, XML 1.0 (Fifth Edition) §2.3.
///
/// `NameStartChar | "-" | "." | [0-9] | #xB7 | [#x0300-#x036F] | [#x203F-#x2040]`
pub open spec fn p_name_char(c: u32) -> bool {
    p_name_start_char(c)
        || c == 0x2D // '-'
        || c == 0x2E // '.'
        || (0x30 <= c && c <= 0x39) // 0-9
        || c == 0xB7
        || (0x300 <= c && c <= 0x36F)
        || (0x203F <= c && c <= 0x2040)
}

/// Production [5] `Name`, XML 1.0 (Fifth Edition) §2.3.
///
/// `Name ::= NameStartChar (NameChar)*`
pub open spec fn p_name(s: Seq<u32>) -> bool {
    s.len() > 0
        && p_name_start_char(s[0])
        && forall|i: int| 1 <= i < s.len() ==> #[trigger] p_name_char(s[i])
}

/// [4] `NameStartChar` as a character class.
pub open spec fn name_start_char() -> spec_fn(u32) -> bool {
    |c: u32| p_name_start_char(c)
}

/// [4a] `NameChar` as a character class.
pub open spec fn name_char() -> spec_fn(u32) -> bool {
    |c: u32| p_name_char(c)
}

/// Production [5] `Name` transcribed with the grammar combinators. Proven equal to
/// [`p_name`] (`interp::names::lemma_name_grammar`).
///
/// `Name ::= NameStartChar (NameChar)*`
pub open spec fn p_name_grammar() -> Lang {
    cat(class(name_start_char()), star(class(name_char())))
}

/// `#x20`, the separator in productions [6] `Names` and [8] `Nmtokens`.
pub open spec fn x20() -> spec_fn(u32) -> bool {
    |c: u32| c == 0x20
}

/// Production [6] `Names`, XML 1.0 (Fifth Edition) §2.3.
///
/// `Names ::= Name (#x20 Name)*`
pub open spec fn p_names() -> Lang {
    cat(p_name_grammar(), star(cat(class(x20()), p_name_grammar())))
}

} // verus!
