//! XML 1.0 (Fifth Edition) §4.3.3 Character Encoding in Entities.

#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::prolog::p_eq;
use vstd::prelude::*;

verus! {

/// `[A-Za-z]`.
pub open spec fn is_ascii_letter(c: u32) -> bool {
    (0x41 <= c && c <= 0x5A) || (0x61 <= c && c <= 0x7A)
}

/// Production [81] `EncName`, XML 1.0 (Fifth Edition) §4.3.3.
///
/// `EncName ::= [A-Za-z] ([A-Za-z0-9._] | '-')*`
pub open spec fn p_enc_name(s: Seq<u32>) -> bool {
    s.len() > 0 && is_ascii_letter(s[0])
        && forall|i: int| 1 <= i < s.len() ==> {
            let c = #[trigger] s[i];
            is_ascii_letter(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F || c == 0x2D
        }
}


/// `[A-Za-z]` as a character class.
pub open spec fn ascii_letter() -> spec_fn(u32) -> bool {
    |c: u32| is_ascii_letter(c)
}

/// `[A-Za-z0-9._] | '-'` as a character class.
pub open spec fn enc_name_rest() -> spec_fn(u32) -> bool {
    |c: u32| is_ascii_letter(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F || c == 0x2D
}

/// Production [81] `EncName` transcribed with the grammar combinators. Proven equal to
/// [`p_enc_name`] (`interp::encoding::lemma_enc_name_grammar`).
///
/// `EncName ::= [A-Za-z] ([A-Za-z0-9._] | '-')*`
pub open spec fn p_enc_name_grammar() -> Lang {
    cat(class(ascii_letter()), star(class(enc_name_rest())))
}


/// Production [80] `EncodingDecl`, XML 1.0 (Fifth Edition) §4.3.3.
///
/// `EncodingDecl ::= S 'encoding' Eq ('"' EncName '"' | "'" EncName "'")`
pub open spec fn p_encoding_decl() -> Lang {
    cat(
        p_s(),
        cat(
            lit(str("encoding")),
            cat(
                p_eq(),
                alt(
                    cat(lit(str("\"")), cat(p_enc_name_grammar(), lit(str("\"")))),
                    cat(lit(str("'")), cat(p_enc_name_grammar(), lit(str("'")))),
                ),
            ),
        ),
    )
}

} // verus!
