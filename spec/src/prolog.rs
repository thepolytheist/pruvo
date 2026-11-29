//! XML 1.0 (Fifth Edition) §2.8 Prolog and Document Type Declaration.

#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

pub const ONE: u32 = 0x31; // '1'
pub const DOT: u32 = 0x2E; // '.'
pub const DIGIT_0: u32 = 0x30; // '0'
pub const DIGIT_9: u32 = 0x39; // '9'

/// Production [26] `VersionNum`, XML 1.0 (Fifth Edition) §2.8.
///
/// `VersionNum ::= '1.' [0-9]+`
pub open spec fn p_version_num(s: Seq<u32>) -> bool {
    s.len() >= 3 && s[0] == ONE && s[1] == DOT
        && forall|i: int| 2 <= i < s.len() ==> DIGIT_0 <= #[trigger] s[i] && s[i] <= DIGIT_9
}


/// `[0-9]`.
pub open spec fn digit() -> spec_fn(u32) -> bool {
    |c: u32| DIGIT_0 <= c && c <= DIGIT_9
}

/// Production [26] `VersionNum` transcribed with the grammar combinators. Proven equal to
/// [`p_version_num`] (`interp::prolog::lemma_version_num_grammar`).
///
/// `VersionNum ::= '1.' [0-9]+`
pub open spec fn p_version_num_grammar() -> Lang {
    cat(lit(str("1.")), plus(class(digit())))
}

} // verus!
