//! XML 1.0 (Fifth Edition) §4.3.3 Character Encoding in Entities.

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

} // verus!
