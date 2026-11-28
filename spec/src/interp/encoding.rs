//! Checkers for XML 1.0 (Fifth Edition) §4.3.3.

#[cfg(verus_only)]
use crate::encoding::{is_ascii_letter, p_enc_name};
use vstd::prelude::*;

verus! {

fn ascii_letter(c: u32) -> (r: bool)
    ensures
        r == is_ascii_letter(c),
{
    (0x41 <= c && c <= 0x5A) || (0x61 <= c && c <= 0x7A)
}

/// Executable check for production [81] `EncName`.
pub fn is_enc_name(s: &[u32]) -> (r: bool)
    ensures
        r == p_enc_name(s@),
{
    if s.is_empty() || !ascii_letter(s[0]) {
        return false;
    }
    let mut i: usize = 1;
    while i < s.len()
        invariant
            1 <= i <= s@.len(),
            is_ascii_letter(s@[0]),
            forall|j: int| 1 <= j < i ==> {
                let c = #[trigger] s@[j];
                is_ascii_letter(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F
                    || c == 0x2D
            },
        decreases s@.len() - i,
    {
        let c = s[i];
        if !(ascii_letter(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F || c == 0x2D) {
            return false;
        }
        i += 1;
    }
    true
}

} // verus!
