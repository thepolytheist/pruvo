//! Checkers for XML 1.0 (Fifth Edition) §2.8.

#[cfg(verus_only)]
use crate::prolog::p_version_num;
use crate::prolog::{DIGIT_0, DIGIT_9, DOT, ONE};
use vstd::prelude::*;

verus! {

/// Executable check for production [26] `VersionNum`.
pub fn is_version_num(s: &[u32]) -> (r: bool)
    ensures
        r == p_version_num(s@),
{
    if s.len() < 3 || s[0] != ONE || s[1] != DOT {
        return false;
    }
    let mut i: usize = 2;
    while i < s.len()
        invariant
            2 <= i <= s@.len(),
            s@[0] == ONE && s@[1] == DOT,
            forall|j: int| 2 <= j < i ==> DIGIT_0 <= #[trigger] s@[j] && s@[j] <= DIGIT_9,
        decreases s@.len() - i,
    {
        if s[i] < DIGIT_0 || s[i] > DIGIT_9 {
            return false;
        }
        i += 1;
    }
    true
}

} // verus!
