//! Checker for XML 1.0 (Fifth Edition) §2.4.

#[cfg(verus_only)]
use crate::chardata::*;
#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::chars::is_char;
use crate::interp::ends::ends_whole;
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
use crate::interp::grammar::contains_exec;
#[cfg(verus_only)]
use crate::interp::grammar::*;
use vstd::prelude::*;

verus! {

/// Executable check for production [14] `CharData`.
pub fn is_char_data(s: &[u32]) -> (r: bool)
    ensures
        r == p_char_data()(s@),
{
    let cd_end: [u32; 3] = [0x5D, 0x5D, 0x3E];
    proof {
        reveal_strlit("]]>");
        assert(cd_end@ =~= str("]]>"));
        lemma_star_without(not_lt_amp(), str("]]>"), s@);
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> not_lt_amp()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        let c = s[i];
        if !is_char(c) || c == 0x3C || c == 0x26 {
            proof {
                reveal_strlit("]]>");
                lemma_star_without(not_lt_amp(), str("]]>"), s@);
            }
            return false;
        }
        i += 1;
    }
    !contains_exec(s, cd_end.as_slice())
}

/// Ends of [14] `CharData`.
pub fn ends_char_data(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_char_data(), r@),
{
    ends_whole(s, k, &is_char_data, Ghost(p_char_data()))
}

} // verus!
