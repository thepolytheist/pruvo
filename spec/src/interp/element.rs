//! Checker for the spike's bare-element fragment of XML 1.0 (Fifth Edition) §3.

use crate::element::{GT, LT, SLASH};
#[cfg(verus_only)]
use crate::element::{
    bare_element, p_bare_element, spec_bare_element_result, wfc_element_type_match,
};
use crate::interp::names::is_name;
#[cfg(verus_only)]
use crate::names::{p_name, p_name_char, p_name_start_char};
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `>` is never part of a name, so the first `>` after `<` ends the start-tag name.
proof fn lemma_gt_not_name_char()
    ensures
        !p_name_start_char(GT),
        !p_name_char(GT),
{
}

/// Every way of reading `s` as `<start></end>` agrees on where the pieces are, given the
/// position `k` of the first `>` at or after index 1 (or `k == s.len()` if there is none).
proof fn lemma_decomposition_is_unique(s: Seq<u32>, k: int)
    requires
        1 <= k <= s.len(),
        forall|j: int| 1 <= j < k ==> s[j] != GT,
        k < s.len() ==> s[k] == GT,
    ensures
        forall|start: Seq<u32>, end: Seq<u32>|
            p_name(start) && p_name(end) && s == #[trigger] bare_element(start, end) ==> {
                &&& k < s.len()
                &&& start.len() + 1 == k
                &&& start == s.subrange(1, k)
                &&& end == s.subrange(k + 3, s.len() - 1)
                &&& s[0] == LT && s[k + 1] == LT && s[k + 2] == SLASH && s[s.len() - 1] == GT
                &&& k + 4 < s.len()
            },
{
    lemma_gt_not_name_char();
    assert forall|start: Seq<u32>, end: Seq<u32>|
        p_name(start) && p_name(end) && s == #[trigger] bare_element(start, end) implies {
            &&& k < s.len()
            &&& start.len() + 1 == k
            &&& start == s.subrange(1, k)
            &&& end == s.subrange(k + 3, s.len() - 1)
            &&& s[0] == LT && s[k + 1] == LT && s[k + 2] == SLASH && s[s.len() - 1] == GT
            &&& k + 4 < s.len()
        } by {
        let kd: int = start.len() as int + 1;
        assert(s.len() == start.len() + end.len() + 5);
        assert(s[kd] == GT);
        assert forall|j: int| 1 <= j < kd implies s[j] != GT by {
            assert(s[j] == start[j - 1]);
            if j == 1 {
                assert(p_name_start_char(start[0]));
            } else {
                assert(p_name_char(start[j - 1]));
            }
        }
        assert(kd == k);
        assert(start =~= s.subrange(1, k));
        assert(end =~= s.subrange(k + 3, s.len() - 1));
    }
}

/// Executable equality of two code-point slices.
fn slices_equal(a: &[u32], b: &[u32]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// Executable check for the bare-element fragment, proven equal to
/// [`spec_bare_element_result`].
pub fn check_bare_element(s: &[u32]) -> (r: WfResult)
    ensures
        r == spec_bare_element_result(s@),
{
    let n = s.len();
    if n == 0 {
        assert(!p_bare_element(s@)) by {
            if p_bare_element(s@) {
                let (a, b) = choose|a: Seq<u32>, b: Seq<u32>|
                    p_name(a) && p_name(b) && s@ == #[trigger] bare_element(a, b);
                assert(bare_element(a, b).len() >= 5);
            }
        }
        return WfResult::NotWellFormed(Rule::P39Element);
    }
    // Find the first '>' at or after index 1.
    let mut k: usize = 1;
    while k < n && s[k] != GT
        invariant
            1 <= k <= n,
            n == s@.len(),
            forall|j: int| 1 <= j < k ==> s@[j] != GT,
        decreases n - k,
    {
        k += 1;
    }
    proof {
        lemma_decomposition_is_unique(s@, k as int);
    }
    if k == n || s[0] != LT || n - k <= 4 || s[k + 1] != LT || s[k + 2] != SLASH
        || s[n - 1] != GT
    {
        return WfResult::NotWellFormed(Rule::P39Element);
    }
    let start = slice_subrange(s, 1, k);
    let end = slice_subrange(s, k + 3, n - 1);
    if !is_name(start) || !is_name(end) {
        return WfResult::NotWellFormed(Rule::P39Element);
    }
    assert(s@ =~= bare_element(start@, end@));
    assert(p_bare_element(s@));
    if !slices_equal(start, end) {
        assert(!wfc_element_type_match(s@));
        return WfResult::NotWellFormed(Rule::WfcElementTypeMatch);
    }
    WfResult::WellFormed
}

} // verus!
