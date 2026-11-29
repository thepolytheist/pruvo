//! Checkers for XML 1.0 (Fifth Edition) §2.8.

#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::prolog::{DIGIT_0, DIGIT_9, DOT, ONE};
#[cfg(verus_only)]
use crate::prolog::{digit, p_version_num, p_version_num_grammar};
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


/// The hand-written [`p_version_num`] equals the combinator transcription of production [26].
pub proof fn lemma_version_num_grammar(s: Seq<u32>)
    ensures
        p_version_num(s) == p_version_num_grammar()(s),
{
    reveal_strlit("1.");
    assert(str("1.") =~= seq![ONE, DOT]);
    lemma_cat_lit_left(str("1."), plus(class(digit())), s);
    if s.len() >= 2 {
        let rest = s.subrange(2, s.len() as int);
        lemma_plus_class(digit(), rest);
        assert((s.subrange(0, 2) == seq![ONE, DOT]) == (s[0] == ONE && s[1] == DOT)) by {
            if s[0] == ONE && s[1] == DOT {
                assert(s.subrange(0, 2) =~= seq![ONE, DOT]);
            }
            assert(s.subrange(0, 2)[0] == s[0] && s.subrange(0, 2)[1] == s[1]);
        }
        assert forall|i: int| 2 <= i < s.len() implies rest[i - 2] == s[i] by {}
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] == s[i + 2] by {}
    }
}

} // verus!
