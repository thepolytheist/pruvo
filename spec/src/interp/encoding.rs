//! Checkers for XML 1.0 (Fifth Edition) §4.3.3.

#[cfg(verus_only)]
use crate::encoding::*;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::grammar::*;
use vstd::prelude::*;

verus! {

fn ascii_letter_exec(c: u32) -> (r: bool)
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
    if s.is_empty() || !ascii_letter_exec(s[0]) {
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
        if !(ascii_letter_exec(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F || c == 0x2D) {
            return false;
        }
        i += 1;
    }
    true
}


/// The hand-written [`p_enc_name`] equals the combinator transcription of production [81].
pub proof fn lemma_enc_name_grammar(s: Seq<u32>)
    ensures
        p_enc_name(s) == p_enc_name_grammar()(s),
{
    lemma_cat_class_left(ascii_letter(), star(class(enc_name_rest())), s);
    if s.len() >= 1 {
        let rest = s.subrange(1, s.len() as int);
        lemma_star_class(enc_name_rest(), rest);
        assert forall|i: int| 1 <= i < s.len() implies rest[i - 1] == s[i] by {}
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] == s[i + 1] by {}
    }
}

} // verus!
