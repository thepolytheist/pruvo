//! Checkers for XML 1.0 (Fifth Edition) §2.3 names.

#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::wends::{
    Ends, dense_of_fn, len_below_max, w_cat, w_class, w_matches, w_star, w_star_class,
};
#[cfg(verus_only)]
use crate::names::*;
use vstd::prelude::*;

verus! {

/// Executable check for production [4] `NameStartChar`.
pub fn is_name_start_char(c: u32) -> (r: bool)
    ensures
        r == p_name_start_char(c),
{
    c == 0x3A
        || (0x41 <= c && c <= 0x5A)
        || c == 0x5F
        || (0x61 <= c && c <= 0x7A)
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

/// Executable check for production [4a] `NameChar`.
pub fn is_name_char(c: u32) -> (r: bool)
    ensures
        r == p_name_char(c),
{
    is_name_start_char(c)
        || c == 0x2D
        || c == 0x2E
        || (0x30 <= c && c <= 0x39)
        || c == 0xB7
        || (0x300 <= c && c <= 0x36F)
        || (0x203F <= c && c <= 0x2040)
}

/// Executable check for production [5] `Name`.
pub fn is_name(s: &[u32]) -> (r: bool)
    ensures
        r == p_name(s@),
{
    if s.is_empty() || !is_name_start_char(s[0]) {
        return false;
    }
    let mut i: usize = 1;
    while i < s.len()
        invariant
            1 <= i <= s@.len(),
            p_name_start_char(s@[0]),
            forall|j: int| 1 <= j < i ==> #[trigger] p_name_char(s@[j]),
        decreases s@.len() - i,
    {
        if !is_name_char(s[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The hand-written `p_name` equals the combinator transcription of production [5].
pub proof fn lemma_name_grammar(s: Seq<u32>)
    ensures
        p_name(s) == p_name_grammar()(s),
{
    lemma_cat_class_left(name_start_char(), star(class(name_char())), s);
    if s.len() >= 1 {
        let rest = s.subrange(1, s.len() as int);
        lemma_star_class(name_char(), rest);
        assert forall|i: int| 1 <= i < s.len() implies rest[i - 1] == s[i] by {}
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] == s[i + 1] by {}
    }
}

/// Executable check for `p_name_grammar`, the combinator form of production [5].
pub fn is_name_grammar(s: &[u32]) -> (r: bool)
    ensures
        r == p_name_grammar()(s@),
{
    proof {
        lemma_name_grammar(s@);
    }
    is_name(s)
}

/// Ends of [5] `Name`, in its combinator form.
pub fn ends_name(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_name_grammar(), r@),
{
    dense_of_fn(s, k, &w_name, Ghost(p_name_grammar()))
}

/// Windowed ends of [5] `Name`: a start character, then one scan of name characters.
pub fn w_name(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_name_grammar(), r@),
{
    w_cat(s, k, &w_name_start, &w_name_rest, Ghost(class(name_start_char())), Ghost(star(class(name_char()))))
}

/// Windowed ends of `NameStartChar`.
fn w_name_start(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, class(name_start_char()), r@),
{
    w_class(s, k, &is_name_start_char, Ghost(name_start_char()))
}

/// Windowed ends of `(NameChar)*`, in one scan.
fn w_name_rest(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, star(class(name_char())), r@),
{
    w_star_class(s, k, &is_name_char, Ghost(name_char()))
}

/// Executable check for `#x20`.
pub fn is_x20(c: u32) -> (r: bool)
    ensures
        r == x20()(c),
{
    c == 0x20
}

/// Windowed ends of `class(x20())`.
fn w_names_part_4(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, class(x20()), r@),
{
    w_class(s, k, &is_x20, Ghost(x20()))
}

/// Windowed ends of `cat(class(x20()), p_name_grammar())`.
fn w_names_part_3(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(class(x20()), p_name_grammar()), r@),
{
    w_cat(s, k, &w_names_part_4, &w_name, Ghost(class(x20())), Ghost(p_name_grammar()))
}

/// Windowed ends of `star(cat(class(x20()), p_name_grammar()))`.
fn w_names_part_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, star(cat(class(x20()), p_name_grammar())), r@),
{
    w_star(s, k, &w_names_part_3, Ghost(cat(class(x20()), p_name_grammar())))
}

/// Windowed ends of `cat(p_name_grammar(), star(cat(class(x20()), p_name_grammar())))`.
fn w_names_part_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(p_name_grammar(), star(cat(class(x20()), p_name_grammar()))), r@),
{
    w_cat(s, k, &w_name, &w_names_part_2, Ghost(p_name_grammar()), Ghost(star(cat(class(x20()), p_name_grammar()))))
}

/// Windowed ends of [6] `Names`.
pub fn w_names(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_names(), r@),
{
    w_names_part_1(s, k)
}

/// Executable check for production [6] `Names`.
pub fn is_names(s: &[u32]) -> (r: bool)
    ensures
        r == p_names()(s@),
{
    len_below_max(s);
    w_matches(s, &w_names, Ghost(p_names()))
}

} // verus!
