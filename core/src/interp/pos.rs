//! Grammar rules by position: `at(l, s, i, j)` says that the characters of `s` from `i` to `j` match
//! `l`. JSON's and TOML's parsers use it.

#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::ends::{cat_split, lemma_cat_at};
#[cfg(verus_only)]
use crate::interp::grammar::lemma_star_class;
use vstd::prelude::*;

verus! {

/// `s[i..j]` matches `l`.
pub open spec fn at(l: Lang, s: Seq<u32>, i: int, j: int) -> bool {
    0 <= i <= j <= s.len() && l(s.subrange(i, j))
}

/// Where a match of `A B` splits.
pub proof fn lemma_cut(a: Lang, b: Lang, s: Seq<u32>, i: int, j: int) -> (m: int)
    requires
        at(cat(a, b), s, i, j),
    ensures
        i <= m <= j,
        at(a, s, i, m),
        at(b, s, m, j),
{
    lemma_cat_at(a, b, s, i, j);
    let m = choose|m: int| #[trigger] cat_split(a, b, s, i, m, j);
    m
}

/// Two matches in a row are a match of `A B`.
pub proof fn lemma_glue(a: Lang, b: Lang, s: Seq<u32>, i: int, m: int, j: int)
    requires
        at(a, s, i, m),
        at(b, s, m, j),
    ensures
        at(cat(a, b), s, i, j),
{
    lemma_cat_at(a, b, s, i, j);
    assert(cat_split(a, b, s, i, m, j));
}

/// `A*` matches nothing.
pub proof fn lemma_star_none(a: Lang, s: Seq<u32>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        at(star(a), s, i, i),
{
}

/// One more match of `A` in front of a match of `A*`.
pub proof fn lemma_star_cons(a: Lang, s: Seq<u32>, i: int, m: int, j: int)
    requires
        i < m,
        at(a, s, i, m),
        at(star(a), s, m, j),
    ensures
        at(star(a), s, i, j),
        at(plus(a), s, i, j),
{
    let t = s.subrange(i, j);
    assert(t.subrange(0, m - i) =~= s.subrange(i, m));
    assert(t.subrange(m - i, t.len() as int) =~= s.subrange(m, j));
    assert(in_star(a, t));
    lemma_glue(a, star(a), s, i, m, j);
}

/// The first match of `A` in a match of `A*` that is not empty.
pub proof fn lemma_star_first(a: Lang, s: Seq<u32>, i: int, j: int) -> (m: int)
    requires
        at(star(a), s, i, j),
        i < j,
    ensures
        i < m <= j,
        at(a, s, i, m),
        at(star(a), s, m, j),
{
    let t = s.subrange(i, j);
    let p = choose|p: int| 1 <= p <= t.len() && #[trigger] a(t.subrange(0, p)) && in_star(a, t.subrange(p, t.len() as int));
    assert(t.subrange(0, p) =~= s.subrange(i, i + p));
    assert(t.subrange(p, t.len() as int) =~= s.subrange(i + p, j));
    i + p
}

/// A match of a class is one character of it.
pub proof fn lemma_class_at(c: spec_fn(u32) -> bool, s: Seq<u32>, i: int, j: int)
    ensures
        at(class(c), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && c(s[i])),
{
    if 0 <= i <= j <= s.len() {
        assert(s.subrange(i, j).len() == j - i);
        if j == i + 1 {
            assert(s.subrange(i, j)[0] == s[i]);
        }
    }
}

/// A match of `A*` for a class is characters of it.
pub proof fn lemma_star_class_at(c: spec_fn(u32) -> bool, s: Seq<u32>, i: int, j: int)
    ensures
        at(star(class(c)), s, i, j) <==> (0 <= i <= j <= s.len() && forall|m: int| i <= m < j ==> c(#[trigger] s[m])),
{
    if 0 <= i <= j <= s.len() {
        let t = s.subrange(i, j);
        lemma_star_class(c, t);
        if star(class(c))(t) {
            assert forall|m: int| i <= m < j implies c(#[trigger] s[m]) by {
                assert(c(t[m - i]));
            }
        }
        if forall|m: int| i <= m < j ==> c(#[trigger] s[m]) {
            assert forall|m: int| 0 <= m < t.len() implies c(#[trigger] t[m]) by {
                assert(t[m] == s[i + m]);
            }
        }
    }
}

} // verus!
