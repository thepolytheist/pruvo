//! The meaning of an ends result, shared by the matcher of `interp::wends`.
//!
//! An ends result for a start position `i` in an input `s` lists every end position `j` such
//! that `s[i..j]` matches a language (`is_ends`), viewed as `s.len() + 1` booleans. The
//! windowed matcher of `interp::wends` (decision 0015) computes such results; this module holds
//! the spec vocabulary its contracts are written in (`is_ends`, `class_fn`, `whole_fn`,
//! `cat_split`, `starts_with`) and the lemmas about concatenation and star its proofs use. The
//! dense matcher that used to live here was removed once no checker used it (decision 0015,
//! step 3).

#[cfg(verus_only)]
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

/// `r` lists the ends of the matches of `l` in `s` that start at `i`: `r[j]` holds exactly
/// when `i <= j` and `s[i..j]` is in `l`.
pub open spec fn is_ends(s: Seq<u32>, i: int, l: Lang, r: Seq<bool>) -> bool {
    &&& r.len() == s.len() + 1
    &&& forall|j: int| 0 <= j <= s.len() ==> (#[trigger] r[j] <==> (i <= j && l(s.subrange(i, j))))
}

/// `c` decides the character predicate `p`.
#[verifier::prophetic]
pub open spec fn class_fn<C: Fn(u32) -> bool>(c: &C, p: spec_fn(u32) -> bool) -> bool {
    &&& forall|x: u32| #[trigger] c.requires((x,))
    &&& forall|x: u32, b: bool| #[trigger] c.ensures((x,), b) ==> b == p(x)
}

/// `f` decides membership of a whole string in `l`.
#[verifier::prophetic]
pub open spec fn whole_fn<F: Fn(&[u32]) -> bool>(f: &F, l: Lang) -> bool {
    &&& forall|x: &[u32]| #[trigger] f.requires((x,))
    &&& forall|x: &[u32], b: bool| #[trigger] f.ensures((x,), b) ==> b == l(x@)
}

// --- Lemmas -------------------------------------------------------------------------------

/// `k` splits `s[i..j]` into a string in `a` followed by one in `b`.
pub open spec fn cat_split(a: Lang, b: Lang, s: Seq<u32>, i: int, k: int, j: int) -> bool {
    i <= k <= j && a(s.subrange(i, k)) && b(s.subrange(k, j))
}

/// `cat` on a substring, with split points as positions in the whole input.
pub proof fn lemma_cat_at(a: Lang, b: Lang, s: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        cat(a, b)(s.subrange(i, j)) == exists|k: int| #[trigger] cat_split(a, b, s, i, k, j),
{
    let x = s.subrange(i, j);
    if cat(a, b)(x) {
        let m = choose|m: int|
            0 <= m <= x.len() && a(x.subrange(0, m)) && b(x.subrange(m, x.len() as int));
        assert(x.subrange(0, m) =~= s.subrange(i, i + m));
        assert(x.subrange(m, x.len() as int) =~= s.subrange(i + m, j));
        assert(cat_split(a, b, s, i, i + m, j));
    }
    if exists|k: int| #[trigger] cat_split(a, b, s, i, k, j) {
        let k = choose|k: int| #[trigger] cat_split(a, b, s, i, k, j);
        assert(x.subrange(0, k - i) =~= s.subrange(i, k));
        assert(x.subrange(k - i, x.len() as int) =~= s.subrange(k, j));
    }
}

/// Appending one more non-empty piece to a match of `A*` gives a match of `A*`.
pub proof fn lemma_star_append(a: Lang, x: Seq<u32>, y: Seq<u32>)
    requires
        in_star(a, x),
        a(y),
        y.len() > 0,
    ensures
        in_star(a, x + y),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
        assert(y.subrange(0, y.len() as int) =~= y);
        assert(in_star(a, y.subrange(y.len() as int, y.len() as int)));
    } else {
        let i = choose|i: int|
            1 <= i <= x.len() && #[trigger] a(x.subrange(0, i)) && in_star(
                a,
                x.subrange(i, x.len() as int),
            );
        lemma_star_append(a, x.subrange(i, x.len() as int), y);
        assert((x + y).subrange(0, i) =~= x.subrange(0, i));
        assert((x + y).subrange(i, (x + y).len() as int) =~= x.subrange(i, x.len() as int) + y);
    }
}

/// A non-empty match of `A*` ends with a piece of `A`, after a match of `A*`.
pub proof fn lemma_star_last(a: Lang, x: Seq<u32>) -> (m: int)
    requires
        in_star(a, x),
        x.len() > 0,
    ensures
        0 <= m < x.len(),
        in_star(a, x.subrange(0, m)),
        a(x.subrange(m, x.len() as int)),
    decreases x.len(),
{
    let i = choose|i: int|
        1 <= i <= x.len() && #[trigger] a(x.subrange(0, i)) && in_star(
            a,
            x.subrange(i, x.len() as int),
        );
    if i == x.len() {
        assert(in_star(a, x.subrange(0, 0)));
        0
    } else {
        let rest = x.subrange(i, x.len() as int);
        let m2 = lemma_star_last(a, rest);
        let m = i + m2;
        let p = x.subrange(0, m);
        assert(p.subrange(0, i) =~= x.subrange(0, i));
        assert(p.subrange(i, p.len() as int) =~= rest.subrange(0, m2));
        assert(in_star(a, p));
        assert(rest.subrange(m2, rest.len() as int) =~= x.subrange(m, x.len() as int));
        m
    }
}

// --- Building blocks ----------------------------------------------------------------------

// --- Combinators --------------------------------------------------------------------------

} // verus!

verus! {

// --- n-ary concatenation ------------------------------------------------------------------
//
// `cat(a1, cat(a2, ... cat(an-1, an)))`, the shape every production with several parts in a
// row is written in. Each is `ends_cat` with the previous one as its right operand.

// --- Tables ---------------------------------------------------------------------------------

// --- Tables by windows ----------------------------------------------------------------------

// --- Linear leaves --------------------------------------------------------------------------
//
// `ends_star` and `ends_whole` are general but cost at least quadratic time per start. The
// leaves below are linear: `[c]*` and `[c]+` are closed under prefixes, so one forward scan
// finds every end, and a whole-string checker for a language whose strings all start with a
// known character need not be tried at a start where that character is absent.

/// Every string in `l` starts with `c`.
pub open spec fn starts_with(l: Lang, c: u32) -> bool {
    forall|x: Seq<u32>| #[trigger] l(x) ==> x.len() > 0 && x[0] == c
}

/// A language that starts with a non-empty literal starts with its first character.
pub proof fn lemma_starts_with_lit(t: Seq<u32>, r: Lang)
    requires
        t.len() > 0,
    ensures
        starts_with(cat(lit(t), r), t[0]),
{
    assert forall|x: Seq<u32>| #[trigger] cat(lit(t), r)(x) implies x.len() > 0 && x[0] == t[0] by {
        let m = choose|m: int| 0 <= m <= x.len() && lit(t)(x.subrange(0, m)) && r(x.subrange(m, x.len() as int));
        assert(x.subrange(0, m)[0] == x[0]);
    }
}

} // verus!
