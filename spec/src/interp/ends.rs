//! A generic matcher for the grammar combinators of [`crate::grammar`].
//!
//! Each combinator gets an executable counterpart that computes, for a start position `i`
//! in an input `s`, every end position `j` such that `s[i..j]` matches the language: an
//! "ends" vector of `s.len() + 1` booleans (`is_ends`). The counterparts take the ends
//! functions of their operands as arguments, so a checker for a production is the
//! production itself, transcribed combinator for combinator into calls of these functions,
//! and its proof is the proofs here. Production-specific split lemmas are not needed.
//!
//! Costs are polynomial (`cat` and `star` are quadratic in the input length times the cost
//! of their operands); this is a reference interpreter, not the parser.

// Combinators take an ends function and a ghost language per operand, so n-ary ones exceed
// clippy's argument limit; `or_into` updates a `Vec` in place through Verus's `IndexMut` spec.
#![allow(clippy::too_many_arguments, clippy::ptr_arg)]

use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::grammar::{avoids, free_of, lemma_plus_class, lemma_star_class};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `r` lists the ends of the matches of `l` in `s` that start at `i`: `r[j]` holds exactly
/// when `i <= j` and `s[i..j]` is in `l`.
pub open spec fn is_ends(s: Seq<u32>, i: int, l: Lang, r: Seq<bool>) -> bool {
    &&& r.len() == s.len() + 1
    &&& forall|j: int| 0 <= j <= s.len() ==> (#[trigger] r[j] <==> (i <= j && l(s.subrange(i, j))))
}

/// `f` computes the ends of `l` from any start position in the input `s`. Combinators only
/// call their operands on the input they are given, so an operand need only be correct for
/// that input: a named ends function is correct for every input, a table computed for one
/// input (as for the recursive content models of §3.2) only for that one.
#[verifier::prophetic]
pub open spec fn ends_fn_at<F: Fn(&[u32], usize) -> Vec<bool>>(f: &F, s: &[u32], l: Lang) -> bool {
    &&& forall|k: usize| k <= s@.len() ==> #[trigger] f.requires((s, k))
    &&& forall|k: usize, r: Vec<bool>|
        k <= s@.len() && #[trigger] f.ensures((s, k), r) ==> is_ends(s@, k as int, l, r@)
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

/// An ends vector with no ends.
pub fn no_ends(s: &[u32]) -> (r: Vec<bool>)
    ensures
        r@.len() == s@.len() + 1,
        forall|j: int| 0 <= j < r@.len() ==> !#[trigger] r@[j],
{
    let mut r: Vec<bool> = vec![false; s.len()];
    r.push(false);
    r
}

/// `r[j] := r[j] || x[j]` for every `j`.
pub fn or_into(r: &mut Vec<bool>, x: &Vec<bool>)
    requires
        old(r)@.len() == x@.len(),
    ensures
        final(r)@.len() == x@.len(),
        forall|j: int| 0 <= j < x@.len() ==> #[trigger] final(r)@[j] == (old(r)@[j] || x@[j]),
{
    let ghost r0 = r@;
    let mut j: usize = 0;
    while j < r.len()
        invariant
            r@.len() == x@.len() == r0.len(),
            j <= r@.len(),
            forall|k: int| 0 <= k < j ==> #[trigger] r@[k] == (r0[k] || x@[k]),
            forall|k: int| j <= k < r@.len() ==> #[trigger] r@[k] == r0[k],
        decreases r@.len() - j,
    {
        if x[j] {
            r[j] = true;
        }
        j += 1;
    }
}

/// Whether the whole of `s` matches `l`, given an ends function for `l`.
pub fn matches<F: Fn(&[u32], usize) -> Vec<bool>>(s: &[u32], f: &F, Ghost(l): Ghost<Lang>) -> (r:
    bool)
    requires
        ends_fn_at(f, s, l),
    ensures
        r == l(s@),
{
    let e = f(s, 0);
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

// --- Combinators --------------------------------------------------------------------------

/// Ends of `lit(t)`.
pub fn ends_lit(s: &[u32], i: usize, t: &[u32]) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
    ensures
        is_ends(s@, i as int, lit(t@), r@),
{
    let mut r = no_ends(s);
    if t.len() <= s.len() - i {
        let rest = slice_subrange(s, i, s.len());
        if has_prefix_exec(rest, t) {
            r[i + t.len()] = true;
            assert(rest@.subrange(0, t@.len() as int) =~= s@.subrange(
                i as int,
                i + t@.len(),
            ));
        }
    }
    assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (i <= j && lit(t@)(
        s@.subrange(i as int, j),
    ))) by {
        if i <= j && s@.subrange(i as int, j) == t@ {
            let rest = s@.subrange(i as int, s@.len() as int);
            assert(rest.subrange(0, t@.len() as int) =~= s@.subrange(i as int, j));
        }
    }
    r
}

/// Executable: `t` is a prefix of `s`.
fn has_prefix_exec(s: &[u32], t: &[u32]) -> (r: bool)
    ensures
        r == (t@.len() <= s@.len() && s@.subrange(0, t@.len() as int) == t@),
{
    if t.len() > s.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < t.len()
        invariant
            0 <= i <= t@.len() <= s@.len(),
            forall|j: int| 0 <= j < i ==> s@[j] == t@[j],
        decreases t@.len() - i,
    {
        if s[i] != t[i] {
            assert(s@.subrange(0, t@.len() as int)[i as int] == s@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(s@.subrange(0, t@.len() as int) =~= t@);
    true
}

/// Ends of `class(p)`, given an executable predicate `c` for `p`.
pub fn ends_class<C: Fn(u32) -> bool>(
    s: &[u32],
    i: usize,
    c: &C,
    Ghost(p): Ghost<spec_fn(u32) -> bool>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        class_fn(c, p),
    ensures
        is_ends(s@, i as int, class(p), r@),
{
    let mut r = no_ends(s);
    if i < s.len() && c(s[i]) {
        r[i + 1] = true;
    }
    assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (i <= j && class(p)(
        s@.subrange(i as int, j),
    ))) by {
        if j == i + 1 {
            assert(s@.subrange(i as int, j)[0] == s@[i as int]);
        }
    }
    r
}

/// Ends of a language decided by a whole-string checker `f`.
pub fn ends_whole<F: Fn(&[u32]) -> bool>(s: &[u32], i: usize, f: &F, Ghost(l): Ghost<Lang>) -> (r:
    Vec<bool>)
    requires
        i <= s@.len(),
        whole_fn(f, l),
    ensures
        is_ends(s@, i as int, l, r@),
{
    let mut r = no_ends(s);
    let mut j: usize = i;
    while j < r.len()
        invariant
            i <= j <= r@.len(),
            r@.len() == s@.len() + 1,
            whole_fn(f, l),
            forall|k: int| 0 <= k < j ==> (#[trigger] r@[k] <==> (i <= k && l(s@.subrange(i as int, k)))),
            forall|k: int| j <= k < r@.len() ==> !#[trigger] r@[k],
        decreases r@.len() - j,
    {
        let x = slice_subrange(s, i, j);
        if f(x) {
            r[j] = true;
        }
        j += 1;
    }
    r
}

/// Ends of `alt(a, b)`.
pub fn ends_alt<FA: Fn(&[u32], usize) -> Vec<bool>, FB: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    fa: &FA,
    fb: &FB,
    Ghost(a): Ghost<Lang>,
    Ghost(b): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(fa, s, a),
        ends_fn_at(fb, s, b),
    ensures
        is_ends(s@, i as int, alt(a, b), r@),
{
    let mut r = fa(s, i);
    let rb = fb(s, i);
    or_into(&mut r, &rb);
    r
}

/// Ends of `opt(a)`.
pub fn ends_opt<FA: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    fa: &FA,
    Ghost(a): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(fa, s, a),
    ensures
        is_ends(s@, i as int, opt(a), r@),
{
    let mut r = fa(s, i);
    r[i] = true;
    r
}

/// Ends of `minus(a, b)`.
pub fn ends_minus<FA: Fn(&[u32], usize) -> Vec<bool>, FB: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    fa: &FA,
    fb: &FB,
    Ghost(a): Ghost<Lang>,
    Ghost(b): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(fa, s, a),
        ends_fn_at(fb, s, b),
    ensures
        is_ends(s@, i as int, minus(a, b), r@),
{
    let mut r = fa(s, i);
    let rb = fb(s, i);
    let ghost ra = r@;
    let mut j: usize = 0;
    while j < r.len()
        invariant
            r@.len() == rb@.len() == ra.len() == s@.len() + 1,
            j <= r@.len(),
            forall|k: int| 0 <= k < j ==> #[trigger] r@[k] == (ra[k] && !rb@[k]),
            forall|k: int| j <= k < r@.len() ==> #[trigger] r@[k] == ra[k],
        decreases r@.len() - j,
    {
        if rb[j] {
            r[j] = false;
        }
        j += 1;
    }
    r
}

/// Ends of `cat(a, b)`.
pub fn ends_cat<FA: Fn(&[u32], usize) -> Vec<bool>, FB: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    fa: &FA,
    fb: &FB,
    Ghost(a): Ghost<Lang>,
    Ghost(b): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(fa, s, a),
        ends_fn_at(fb, s, b),
    ensures
        is_ends(s@, i as int, cat(a, b), r@),
{
    let ra = fa(s, i);
    let mut r = no_ends(s);
    let mut k: usize = 0;
    while k < ra.len()
        invariant
            i <= s@.len(),
            ends_fn_at(fb, s, b),
            k <= ra@.len(),
            is_ends(s@, i as int, a, ra@),
            r@.len() == s@.len() + 1,
            forall|j: int|
                0 <= j <= s@.len() ==> (#[trigger] r@[j] <==> exists|m: int|
                    m < k && #[trigger] cat_split(a, b, s@, i as int, m, j)),
        decreases ra@.len() - k,
    {
        if ra[k] {
            let rb = fb(s, k);
            let ghost r0 = r@;
            or_into(&mut r, &rb);
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> exists|m: int|
                m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j)) by {
                if r@[j] && !r0[j] {
                    assert(cat_split(a, b, s@, i as int, k as int, j));
                }
                if exists|m: int| m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j) {
                    let m = choose|m: int| m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j);
                    if m < k {
                        assert(r0[j]);
                    }
                }
            }
        } else {
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> exists|m: int|
                m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j)) by {
                if exists|m: int| m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j) {
                    let m = choose|m: int| m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j);
                    assert(m != k);
                }
            }
        }
        k += 1;
    }
    assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (i <= j && cat(a, b)(
        s@.subrange(i as int, j),
    ))) by {
        if i <= j {
            lemma_cat_at(a, b, s@, i as int, j);
        }
        if r@[j] {
            let m = choose|m: int| m < k && #[trigger] cat_split(a, b, s@, i as int, m, j);
        }
    }
    r
}

/// Ends of `star(a)`.
pub fn ends_star<FA: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    fa: &FA,
    Ghost(a): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(fa, s, a),
    ensures
        is_ends(s@, i as int, star(a), r@),
{
    let mut r = no_ends(s);
    r[i] = true;
    assert(in_star(a, s@.subrange(i as int, i as int)));
    let mut k: usize = i;
    // Pieces are non-empty, so every piece of a match ends after it starts: one pass from
    // left to right sees each start position after all the matches that reach it.
    while k < r.len()
        invariant
            ends_fn_at(fa, s, a),
            i <= k <= r@.len(),
            r@.len() == s@.len() + 1,
            r@[i as int],
            forall|j: int|
                0 <= j <= s@.len() && #[trigger] r@[j] ==> i <= j && in_star(
                    a,
                    s@.subrange(i as int, j),
                ),
            forall|j: int| i <= j < k && in_star(a, s@.subrange(i as int, j)) ==> #[trigger] r@[j],
            forall|m: int, j: int|
                i <= m < k && r@[m] && m < j <= s@.len() && #[trigger] a(s@.subrange(m, j))
                    ==> r@[j],
        decreases r@.len() - k,
    {
        proof {
            if k > i && in_star(a, s@.subrange(i as int, k as int)) {
                let x = s@.subrange(i as int, k as int);
                let m0 = lemma_star_last(a, x);
                let m = i + m0;
                assert(x.subrange(0, m0) =~= s@.subrange(i as int, m));
                assert(x.subrange(m0, x.len() as int) =~= s@.subrange(m, k as int));
                assert(r@[m]);
                assert(a(s@.subrange(m, k as int)));
            }
        }
        if r[k] {
            let ra = fa(s, k);
            let mut j: usize = k + 1;
            while j < r.len()
                invariant
                    i <= k < j <= r@.len(),
                    r@.len() == s@.len() + 1,
                    is_ends(s@, k as int, a, ra@),
                    r@[i as int],
                    r@[k as int],
                    in_star(a, s@.subrange(i as int, k as int)),
                    forall|j2: int|
                        0 <= j2 <= s@.len() && #[trigger] r@[j2] ==> i <= j2 && in_star(
                            a,
                            s@.subrange(i as int, j2),
                        ),
                    forall|j2: int|
                        i <= j2 <= k && in_star(a, s@.subrange(i as int, j2)) ==> #[trigger] r@[j2],
                    forall|m: int, j2: int|
                        i <= m < k && r@[m] && m < j2 <= s@.len() && #[trigger] a(
                            s@.subrange(m, j2),
                        ) ==> r@[j2],
                    forall|j2: int| k < j2 < j && a(s@.subrange(k as int, j2)) ==> #[trigger] r@[j2],
                decreases r@.len() - j,
            {
                if ra[j] {
                    proof {
                        let x = s@.subrange(i as int, k as int);
                        let y = s@.subrange(k as int, j as int);
                        lemma_star_append(a, x, y);
                        assert(x + y =~= s@.subrange(i as int, j as int));
                    }
                    r[j] = true;
                }
                j += 1;
            }
        }
        k += 1;
    }
    r
}

/// Ends of `plus(a)`, that is `cat(a, star(a))`.
pub fn ends_plus<FA: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    fa: &FA,
    Ghost(a): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(fa, s, a),
    ensures
        is_ends(s@, i as int, plus(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let fs = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fa, s, ga@),
        ensures
            is_ends(s@, k as int, star(ga@), r@),
        { ends_star(s, k, fa, ga) };
    ends_cat(s, i, fa, &fs, Ghost(a), Ghost(star(a)))
}

} // verus!

verus! {

// --- n-ary concatenation ------------------------------------------------------------------
//
// `cat(a1, cat(a2, ... cat(an-1, an)))`, the shape every production with several parts in a
// row is written in. Each is `ends_cat` with the previous one as its right operand.

/// Ends of `cat(l1, cat(l2, l3))`.
pub fn ends_cat3<F1: Fn(&[u32], usize) -> Vec<bool>, F2: Fn(&[u32], usize) -> Vec<bool>, F3: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(f1, s, l1),
        ends_fn_at(f2, s, l2),
        ends_fn_at(f3, s, l3),
    ensures
        is_ends(s@, i as int, cat(l1, cat(l2, l3)), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let rest = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f2, s, g2@),
            ends_fn_at(f3, s, g3@),
        ensures
            is_ends(s@, k as int, cat(g2@, g3@), r@),
        { ends_cat(s, k, f2, f3, g2, g3) };
    ends_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, l3)))
}

/// Ends of `cat(l1, cat(l2, cat(l3, l4)))`.
pub fn ends_cat4<F1: Fn(&[u32], usize) -> Vec<bool>, F2: Fn(&[u32], usize) -> Vec<bool>, F3: Fn(&[u32], usize) -> Vec<bool>, F4: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(f1, s, l1),
        ends_fn_at(f2, s, l2),
        ends_fn_at(f3, s, l3),
        ends_fn_at(f4, s, l4),
    ensures
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, l4))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let rest = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f2, s, g2@),
            ends_fn_at(f3, s, g3@),
            ends_fn_at(f4, s, g4@),
        ensures
            is_ends(s@, k as int, cat(g2@, cat(g3@, g4@)), r@),
        { ends_cat3(s, k, f2, f3, f4, g2, g3, g4) };
    ends_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, l4))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, l5))))`.
pub fn ends_cat5<F1: Fn(&[u32], usize) -> Vec<bool>, F2: Fn(&[u32], usize) -> Vec<bool>, F3: Fn(&[u32], usize) -> Vec<bool>, F4: Fn(&[u32], usize) -> Vec<bool>, F5: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(f1, s, l1),
        ends_fn_at(f2, s, l2),
        ends_fn_at(f3, s, l3),
        ends_fn_at(f4, s, l4),
        ends_fn_at(f5, s, l5),
    ensures
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, l5)))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let rest = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f2, s, g2@),
            ends_fn_at(f3, s, g3@),
            ends_fn_at(f4, s, g4@),
            ends_fn_at(f5, s, g5@),
        ensures
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, g5@))), r@),
        { ends_cat4(s, k, f2, f3, f4, f5, g2, g3, g4, g5) };
    ends_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, l5)))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, l6)))))`.
pub fn ends_cat6<F1: Fn(&[u32], usize) -> Vec<bool>, F2: Fn(&[u32], usize) -> Vec<bool>, F3: Fn(&[u32], usize) -> Vec<bool>, F4: Fn(&[u32], usize) -> Vec<bool>, F5: Fn(&[u32], usize) -> Vec<bool>, F6: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    f6: &F6,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
    Ghost(l6): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(f1, s, l1),
        ends_fn_at(f2, s, l2),
        ends_fn_at(f3, s, l3),
        ends_fn_at(f4, s, l4),
        ends_fn_at(f5, s, l5),
        ends_fn_at(f6, s, l6),
    ensures
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, l6))))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let g6: Ghost<Lang> = Ghost(l6);
    let rest = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f2, s, g2@),
            ends_fn_at(f3, s, g3@),
            ends_fn_at(f4, s, g4@),
            ends_fn_at(f5, s, g5@),
            ends_fn_at(f6, s, g6@),
        ensures
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, cat(g5@, g6@)))), r@),
        { ends_cat5(s, k, f2, f3, f4, f5, f6, g2, g3, g4, g5, g6) };
    ends_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, cat(l5, l6))))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, l7))))))`.
pub fn ends_cat7<F1: Fn(&[u32], usize) -> Vec<bool>, F2: Fn(&[u32], usize) -> Vec<bool>, F3: Fn(&[u32], usize) -> Vec<bool>, F4: Fn(&[u32], usize) -> Vec<bool>, F5: Fn(&[u32], usize) -> Vec<bool>, F6: Fn(&[u32], usize) -> Vec<bool>, F7: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    f6: &F6,
    f7: &F7,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
    Ghost(l6): Ghost<Lang>,
    Ghost(l7): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(f1, s, l1),
        ends_fn_at(f2, s, l2),
        ends_fn_at(f3, s, l3),
        ends_fn_at(f4, s, l4),
        ends_fn_at(f5, s, l5),
        ends_fn_at(f6, s, l6),
        ends_fn_at(f7, s, l7),
    ensures
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, l7)))))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let g6: Ghost<Lang> = Ghost(l6);
    let g7: Ghost<Lang> = Ghost(l7);
    let rest = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f2, s, g2@),
            ends_fn_at(f3, s, g3@),
            ends_fn_at(f4, s, g4@),
            ends_fn_at(f5, s, g5@),
            ends_fn_at(f6, s, g6@),
            ends_fn_at(f7, s, g7@),
        ensures
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, cat(g5@, cat(g6@, g7@))))), r@),
        { ends_cat6(s, k, f2, f3, f4, f5, f6, f7, g2, g3, g4, g5, g6, g7) };
    ends_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, l7)))))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, l8)))))))`.
pub fn ends_cat8<F1: Fn(&[u32], usize) -> Vec<bool>, F2: Fn(&[u32], usize) -> Vec<bool>, F3: Fn(&[u32], usize) -> Vec<bool>, F4: Fn(&[u32], usize) -> Vec<bool>, F5: Fn(&[u32], usize) -> Vec<bool>, F6: Fn(&[u32], usize) -> Vec<bool>, F7: Fn(&[u32], usize) -> Vec<bool>, F8: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    f6: &F6,
    f7: &F7,
    f8: &F8,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
    Ghost(l6): Ghost<Lang>,
    Ghost(l7): Ghost<Lang>,
    Ghost(l8): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(f1, s, l1),
        ends_fn_at(f2, s, l2),
        ends_fn_at(f3, s, l3),
        ends_fn_at(f4, s, l4),
        ends_fn_at(f5, s, l5),
        ends_fn_at(f6, s, l6),
        ends_fn_at(f7, s, l7),
        ends_fn_at(f8, s, l8),
    ensures
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, l8))))))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let g6: Ghost<Lang> = Ghost(l6);
    let g7: Ghost<Lang> = Ghost(l7);
    let g8: Ghost<Lang> = Ghost(l8);
    let rest = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f2, s, g2@),
            ends_fn_at(f3, s, g3@),
            ends_fn_at(f4, s, g4@),
            ends_fn_at(f5, s, g5@),
            ends_fn_at(f6, s, g6@),
            ends_fn_at(f7, s, g7@),
            ends_fn_at(f8, s, g8@),
        ensures
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, cat(g5@, cat(g6@, cat(g7@, g8@)))))), r@),
        { ends_cat7(s, k, f2, f3, f4, f5, f6, f7, f8, g2, g3, g4, g5, g6, g7, g8) };
    ends_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, l8))))))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, cat(l8, l9))))))))`.
pub fn ends_cat9<F1: Fn(&[u32], usize) -> Vec<bool>, F2: Fn(&[u32], usize) -> Vec<bool>, F3: Fn(&[u32], usize) -> Vec<bool>, F4: Fn(&[u32], usize) -> Vec<bool>, F5: Fn(&[u32], usize) -> Vec<bool>, F6: Fn(&[u32], usize) -> Vec<bool>, F7: Fn(&[u32], usize) -> Vec<bool>, F8: Fn(&[u32], usize) -> Vec<bool>, F9: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    f6: &F6,
    f7: &F7,
    f8: &F8,
    f9: &F9,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
    Ghost(l6): Ghost<Lang>,
    Ghost(l7): Ghost<Lang>,
    Ghost(l8): Ghost<Lang>,
    Ghost(l9): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(f1, s, l1),
        ends_fn_at(f2, s, l2),
        ends_fn_at(f3, s, l3),
        ends_fn_at(f4, s, l4),
        ends_fn_at(f5, s, l5),
        ends_fn_at(f6, s, l6),
        ends_fn_at(f7, s, l7),
        ends_fn_at(f8, s, l8),
        ends_fn_at(f9, s, l9),
    ensures
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, cat(l8, l9)))))))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let g6: Ghost<Lang> = Ghost(l6);
    let g7: Ghost<Lang> = Ghost(l7);
    let g8: Ghost<Lang> = Ghost(l8);
    let g9: Ghost<Lang> = Ghost(l9);
    let rest = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f2, s, g2@),
            ends_fn_at(f3, s, g3@),
            ends_fn_at(f4, s, g4@),
            ends_fn_at(f5, s, g5@),
            ends_fn_at(f6, s, g6@),
            ends_fn_at(f7, s, g7@),
            ends_fn_at(f8, s, g8@),
            ends_fn_at(f9, s, g9@),
        ensures
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, cat(g5@, cat(g6@, cat(g7@, cat(g8@, g9@))))))), r@),
        { ends_cat8(s, k, f2, f3, f4, f5, f6, f7, f8, f9, g2, g3, g4, g5, g6, g7, g8, g9) };
    ends_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, cat(l8, l9)))))))))
}

// --- Tables ---------------------------------------------------------------------------------

/// The ends of `l` from every start position in `s`, computed once: a table that can stand
/// in for `f` as an operand while `s` is the input (see `ends_fn_at`).
pub fn table_of<F: Fn(&[u32], usize) -> Vec<bool>>(s: &[u32], f: &F, Ghost(l): Ghost<Lang>) -> (t:
    Vec<Vec<bool>>)
    requires
        ends_fn_at(f, s, l),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, l, #[trigger] t@[k]@),
{
    let e = no_ends(s);
    let mut t: Vec<Vec<bool>> = Vec::new();
    let mut k: usize = 0;
    while k < e.len()
        invariant
            ends_fn_at(f, s, l),
            e@.len() == s@.len() + 1,
            k <= e@.len(),
            t@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> is_ends(s@, k2, l, #[trigger] t@[k2]@),
        decreases e@.len() - k,
    {
        let r = f(s, k);
        t.push(r);
        k += 1;
    }
    t
}

// --- Tables by windows ----------------------------------------------------------------------

/// The first position at or after `a` that holds `sep`, or the end of `s`.
pub fn next_sep(s: &[u32], a: usize, sep: u32) -> (b: usize)
    requires
        a <= s@.len(),
    ensures
        a <= b <= s@.len(),
        b == s@.len() || s@[b as int] == sep,
        forall|j: int| a <= j < b ==> s@[j] != sep,
{
    let mut b = a;
    while b < s.len() && s[b] != sep
        invariant
            a <= b <= s@.len(),
            forall|j: int| a <= j < b ==> s@[j] != sep,
        decreases s@.len() - b,
    {
        b += 1;
    }
    b
}

/// Ends of `A B` when no string in `A` contains `c` and every string in `B` starts with `c`: the
/// only split is at the first `c` from `k`, so `B` is matched from there alone. (`ends_cat`
/// matches `B` from every end of `A`.)
pub fn ends_cat_sep<FA: Fn(&[u32], usize) -> Vec<bool>, FB: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    fa: &FA,
    fb: &FB,
    Ghost(a): Ghost<Lang>,
    Ghost(b): Ghost<Lang>,
    c: u32,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fa, s, a),
        ends_fn_at(fb, s, b),
        avoids(a, c),
        forall|x: Seq<u32>| #[trigger] b(x) ==> x.len() > 0 && x[0] == c,
    ensures
        is_ends(s@, k as int, cat(a, b), r@),
{
    let e = next_sep(s, k, c);
    let r = if e == s.len() {
        no_ends(s)
    } else {
        let ra = fa(s, k);
        if ra[e] {
            fb(s, e)
        } else {
            no_ends(s)
        }
    };
    proof {
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && cat(a, b)(s@.subrange(k as int, j)))) by {
            if k <= j {
                let x = s@.subrange(k as int, j);
                if cat(a, b)(x) {
                    let i = choose|i: int| 0 <= i <= x.len() && a(x.subrange(0, i)) && b(x.subrange(i, x.len() as int));
                    let y = x.subrange(i, x.len() as int);
                    assert(y[0] == s@[k + i]);
                    assert(free_of(x.subrange(0, i), c));
                    assert forall|q: int| k <= q < k + i implies s@[q] != c by {
                        assert(x.subrange(0, i)[q - k] == s@[q]);
                    }
                    assert(k + i == e);
                    assert(x.subrange(0, i) =~= s@.subrange(k as int, e as int));
                    assert(y =~= s@.subrange(e as int, j));
                }
                if e < s@.len() && r@[j] {
                    assert(e <= j);
                    let i = e - k;
                    assert(x.subrange(0, i) =~= s@.subrange(k as int, e as int));
                    assert(x.subrange(i, x.len() as int) =~= s@.subrange(e as int, j));
                }
            }
        }
    }
    r
}

/// The ends of `l` from `k` in `s`, from its ends from `k - a` in the window `s[a..b]`. No
/// string in `l` contains `sep`, and the window stops at a `sep` or at the end of `s`, so no
/// end lies past the window.
pub fn embed_row(
    s: &[u32],
    a: usize,
    w: &[bool],
    Ghost(b): Ghost<usize>,
    Ghost(k): Ghost<usize>,
    Ghost(l): Ghost<Lang>,
    Ghost(sep): Ghost<u32>,
) -> (r: Vec<bool>)
    requires
        a <= k <= b <= s@.len(),
        b == s@.len() || s@[b as int] == sep,
        avoids(l, sep),
        is_ends(s@.subrange(a as int, b as int), (k - a) as int, l, w@),
    ensures
        is_ends(s@, k as int, l, r@),
{
    let ghost win = s@.subrange(a as int, b as int);
    let mut r = no_ends(s);
    let mut i: usize = 0;
    while i < w.len()
        invariant
            a <= k <= b <= s@.len(),
            w@.len() == b - a + 1,
            i <= w@.len(),
            r@.len() == s@.len() + 1,
            forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j] == if a <= j < a + i { w@[j - a] } else { false }),
        decreases w@.len() - i,
    {
        r.set(a + i, w[i]);
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && l(s@.subrange(k as int, j)))) by {
            if a <= j <= b {
                assert(w@[j - a] <==> ((k - a) <= j - a && l(win.subrange(k - a, j - a))));
                if k <= j {
                    assert(win.subrange(k - a, j - a) =~= s@.subrange(k as int, j));
                }
            } else if j > b && k <= j {
                let x = s@.subrange(k as int, j);
                if l(x) {
                    assert(free_of(x, sep));
                    assert(x[b - k] == s@[b as int]);
                }
            }
        }
    }
    r
}

/// A copy of an ends vector.
pub fn copy_ends_of(v: &[bool]) -> (r: Vec<bool>)
    ensures
        r@ == v@,
{
    vstd::slice::slice_to_vec(v)
}

// --- Linear leaves --------------------------------------------------------------------------
//
// `ends_star` and `ends_whole` are general but cost at least quadratic time per start. The
// leaves below are linear: `[c]*` and `[c]+` are closed under prefixes, so one forward scan
// finds every end, and a whole-string checker for a language whose strings all start with a
// known character need not be tried at a start where that character is absent.

/// Ends of `star(class(p))`, in one forward scan.
pub fn ends_star_class<C: Fn(u32) -> bool>(
    s: &[u32],
    i: usize,
    c: &C,
    Ghost(p): Ghost<spec_fn(u32) -> bool>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        class_fn(c, p),
    ensures
        is_ends(s@, i as int, star(class(p)), r@),
{
    let mut r = no_ends(s);
    r[i] = true;
    let mut j: usize = i;
    while j < s.len() && c(s[j])
        invariant
            i <= j <= s@.len(),
            r@.len() == s@.len() + 1,
            class_fn(c, p),
            forall|q: int| i <= q < j ==> p(#[trigger] s@[q]),
            forall|m: int| 0 <= m <= s@.len() ==> (#[trigger] r@[m] <==> i <= m <= j),
        decreases s@.len() - j,
    {
        r[j + 1] = true;
        j += 1;
    }
    assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (i <= m && star(
        class(p),
    )(s@.subrange(i as int, m)))) by {
        if i <= m {
            let x = s@.subrange(i as int, m);
            lemma_star_class(p, x);
            if m <= j {
                assert forall|q: int| 0 <= q < x.len() implies p(#[trigger] x[q]) by {
                    assert(x[q] == s@[i + q]);
                }
            } else {
                assert(x[j - i] == s@[j as int]);
            }
        }
    }
    r
}

/// Ends of `plus(class(p))`, in one forward scan.
pub fn ends_plus_class<C: Fn(u32) -> bool>(
    s: &[u32],
    i: usize,
    c: &C,
    Ghost(p): Ghost<spec_fn(u32) -> bool>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        class_fn(c, p),
    ensures
        is_ends(s@, i as int, plus(class(p)), r@),
{
    let mut r = ends_star_class(s, i, c, Ghost(p));
    r[i] = false;
    assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (i <= m && plus(
        class(p),
    )(s@.subrange(i as int, m)))) by {
        if i <= m {
            let x = s@.subrange(i as int, m);
            lemma_star_class(p, x);
            lemma_plus_class(p, x);
        }
    }
    r
}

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

/// Ends of a language decided by a whole-string checker `f`, tried only where the input has
/// the character every string of the language starts with.
pub fn ends_whole_from<F: Fn(&[u32]) -> bool>(
    s: &[u32],
    i: usize,
    f: &F,
    Ghost(l): Ghost<Lang>,
    c: u32,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        whole_fn(f, l),
        starts_with(l, c),
    ensures
        is_ends(s@, i as int, l, r@),
{
    if i < s.len() && s[i] == c {
        ends_whole(s, i, f, Ghost(l))
    } else {
        let r = no_ends(s);
        assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (i <= m && l(
            s@.subrange(i as int, m),
        ))) by {
            if i <= m && l(s@.subrange(i as int, m)) {
                assert(s@.subrange(i as int, m)[0] == s@[i as int]);
            }
        }
        r
    }
}

/// Ends of `cat(a, opt(class(p)))`: `a`, optionally followed by one character of `p`,
/// computed from `a`'s ends in one pass.
pub fn ends_cat_opt_class<FA: Fn(&[u32], usize) -> Vec<bool>, C: Fn(u32) -> bool>(
    s: &[u32],
    i: usize,
    fa: &FA,
    Ghost(a): Ghost<Lang>,
    c: &C,
    Ghost(p): Ghost<spec_fn(u32) -> bool>,
) -> (r: Vec<bool>)
    requires
        i <= s@.len(),
        ends_fn_at(fa, s, a),
        class_fn(c, p),
    ensures
        is_ends(s@, i as int, cat(a, opt(class(p))), r@),
{
    let ra = fa(s, i);
    let mut r = no_ends(s);
    let mut j: usize = 0;
    while j < r.len()
        invariant
            r@.len() == ra@.len() == s@.len() + 1,
            j <= r@.len(),
            class_fn(c, p),
            forall|m: int| 0 <= m < j ==> #[trigger] r@[m] == (ra@[m] || (m >= 1 && ra@[m - 1] && p(s@[m - 1]))),
            forall|m: int| j <= m < r@.len() ==> !#[trigger] r@[m],
        decreases r@.len() - j,
    {
        let v = ra[j] || (j >= 1 && ra[j - 1] && c(s[j - 1]));
        r[j] = v;
        j += 1;
    }
    assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (i <= m && cat(a, opt(class(p)))(s@.subrange(i as int, m)))) by {
        if i <= m {
            let x = s@.subrange(i as int, m);
            if cat(a, opt(class(p)))(x) {
                let q = choose|q: int| 0 <= q <= x.len() && a(x.subrange(0, q)) && opt(class(p))(x.subrange(q, x.len() as int));
                assert(x.subrange(0, q) =~= s@.subrange(i as int, i + q));
                if q < x.len() {
                    assert(q == x.len() - 1);
                    assert(x.subrange(q, x.len() as int)[0] == s@[m - 1]);
                } else {
                    assert(x.subrange(0, q) =~= x);
                }
            }
            if ra@[m] {
                assert(x.subrange(0, x.len() as int) =~= x);
                assert(x.subrange(x.len() as int, x.len() as int).len() == 0);
            } else if m >= 1 && ra@[m - 1] && p(s@[m - 1]) {
                let q = x.len() - 1;
                assert(i <= m - 1);
                assert(x.subrange(0, q) =~= s@.subrange(i as int, m - 1));
                assert(x.subrange(q, x.len() as int) =~= seq![s@[m - 1]]);
                assert(class(p)(x.subrange(q, x.len() as int)));
            }
        }
    }
    r
}

} // verus!
