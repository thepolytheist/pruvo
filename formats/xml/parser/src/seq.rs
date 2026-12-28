//! Composition lemmas for the recognizers: how a concatenation `cat(a, b)` from a position splits
//! when the recognizer for `a` has found its one end, or the end of its longest run (decision
//! 0018, section 2). With them, a recognizer for a production written as a chain of `cat`s reads
//! the chain left to right, one part at a time.

#[cfg(verus_only)]
use crate::element::{all_in_class, starts_outside};
#[cfg(verus_only)]
use crate::lex::one_end;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::ends::lemma_star_append;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::{
    lemma_cat_assoc, lemma_cat_lit_left, lemma_cat_lit_right, lemma_plus_class,
};
use vstd::prelude::*;

verus! {

/// `a` from `i` ends at `j` and nowhere else.
pub open spec fn ends_only(a: Lang, t: Seq<u32>, i: int, j: int) -> bool {
    &&& 0 <= i <= j <= t.len()
    &&& a(t.subrange(i, j))
    &&& forall|k: int| i <= k <= t.len() && #[trigger] a(t.subrange(i, k)) ==> k == j
}

/// `a` does not start at `i`.
pub open spec fn ends_none(a: Lang, t: Seq<u32>, i: int) -> bool {
    forall|k: int| i <= k <= t.len() ==> !#[trigger] a(t.subrange(i, k))
}

/// After a part that ends at one place, the rest starts there.
pub proof fn lemma_cat_one(a: Lang, b: Lang, t: Seq<u32>, i: int, j: int, e: int)
    requires
        ends_only(a, t, i, j),
        i <= e <= t.len(),
    ensures
        cat(a, b)(t.subrange(i, e)) == (j <= e && b(t.subrange(j, e))),
{
    let y = t.subrange(i, e);
    if cat(a, b)(y) {
        let q = lemma_mid(a, b, t, i, e);
    }
    if j <= e && b(t.subrange(j, e)) {
        assert(y.subrange(0, j - i) =~= t.subrange(i, j));
        assert(y.subrange(j - i, y.len() as int) =~= t.subrange(j, e));
    }
}

/// Two parts that meet at `k` make their concatenation.
pub proof fn lemma_cat_at(a: Lang, b: Lang, t: Seq<u32>, i: int, k: int, j: int)
    requires
        0 <= i <= k <= j <= t.len(),
        a(t.subrange(i, k)),
        b(t.subrange(k, j)),
    ensures
        cat(a, b)(t.subrange(i, j)),
{
    let y = t.subrange(i, j);
    assert(y.subrange(0, k - i) =~= t.subrange(i, k));
    assert(y.subrange(k - i, y.len() as int) =~= t.subrange(k, j));
}

/// Every string of `a` is one of `b`.
pub open spec fn sub_lang(a: Lang, b: Lang) -> bool {
    forall|w: Seq<u32>| #[trigger] a(w) ==> b(w)
}

/// Concatenation keeps inclusion.
pub proof fn lemma_cat_sub(a1: Lang, a2: Lang, b1: Lang, b2: Lang)
    requires
        sub_lang(a1, a2),
        sub_lang(b1, b2),
    ensures
        sub_lang(cat(a1, b1), cat(a2, b2)),
{
    assert forall|w: Seq<u32>| #[trigger] cat(a1, b1)(w) implies cat(a2, b2)(w) by {
        let i = choose|i: int| 0 <= i <= w.len() && a1(w.subrange(0, i)) && b1(w.subrange(i, w.len() as int));
        assert(a2(w.subrange(0, i)));
    }
}

/// A part of a language that starts outside `c` starts outside it too.
pub proof fn lemma_starts_sub(a: Lang, b: Lang, c: spec_fn(u32) -> bool)
    requires
        sub_lang(a, b),
        starts_outside(b, c),
    ensures
        starts_outside(a, c),
{
    assert forall|w: Seq<u32>| #[trigger] a(w) implies w.len() >= 1 && !c(w[0]) by {
        assert(b(w));
    }
}

/// A part that does not start at `i` leaves nothing for the rest.
pub proof fn lemma_cat_none(a: Lang, b: Lang, t: Seq<u32>, i: int, e: int)
    requires
        ends_none(a, t, i),
        0 <= i <= e <= t.len(),
    ensures
        !cat(a, b)(t.subrange(i, e)),
{
    if cat(a, b)(t.subrange(i, e)) {
        let q = lemma_mid(a, b, t, i, e);
    }
}

/// A run of `c` followed by something that starts outside `c` splits at the end `m` of the
/// longest run of `c` from `i`.
pub proof fn lemma_cat_run(a: Lang, b: Lang, c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, m: int, e: int)
    requires
        all_in_class(a, c),
        starts_outside(b, c),
        0 <= i <= m <= t.len(),
        forall|q: int| i <= q < m ==> c(#[trigger] t[q]),
        m < t.len() ==> !c(t[m]),
        i <= e <= t.len(),
    ensures
        cat(a, b)(t.subrange(i, e)) == (m <= e && a(t.subrange(i, m)) && b(t.subrange(m, e))),
{
    let y = t.subrange(i, e);
    if cat(a, b)(y) {
        let q = lemma_mid(a, b, t, i, e);
        if q > m {
            assert(t.subrange(i, q)[m - i] == t[m]);
        } else if q < m {
            assert(b(t.subrange(q, e)));
            assert(t.subrange(q, e)[0] == t[q]);
        }
    }
    if m <= e && a(t.subrange(i, m)) && b(t.subrange(m, e)) {
        assert(y.subrange(0, m - i) =~= t.subrange(i, m));
        assert(y.subrange(m - i, y.len() as int) =~= t.subrange(m, e));
    }
}

/// A literal head: `cat(lit(u), b)` from `i` is `u` at `i`, then `b`.
pub proof fn lemma_cat_lit(u: Seq<u32>, b: Lang, t: Seq<u32>, i: int, e: int)
    requires
        0 <= i <= e <= t.len(),
    ensures
        cat(lit(u), b)(t.subrange(i, e)) == (i + u.len() <= e && t.subrange(i, i + u.len()) == u && b(
            t.subrange(i + u.len(), e),
        )),
{
    let y = t.subrange(i, e);
    lemma_cat_lit_left(u, b, y);
    if i + u.len() <= e {
        assert(y.subrange(0, u.len() as int) =~= t.subrange(i, i + u.len()));
        assert(y.subrange(u.len() as int, y.len() as int) =~= t.subrange(i + u.len(), e));
    }
}

/// `cat(a, b)` from `i`, when `a` from `i` has one end or none and `b` from there has one end or
/// none: it ends where `b` does.
pub proof fn lemma_cat_ends(a: Lang, b: Lang, t: Seq<u32>, i: int, ra: Option<usize>, rb: Option<usize>)
    requires
        0 <= i <= t.len(),
        one_end(a, t, i, ra),
        ra is Some ==> one_end(b, t, ra->0 as int, rb),
        ra is None ==> rb is None,
    ensures
        one_end(cat(a, b), t, i, rb),
{
    match ra {
        Some(j) => {
            assert(ends_only(a, t, i, j as int));
            assert forall|k: int| i <= k <= t.len() implies #[trigger] cat(a, b)(t.subrange(i, k)) == (match rb {
                Some(e) => k == e,
                None => false,
            }) by {
                lemma_cat_one(a, b, t, i, j as int, k);
            }
            if let Some(e) = rb {
                lemma_cat_one(a, b, t, i, j as int, e as int);
            }
        },
        None => {
            assert forall|k: int| i <= k <= t.len() implies !#[trigger] cat(a, b)(t.subrange(i, k)) by {
                lemma_cat_none(a, b, t, i, k);
            }
        },
    }
}

/// `alt(a, b)` from `i`, when at most one of them starts there.
pub proof fn lemma_alt_ends(a: Lang, b: Lang, t: Seq<u32>, i: int, ra: Option<usize>, rb: Option<usize>)
    requires
        0 <= i <= t.len(),
        one_end(a, t, i, ra),
        one_end(b, t, i, rb),
        ra is None || rb is None,
    ensures
        one_end(alt(a, b), t, i, if ra is Some { ra } else { rb }),
{
}

/// Concatenation is associative, as languages.
pub proof fn lemma_assoc(a: Lang, b: Lang, c: Lang)
    ensures
        cat(cat(a, b), c) == cat(a, cat(b, c)),
{
    assert forall|w: Seq<u32>| #[trigger] cat(cat(a, b), c)(w) == cat(a, cat(b, c))(w) by {
        lemma_cat_assoc(a, b, c, w);
    }
    assert(cat(cat(a, b), c) =~= cat(a, cat(b, c)));
}

/// Concatenation distributes over a choice on its left, as languages.
pub proof fn lemma_cat_alt_eq(x: Lang, y: Lang, z: Lang)
    ensures
        cat(alt(x, y), z) == alt(cat(x, z), cat(y, z)),
{
    assert forall|w: Seq<u32>| #[trigger] cat(alt(x, y), z)(w) == alt(cat(x, z), cat(y, z))(w) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        if cat(alt(x, y), z)(w) {
            let q = lemma_mid(alt(x, y), z, w, 0, w.len() as int);
        }
        if cat(x, z)(w) {
            let q = lemma_mid(x, z, w, 0, w.len() as int);
        }
        if cat(y, z)(w) {
            let q = lemma_mid(y, z, w, 0, w.len() as int);
        }
    }
    assert(cat(alt(x, y), z) =~= alt(cat(x, z), cat(y, z)));
}

/// An optional part on the left: without it, or with it.
pub proof fn lemma_cat_opt_eq(x: Lang, z: Lang)
    ensures
        cat(opt(x), z) == alt(z, cat(x, z)),
{
    assert forall|w: Seq<u32>| #[trigger] cat(opt(x), z)(w) == alt(z, cat(x, z))(w) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        assert(w.subrange(0, 0) =~= Seq::<u32>::empty());
        if cat(opt(x), z)(w) {
            let q = lemma_mid(opt(x), z, w, 0, w.len() as int);
            if q == 0 {
                assert(w.subrange(q, w.len() as int) =~= w);
            }
        }
        if z(w) {
            assert(opt(x)(w.subrange(0, 0)));
        }
        if cat(x, z)(w) {
            let q = lemma_mid(x, z, w, 0, w.len() as int);
        }
    }
    assert(cat(opt(x), z) =~= alt(z, cat(x, z)));
}

/// A concatenation that starts with a literal starts with the literal's first character.
pub proof fn lemma_lit_starts(u: Seq<u32>, b: Lang, c: spec_fn(u32) -> bool)
    requires
        u.len() > 0,
        !c(u[0]),
    ensures
        starts_outside(cat(lit(u), b), c),
{
    assert forall|w: Seq<u32>| #[trigger] cat(lit(u), b)(w) implies w.len() >= 1 && !c(w[0]) by {
        lemma_cat_lit_left(u, b, w);
        assert(w.subrange(0, u.len() as int)[0] == w[0]);
    }
}

// --- White space, then a literal ------------------------------------------------------------------

/// `S? u` from `k`, where `a` is the first non-white-space position from `k` and `u` starts with
/// a non-space: it ends exactly when `u` is at `a`.
pub proof fn lemma_close_lit_at(u: Seq<u32>, t: Seq<u32>, k: int, a: int, e: int)
    requires
        u.len() > 0,
        !space()(u[0]),
        0 <= k <= a <= t.len(),
        k <= e <= t.len(),
        forall|q: int| k <= q < a ==> space()(#[trigger] t[q]),
        a < t.len() ==> !space()(t[a]),
    ensures
        cat(opt(p_s()), lit(u))(t.subrange(k, e)) == (e == a + u.len() && t.subrange(a, e) == u),
{
    let z = t.subrange(k, e);
    lemma_cat_lit_right(opt(p_s()), u, z);
    if u.len() <= z.len() {
        let w = z.subrange(0, z.len() - u.len());
        lemma_plus_class(space(), w);
        assert(z.subrange(z.len() - u.len(), z.len() as int) =~= t.subrange(e - u.len(), e));
        if cat(opt(p_s()), lit(u))(z) {
            assert(t.subrange(e - u.len(), e)[0] == t[e - u.len()]);
            if e - u.len() > a {
                assert(w[a - k] == t[a]);
            } else if e - u.len() < a {
                assert(space()(t[e - u.len()]));
            }
        }
        if e == a + u.len() && t.subrange(a, e) == u {
            assert forall|q: int| 0 <= q < w.len() implies space()(#[trigger] w[q]) by {
                assert(w[q] == t[k + q]);
            }
            assert(opt(p_s())(w));
        }
    }
}

/// `S? u` starts with white space or with `u`'s first character.
pub proof fn lemma_close_lit_starts(u: Seq<u32>, c: spec_fn(u32) -> bool)
    requires
        u.len() > 0,
        !c(u[0]),
        forall|x: u32| #[trigger] space()(x) ==> !c(x),
    ensures
        starts_outside(cat(opt(p_s()), lit(u)), c),
{
    assert forall|w: Seq<u32>| #[trigger] cat(opt(p_s()), lit(u))(w) implies w.len() >= 1 && !c(w[0]) by {
        lemma_cat_lit_right(opt(p_s()), u, w);
        let v = w.subrange(0, w.len() - u.len());
        lemma_plus_class(space(), v);
        if v.len() > 0 {
            assert(v[0] == w[0]);
        } else {
            assert(w.subrange(w.len() - u.len(), w.len() as int)[0] == w[0]);
        }
    }
}

/// `S? u b` starts with white space or with `u`'s first character.
pub proof fn lemma_opt_s_lit_starts(u: Seq<u32>, b: Lang, c: spec_fn(u32) -> bool)
    requires
        u.len() > 0,
        !c(u[0]),
        forall|x: u32| #[trigger] space()(x) ==> !c(x),
    ensures
        starts_outside(cat(opt(p_s()), cat(lit(u), b)), c),
{
    lemma_lit_starts(u, b, c);
    lemma_cat_opt_eq(p_s(), cat(lit(u), b));
    assert forall|w: Seq<u32>| #[trigger] p_s()(w) implies w.len() >= 1 && !c(w[0]) by {
        lemma_plus_class(space(), w);
    }
    lemma_starts_cat(p_s(), cat(lit(u), b), c);
}

/// A concatenation starts where its first part does.
pub proof fn lemma_starts_cat(a: Lang, b: Lang, c: spec_fn(u32) -> bool)
    requires
        starts_outside(a, c),
    ensures
        starts_outside(cat(a, b), c),
{
    assert forall|w: Seq<u32>| #[trigger] cat(a, b)(w) implies w.len() >= 1 && !c(w[0]) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        let q = lemma_mid(a, b, w, 0, w.len() as int);
        assert(w.subrange(0, q)[0] == w[0]);
    }
}

// --- A run of pieces, then a close: `A* Z` --------------------------------------------------------

/// `A* Z`.
pub open spec fn star_then(a: Lang, z: Lang) -> Lang {
    cat(star(a), z)
}

/// A loop reading `A* Z` from `m` has read whole pieces up to `k`, and every match from `m` passes
/// through `k`.
pub open spec fn star_inv(a: Lang, z: Lang, t: Seq<u32>, m: int, k: int) -> bool {
    &&& 0 <= m <= k <= t.len()
    &&& in_star(a, t.subrange(m, k))
    &&& forall|e: int| k <= e <= t.len() && #[trigger] star_then(a, z)(t.subrange(m, e)) ==> star_then(a, z)(
        t.subrange(k, e),
    )
    &&& forall|e: int| m <= e < k ==> !#[trigger] star_then(a, z)(t.subrange(m, e))
}

/// The first piece of a non-empty run of `A`.
pub proof fn lemma_star_first(a: Lang, s: Seq<u32>) -> (p: int)
    requires
        in_star(a, s),
        s.len() > 0,
    ensures
        1 <= p <= s.len(),
        a(s.subrange(0, p)),
        in_star(a, s.subrange(p, s.len() as int)),
{
    choose|p: int| 1 <= p <= s.len() && #[trigger] a(s.subrange(0, p)) && in_star(a, s.subrange(p, s.len() as int))
}

/// `A* Z` from `k` is `Z`, or a piece of `A` and then `A* Z` again.
pub proof fn lemma_star_split(a: Lang, z: Lang, t: Seq<u32>, k: int, e: int) -> (p: int)
    requires
        0 <= k <= e <= t.len(),
        star_then(a, z)(t.subrange(k, e)),
    ensures
        z(t.subrange(k, e)) || (k < p <= e && a(t.subrange(k, p)) && star_then(a, z)(t.subrange(p, e))),
{
    let q = lemma_mid(star(a), z, t, k, e);
    if q == k {
        assert(t.subrange(k, e) =~= t.subrange(q, e));
        e
    } else {
        let u = t.subrange(k, q);
        let p1 = lemma_star_first(a, u);
        assert(u.subrange(0, p1) =~= t.subrange(k, k + p1));
        let rest = u.subrange(p1, u.len() as int);
        assert(rest =~= t.subrange(k + p1, q));
        let w = t.subrange(k + p1, e);
        assert(w.subrange(0, q - k - p1) =~= rest);
        assert(w.subrange(q - k - p1, w.len() as int) =~= t.subrange(q, e));
        assert(star_then(a, z)(w));
        k + p1
    }
}

/// `A* Z` starts where `A` and `Z` both start outside `c`.
pub proof fn lemma_star_then_starts(a: Lang, z: Lang, c: spec_fn(u32) -> bool)
    requires
        starts_outside(a, c),
        starts_outside(z, c),
    ensures
        starts_outside(star_then(a, z), c),
{
    assert forall|w: Seq<u32>| #[trigger] star_then(a, z)(w) implies w.len() >= 1 && !c(w[0]) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        let p = lemma_star_split(a, z, w, 0, w.len() as int);
        if !z(w) {
            assert(w.subrange(0, p)[0] == w[0]);
        }
    }
}

/// The loop starts with nothing read.
pub proof fn lemma_star_start(a: Lang, z: Lang, t: Seq<u32>, m: int)
    requires
        0 <= m <= t.len(),
    ensures
        star_inv(a, z, t, m, m),
{
    assert(t.subrange(m, m).len() == 0);
}

/// The loop reads one more piece, from `k` to `p`: `Z` does not start at `k`, and no other piece
/// from `k` is followed by a match.
pub proof fn lemma_star_advance(a: Lang, z: Lang, t: Seq<u32>, m: int, k: int, p: int)
    requires
        star_inv(a, z, t, m, k),
        k < p <= t.len(),
        a(t.subrange(k, p)),
        ends_none(z, t, k),
        forall|p2: int, e: int|
            #![trigger a(t.subrange(k, p2)), star_then(a, z)(t.subrange(p2, e))]
            k < p2 <= e <= t.len() && a(t.subrange(k, p2)) && star_then(a, z)(t.subrange(p2, e)) ==> p2 == p,
    ensures
        star_inv(a, z, t, m, p),
{
    lemma_star_append(a, t.subrange(m, k), t.subrange(k, p));
    assert(t.subrange(m, k) + t.subrange(k, p) =~= t.subrange(m, p));
    assert forall|e: int| p <= e <= t.len() && #[trigger] star_then(a, z)(t.subrange(m, e)) implies star_then(a, z)(
        t.subrange(p, e),
    ) by {
        let p2 = lemma_star_split(a, z, t, k, e);
    }
    assert forall|e: int| m <= e < p implies !#[trigger] star_then(a, z)(t.subrange(m, e)) by {
        if e >= k && star_then(a, z)(t.subrange(m, e)) {
            let p2 = lemma_star_split(a, z, t, k, e);
        }
    }
}

/// The loop stops at `k`, where no piece starts: `A* Z` from `m` ends where `Z` from `k` does.
pub proof fn lemma_star_close(a: Lang, z: Lang, t: Seq<u32>, m: int, k: int, rz: Option<usize>)
    requires
        star_inv(a, z, t, m, k),
        one_end(z, t, k, rz),
        ends_none(a, t, k),
    ensures
        one_end(star_then(a, z), t, m, rz),
{
    assert forall|e: int| m <= e <= t.len() && #[trigger] star_then(a, z)(t.subrange(m, e)) implies (match rz {
        Some(f) => e == f,
        None => false,
    }) by {
        let p2 = lemma_star_split(a, z, t, k, e);
    }
    if let Some(f) = rz {
        let y = t.subrange(m, f as int);
        assert(y.subrange(0, k - m) =~= t.subrange(m, k));
        assert(y.subrange(k - m, y.len() as int) =~= t.subrange(k, f as int));
        assert(star_then(a, z)(y));
    }
}

/// `l1` from `i` is `l2` from `n`: it ends where `l2` does.
pub proof fn lemma_one_end_from(l1: Lang, l2: Lang, t: Seq<u32>, i: int, n: int, r: Option<usize>)
    requires
        0 <= i <= n <= t.len(),
        forall|e: int| i <= e <= t.len() ==> #[trigger] l1(t.subrange(i, e)) == (n <= e && l2(t.subrange(n, e))),
        one_end(l2, t, n, r),
    ensures
        one_end(l1, t, i, r),
{
    if let Some(f) = r {
        assert(l1(t.subrange(i, f as int)));
    }
}

/// `A* Z` from `q` inside a run of `c` that ends at `p`, where every piece of `A` that starts in
/// the run stays in it and `Z` starts outside `c`: the match passes through `p`.
pub proof fn lemma_star_skip(a: Lang, z: Lang, c: spec_fn(u32) -> bool, t: Seq<u32>, q: int, p: int, e: int)
    requires
        0 <= q <= p <= t.len(),
        q <= e <= t.len(),
        forall|r: int| q <= r < p ==> c(#[trigger] t[r]),
        forall|r: int, x: int| q <= r < p && r <= x <= t.len() && #[trigger] a(t.subrange(r, x)) ==> x <= p,
        starts_outside(z, c),
        star_then(a, z)(t.subrange(q, e)),
    ensures
        p <= e,
        star_then(a, z)(t.subrange(p, e)),
    decreases p - q,
{
    if q < p {
        let p2 = lemma_star_split(a, z, t, q, e);
        if z(t.subrange(q, e)) {
            assert(t.subrange(q, e)[0] == t[q]);
        } else {
            lemma_star_skip(a, z, c, t, p2, p, e);
        }
    }
}

/// The loop reads a whole run of `c` from `k` to `p` as pieces of `A`; pieces that start in the
/// run stay in it, and `Z` starts outside `c`.
pub proof fn lemma_star_advance_run(a: Lang, z: Lang, c: spec_fn(u32) -> bool, t: Seq<u32>, m: int, k: int, p: int)
    requires
        star_inv(a, z, t, m, k),
        k < p <= t.len(),
        a(t.subrange(k, p)),
        forall|r: int| k <= r < p ==> c(#[trigger] t[r]),
        forall|r: int, x: int| k <= r < p && r <= x <= t.len() && #[trigger] a(t.subrange(r, x)) ==> x <= p,
        starts_outside(z, c),
    ensures
        star_inv(a, z, t, m, p),
{
    lemma_star_append(a, t.subrange(m, k), t.subrange(k, p));
    assert(t.subrange(m, k) + t.subrange(k, p) =~= t.subrange(m, p));
    assert forall|e: int| p <= e <= t.len() && #[trigger] star_then(a, z)(t.subrange(m, e)) implies star_then(a, z)(
        t.subrange(p, e),
    ) by {
        lemma_star_skip(a, z, c, t, k, p, e);
    }
    assert forall|e: int| m <= e < p implies !#[trigger] star_then(a, z)(t.subrange(m, e)) by {
        if e >= k && star_then(a, z)(t.subrange(m, e)) {
            lemma_star_skip(a, z, c, t, k, p, e);
        }
    }
}

/// A literal head fixes the characters there.
pub proof fn lemma_lit_char(u: Seq<u32>, b: Lang, t: Seq<u32>, k: int, e: int, i: int)
    requires
        0 <= k <= e <= t.len(),
        0 <= i < u.len(),
        cat(lit(u), b)(t.subrange(k, e)),
    ensures
        k + i < t.len(),
        t[k + i] == u[i],
{
    lemma_cat_lit(u, b, t, k, e);
    assert(t.subrange(k, k + u.len())[i] == t[k + i]);
}

// --- Runs of pieces alone: `A*` ------------------------------------------------------------------

/// Every run of `A` from `k` that ends at or after `j` passes through `j`.
pub open spec fn star_pass(a: Lang, t: Seq<u32>, k: int, j: int) -> bool {
    forall|e: int| j <= e <= t.len() && #[trigger] in_star(a, t.subrange(k, e)) ==> in_star(a, t.subrange(j, e))
}

/// The first piece of a non-empty run of `A` from `j`.
pub proof fn lemma_in_star_first(a: Lang, t: Seq<u32>, j: int, e: int) -> (p: int)
    requires
        0 <= j < e <= t.len(),
        in_star(a, t.subrange(j, e)),
    ensures
        j < p <= e,
        a(t.subrange(j, p)),
        in_star(a, t.subrange(p, e)),
{
    let u = t.subrange(j, e);
    let p1 = lemma_star_first(a, u);
    assert(u.subrange(0, p1) =~= t.subrange(j, j + p1));
    assert(u.subrange(p1, u.len() as int) =~= t.subrange(j + p1, e));
    j + p1
}

/// A run of `A` from `q` passes through `p` when no piece that starts in `[q, p)` crosses `p`.
pub proof fn lemma_in_star_skip(a: Lang, t: Seq<u32>, q: int, p: int, e: int)
    requires
        0 <= q <= p <= e <= t.len(),
        forall|r: int, x: int| q <= r < p && r <= x <= t.len() && #[trigger] a(t.subrange(r, x)) ==> x <= p,
        in_star(a, t.subrange(q, e)),
    ensures
        in_star(a, t.subrange(p, e)),
    decreases p - q,
{
    if q < p {
        let p2 = lemma_in_star_first(a, t, q, e);
        lemma_in_star_skip(a, t, p2, p, e);
    }
}

/// The start: every run from `k` passes through `k`.
pub proof fn lemma_star_pass_start(a: Lang, t: Seq<u32>, k: int)
    ensures
        star_pass(a, t, k, k),
{
}

/// Past one piece that ends only at `p`.
pub proof fn lemma_star_pass_one(a: Lang, t: Seq<u32>, k: int, j: int, p: int)
    requires
        star_pass(a, t, k, j),
        0 <= j < p <= t.len(),
        forall|x: int| j <= x <= t.len() && #[trigger] a(t.subrange(j, x)) ==> x == p,
    ensures
        star_pass(a, t, k, p),
{
    assert forall|e: int| p <= e <= t.len() && #[trigger] in_star(a, t.subrange(k, e)) implies in_star(
        a,
        t.subrange(p, e),
    ) by {
        let p2 = lemma_in_star_first(a, t, j, e);
    }
}

/// Past `p`, when no piece that starts in `[j, p)` crosses `p`.
pub proof fn lemma_star_pass_run(a: Lang, t: Seq<u32>, k: int, j: int, p: int)
    requires
        star_pass(a, t, k, j),
        0 <= j <= p <= t.len(),
        forall|r: int, x: int| j <= r < p && r <= x <= t.len() && #[trigger] a(t.subrange(r, x)) ==> x <= p,
    ensures
        star_pass(a, t, k, p),
{
    assert forall|e: int| p <= e <= t.len() && #[trigger] in_star(a, t.subrange(k, e)) implies in_star(
        a,
        t.subrange(p, e),
    ) by {
        lemma_in_star_skip(a, t, j, p, e);
    }
}

// --- Inclusion of languages ---------------------------------------------------------------------

/// A run of `a` is a run of `b` when every piece of `a` is one of `b`.
pub proof fn lemma_star_sub(a: Lang, b: Lang, s: Seq<u32>)
    requires
        sub_lang(a, b),
        in_star(a, s),
    ensures
        in_star(b, s),
    decreases s.len(),
{
    if s.len() > 0 {
        let i = choose|i: int| 1 <= i <= s.len() && #[trigger] a(s.subrange(0, i)) && in_star(a, s.subrange(i, s.len() as int));
        lemma_star_sub(a, b, s.subrange(i, s.len() as int));
        assert(b(s.subrange(0, i)));
    }
}

/// Content keeps inclusion of its elements.
pub proof fn lemma_content_with_sub(e1: Lang, e2: Lang)
    requires
        sub_lang(e1, e2),
    ensures
        sub_lang(pruvo_xml_spec::element::content_with(e1), pruvo_xml_spec::element::content_with(e2)),
{
    let cd = opt(pruvo_xml_spec::chardata::p_char_data());
    assert(sub_lang(pruvo_xml_spec::interp::content::item_with(e1), pruvo_xml_spec::interp::content::item_with(e2)));
    assert(sub_lang(cd, cd));
    lemma_cat_sub(pruvo_xml_spec::interp::content::item_with(e1), pruvo_xml_spec::interp::content::item_with(e2), cd, cd);
    assert forall|w: Seq<u32>| #[trigger] star(cat(pruvo_xml_spec::interp::content::item_with(e1), cd))(w) implies star(cat(pruvo_xml_spec::interp::content::item_with(e2), cd))(w) by {
        lemma_star_sub(cat(pruvo_xml_spec::interp::content::item_with(e1), cd), cat(pruvo_xml_spec::interp::content::item_with(e2), cd), w);
    }
    lemma_cat_sub(cd, cd, star(cat(pruvo_xml_spec::interp::content::item_with(e1), cd)), star(cat(pruvo_xml_spec::interp::content::item_with(e2), cd)));
}

} // verus!
