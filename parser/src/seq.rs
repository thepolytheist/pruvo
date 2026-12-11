//! Composition lemmas for the recognizers: how a concatenation `cat(a, b)` from a position splits
//! when the recognizer for `a` has found its one end, or the end of its longest run (decision
//! 0018, section 2). With them, a recognizer for a production written as a chain of `cat`s reads
//! the chain left to right, one part at a time.

#[cfg(verus_only)]
use crate::element::{all_in_class, starts_outside};
#[cfg(verus_only)]
use crate::lex::one_end;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::interp::grammar::{lemma_cat_assoc, lemma_cat_lit_left};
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

} // verus!
