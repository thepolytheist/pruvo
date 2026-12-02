//! Where a match ends: the languages of the internal subset's declarations end at one place.
//!
//! `det2(a, b, f)` says that a string of `a` and a string of `b` that start at the same position
//! and are each followed by a string of `f` end at the same position; `det(l, f)` is
//! `det2(l, l, f)`. The lemmas below build it production by production (`cat`, `alt`, `opt`,
//! `star`, runs of a character class, delimited strings), so that every [29] `markupdecl` ends
//! at one place, whatever follows it (`lemma_markupdecl_det`). So in a run of declarations and
//! white space the declarations' boundaries are the same however it is split, though the white
//! space between them can split into different `S` items (`lemma_aligned`; decision 0007, the
//! bound on the reading's fuel).

#[cfg(verus_only)]
use crate::attlist::*;
#[cfg(verus_only)]
use crate::cdata::any_char;
#[cfg(verus_only)]
use crate::comment::*;
#[cfg(verus_only)]
use crate::common::*;
#[cfg(verus_only)]
use crate::dtd::p_markupdecl;
#[cfg(verus_only)]
use crate::element_decl::*;
#[cfg(verus_only)]
use crate::entity_decl::*;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::entities::{lemma_cat_in, lemma_mid, lemma_ref_no_quote};
#[cfg(verus_only)]
use crate::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use crate::interp::grammar::lemma_star_class;
#[cfg(verus_only)]
use crate::names::*;
#[cfg(verus_only)]
use crate::notation::*;
#[cfg(verus_only)]
use crate::pi::*;
#[cfg(verus_only)]
use crate::references::{p_pe_reference, p_reference};
use vstd::prelude::*;

verus! {

// --- Definitions --------------------------------------------------------------------------------

/// A string of `f` starts at `j` in `s`.
pub open spec fn starts(f: Lang, s: Seq<u32>, j: int) -> bool {
    exists|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e))
}

/// A string of `a` and a string of `b` that start at the same position of any `s`, each followed
/// by a string of `f`, end at the same position.
#[verifier::opaque]
pub open spec fn det2(a: Lang, b: Lang, f: Lang) -> bool {
    forall|s: Seq<u32>, i: int, j: int, k: int|
        #![trigger a(s.subrange(i, j)), b(s.subrange(i, k)), starts(f, s, j), starts(f, s, k)]
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j)) && b(s.subrange(i, k)) && starts(f, s, j)
            && starts(f, s, k) ==> j == k
}

/// `l` ends at one place when followed by `f`.
pub open spec fn det(l: Lang, f: Lang) -> bool {
    det2(l, l, f)
}

/// Any string.
pub open spec fn anything() -> Lang {
    |t: Seq<u32>| true
}

/// Every string of `l` is a run of characters in `c` (possibly empty).
pub open spec fn run_of(l: Lang, c: spec_fn(u32) -> bool) -> bool {
    forall|t: Seq<u32>, q: int| l(t) && 0 <= q < t.len() ==> c(#[trigger] t[q])
}

/// Every string of `l` has white space up to a character in `p` (not white space).
pub open spec fn ws_then(l: Lang, p: spec_fn(u32) -> bool) -> bool {
    forall|t: Seq<u32>| #[trigger] l(t) ==> exists|r: int| ws_at(t, r) && p(t[r])
}

/// `t` is white space up to `r`, then a character that is not.
pub open spec fn ws_at(t: Seq<u32>, r: int) -> bool {
    &&& 0 <= r < t.len()
    &&& forall|q: int| 0 <= q < r ==> space()(#[trigger] t[q])
    &&& !space()(t[r])
}

/// No string of `l` has `c` anywhere but its last character, which is `c`; strings of two
/// or more may also start with `c` (a delimited string).
pub open spec fn ends_with_only(l: Lang, c: u32) -> bool {
    forall|t: Seq<u32>| #[trigger] l(t) ==> t.len() >= 1 && t[t.len() - 1] == c && forall|q: int| 0 < q < t.len() - 1 ==> t[q] != c
}

// --- Using `det2` -------------------------------------------------------------------------------

pub proof fn lemma_det2(a: Lang, b: Lang, f: Lang, s: Seq<u32>, i: int, j: int, k: int)
    requires
        det2(a, b, f),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        a(s.subrange(i, j)),
        b(s.subrange(i, k)),
        starts(f, s, j),
        starts(f, s, k),
    ensures
        j == k,
{
    reveal(det2);
}

/// `det2` is symmetric.
pub proof fn lemma_det2_sym(a: Lang, b: Lang, f: Lang)
    requires
        det2(a, b, f),
    ensures
        det2(b, a, f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && b(s.subrange(i, j)) && a(s.subrange(i, k)) && starts(f, s, j)
            && starts(f, s, k) implies j == k by {
        lemma_det2(a, b, f, s, i, k, j);
    }
}

/// A string of `f` at `e`.
pub proof fn lemma_starts(f: Lang, s: Seq<u32>, j: int, e: int)
    requires
        0 <= j <= e <= s.len(),
        f(s.subrange(j, e)),
    ensures
        starts(f, s, j),
{
}

/// A follower made of `b` then `f`.
proof fn lemma_starts_cat(b: Lang, f: Lang, s: Seq<u32>, m: int, j: int)
    requires
        0 <= m <= j <= s.len(),
        b(s.subrange(m, j)),
        starts(f, s, j),
    ensures
        starts(cat(b, f), s, m),
{
    let e = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
    lemma_cat_in(b, f, s, m, j, e);
    lemma_starts(cat(b, f), s, m, e);
}

// --- Combinators --------------------------------------------------------------------------------

/// `a b` ends at one place when `a` does before `b f`, and `b` does before `f`.
pub proof fn lemma_det2_cat(a1: Lang, a2: Lang, b1: Lang, b2: Lang, f: Lang)
    requires
        det2(a1, a2, alt(cat(b1, f), cat(b2, f))),
        det2(b1, b2, f),
    ensures
        det2(cat(a1, b1), cat(a2, b2), f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && cat(a1, b1)(s.subrange(i, j)) && cat(a2, b2)(s.subrange(i, k))
            && starts(f, s, j) && starts(f, s, k) implies j == k by {
        let m1 = lemma_mid(a1, b1, s, i, j);
        let m2 = lemma_mid(a2, b2, s, i, k);
        lemma_starts_cat(b1, f, s, m1, j);
        lemma_starts_cat(b2, f, s, m2, k);
        lemma_starts_alt(cat(b1, f), cat(b2, f), s, m1);
        lemma_starts_alt(cat(b1, f), cat(b2, f), s, m2);
        lemma_det2(a1, a2, alt(cat(b1, f), cat(b2, f)), s, i, m1, m2);
        lemma_det2(b1, b2, f, s, m1, j, k);
    }
}

/// `det2` of an `alt` follower gives `det2` of either part.
proof fn lemma_starts_alt(f: Lang, g: Lang, s: Seq<u32>, j: int)
    ensures
        starts(f, s, j) ==> starts(alt(f, g), s, j),
        starts(g, s, j) ==> starts(alt(f, g), s, j),
{
    if starts(f, s, j) {
        let e = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
        assert(alt(f, g)(s.subrange(j, e)));
    }
    if starts(g, s, j) {
        let e = choose|e: int| j <= e <= s.len() && #[trigger] g(s.subrange(j, e));
        assert(alt(f, g)(s.subrange(j, e)));
    }
}

/// `det` of `a b` from `det` of its parts.
pub proof fn lemma_det_cat(a: Lang, b: Lang, f: Lang)
    requires
        det(a, cat(b, f)),
        det(b, f),
    ensures
        det(cat(a, b), f),
{
    lemma_det2_follower(a, a, alt(cat(b, f), cat(b, f)), cat(b, f));
    lemma_det2_cat(a, a, b, b, f);
}

/// A follower that starts wherever another one does can replace it.
pub proof fn lemma_det2_follower(a: Lang, b: Lang, f: Lang, g: Lang)
    requires
        det2(a, b, g),
        forall|t: Seq<u32>| #[trigger] f(t) ==> g(t),
    ensures
        det2(a, b, f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j)) && b(s.subrange(i, k)) && starts(f, s, j)
            && starts(f, s, k) implies j == k by {
        let e1 = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
        let e2 = choose|e: int| k <= e <= s.len() && #[trigger] f(s.subrange(k, e));
        lemma_starts(g, s, j, e1);
        lemma_starts(g, s, k, e2);
        lemma_det2(a, b, g, s, i, j, k);
    }
}

/// `det2` of `alt`s from `det2` of the parts.
pub proof fn lemma_det2_alt_left(a: Lang, b: Lang, c: Lang, f: Lang)
    requires
        det2(a, c, f),
        det2(b, c, f),
    ensures
        det2(alt(a, b), c, f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && alt(a, b)(s.subrange(i, j)) && c(s.subrange(i, k)) && starts(f, s, j)
            && starts(f, s, k) implies j == k by {
        if a(s.subrange(i, j)) {
            lemma_det2(a, c, f, s, i, j, k);
        } else {
            lemma_det2(b, c, f, s, i, j, k);
        }
    }
}

/// `det` of `alt(a, b)` from `det` of each and `det2` between them.
pub proof fn lemma_det_alt(a: Lang, b: Lang, f: Lang)
    requires
        det(a, f),
        det(b, f),
        det2(a, b, f),
    ensures
        det(alt(a, b), f),
{
    lemma_det2_sym(a, b, f);
    lemma_det2_alt_left(a, b, a, f);
    lemma_det2_alt_left(a, b, b, f);
    lemma_det2_sym(alt(a, b), a, f);
    lemma_det2_sym(alt(a, b), b, f);
    lemma_det2_alt_left(a, b, alt(a, b), f);
}

/// A literal ends at one place.
pub proof fn lemma_det_lit(t: Seq<u32>, f: Lang)
    ensures
        det(lit(t), f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && lit(t)(s.subrange(i, j)) && lit(t)(s.subrange(i, k)) && starts(
            f,
            s,
            j,
        ) && starts(f, s, k) implies j == k by {
        assert(s.subrange(i, j).len() == t.len());
        assert(s.subrange(i, k).len() == t.len());
    }
}

/// A run of characters in `c` followed by a string that starts with a character not in `c`
/// ends at one place.
pub proof fn lemma_det_run(a: Lang, b: Lang, c: spec_fn(u32) -> bool, f: Lang)
    requires
        run_of(a, c),
        run_of(b, c),
        forall|t: Seq<u32>| #[trigger] f(t) ==> t.len() > 0 && !c(t[0]),
    ensures
        det2(a, b, f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j)) && b(s.subrange(i, k)) && starts(f, s, j)
            && starts(f, s, k) implies j == k by {
        let e1 = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
        let e2 = choose|e: int| k <= e <= s.len() && #[trigger] f(s.subrange(k, e));
        assert(s.subrange(j, e1)[0] == s[j]);
        assert(s.subrange(k, e2)[0] == s[k]);
        if j < k {
            assert(c(s.subrange(i, k)[j - i]));
        }
        if k < j {
            assert(c(s.subrange(i, j)[k - i]));
        }
    }
}

/// A string whose last character `c` appears nowhere else but possibly first, two characters or
/// more, ends at one place.
pub proof fn lemma_det_ends_with(a: Lang, c: u32, f: Lang)
    requires
        ends_with_only(a, c),
        forall|t: Seq<u32>| #[trigger] a(t) ==> t.len() >= 2,
    ensures
        det(a, f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j)) && a(s.subrange(i, k)) && starts(f, s, j)
            && starts(f, s, k) implies j == k by {
        let u = s.subrange(i, j);
        let v = s.subrange(i, k);
        if j < k {
            assert(u[u.len() - 1] == c);
            assert(v[j - 1 - i] == u[j - 1 - i]);
        }
        if k < j {
            assert(v[v.len() - 1] == c);
            assert(u[k - 1 - i] == v[k - 1 - i]);
        }
    }
}

/// Strings of `a` and `b` cannot start at the same position when, after white space, one has a
/// character in `p` and the other one in `q`, and no character is in both.
pub proof fn lemma_excl(a: Lang, b: Lang, p: spec_fn(u32) -> bool, q: spec_fn(u32) -> bool, s: Seq<u32>, i: int, j: int, k: int)
    requires
        ws_then(a, p),
        ws_then(b, q),
        forall|c: u32| !(#[trigger] p(c) && q(c)),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        a(s.subrange(i, j)),
        b(s.subrange(i, k)),
    ensures
        false,
{
    let u = s.subrange(i, j);
    let v = s.subrange(i, k);
    let r1 = choose|r: int| ws_at(u, r) && p(u[r]);
    let r2 = choose|r: int| ws_at(v, r) && q(v[r]);
    if r1 < r2 {
        assert(space()(v[r1]));
        assert(u[r1] == v[r1]);
    } else if r2 < r1 {
        assert(space()(u[r2]));
        assert(u[r2] == v[r2]);
    } else {
        assert(u[r1] == v[r2]);
    }
}

/// No string of `a` starts where a string of `f` does.
#[verifier::opaque]
pub open spec fn excl(a: Lang, f: Lang) -> bool {
    forall|s: Seq<u32>, i: int, j: int, e: int|
        #![trigger a(s.subrange(i, j)), f(s.subrange(i, e))]
        0 <= i <= j <= s.len() && i <= e <= s.len() && a(s.subrange(i, j)) && f(s.subrange(i, e)) ==> false
}

pub proof fn lemma_excl_use(a: Lang, f: Lang, s: Seq<u32>, i: int, j: int, e: int)
    requires
        excl(a, f),
        0 <= i <= j <= s.len(),
        i <= e <= s.len(),
        a(s.subrange(i, j)),
        f(s.subrange(i, e)),
    ensures
        false,
{
    reveal(excl);
}

/// `excl` from disjoint first characters after white space.
pub proof fn lemma_excl_ws(a: Lang, f: Lang, p: spec_fn(u32) -> bool, q: spec_fn(u32) -> bool)
    requires
        ws_then(a, p),
        ws_then(f, q),
        forall|c: u32| !(#[trigger] p(c) && q(c)),
    ensures
        excl(a, f),
{
    reveal(excl);
    assert forall|s: Seq<u32>, i: int, j: int, e: int|
        0 <= i <= j <= s.len() && i <= e <= s.len() && a(s.subrange(i, j)) && f(s.subrange(i, e)) implies false by {
        lemma_excl(a, f, p, q, s, i, j, e);
    }
}

/// `opt(a)` ends at one place when `a` does and cannot start where `f` does.
pub proof fn lemma_det_opt(a: Lang, f: Lang)
    requires
        det(a, f),
        excl(a, f),
    ensures
        det(opt(a), f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && opt(a)(s.subrange(i, j)) && opt(a)(s.subrange(i, k)) && starts(
            f,
            s,
            j,
        ) && starts(f, s, k) implies j == k by {
        let u = s.subrange(i, j);
        let v = s.subrange(i, k);
        if u.len() == 0 && v.len() == 0 {
        } else if u.len() == 0 {
            let e = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
            lemma_excl_use(a, f, s, i, k, e);
        } else if v.len() == 0 {
            let e = choose|e: int| k <= e <= s.len() && #[trigger] f(s.subrange(k, e));
            lemma_excl_use(a, f, s, i, j, e);
        } else {
            lemma_det2(a, a, f, s, i, j, k);
        }
    }
}

/// The induction of `lemma_det_star`.
proof fn lemma_det_star_at(a: Lang, f: Lang, s: Seq<u32>, i: int, j: int, k: int)
    requires
        det(a, cat(star(a), f)),
        excl(a, f),
        0 <= i <= j <= s.len(),
        i <= k <= s.len(),
        in_star(a, s.subrange(i, j)),
        in_star(a, s.subrange(i, k)),
        starts(f, s, j),
        starts(f, s, k),
    ensures
        j == k,
    decreases j - i + k - i,
{
    let u = s.subrange(i, j);
    let v = s.subrange(i, k);
    if u.len() == 0 && v.len() == 0 {
    } else if u.len() == 0 {
        let m = choose|m: int| 1 <= m <= v.len() && #[trigger] a(v.subrange(0, m)) && in_star(a, v.subrange(m, v.len() as int));
        assert(v.subrange(0, m) =~= s.subrange(i, i + m));
        let e = choose|e: int| j <= e <= s.len() && #[trigger] f(s.subrange(j, e));
        lemma_excl_use(a, f, s, i, i + m, e);
    } else if v.len() == 0 {
        let m = choose|m: int| 1 <= m <= u.len() && #[trigger] a(u.subrange(0, m)) && in_star(a, u.subrange(m, u.len() as int));
        assert(u.subrange(0, m) =~= s.subrange(i, i + m));
        let e = choose|e: int| k <= e <= s.len() && #[trigger] f(s.subrange(k, e));
        lemma_excl_use(a, f, s, i, i + m, e);
    } else {
        let m1 = choose|m: int| 1 <= m <= u.len() && #[trigger] a(u.subrange(0, m)) && in_star(a, u.subrange(m, u.len() as int));
        let m2 = choose|m: int| 1 <= m <= v.len() && #[trigger] a(v.subrange(0, m)) && in_star(a, v.subrange(m, v.len() as int));
        assert(u.subrange(0, m1) =~= s.subrange(i, i + m1));
        assert(v.subrange(0, m2) =~= s.subrange(i, i + m2));
        assert(u.subrange(m1, u.len() as int) =~= s.subrange(i + m1, j));
        assert(v.subrange(m2, v.len() as int) =~= s.subrange(i + m2, k));
        assert(star(a)(s.subrange(i + m1, j)));
        assert(star(a)(s.subrange(i + m2, k)));
        lemma_starts_cat(star(a), f, s, i + m1, j);
        lemma_starts_cat(star(a), f, s, i + m2, k);
        lemma_det2(a, a, cat(star(a), f), s, i, i + m1, i + m2);
        lemma_det_star_at(a, f, s, i + m1, j, k);
    }
}

/// `star(a)` ends at one place when each `a` does before the rest, and `a` cannot start where
/// `f` does.
pub proof fn lemma_det_star(a: Lang, f: Lang)
    requires
        det(a, cat(star(a), f)),
        excl(a, f),
    ensures
        det(star(a), f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && star(a)(s.subrange(i, j)) && star(a)(s.subrange(i, k)) && starts(
            f,
            s,
            j,
        ) && starts(f, s, k) implies j == k by {
        lemma_det_star_at(a, f, s, i, j, k);
    }
}

// --- A character that occurs only last ----------------------------------------------------------

/// No string of `l` contains `c`.
pub open spec fn nochar(l: Lang, c: u32) -> bool {
    forall|t: Seq<u32>, q: int| #![trigger l(t), t[q]] l(t) && 0 <= q < t.len() ==> t[q] != c
}

/// Every string of `l` ends with `c` and has no other `c`.
pub open spec fn only_last(l: Lang, c: u32) -> bool {
    forall|t: Seq<u32>| #[trigger] l(t) ==> t.len() >= 1 && t[t.len() - 1] == c && forall|q: int| 0 <= q < t.len() - 1 ==> t[q] != c
}

pub proof fn lemma_nochar_cat(a: Lang, b: Lang, c: u32)
    requires
        nochar(a, c),
        nochar(b, c),
    ensures
        nochar(cat(a, b), c),
{
    assert forall|t: Seq<u32>, q: int| cat(a, b)(t) && 0 <= q < t.len() implies t[q] != c by {
        let m = choose|m: int| 0 <= m <= t.len() && a(t.subrange(0, m)) && b(t.subrange(m, t.len() as int));
        if q < m {
            assert(t.subrange(0, m)[q] == t[q]);
        } else {
            assert(t.subrange(m, t.len() as int)[q - m] == t[q]);
        }
    }
}

pub proof fn lemma_nochar_alt(a: Lang, b: Lang, c: u32)
    requires
        nochar(a, c),
        nochar(b, c),
    ensures
        nochar(alt(a, b), c),
{
}

pub proof fn lemma_nochar_opt(a: Lang, c: u32)
    requires
        nochar(a, c),
    ensures
        nochar(opt(a), c),
{
}

proof fn lemma_nochar_star_at(a: Lang, c: u32, t: Seq<u32>)
    requires
        nochar(a, c),
        in_star(a, t),
    ensures
        forall|q: int| 0 <= q < t.len() ==> t[q] != c,
    decreases t.len(),
{
    if t.len() > 0 {
        let m = choose|m: int| 1 <= m <= t.len() && #[trigger] a(t.subrange(0, m)) && in_star(a, t.subrange(m, t.len() as int));
        let r = t.subrange(m, t.len() as int);
        lemma_nochar_star_at(a, c, r);
        assert forall|q: int| 0 <= q < t.len() implies t[q] != c by {
            if q < m {
                assert(t.subrange(0, m)[q] == t[q]);
            } else {
                assert(r[q - m] == t[q]);
            }
        }
    }
}

pub proof fn lemma_nochar_star(a: Lang, c: u32)
    requires
        nochar(a, c),
    ensures
        nochar(star(a), c),
        nochar(plus(a), c),
{
    assert forall|t: Seq<u32>, q: int| star(a)(t) && 0 <= q < t.len() implies t[q] != c by {
        lemma_nochar_star_at(a, c, t);
    }
    lemma_nochar_cat(a, star(a), c);
}

pub proof fn lemma_nochar_class(p: spec_fn(u32) -> bool, c: u32)
    requires
        !p(c),
    ensures
        nochar(class(p), c),
{
}

pub proof fn lemma_nochar_lit(t: Seq<u32>, c: u32)
    requires
        forall|q: int| 0 <= q < t.len() ==> t[q] != c,
    ensures
        nochar(lit(t), c),
{
}

pub proof fn lemma_only_last_cat(a: Lang, b: Lang, c: u32)
    requires
        nochar(a, c),
        only_last(b, c),
    ensures
        only_last(cat(a, b), c),
{
    assert forall|t: Seq<u32>| #[trigger] cat(a, b)(t) implies t.len() >= 1 && t[t.len() - 1] == c && forall|q: int|
        0 <= q < t.len() - 1 ==> t[q] != c by {
        let m = choose|m: int| 0 <= m <= t.len() && a(t.subrange(0, m)) && b(t.subrange(m, t.len() as int));
        let u = t.subrange(m, t.len() as int);
        assert(u[u.len() - 1] == t[t.len() - 1]);
        assert forall|q: int| 0 <= q < t.len() - 1 implies t[q] != c by {
            if q < m {
                assert(t.subrange(0, m)[q] == t[q]);
            } else {
                assert(u[q - m] == t[q]);
            }
        }
    }
}

/// A language whose strings end with their only `c` ends at one place.
pub proof fn lemma_det_only_last(a: Lang, c: u32, f: Lang)
    requires
        only_last(a, c),
    ensures
        det(a, f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j)) && a(s.subrange(i, k)) && starts(f, s, j)
            && starts(f, s, k) implies j == k by {
        let u = s.subrange(i, j);
        let v = s.subrange(i, k);
        if j < k {
            assert(u[u.len() - 1] == c);
            assert(v[j - 1 - i] == u[j - 1 - i]);
        }
        if k < j {
            assert(v[v.len() - 1] == c);
            assert(u[k - 1 - i] == v[k - 1 - i]);
        }
    }
}

// --- Element type declarations ([45]) ----------------------------------------------------------

/// No `>` in white space or a name.
proof fn lemma_nochar_gt_basics()
    ensures
        nochar(p_s(), 0x3E),
        nochar(opt(p_s()), 0x3E),
        nochar(p_name_grammar(), 0x3E),
{
    lemma_nochar_class(space(), 0x3E);
    lemma_nochar_star(class(space()), 0x3E);
    lemma_nochar_opt(p_s(), 0x3E);
    lemma_nochar_class(name_start_char(), 0x3E);
    lemma_nochar_class(name_char(), 0x3E);
    lemma_nochar_star(class(name_char()), 0x3E);
    lemma_nochar_cat(class(name_start_char()), star(class(name_char())), 0x3E);
}

/// No `>` in a literal of these.
proof fn lemma_nochar_gt_lit(t: Seq<u32>)
    requires
        t == str("(") || t == str(")") || t == str("|") || t == str(",") || t == str("?") || t == str("*") || t == str("+")
            || t == str("#PCDATA") || t == str(")*") || t == str("EMPTY") || t == str("ANY") || t == str("<!ELEMENT"),
    ensures
        nochar(lit(t), 0x3E),
{
    reveal_strlit("(");
    reveal_strlit(")");
    reveal_strlit("|");
    reveal_strlit(",");
    reveal_strlit("?");
    reveal_strlit("*");
    reveal_strlit("+");
    reveal_strlit("#PCDATA");
    reveal_strlit(")*");
    reveal_strlit("EMPTY");
    reveal_strlit("ANY");
    reveal_strlit("<!ELEMENT");
    lemma_nochar_lit(t, 0x3E);
}

/// No `>` in a content particle of depth `d`, given none in those of depth `d - 1`.
proof fn lemma_nochar_cp_with(cp: Lang)
    requires
        nochar(cp, 0x3E),
    ensures
        nochar(cp_with(cp), 0x3E),
        nochar(choice_with(cp), 0x3E),
        nochar(seq_with(cp), 0x3E),
{
    lemma_nochar_gt_basics();
    let g = 0x3Eu32;
    lemma_nochar_gt_lit(str("("));
    lemma_nochar_gt_lit(str(")"));
    lemma_nochar_gt_lit(str("|"));
    lemma_nochar_gt_lit(str(","));
    lemma_nochar_gt_lit(str("?"));
    lemma_nochar_gt_lit(str("*"));
    lemma_nochar_gt_lit(str("+"));
    let close = cat(opt(p_s()), lit(str(")")));
    lemma_nochar_cat(opt(p_s()), lit(str(")")), g);
    let bar = cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), cp)));
    lemma_nochar_cat(opt(p_s()), cp, g);
    lemma_nochar_cat(lit(str("|")), cat(opt(p_s()), cp), g);
    lemma_nochar_cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), cp)), g);
    lemma_nochar_star(bar, g);
    let comma = cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), cp)));
    lemma_nochar_cat(lit(str(",")), cat(opt(p_s()), cp), g);
    lemma_nochar_cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), cp)), g);
    lemma_nochar_star(comma, g);
    lemma_nochar_cat(plus(bar), close, g);
    lemma_nochar_cat(cp, cat(plus(bar), close), g);
    lemma_nochar_cat(opt(p_s()), cat(cp, cat(plus(bar), close)), g);
    lemma_nochar_cat(lit(str("(")), cat(opt(p_s()), cat(cp, cat(plus(bar), close))), g);
    lemma_nochar_cat(star(comma), close, g);
    lemma_nochar_cat(cp, cat(star(comma), close), g);
    lemma_nochar_cat(opt(p_s()), cat(cp, cat(star(comma), close)), g);
    lemma_nochar_cat(lit(str("(")), cat(opt(p_s()), cat(cp, cat(star(comma), close))), g);
    lemma_nochar_alt(lit(str("*")), lit(str("+")), g);
    lemma_nochar_alt(lit(str("?")), alt(lit(str("*")), lit(str("+"))), g);
    lemma_nochar_opt(quantifier(), g);
    lemma_nochar_alt(choice_with(cp), seq_with(cp), g);
    lemma_nochar_alt(p_name_grammar(), alt(choice_with(cp), seq_with(cp)), g);
    lemma_nochar_cat(alt(p_name_grammar(), alt(choice_with(cp), seq_with(cp))), opt(quantifier()), g);
}

proof fn lemma_nochar_cp_at(d: nat)
    ensures
        nochar(cp_at(d), 0x3E),
    decreases d,
{
    if d > 0 {
        lemma_nochar_cp_at((d - 1) as nat);
        lemma_nochar_cp_with(cp_at((d - 1) as nat));
    }
}

/// No `>` in a [46] `contentspec`.
proof fn lemma_nochar_content_spec()
    ensures
        nochar(p_content_spec(), 0x3E),
{
    let g = 0x3Eu32;
    assert forall|t: Seq<u32>, q: int| p_cp()(t) && 0 <= q < t.len() implies t[q] != g by {
        let d = choose|d: nat| #[trigger] cp_at(d)(t);
        lemma_nochar_cp_at(d);
    }
    lemma_nochar_cp_with(p_cp());
    lemma_nochar_gt_basics();
    lemma_nochar_gt_lit(str("("));
    lemma_nochar_gt_lit(str(")"));
    lemma_nochar_gt_lit(str("|"));
    lemma_nochar_gt_lit(str("?"));
    lemma_nochar_gt_lit(str("*"));
    lemma_nochar_gt_lit(str("+"));
    lemma_nochar_gt_lit(str("#PCDATA"));
    lemma_nochar_gt_lit(str(")*"));
    lemma_nochar_gt_lit(str("EMPTY"));
    lemma_nochar_gt_lit(str("ANY"));
    lemma_nochar_alt(lit(str("*")), lit(str("+")), g);
    lemma_nochar_alt(lit(str("?")), alt(lit(str("*")), lit(str("+"))), g);
    lemma_nochar_opt(quantifier(), g);
    lemma_nochar_alt(p_choice(), p_seq(), g);
    lemma_nochar_cat(alt(p_choice(), p_seq()), opt(quantifier()), g);
    // [51] Mixed.
    lemma_nochar_cat(opt(p_s()), p_name_grammar(), g);
    lemma_nochar_cat(lit(str("|")), cat(opt(p_s()), p_name_grammar()), g);
    lemma_nochar_cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_name_grammar())), g);
    lemma_nochar_star(mixed_more(), g);
    lemma_nochar_cat(opt(p_s()), lit(str(")*")), g);
    lemma_nochar_cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))), g);
    lemma_nochar_cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*")))), g);
    lemma_nochar_cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))), g);
    lemma_nochar_cat(
        lit(str("(")),
        cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*")))))),
        g,
    );
    lemma_nochar_cat(opt(p_s()), lit(str(")")), g);
    lemma_nochar_cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")"))), g);
    lemma_nochar_cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))), g);
    lemma_nochar_cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")"))))), g);
    lemma_nochar_alt(
        cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))))),
        cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))))),
        g,
    );
    lemma_nochar_alt(p_mixed(), p_children(), g);
    lemma_nochar_alt(lit(str("ANY")), alt(p_mixed(), p_children()), g);
    lemma_nochar_alt(lit(str("EMPTY")), alt(lit(str("ANY")), alt(p_mixed(), p_children())), g);
}

/// A [45] `elementdecl` ends with its only `>`, so it ends at one place.
pub proof fn lemma_element_decl_det(f: Lang)
    ensures
        only_last(p_element_decl(), 0x3E),
        det(p_element_decl(), f),
{
    let g = 0x3Eu32;
    reveal_strlit(">");
    lemma_nochar_content_spec();
    lemma_nochar_gt_basics();
    lemma_nochar_gt_lit(str("<!ELEMENT"));
    assert(only_last(lit(str(">")), g));
    lemma_only_last_cat(opt(p_s()), lit(str(">")), g);
    lemma_only_last_cat(p_content_spec(), cat(opt(p_s()), lit(str(">"))), g);
    lemma_only_last_cat(p_s(), cat(p_content_spec(), cat(opt(p_s()), lit(str(">")))), g);
    lemma_only_last_cat(p_name_grammar(), cat(p_s(), cat(p_content_spec(), cat(opt(p_s()), lit(str(">"))))), g);
    lemma_only_last_cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_content_spec(), cat(opt(p_s()), lit(str(">")))))), g);
    lemma_only_last_cat(
        lit(str("<!ELEMENT")),
        cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_content_spec(), cat(opt(p_s()), lit(str(">"))))))),
        g,
    );
    lemma_det_only_last(p_element_decl(), g, f);
}

// --- Comments ([15]) ---------------------------------------------------------------------------

/// In the body of a comment, every `-` is followed by a character that is not one.
proof fn lemma_comment_body(u: Seq<u32>)
    requires
        in_star(comment_piece(), u),
    ensures
        forall|q: int| 0 <= q < u.len() && #[trigger] u[q] == 0x2D ==> q + 1 < u.len() && u[q + 1] != 0x2D,
    decreases u.len(),
{
    reveal_strlit("-");
    if u.len() > 0 {
        let m = choose|m: int| 1 <= m <= u.len() && #[trigger] comment_piece()(u.subrange(0, m)) && in_star(comment_piece(), u.subrange(m, u.len() as int));
        let r = u.subrange(m, u.len() as int);
        lemma_comment_body(r);
        let p = u.subrange(0, m);
        if !class(char_not_dash())(p) {
            let h = choose|h: int| 0 <= h <= p.len() && lit(str("-"))(p.subrange(0, h)) && class(char_not_dash())(p.subrange(h, p.len() as int));
            assert(p.subrange(0, h).len() == 1);
            assert(p.subrange(h, p.len() as int)[0] == p[1]);
        }
        assert forall|q: int| 0 <= q < u.len() && #[trigger] u[q] == 0x2D implies q + 1 < u.len() && u[q + 1] != 0x2D by {
            if q < m {
                assert(p[q] == u[q]);
                if q + 1 < m {
                    assert(p[q + 1] == u[q + 1]);
                }
            } else {
                assert(r[q - m] == u[q]);
                if q + 1 < u.len() {
                    assert(r[q + 1 - m] == u[q + 1]);
                }
            }
        }
    }
}

/// The shape of a [15] `Comment`.
proof fn lemma_comment_shape(t: Seq<u32>)
    requires
        p_comment()(t),
    ensures
        t.len() >= 7,
        t[t.len() - 3] == 0x2D,
        t[t.len() - 2] == 0x2D,
        t[t.len() - 1] == 0x3E,
        forall|q: int| 4 <= q < t.len() - 3 && #[trigger] t[q] == 0x2D ==> q + 1 < t.len() - 3 && t[q + 1] != 0x2D,
{
    reveal_strlit("<!--");
    reveal_strlit("-->");
    crate::interp::grammar::lemma_delimited(str("<!--"), star(comment_piece()), str("-->"), t);
    let u = t.subrange(4, t.len() - 3);
    lemma_comment_body(u);
    let e = t.subrange(t.len() - 3, t.len() as int);
    assert(e[0] == t[t.len() - 3]);
    assert(e[1] == t[t.len() - 2]);
    assert(e[2] == t[t.len() - 1]);
    assert forall|q: int| 4 <= q < t.len() - 3 && #[trigger] t[q] == 0x2D implies q + 1 < t.len() - 3 && t[q + 1] != 0x2D by {
        assert(u[q - 4] == t[q]);
        if q + 1 < t.len() - 3 {
            assert(u[q + 1 - 4] == t[q + 1]);
        }
    }
}

/// A [15] `Comment` ends at one place.
pub proof fn lemma_comment_det(f: Lang)
    ensures
        det(p_comment(), f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && p_comment()(s.subrange(i, j)) && p_comment()(s.subrange(i, k))
            && starts(f, s, j) && starts(f, s, k) implies j == k by {
        if j != k {
            let (j, k) = if j < k {
                (j, k)
            } else {
                (k, j)
            };
            let u = s.subrange(i, j);
            let v = s.subrange(i, k);
            lemma_comment_shape(u);
            lemma_comment_shape(v);
            let q = j - 3 - i;
            assert(u[q] == v[q]);
            assert(u[q + 1] == v[q + 1]);
        }
    }
}

// --- Processing instructions ([16]) -------------------------------------------------------------

/// The body of a PI after its white space has no `?>`.
proof fn lemma_pi_content(u: Seq<u32>, q: int)
    requires
        pi_content()(u),
        0 <= q,
        q + 1 < u.len(),
    ensures
        !(u[q] == 0x3F && u[q + 1] == 0x3E),
{
    reveal_strlit("?>");
    lemma_star_class(any_char(), u);
    if u[q] == 0x3F && u[q + 1] == 0x3E {
        let a = u.subrange(0, q);
        let b = u.subrange(q + 2, u.len() as int);
        lemma_star_class(any_char(), a);
        lemma_star_class(any_char(), b);
        let w = cat(lit(str("?>")), star(class(any_char())));
        assert(u.subrange(q, q + 2) =~= str("?>"));
        assert(u.subrange(q, u.len() as int).subrange(0, 2) =~= str("?>"));
        assert(u.subrange(q, u.len() as int).subrange(2, u.len() - q) =~= b);
        assert(w(u.subrange(q, u.len() as int)));
        assert(u.subrange(0, q) =~= a);
        assert(cat(star(class(any_char())), w)(u));
    }
}

/// The shape of a [16] `PI`: a name up to `a`, white space up to `b`, a body without `?>`, then `?>`.
proof fn lemma_pi_shape(t: Seq<u32>) -> (ab: (int, int))
    requires
        p_pi()(t),
    ensures
        2 < ab.0 <= ab.1 <= t.len() - 2,
        t[t.len() - 2] == 0x3F,
        t[t.len() - 1] == 0x3E,
        forall|q: int| 2 <= q < ab.0 ==> p_name_char(#[trigger] t[q]),
        forall|q: int| ab.0 <= q < ab.1 ==> space()(#[trigger] t[q]),
        forall|q: int| ab.1 <= q && q + 1 < t.len() - 2 ==> !(#[trigger] t[q] == 0x3F && t[q + 1] == 0x3E),
{
    reveal_strlit("<?");
    reveal_strlit("?>");
    let mid = cat(p_pi_target(), opt(cat(p_s(), pi_content())));
    crate::interp::grammar::lemma_delimited(str("<?"), mid, str("?>"), t);
    let len = t.len() as int;
    let e = t.subrange(len - 2, len);
    assert(e[0] == t[len - 2]);
    assert(e[1] == t[len - 1]);
    let a = lemma_mid(p_pi_target(), opt(cat(p_s(), pi_content())), t, 2, len - 2);
    let nm = t.subrange(2, a);
    crate::interp::names::lemma_name_grammar(nm);
    assert forall|q: int| 2 <= q < a implies p_name_char(#[trigger] t[q]) by {
        assert(nm[q - 2] == t[q]);
    }
    let rest = t.subrange(a, len - 2);
    if rest.len() == 0 {
        assert forall|q: int| a <= q && q + 1 < len - 2 implies !(#[trigger] t[q] == 0x3F && t[q + 1] == 0x3E) by {}
        (a, a)
    } else {
        let b = lemma_mid(p_s(), pi_content(), t, a, len - 2);
        lemma_plus_class(space(), t.subrange(a, b));
        assert forall|q: int| a <= q < b implies space()(#[trigger] t[q]) by {
            assert(t.subrange(a, b)[q - a] == t[q]);
        }
        let c = t.subrange(b, len - 2);
        assert forall|q: int| b <= q && q + 1 < len - 2 implies !(#[trigger] t[q] == 0x3F && t[q + 1] == 0x3E) by {
            lemma_pi_content(c, q - b);
            assert(c[q - b] == t[q]);
            assert(c[q + 1 - b] == t[q + 1]);
        }
        (a, b)
    }
}

/// A [16] `PI` ends at one place.
pub proof fn lemma_pi_det(f: Lang)
    ensures
        det(p_pi(), f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && p_pi()(s.subrange(i, j)) && p_pi()(s.subrange(i, k)) && starts(
            f,
            s,
            j,
        ) && starts(f, s, k) implies j == k by {
        if j != k {
            let (j, k) = if j < k {
                (j, k)
            } else {
                (k, j)
            };
            let u = s.subrange(i, j);
            let v = s.subrange(i, k);
            let _ab1 = lemma_pi_shape(u);
            let ab = lemma_pi_shape(v);
            let q = j - 2 - i;
            assert(u[q] == v[q]);
            assert(u[q + 1] == v[q + 1]);
            if q < ab.0 {
                assert(p_name_char(v[q]));
            } else if q < ab.1 {
                assert(space()(v[q]));
            }
        }
    }
}

// --- First characters and white space -----------------------------------------------------------

/// Every string of `l` is non-empty and starts with a character in `p`.
pub open spec fn firsts(l: Lang, p: spec_fn(u32) -> bool) -> bool {
    forall|t: Seq<u32>| #[trigger] l(t) ==> t.len() > 0 && p(t[0])
}

pub proof fn lemma_firsts_cat(a: Lang, b: Lang, p: spec_fn(u32) -> bool)
    requires
        firsts(a, p),
    ensures
        firsts(cat(a, b), p),
{
    assert forall|t: Seq<u32>| #[trigger] cat(a, b)(t) implies t.len() > 0 && p(t[0]) by {
        let m = choose|m: int| 0 <= m <= t.len() && a(t.subrange(0, m)) && b(t.subrange(m, t.len() as int));
        assert(t.subrange(0, m)[0] == t[0]);
    }
}

/// A run of `c`, possibly empty, then a string of `b`.
pub proof fn lemma_firsts_cat_run(a: Lang, b: Lang, c: spec_fn(u32) -> bool, p: spec_fn(u32) -> bool, r: spec_fn(u32) -> bool)
    requires
        run_of(a, c),
        firsts(b, p),
        forall|x: u32| #[trigger] c(x) ==> r(x),
        forall|x: u32| #[trigger] p(x) ==> r(x),
    ensures
        firsts(cat(a, b), r),
{
    assert forall|t: Seq<u32>| #[trigger] cat(a, b)(t) implies t.len() > 0 && r(t[0]) by {
        let m = choose|m: int| 0 <= m <= t.len() && a(t.subrange(0, m)) && b(t.subrange(m, t.len() as int));
        if m > 0 {
            assert(t.subrange(0, m)[0] == t[0]);
            assert(c(t.subrange(0, m)[0]));
        } else {
            assert(t.subrange(m, t.len() as int)[0] == t[0]);
        }
    }
}

/// A star of `a`, then a string of `b`.
pub proof fn lemma_firsts_star_cat(a: Lang, b: Lang, p: spec_fn(u32) -> bool, q: spec_fn(u32) -> bool, r: spec_fn(u32) -> bool)
    requires
        firsts(a, p),
        firsts(b, q),
        forall|x: u32| #[trigger] p(x) ==> r(x),
        forall|x: u32| #[trigger] q(x) ==> r(x),
    ensures
        firsts(cat(star(a), b), r),
{
    assert forall|t: Seq<u32>| #[trigger] cat(star(a), b)(t) implies t.len() > 0 && r(t[0]) by {
        let m = choose|m: int| 0 <= m <= t.len() && star(a)(t.subrange(0, m)) && b(t.subrange(m, t.len() as int));
        let u = t.subrange(0, m);
        if m > 0 {
            let h = choose|h: int| 1 <= h <= u.len() && #[trigger] a(u.subrange(0, h)) && in_star(a, u.subrange(h, u.len() as int));
            assert(u.subrange(0, h)[0] == t[0]);
        } else {
            assert(t.subrange(m, t.len() as int)[0] == t[0]);
        }
    }
}

pub proof fn lemma_firsts_alt(a: Lang, b: Lang, p: spec_fn(u32) -> bool)
    requires
        firsts(a, p),
        firsts(b, p),
    ensures
        firsts(alt(a, b), p),
{
}

pub proof fn lemma_firsts_lit(t: Seq<u32>, p: spec_fn(u32) -> bool)
    requires
        t.len() > 0,
        p(t[0]),
    ensures
        firsts(lit(t), p),
{
}

/// A first character that is not white space.
pub proof fn lemma_ws_of_firsts(l: Lang, p: spec_fn(u32) -> bool)
    requires
        firsts(l, p),
        forall|x: u32| #[trigger] p(x) ==> !space()(x),
    ensures
        ws_then(l, p),
{
    assert forall|t: Seq<u32>| #[trigger] l(t) implies exists|r: int| ws_at(t, r) && p(t[r]) by {
        assert(ws_at(t, 0));
    }
}

/// White space, then `b`.
pub proof fn lemma_ws_cat_run(a: Lang, b: Lang, p: spec_fn(u32) -> bool)
    requires
        run_of(a, space()),
        ws_then(b, p),
    ensures
        ws_then(cat(a, b), p),
{
    assert forall|t: Seq<u32>| #[trigger] cat(a, b)(t) implies exists|r: int| ws_at(t, r) && p(t[r]) by {
        let m = choose|m: int| 0 <= m <= t.len() && a(t.subrange(0, m)) && b(t.subrange(m, t.len() as int));
        let v = t.subrange(m, t.len() as int);
        let r = choose|r: int| ws_at(v, r) && p(v[r]);
        assert forall|q: int| 0 <= q < m + r implies space()(#[trigger] t[q]) by {
            if q < m {
                assert(t.subrange(0, m)[q] == t[q]);
            } else {
                assert(v[q - m] == t[q]);
            }
        }
        assert(v[r] == t[m + r]);
        assert(ws_at(t, m + r));
    }
}

/// `a`'s white space and first character, then anything.
pub proof fn lemma_ws_cat(a: Lang, b: Lang, p: spec_fn(u32) -> bool)
    requires
        ws_then(a, p),
    ensures
        ws_then(cat(a, b), p),
{
    assert forall|t: Seq<u32>| #[trigger] cat(a, b)(t) implies exists|r: int| ws_at(t, r) && p(t[r]) by {
        let m = choose|m: int| 0 <= m <= t.len() && a(t.subrange(0, m)) && b(t.subrange(m, t.len() as int));
        let u = t.subrange(0, m);
        let r = choose|r: int| ws_at(u, r) && p(u[r]);
        assert forall|q: int| 0 <= q < r implies space()(#[trigger] t[q]) by {
            assert(u[q] == t[q]);
        }
        assert(u[r] == t[r]);
        assert(ws_at(t, r));
    }
}

/// `excl` gives `det2` (no two such strings start at one place).
pub proof fn lemma_det2_of_excl(a: Lang, b: Lang, f: Lang)
    requires
        excl(a, b),
    ensures
        det2(a, b, f),
{
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j)) && b(s.subrange(i, k)) && starts(f, s, j)
            && starts(f, s, k) implies j == k by {
        lemma_excl_use(a, b, s, i, j, k);
    }
}

/// `det` for any follower from `det` with `anything` after it.
pub proof fn lemma_det_any(l: Lang, f: Lang)
    requires
        det(l, anything()),
    ensures
        det(l, f),
{
    lemma_det2_follower(l, l, f, anything());
}

/// White space and names are runs.
pub proof fn lemma_runs()
    ensures
        run_of(p_s(), space()),
        run_of(opt(p_s()), space()),
        run_of(p_name_grammar(), name_char()),
        run_of(p_nmtoken(), name_char()),
{
    assert forall|t: Seq<u32>, q: int| p_s()(t) && 0 <= q < t.len() implies space()(#[trigger] t[q]) by {
        lemma_plus_class(space(), t);
    }
    assert forall|t: Seq<u32>, q: int| opt(p_s())(t) && 0 <= q < t.len() implies space()(#[trigger] t[q]) by {
        lemma_plus_class(space(), t);
    }
    assert forall|t: Seq<u32>, q: int| p_name_grammar()(t) && 0 <= q < t.len() implies name_char()(#[trigger] t[q]) by {
        crate::interp::names::lemma_name_grammar(t);
    }
    assert forall|t: Seq<u32>, q: int| p_nmtoken()(t) && 0 <= q < t.len() implies name_char()(#[trigger] t[q]) by {
        lemma_plus_class(name_char(), t);
    }
}

/// A quote.
pub open spec fn quote_c() -> spec_fn(u32) -> bool {
    |x: u32| x == 0x22 || x == 0x27
}

/// White space or `>`.
pub open spec fn sp_gt_c() -> spec_fn(u32) -> bool {
    |x: u32| space()(x) || x == 0x3E
}

/// `>`.
pub open spec fn gt_c() -> spec_fn(u32) -> bool {
    |x: u32| x == 0x3E
}

/// A run of `c` before `b`, when `b` starts with a character not in `c`.
pub proof fn lemma_det_cat_run(a: Lang, b: Lang, f: Lang, c: spec_fn(u32) -> bool, p: spec_fn(u32) -> bool)
    requires
        run_of(a, c),
        firsts(b, p),
        forall|x: u32| #[trigger] p(x) ==> !c(x),
        det(b, f),
    ensures
        det(cat(a, b), f),
{
    lemma_firsts_cat(b, f, p);
    lemma_det_run(a, a, c, cat(b, f));
    lemma_det_cat(a, b, f);
}

/// A literal before `b`.
pub proof fn lemma_det_cat_lit(t: Seq<u32>, b: Lang, f: Lang)
    requires
        det(b, f),
    ensures
        det(cat(lit(t), b), f),
{
    lemma_det_lit(t, cat(b, f));
    lemma_det_cat(lit(t), b, f);
}

/// `excl` when the strings differ at index `idx`.
pub proof fn lemma_excl_at(a: Lang, b: Lang, idx: int, p: spec_fn(u32) -> bool, q: spec_fn(u32) -> bool)
    requires
        0 <= idx,
        forall|t: Seq<u32>| #[trigger] a(t) ==> t.len() > idx && p(t[idx]),
        forall|t: Seq<u32>| #[trigger] b(t) ==> t.len() > idx && q(t[idx]),
        forall|x: u32| !(#[trigger] p(x) && q(x)),
    ensures
        excl(a, b),
{
    reveal(excl);
    assert forall|s: Seq<u32>, i: int, j: int, e: int|
        0 <= i <= j <= s.len() && i <= e <= s.len() && a(s.subrange(i, j)) && b(s.subrange(i, e)) implies false by {
        assert(s.subrange(i, j)[idx] == s.subrange(i, e)[idx]);
    }
}

pub proof fn lemma_excl_sym(a: Lang, b: Lang)
    requires
        excl(a, b),
    ensures
        excl(b, a),
{
    reveal(excl);
    assert forall|s: Seq<u32>, i: int, j: int, e: int|
        0 <= i <= j <= s.len() && i <= e <= s.len() && b(s.subrange(i, j)) && a(s.subrange(i, e)) implies false by {
        lemma_excl_use(a, b, s, i, e, j);
    }
}

/// `excl` after a common literal.
pub proof fn lemma_excl_after_lit(t: Seq<u32>, a: Lang, b: Lang)
    requires
        excl(a, b),
    ensures
        excl(cat(lit(t), a), cat(lit(t), b)),
{
    reveal(excl);
    assert forall|s: Seq<u32>, i: int, j: int, e: int|
        0 <= i <= j <= s.len() && i <= e <= s.len() && cat(lit(t), a)(s.subrange(i, j)) && cat(lit(t), b)(s.subrange(i, e)) implies false by {
        let m1 = lemma_mid(lit(t), a, s, i, j);
        let m2 = lemma_mid(lit(t), b, s, i, e);
        assert(s.subrange(i, m1).len() == t.len());
        assert(s.subrange(i, m2).len() == t.len());
        lemma_excl_use(a, b, s, m1, j, e);
    }
}

/// Strings of `cat(lit(t), b)` start with `t`.
pub proof fn lemma_prefix(t: Seq<u32>, b: Lang, u: Seq<u32>, idx: int)
    requires
        cat(lit(t), b)(u),
        0 <= idx < t.len(),
    ensures
        u.len() > idx,
        u[idx] == t[idx],
{
    crate::interp::grammar::lemma_cat_lit_left(t, b, u);
    assert(u.subrange(0, t.len() as int)[idx] == u[idx]);
}

// --- Quoted literals -------------------------------------------------------------------------------

/// A quote, a star of `inner` without that quote, the quote.
pub proof fn lemma_det_quoted(t: Seq<u32>, q: u32, inner: Lang, f: Lang)
    requires
        t == seq![q],
        nochar(inner, q),
    ensures
        det(cat(lit(t), cat(star(inner), lit(t))), f),
        firsts(cat(lit(t), cat(star(inner), lit(t))), |x: u32| x == q),
{
    let l = cat(lit(t), cat(star(inner), lit(t)));
    lemma_nochar_star(inner, q);
    assert forall|u: Seq<u32>| #[trigger] l(u) implies u.len() >= 1 && u[u.len() - 1] == q && forall|p: int|
        0 < p < u.len() - 1 ==> u[p] != q by {
        crate::interp::grammar::lemma_delimited(t, star(inner), t, u);
        let w = u.subrange(1, u.len() - 1);
        assert(u.subrange(u.len() - 1, u.len() as int)[0] == u[u.len() - 1]);
        assert forall|p: int| 0 < p < u.len() - 1 implies u[p] != q by {
            assert(w[p - 1] == u[p]);
        }
    }
    assert forall|u: Seq<u32>| #[trigger] l(u) implies u.len() >= 2 by {
        crate::interp::grammar::lemma_delimited(t, star(inner), t, u);
    }
    lemma_det_ends_with(l, q, f);
    assert forall|u: Seq<u32>| #[trigger] l(u) implies u.len() > 0 && u[0] == q by {
        crate::interp::grammar::lemma_delimited(t, star(inner), t, u);
        assert(u.subrange(0, 1)[0] == u[0]);
    }
}

/// Two quoted forms, one with each quote.
pub proof fn lemma_det_quoted_pair(dq: Lang, sq: Lang, f: Lang)
    requires
        nochar(dq, 0x22),
        nochar(sq, 0x27),
    ensures
        det(alt(cat(lit(str("\"")), cat(star(dq), lit(str("\"")))), cat(lit(str("'")), cat(star(sq), lit(str("'"))))), f),
        firsts(
            alt(cat(lit(str("\"")), cat(star(dq), lit(str("\"")))), cat(lit(str("'")), cat(star(sq), lit(str("'"))))),
            quote_c(),
        ),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    let a = cat(lit(str("\"")), cat(star(dq), lit(str("\""))));
    let b = cat(lit(str("'")), cat(star(sq), lit(str("'"))));
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    lemma_det_quoted(str("\""), 0x22, dq, f);
    lemma_det_quoted(str("'"), 0x27, sq, f);
    let p = |x: u32| x == 0x22;
    let q = |x: u32| x == 0x27;
    lemma_ws_of_firsts(a, p);
    lemma_ws_of_firsts(b, q);
    lemma_excl_ws(a, b, p, q);
    lemma_det2_of_excl(a, b, f);
    lemma_det_alt(a, b, f);
}

/// [11] `SystemLiteral`, [12] `PubidLiteral`, [10] `AttValue` and [9] `EntityValue` end at one
/// place and start with a quote.
pub proof fn lemma_literals_det(f: Lang)
    ensures
        det(p_system_literal(), f),
        det(p_pubid_literal(), f),
        det(p_att_value(), f),
        det(p_entity_value(), f),
        firsts(p_system_literal(), quote_c()),
        firsts(p_pubid_literal(), quote_c()),
        firsts(p_att_value(), quote_c()),
        firsts(p_entity_value(), quote_c()),
{
    reveal_strlit("'");
    lemma_nochar_class(not_dquote(), 0x22);
    lemma_nochar_class(not_squote(), 0x27);
    lemma_det_quoted_pair(class(not_dquote()), class(not_squote()), f);
    lemma_nochar_class(pubid_char(), 0x22);
    assert(nochar(minus(p_pubid_char(), lit(str("'"))), 0x27)) by {
        assert forall|t: Seq<u32>, q: int| minus(p_pubid_char(), lit(str("'")))(t) && 0 <= q < t.len() implies t[q] != 0x27 by {
            if t[q] == 0x27 {
                assert(t =~= str("'"));
            }
        }
    }
    lemma_det_quoted_pair(p_pubid_char(), minus(p_pubid_char(), lit(str("'"))), f);
    assert forall|t: Seq<u32>, q: int| p_reference()(t) && 0 <= q < t.len() implies t[q] != 0x22 && t[q] != 0x27 by {
        lemma_ref_no_quote(t, q);
    }
    assert forall|t: Seq<u32>, q: int| p_pe_reference()(t) && 0 <= q < t.len() implies t[q] != 0x22 && t[q] != 0x27 by {
        lemma_ref_no_quote(t, q);
    }
    lemma_nochar_class(att_value_char_dquote(), 0x22);
    lemma_nochar_class(att_value_char_squote(), 0x27);
    lemma_nochar_alt(class(att_value_char_dquote()), p_reference(), 0x22);
    lemma_nochar_alt(class(att_value_char_squote()), p_reference(), 0x27);
    lemma_det_quoted_pair(alt(class(att_value_char_dquote()), p_reference()), alt(class(att_value_char_squote()), p_reference()), f);
    lemma_nochar_class(entity_value_char_dquote(), 0x22);
    lemma_nochar_class(entity_value_char_squote(), 0x27);
    lemma_nochar_alt(p_pe_reference(), p_reference(), 0x22);
    lemma_nochar_alt(p_pe_reference(), p_reference(), 0x27);
    lemma_nochar_alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()), 0x22);
    lemma_nochar_alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()), 0x27);
    lemma_det_quoted_pair(
        alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference())),
        alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference())),
        f,
    );
}

// --- External identifiers ([75], [76], [83]) ----------------------------------------------------

/// [75] `ExternalID` and [83] `PublicID` end at one place; `ExternalID` starts with `S` or `P`.
pub proof fn lemma_external_id_det(f: Lang)
    ensures
        det(p_external_id(), f),
        det(p_public_id(), f),
        firsts(p_external_id(), |x: u32| x == 0x53 || x == 0x50),
        firsts(p_public_id(), |x: u32| x == 0x50),
{
    reveal_strlit("SYSTEM");
    reveal_strlit("PUBLIC");
    lemma_runs();
    let sys = cat(p_s(), p_system_literal());
    lemma_literals_det(f);
    lemma_det_cat_run(p_s(), p_system_literal(), f, space(), quote_c());
    lemma_det_cat_lit(str("SYSTEM"), sys, f);
    let rest = cat(p_s(), p_system_literal());
    lemma_literals_det(cat(rest, f));
    lemma_det_cat(p_pubid_literal(), rest, f);
    lemma_firsts_cat(p_pubid_literal(), rest, quote_c());
    lemma_det_cat_run(p_s(), cat(p_pubid_literal(), rest), f, space(), quote_c());
    lemma_det_cat_lit(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), rest)), f);
    let a = cat(lit(str("SYSTEM")), sys);
    let b = cat(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), rest)));
    assert forall|u: Seq<u32>| #[trigger] a(u) implies u.len() > 0 && u[0] == 0x53 by {
        lemma_prefix(str("SYSTEM"), sys, u, 0);
    }
    assert forall|u: Seq<u32>| #[trigger] b(u) implies u.len() > 0 && u[0] == 0x50 by {
        lemma_prefix(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), rest)), u, 0);
    }
    lemma_excl_at(a, b, 0, |x: u32| x == 0x53, |x: u32| x == 0x50);
    lemma_det2_of_excl(a, b, f);
    lemma_det_alt(a, b, f);
    // [83] PublicID.
    lemma_det_cat_run(p_s(), p_pubid_literal(), f, space(), quote_c());
    lemma_det_cat_lit(str("PUBLIC"), cat(p_s(), p_pubid_literal()), f);
    assert forall|u: Seq<u32>| #[trigger] p_public_id()(u) implies u.len() > 0 && u[0] == 0x50 by {
        lemma_prefix(str("PUBLIC"), cat(p_s(), p_pubid_literal()), u, 0);
    }
}

/// `S? '>'`, the end of a declaration: ends at one place, white space then `>`.
pub proof fn lemma_close_det(f: Lang)
    ensures
        det(cat(opt(p_s()), lit(str(">"))), f),
        ws_then(cat(opt(p_s()), lit(str(">"))), gt_c()),
        ws_then(cat(cat(opt(p_s()), lit(str(">"))), f), gt_c()),
        firsts(cat(opt(p_s()), lit(str(">"))), sp_gt_c()),
        firsts(cat(cat(opt(p_s()), lit(str(">"))), f), sp_gt_c()),
{
    reveal_strlit(">");
    lemma_runs();
    lemma_firsts_lit(str(">"), gt_c());
    lemma_det_lit(str(">"), f);
    lemma_det_cat_run(opt(p_s()), lit(str(">")), f, space(), gt_c());
    lemma_ws_of_firsts(lit(str(">")), gt_c());
    lemma_ws_cat_run(opt(p_s()), lit(str(">")), gt_c());
    lemma_ws_cat(cat(opt(p_s()), lit(str(">"))), f, gt_c());
    lemma_firsts_cat_run(opt(p_s()), lit(str(">")), space(), gt_c(), sp_gt_c());
    lemma_firsts_cat(cat(opt(p_s()), lit(str(">"))), f, sp_gt_c());
}

/// [76] `NDataDecl` before a follower that starts with white space or `>`.
pub proof fn lemma_ndata_det(f: Lang)
    requires
        firsts(f, sp_gt_c()),
    ensures
        det(p_ndata_decl(), f),
        ws_then(p_ndata_decl(), |x: u32| x == 0x4E),
{
    reveal_strlit("NDATA");
    lemma_runs();
    lemma_det_run(p_name_grammar(), p_name_grammar(), name_char(), f);
    lemma_det_cat_run(p_s(), p_name_grammar(), f, space(), name_start_char());
    lemma_det_cat_lit(str("NDATA"), cat(p_s(), p_name_grammar()), f);
    lemma_firsts_lit(str("NDATA"), |x: u32| x == 0x4E);
    lemma_firsts_cat(lit(str("NDATA")), cat(p_s(), p_name_grammar()), |x: u32| x == 0x4E);
    lemma_det_cat_run(p_s(), cat(lit(str("NDATA")), cat(p_s(), p_name_grammar())), f, space(), |x: u32| x == 0x4E);
    lemma_ws_of_firsts(cat(lit(str("NDATA")), cat(p_s(), p_name_grammar())), |x: u32| x == 0x4E);
    lemma_ws_cat_run(p_s(), cat(lit(str("NDATA")), cat(p_s(), p_name_grammar())), |x: u32| x == 0x4E);
}

// --- Entity and notation declarations ([70]-[74], [82]) ---------------------------------------

/// A quote, `S` or `P`: how a [73] `EntityDef` or [74] `PEDef` starts.
pub open spec fn def_c() -> spec_fn(u32) -> bool {
    |x: u32| x == 0x22 || x == 0x27 || x == 0x53 || x == 0x50
}

/// White space and names start as they do.
pub proof fn lemma_firsts_basic()
    ensures
        firsts(p_s(), space()),
        firsts(p_name_grammar(), name_start_char()),
{
    assert forall|t: Seq<u32>| #[trigger] p_s()(t) implies t.len() > 0 && space()(t[0]) by {
        lemma_plus_class(space(), t);
    }
    lemma_firsts_cat(class(name_start_char()), star(class(name_char())), name_start_char());
}

/// The part of a declaration from a name: `Name S X S? '>'`, where `X` starts with a character
/// in `def_c()` and ends at one place before `S? '>'`.
proof fn lemma_det_name_tail(x: Lang, f: Lang)
    requires
        firsts(x, def_c()),
        det(x, cat(cat(opt(p_s()), lit(str(">"))), f)),
    ensures
        det(cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(x, cat(opt(p_s()), lit(str(">"))))))), f),
        ws_then(cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(x, cat(opt(p_s()), lit(str(">"))))))), name_start_char()),
{
    let t = cat(opt(p_s()), lit(str(">")));
    lemma_runs();
    lemma_firsts_basic();
    lemma_close_det(f);
    lemma_det_cat(x, t, f);
    lemma_firsts_cat(x, t, def_c());
    lemma_det_cat_run(p_s(), cat(x, t), f, space(), def_c());
    lemma_firsts_cat(p_s(), cat(x, t), space());
    lemma_det_cat_run(p_name_grammar(), cat(p_s(), cat(x, t)), f, name_char(), space());
    lemma_firsts_cat(p_name_grammar(), cat(p_s(), cat(x, t)), name_start_char());
    lemma_det_cat_run(p_s(), cat(p_name_grammar(), cat(p_s(), cat(x, t))), f, space(), name_start_char());
    lemma_ws_of_firsts(cat(p_name_grammar(), cat(p_s(), cat(x, t))), name_start_char());
    lemma_ws_cat_run(p_s(), cat(p_name_grammar(), cat(p_s(), cat(x, t))), name_start_char());
}

/// [73] `EntityDef` and [74] `PEDef` before `S? '>'`.
proof fn lemma_defs_det(f: Lang)
    ensures
        det(p_entity_def(), cat(cat(opt(p_s()), lit(str(">"))), f)),
        det(p_pe_def(), cat(cat(opt(p_s()), lit(str(">"))), f)),
        firsts(p_entity_def(), def_c()),
        firsts(p_pe_def(), def_c()),
{
    let g = cat(cat(opt(p_s()), lit(str(">"))), f);
    lemma_close_det(f);
    lemma_literals_det(g);
    lemma_external_id_det(cat(opt(p_ndata_decl()), g));
    lemma_external_id_det(g);
    lemma_ndata_det(g);
    lemma_excl_ws(p_ndata_decl(), g, |x: u32| x == 0x4E, gt_c());
    lemma_det_opt(p_ndata_decl(), g);
    lemma_det_cat(p_external_id(), opt(p_ndata_decl()), g);
    let ext = cat(p_external_id(), opt(p_ndata_decl()));
    lemma_firsts_cat(p_external_id(), opt(p_ndata_decl()), |x: u32| x == 0x53 || x == 0x50);
    lemma_ws_of_firsts(p_entity_value(), quote_c());
    lemma_ws_of_firsts(ext, |x: u32| x == 0x53 || x == 0x50);
    lemma_ws_of_firsts(p_external_id(), |x: u32| x == 0x53 || x == 0x50);
    lemma_excl_ws(p_entity_value(), ext, quote_c(), |x: u32| x == 0x53 || x == 0x50);
    lemma_excl_ws(p_entity_value(), p_external_id(), quote_c(), |x: u32| x == 0x53 || x == 0x50);
    lemma_det2_of_excl(p_entity_value(), ext, g);
    lemma_det2_of_excl(p_entity_value(), p_external_id(), g);
    lemma_det_alt(p_entity_value(), ext, g);
    lemma_det_alt(p_entity_value(), p_external_id(), g);
}

/// [70] `EntityDecl` ends at one place.
pub proof fn lemma_entity_decl_det(f: Lang)
    ensures
        det(p_entity_decl(), f),
{
    reveal_strlit("%");
    let t = cat(opt(p_s()), lit(str(">")));
    lemma_defs_det(f);
    lemma_det_name_tail(p_entity_def(), f);
    lemma_det_name_tail(p_pe_def(), f);
    let ge_tail = cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_entity_def(), t))));
    let pe_name = cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_pe_def(), t))));
    lemma_det_cat_lit(str("<!ENTITY"), ge_tail, f);
    lemma_det_cat_lit(str("%"), pe_name, f);
    lemma_runs();
    lemma_firsts_lit(str("%"), |x: u32| x == 0x25);
    lemma_firsts_cat(lit(str("%")), pe_name, |x: u32| x == 0x25);
    lemma_det_cat_run(p_s(), cat(lit(str("%")), pe_name), f, space(), |x: u32| x == 0x25);
    let pe_tail = cat(p_s(), cat(lit(str("%")), pe_name));
    lemma_det_cat_lit(str("<!ENTITY"), pe_tail, f);
    lemma_ws_of_firsts(cat(lit(str("%")), pe_name), |x: u32| x == 0x25);
    lemma_ws_cat_run(p_s(), cat(lit(str("%")), pe_name), |x: u32| x == 0x25);
    lemma_excl_ws(ge_tail, pe_tail, name_start_char(), |x: u32| x == 0x25);
    lemma_excl_after_lit(str("<!ENTITY"), ge_tail, pe_tail);
    lemma_det2_of_excl(p_ge_decl(), p_pe_decl(), f);
    lemma_det_alt(p_ge_decl(), p_pe_decl(), f);
}

/// `PUBLIC` with a system literal and `PUBLIC` without one, each before its follower.
proof fn lemma_det2_public(f: Lang)
    requires
        ws_then(f, gt_c()),
    ensures
        det2(
            cat(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal())))),
            p_public_id(),
            f,
        ),
{
    hide(p_s);
    hide(p_pubid_literal);
    hide(p_system_literal);
    reveal_strlit("PUBLIC");
    let y = cat(p_s(), p_system_literal());
    let a = cat(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), y)));
    let sp = cat(p_s(), p_pubid_literal());
    lemma_runs();
    lemma_literals_det(anything());
    lemma_det_cat_run(p_s(), p_pubid_literal(), anything(), space(), quote_c());
    lemma_ws_of_firsts(p_system_literal(), quote_c());
    lemma_ws_cat_run(p_s(), p_system_literal(), quote_c());
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && a(s.subrange(i, j)) && p_public_id()(s.subrange(i, k)) && starts(
            f,
            s,
            j,
        ) && starts(f, s, k) implies j == k by {
        let m1 = lemma_mid(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), y)), s, i, j);
        let m2 = lemma_mid(p_s(), cat(p_pubid_literal(), y), s, m1, j);
        let m3 = lemma_mid(p_pubid_literal(), y, s, m2, j);
        let n1 = lemma_mid(lit(str("PUBLIC")), sp, s, i, k);
        assert(s.subrange(i, m1).len() == 6);
        assert(s.subrange(i, n1).len() == 6);
        lemma_cat_in(p_s(), p_pubid_literal(), s, m1, m2, m3);
        assert(anything()(s.subrange(m3, m3)));
        assert(anything()(s.subrange(k, k)));
        lemma_det2(sp, sp, anything(), s, m1, m3, k);
        let e = choose|e: int| k <= e <= s.len() && #[trigger] f(s.subrange(k, e));
        lemma_excl(y, f, quote_c(), gt_c(), s, k, j, e);
    }
}

/// [82] `NotationDecl` ends at one place.
pub proof fn lemma_notation_decl_det(f: Lang)
    ensures
        det(p_notation_decl(), f),
{
    reveal_strlit("SYSTEM");
    reveal_strlit("PUBLIC");
    let t = cat(opt(p_s()), lit(str(">")));
    let g = cat(t, f);
    lemma_close_det(f);
    lemma_external_id_det(g);
    let sys = cat(lit(str("SYSTEM")), cat(p_s(), p_system_literal()));
    let publ = cat(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))));
    assert forall|u: Seq<u32>| #[trigger] sys(u) implies u.len() > 0 && u[0] == 0x53 by {
        lemma_prefix(str("SYSTEM"), cat(p_s(), p_system_literal()), u, 0);
    }
    lemma_excl_at(sys, p_public_id(), 0, |x: u32| x == 0x53, |x: u32| x == 0x50);
    lemma_det2_of_excl(sys, p_public_id(), g);
    lemma_det2_public(g);
    lemma_det2_alt_left(sys, publ, p_public_id(), g);
    lemma_det_alt(p_external_id(), p_public_id(), g);
    let x = alt(p_external_id(), p_public_id());
    lemma_firsts_alt(p_external_id(), p_public_id(), |c: u32| c == 0x53 || c == 0x50);
    assert(firsts(x, def_c()));
    lemma_det_name_tail(x, f);
    lemma_det_cat_lit(str("<!NOTATION"), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(x, t)))), f);
}

// --- Attribute-list declarations ([52]-[60]) ---------------------------------------------------

/// An upper-case ASCII letter.
pub open spec fn upper_c() -> spec_fn(u32) -> bool {
    |x: u32| 0x41 <= x && x <= 0x5A
}

/// An upper-case letter or `(`: how an [54] `AttType` starts.
pub open spec fn att_c() -> spec_fn(u32) -> bool {
    |x: u32| (0x41 <= x && x <= 0x5A) || x == 0x28
}

/// `#` or a quote: how a [60] `DefaultDecl` starts.
pub open spec fn hashq_c() -> spec_fn(u32) -> bool {
    |x: u32| x == 0x23 || x == 0x22 || x == 0x27
}

/// The keyword types [55] `StringType` and [56] `TokenizedType`.
pub open spec fn keyword_type() -> Lang {
    alt(p_string_type(), p_tokenized_type())
}

/// The keyword types are upper-case words, none of them `NOTATION`.
proof fn lemma_keyword_type()
    ensures
        run_of(keyword_type(), upper_c()),
        firsts(keyword_type(), upper_c()),
        forall|t: Seq<u32>| #[trigger] keyword_type()(t) ==> t != str("NOTATION"),
{
    reveal_strlit("CDATA");
    reveal_strlit("ID");
    reveal_strlit("IDREF");
    reveal_strlit("IDREFS");
    reveal_strlit("ENTITY");
    reveal_strlit("ENTITIES");
    reveal_strlit("NMTOKEN");
    reveal_strlit("NMTOKENS");
    reveal_strlit("NOTATION");
    assert forall|t: Seq<u32>| #[trigger] keyword_type()(t) implies t != str("NOTATION") by {
        if t == str("NOTATION") {
            assert(t[0] == 0x4E && t[1] == 0x4F);
        }
    }
}

/// [58] `NotationType` and [59] `Enumeration` end with their only `)`.
proof fn lemma_enumerated_type()
    ensures
        only_last(p_notation_type(), 0x29),
        only_last(p_enumeration(), 0x29),
{
    reveal_strlit(")");
    reveal_strlit("(");
    reveal_strlit("|");
    reveal_strlit("NOTATION");
    let c = 0x29u32;
    lemma_nochar_class(space(), c);
    lemma_nochar_star(class(space()), c);
    lemma_nochar_opt(p_s(), c);
    lemma_nochar_class(name_start_char(), c);
    lemma_nochar_class(name_char(), c);
    lemma_nochar_star(class(name_char()), c);
    lemma_nochar_cat(class(name_start_char()), star(class(name_char())), c);
    lemma_nochar_lit(str("("), c);
    lemma_nochar_lit(str("|"), c);
    lemma_nochar_lit(str("NOTATION"), c);
    assert(only_last(lit(str(")")), c));
    let close = cat(opt(p_s()), lit(str(")")));
    lemma_only_last_cat(opt(p_s()), lit(str(")")), c);
    lemma_nochar_cat(opt(p_s()), p_name_grammar(), c);
    lemma_nochar_cat(lit(str("|")), cat(opt(p_s()), p_name_grammar()), c);
    lemma_nochar_cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_name_grammar())), c);
    lemma_nochar_star(notation_type_more(), c);
    lemma_only_last_cat(star(notation_type_more()), close, c);
    lemma_only_last_cat(p_name_grammar(), cat(star(notation_type_more()), close), c);
    lemma_only_last_cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), close)), c);
    lemma_only_last_cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), close))), c);
    lemma_only_last_cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), close)))), c);
    lemma_only_last_cat(
        lit(str("NOTATION")),
        cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), close))))),
        c,
    );
    lemma_nochar_star(class(name_char()), c);
    lemma_nochar_cat(class(name_char()), star(class(name_char())), c);
    lemma_nochar_cat(opt(p_s()), p_nmtoken(), c);
    lemma_nochar_cat(lit(str("|")), cat(opt(p_s()), p_nmtoken()), c);
    lemma_nochar_cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_nmtoken())), c);
    lemma_nochar_star(enumeration_more(), c);
    lemma_only_last_cat(star(enumeration_more()), close, c);
    lemma_only_last_cat(p_nmtoken(), cat(star(enumeration_more()), close), c);
    lemma_only_last_cat(opt(p_s()), cat(p_nmtoken(), cat(star(enumeration_more()), close)), c);
    lemma_only_last_cat(lit(str("(")), cat(opt(p_s()), cat(p_nmtoken(), cat(star(enumeration_more()), close))), c);
}

/// A keyword type cannot end where a following white space starts if a `NotationType` starts
/// at the same place.
proof fn lemma_det2_keyword_notation(g: Lang)
    requires
        firsts(g, space()),
    ensures
        det2(keyword_type(), p_notation_type(), g),
{
    reveal_strlit("NOTATION");
    lemma_keyword_type();
    lemma_firsts_basic();
    let rest = cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))))));
    lemma_firsts_cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")"))))))), space());
    reveal(det2);
    assert forall|s: Seq<u32>, i: int, j: int, k: int|
        0 <= i <= j <= s.len() && i <= k <= s.len() && keyword_type()(s.subrange(i, j)) && p_notation_type()(s.subrange(i, k))
            && starts(g, s, j) && starts(g, s, k) implies j == k by {
        let u = s.subrange(i, j);
        let v = s.subrange(i, k);
        crate::interp::grammar::lemma_cat_lit_left(str("NOTATION"), rest, v);
        let r = v.subrange(8, v.len() as int);
        assert(r[0] == v[8]);
        let e = choose|e: int| j <= e <= s.len() && #[trigger] g(s.subrange(j, e));
        assert(s.subrange(j, e)[0] == s[j]);
        if j - i < 8 {
            assert(v.subrange(0, 8)[j - i] == s[j]);
        } else if j - i > 8 {
            assert(u[8] == v[8]);
        } else {
            assert(u =~= v.subrange(0, 8));
        }
    }
}

/// [54] `AttType` before a follower that starts with white space.
proof fn lemma_att_type_det(g: Lang)
    requires
        firsts(g, space()),
    ensures
        det(p_att_type(), g),
        firsts(p_att_type(), att_c()),
{
    reveal_strlit("NOTATION");
    reveal_strlit("(");
    lemma_keyword_type();
    lemma_enumerated_type();
    let kw = keyword_type();
    let nt = p_notation_type();
    let en = p_enumeration();
    assert(p_att_type() =~= alt(kw, alt(nt, en)));
    lemma_det_run(kw, kw, upper_c(), g);
    lemma_det_only_last(nt, 0x29, g);
    lemma_det_only_last(en, 0x29, g);
    assert forall|u: Seq<u32>| #[trigger] nt(u) implies u.len() > 0 && u[0] == 0x4E by {
        lemma_prefix(str("NOTATION"), cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(p_name_grammar(), cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))))))), u, 0);
    }
    assert forall|u: Seq<u32>| #[trigger] en(u) implies u.len() > 0 && u[0] == 0x28 by {
        lemma_prefix(str("("), cat(opt(p_s()), cat(p_nmtoken(), cat(star(enumeration_more()), cat(opt(p_s()), lit(str(")")))))), u, 0);
    }
    lemma_excl_at(nt, en, 0, |x: u32| x == 0x4E, |x: u32| x == 0x28);
    lemma_det2_of_excl(nt, en, g);
    lemma_det_alt(nt, en, g);
    lemma_det2_keyword_notation(g);
    lemma_det2_sym(kw, nt, g);
    lemma_excl_at(en, kw, 0, |x: u32| x == 0x28, upper_c());
    lemma_det2_of_excl(en, kw, g);
    lemma_det2_alt_left(nt, en, kw, g);
    lemma_det2_sym(alt(nt, en), kw, g);
    lemma_det_alt(kw, alt(nt, en), g);
}

/// `#FIXED S? AttValue` alternatives cannot start where `#REQUIRED` or `#IMPLIED` does.
proof fn lemma_excl_fixed(t: Seq<u32>)
    requires
        t.len() >= 2,
        t[0] == 0x23,
        t[1] != 0x46,
    ensures
        excl(lit(t), cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value())),
{
    reveal_strlit("#FIXED");
    lemma_literals_det(anything());
    reveal(excl);
    let fx = cat(lit(str("#FIXED")), p_s());
    assert forall|s: Seq<u32>, i: int, j: int, e: int|
        0 <= i <= j <= s.len() && i <= e <= s.len() && lit(t)(s.subrange(i, j)) && cat(opt(fx), p_att_value())(s.subrange(i, e)) implies false by {
        let m = lemma_mid(opt(fx), p_att_value(), s, i, e);
        assert(s.subrange(i, j)[0] == s[i]);
        assert(s.subrange(i, j)[1] == s[i + 1]);
        if m == i {
            assert(s.subrange(m, e)[0] == s[i]);
        } else {
            lemma_prefix(str("#FIXED"), p_s(), s.subrange(i, m), 1);
            assert(s.subrange(i, m)[1] == s[i + 1]);
        }
    }
}

/// [60] `DefaultDecl` ends at one place.
proof fn lemma_default_decl_det(h: Lang)
    ensures
        det(p_default_decl(), h),
        firsts(p_default_decl(), hashq_c()),
{
    reveal_strlit("#REQUIRED");
    reveal_strlit("#IMPLIED");
    reveal_strlit("#FIXED");
    let fx = cat(lit(str("#FIXED")), p_s());
    let av = p_att_value();
    let fxv = cat(opt(fx), av);
    let r = lit(str("#REQUIRED"));
    let im = lit(str("#IMPLIED"));
    lemma_runs();
    lemma_literals_det(h);
    lemma_firsts_cat(av, h, quote_c());
    lemma_det_run(p_s(), p_s(), space(), cat(av, h));
    lemma_det_cat_lit(str("#FIXED"), p_s(), cat(av, h));
    lemma_firsts_lit(str("#FIXED"), |x: u32| x == 0x23);
    lemma_firsts_cat(lit(str("#FIXED")), p_s(), |x: u32| x == 0x23);
    lemma_ws_of_firsts(fx, |x: u32| x == 0x23);
    lemma_ws_of_firsts(cat(av, h), quote_c());
    lemma_excl_ws(fx, cat(av, h), |x: u32| x == 0x23, quote_c());
    lemma_det_opt(fx, cat(av, h));
    lemma_det_cat(opt(fx), av, h);
    lemma_det_lit(str("#REQUIRED"), h);
    lemma_det_lit(str("#IMPLIED"), h);
    lemma_excl_at(r, im, 1, |x: u32| x == 0x52, |x: u32| x == 0x49);
    lemma_det2_of_excl(r, im, h);
    lemma_excl_fixed(str("#REQUIRED"));
    lemma_excl_fixed(str("#IMPLIED"));
    lemma_det2_of_excl(r, fxv, h);
    lemma_det2_of_excl(im, fxv, h);
    lemma_det_alt(im, fxv, h);
    lemma_det2_sym(r, im, h);
    lemma_det2_sym(r, fxv, h);
    lemma_det2_alt_left(im, fxv, r, h);
    lemma_det2_sym(alt(im, fxv), r, h);
    lemma_det_alt(r, alt(im, fxv), h);
    assert(firsts(p_default_decl(), hashq_c())) by {
        assert forall|t: Seq<u32>| #[trigger] fxv(t) implies t.len() > 0 && hashq_c()(t[0]) by {
            let m = choose|m: int| 0 <= m <= t.len() && opt(fx)(t.subrange(0, m)) && av(t.subrange(m, t.len() as int));
            if m > 0 {
                assert(t.subrange(0, m)[0] == t[0]);
            } else {
                assert(t.subrange(m, t.len() as int)[0] == t[0]);
            }
        }
    }
}

/// [53] `AttDef` before the rest of an attribute-list declaration.
proof fn lemma_att_def_det(k: Lang)
    requires
        firsts(k, sp_gt_c()),
    ensures
        det(p_att_def(), k),
        firsts(p_att_def(), space()),
        ws_then(p_att_def(), name_start_char()),
{
    lemma_runs();
    lemma_firsts_basic();
    let dd = p_default_decl();
    lemma_default_decl_det(k);
    lemma_det_cat_run(p_s(), dd, k, space(), hashq_c());
    lemma_firsts_cat(p_s(), dd, space());
    lemma_firsts_cat(cat(p_s(), dd), k, space());
    lemma_att_type_det(cat(cat(p_s(), dd), k));
    lemma_det_cat(p_att_type(), cat(p_s(), dd), k);
    lemma_firsts_cat(p_att_type(), cat(p_s(), dd), att_c());
    lemma_det_cat_run(p_s(), cat(p_att_type(), cat(p_s(), dd)), k, space(), att_c());
    lemma_firsts_cat(p_s(), cat(p_att_type(), cat(p_s(), dd)), space());
    lemma_det_cat_run(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), dd))), k, name_char(), space());
    let nm = cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), dd))));
    lemma_firsts_cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), dd))), name_start_char());
    lemma_det_cat_run(p_s(), nm, k, space(), name_start_char());
    lemma_firsts_cat(p_s(), nm, space());
    lemma_ws_of_firsts(nm, name_start_char());
    lemma_ws_cat_run(p_s(), nm, name_start_char());
}

/// [52] `AttlistDecl` ends at one place.
pub proof fn lemma_attlist_decl_det(f: Lang)
    ensures
        det(p_attlist_decl(), f),
{
    let t = cat(opt(p_s()), lit(str(">")));
    let g = cat(t, f);
    let ad = p_att_def();
    lemma_runs();
    lemma_firsts_basic();
    lemma_close_det(f);
    lemma_att_def_det(g);
    let k = cat(star(ad), g);
    lemma_firsts_star_cat(ad, g, space(), sp_gt_c(), sp_gt_c());
    lemma_att_def_det(k);
    lemma_excl_ws(ad, g, name_start_char(), gt_c());
    lemma_det_star(ad, g);
    lemma_det_cat(star(ad), t, f);
    lemma_firsts_star_cat(ad, t, space(), sp_gt_c(), sp_gt_c());
    lemma_det_cat_run(p_name_grammar(), cat(star(ad), t), f, name_char(), sp_gt_c());
    lemma_firsts_cat(p_name_grammar(), cat(star(ad), t), name_start_char());
    lemma_det_cat_run(p_s(), cat(p_name_grammar(), cat(star(ad), t)), f, space(), name_start_char());
    lemma_det_cat_lit(str("<!ATTLIST"), cat(p_s(), cat(p_name_grammar(), cat(star(ad), t))), f);
}

// --- Markup declarations ([29]) -----------------------------------------------------------------

/// The character at index `idx` of every string of `l` satisfies `p`.
pub open spec fn char_at(l: Lang, idx: int, p: spec_fn(u32) -> bool) -> bool {
    &&& 0 <= idx
    &&& forall|t: Seq<u32>| #[trigger] l(t) ==> t.len() > idx && p(t[idx])
}

/// How each kind of [29] `markupdecl` starts.
proof fn lemma_markupdecl_prefixes()
    ensures
        char_at(p_element_decl(), 1, |x: u32| x == 0x21),
        char_at(p_element_decl(), 2, |x: u32| x == 0x45),
        char_at(p_element_decl(), 3, |x: u32| x == 0x4C),
        char_at(p_attlist_decl(), 1, |x: u32| x == 0x21),
        char_at(p_attlist_decl(), 2, |x: u32| x == 0x41),
        char_at(p_entity_decl(), 1, |x: u32| x == 0x21),
        char_at(p_entity_decl(), 2, |x: u32| x == 0x45),
        char_at(p_entity_decl(), 3, |x: u32| x == 0x4E),
        char_at(p_notation_decl(), 1, |x: u32| x == 0x21),
        char_at(p_notation_decl(), 2, |x: u32| x == 0x4E),
        char_at(p_pi(), 1, |x: u32| x == 0x3F),
        char_at(p_comment(), 1, |x: u32| x == 0x21),
        char_at(p_comment(), 2, |x: u32| x == 0x2D),
{
    reveal_strlit("<!ELEMENT");
    reveal_strlit("<!ATTLIST");
    reveal_strlit("<!ENTITY");
    reveal_strlit("<!NOTATION");
    reveal_strlit("<?");
    reveal_strlit("<!--");
    assert forall|u: Seq<u32>| #[trigger] p_element_decl()(u) implies u.len() > 3 && u[1] == 0x21 && u[2] == 0x45 && u[3] == 0x4C by {
        let r = cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_content_spec(), cat(opt(p_s()), lit(str(">")))))));
        lemma_prefix(str("<!ELEMENT"), r, u, 1);
        lemma_prefix(str("<!ELEMENT"), r, u, 2);
        lemma_prefix(str("<!ELEMENT"), r, u, 3);
    }
    assert forall|u: Seq<u32>| #[trigger] p_attlist_decl()(u) implies u.len() > 2 && u[1] == 0x21 && u[2] == 0x41 by {
        let r = cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))));
        lemma_prefix(str("<!ATTLIST"), r, u, 1);
        lemma_prefix(str("<!ATTLIST"), r, u, 2);
    }
    assert forall|u: Seq<u32>| #[trigger] p_entity_decl()(u) implies u.len() > 3 && u[1] == 0x21 && u[2] == 0x45 && u[3] == 0x4E by {
        if p_ge_decl()(u) {
            let r = cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_entity_def(), cat(opt(p_s()), lit(str(">")))))));
            lemma_prefix(str("<!ENTITY"), r, u, 1);
            lemma_prefix(str("<!ENTITY"), r, u, 2);
            lemma_prefix(str("<!ENTITY"), r, u, 3);
        } else {
            let r = cat(
                p_s(),
                cat(lit(str("%")), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_pe_def(), cat(opt(p_s()), lit(str(">")))))))),
            );
            lemma_prefix(str("<!ENTITY"), r, u, 1);
            lemma_prefix(str("<!ENTITY"), r, u, 2);
            lemma_prefix(str("<!ENTITY"), r, u, 3);
        }
    }
    assert forall|u: Seq<u32>| #[trigger] p_notation_decl()(u) implies u.len() > 2 && u[1] == 0x21 && u[2] == 0x4E by {
        let r = cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(alt(p_external_id(), p_public_id()), cat(opt(p_s()), lit(str(">")))))));
        lemma_prefix(str("<!NOTATION"), r, u, 1);
        lemma_prefix(str("<!NOTATION"), r, u, 2);
    }
    assert forall|u: Seq<u32>| #[trigger] p_pi()(u) implies u.len() > 1 && u[1] == 0x3F by {
        lemma_prefix(str("<?"), cat(cat(p_pi_target(), opt(cat(p_s(), pi_content()))), lit(str("?>"))), u, 1);
    }
    assert forall|u: Seq<u32>| #[trigger] p_comment()(u) implies u.len() > 2 && u[1] == 0x21 && u[2] == 0x2D by {
        lemma_prefix(str("<!--"), cat(star(comment_piece()), lit(str("-->"))), u, 1);
        lemma_prefix(str("<!--"), cat(star(comment_piece()), lit(str("-->"))), u, 2);
    }
}

/// A [29] `markupdecl` ends at one place, whatever follows it.
pub proof fn lemma_markupdecl_det(f: Lang)
    ensures
        det(p_markupdecl(), f),
{
    let e = p_element_decl();
    let a = p_attlist_decl();
    let n = p_entity_decl();
    let o = p_notation_decl();
    let p = p_pi();
    let c = p_comment();
    lemma_element_decl_det(f);
    lemma_attlist_decl_det(f);
    lemma_entity_decl_det(f);
    lemma_notation_decl_det(f);
    lemma_pi_det(f);
    lemma_comment_det(f);
    lemma_markupdecl_prefixes();
    // PI against the rest: `?` against `!` at index 1.
    lemma_excl_at(p, c, 1, |x: u32| x == 0x3F, |x: u32| x == 0x21);
    lemma_det2_of_excl(p, c, f);
    lemma_det_alt(p, c, f);
    let pc = alt(p, c);
    // Notation against PI and comment.
    lemma_excl_at(o, p, 1, |x: u32| x == 0x21, |x: u32| x == 0x3F);
    lemma_excl_at(o, c, 2, |x: u32| x == 0x4E, |x: u32| x == 0x2D);
    lemma_det2_of_excl(o, p, f);
    lemma_det2_of_excl(o, c, f);
    lemma_det2_sym(o, p, f);
    lemma_det2_sym(o, c, f);
    lemma_det2_alt_left(p, c, o, f);
    lemma_det2_sym(pc, o, f);
    lemma_det_alt(o, pc, f);
    let opc = alt(o, pc);
    // Entity against notation, PI, comment.
    lemma_excl_at(n, o, 2, |x: u32| x == 0x45, |x: u32| x == 0x4E);
    lemma_excl_at(n, p, 1, |x: u32| x == 0x21, |x: u32| x == 0x3F);
    lemma_excl_at(n, c, 2, |x: u32| x == 0x45, |x: u32| x == 0x2D);
    lemma_det2_of_excl(n, o, f);
    lemma_det2_of_excl(n, p, f);
    lemma_det2_of_excl(n, c, f);
    lemma_det2_sym(n, o, f);
    lemma_det2_sym(n, p, f);
    lemma_det2_sym(n, c, f);
    lemma_det2_alt_left(p, c, n, f);
    lemma_det2_alt_left(o, pc, n, f);
    lemma_det2_sym(opc, n, f);
    lemma_det_alt(n, opc, f);
    let nopc = alt(n, opc);
    // Attribute list against the rest.
    lemma_excl_at(a, n, 2, |x: u32| x == 0x41, |x: u32| x == 0x45);
    lemma_excl_at(a, o, 2, |x: u32| x == 0x41, |x: u32| x == 0x4E);
    lemma_excl_at(a, p, 1, |x: u32| x == 0x21, |x: u32| x == 0x3F);
    lemma_excl_at(a, c, 2, |x: u32| x == 0x41, |x: u32| x == 0x2D);
    lemma_det2_of_excl(a, n, f);
    lemma_det2_of_excl(a, o, f);
    lemma_det2_of_excl(a, p, f);
    lemma_det2_of_excl(a, c, f);
    lemma_det2_sym(a, n, f);
    lemma_det2_sym(a, o, f);
    lemma_det2_sym(a, p, f);
    lemma_det2_sym(a, c, f);
    lemma_det2_alt_left(p, c, a, f);
    lemma_det2_alt_left(o, pc, a, f);
    lemma_det2_alt_left(n, opc, a, f);
    lemma_det2_sym(nopc, a, f);
    lemma_det_alt(a, nopc, f);
    let anopc = alt(a, nopc);
    // Element against the rest.
    lemma_excl_at(e, a, 2, |x: u32| x == 0x45, |x: u32| x == 0x41);
    lemma_excl_at(e, n, 3, |x: u32| x == 0x4C, |x: u32| x == 0x4E);
    lemma_excl_at(e, o, 2, |x: u32| x == 0x45, |x: u32| x == 0x4E);
    lemma_excl_at(e, p, 1, |x: u32| x == 0x21, |x: u32| x == 0x3F);
    lemma_excl_at(e, c, 2, |x: u32| x == 0x45, |x: u32| x == 0x2D);
    lemma_det2_of_excl(e, a, f);
    lemma_det2_of_excl(e, n, f);
    lemma_det2_of_excl(e, o, f);
    lemma_det2_of_excl(e, p, f);
    lemma_det2_of_excl(e, c, f);
    lemma_det2_sym(e, a, f);
    lemma_det2_sym(e, n, f);
    lemma_det2_sym(e, o, f);
    lemma_det2_sym(e, p, f);
    lemma_det2_sym(e, c, f);
    lemma_det2_alt_left(p, c, e, f);
    lemma_det2_alt_left(o, pc, e, f);
    lemma_det2_alt_left(n, opc, e, f);
    lemma_det2_alt_left(a, nopc, e, f);
    lemma_det2_sym(anopc, e, f);
    lemma_det_alt(e, anopc, f);
}

// --- One split for a run of declarations and white space ----------------------------------------

/// `x[a..b]` is white space, at least one character.
pub open spec fn space_atom(x: Seq<u32>, a: int, b: int) -> bool {
    &&& a < b
    &&& forall|q: int| a <= q < b ==> space()(#[trigger] x[q])
}

/// `b` splits `x` into atoms: each a [29] `markupdecl` or white space.
#[verifier::opaque]
pub open spec fn atoms_ok(x: Seq<u32>, b: Seq<int>) -> bool {
    &&& b.len() >= 1
    &&& b[0] == 0
    &&& b[b.len() - 1] == x.len()
    &&& forall|k: int| #![trigger b[k]] 0 <= k < b.len() - 1 ==> b[k] < b[k + 1] && (p_markupdecl()(x.subrange(b[k], b[k + 1]))
        || space_atom(x, b[k], b[k + 1]))
}

/// The facts of `atoms_ok` about atom `k`.
pub proof fn lemma_atom(x: Seq<u32>, b: Seq<int>, k: int)
    requires
        atoms_ok(x, b),
    ensures
        b.len() >= 1,
        b[0] == 0,
        b[b.len() - 1] == x.len(),
        0 <= k < b.len() - 1 ==> b[k] < b[k + 1] && (p_markupdecl()(x.subrange(b[k], b[k + 1])) || space_atom(x, b[k], b[k + 1])),
{
    reveal(atoms_ok);
}

/// Atom boundaries are within `x`.
proof fn lemma_atom_bounds(x: Seq<u32>, b: Seq<int>, k: int)
    requires
        atoms_ok(x, b),
        0 <= k < b.len(),
    ensures
        0 <= b[k] <= x.len(),
    decreases b.len() - k,
{
    lemma_atom(x, b, k);
    if k + 1 < b.len() {
        lemma_atom_bounds(x, b, k + 1);
    }
    lemma_atom_lower(x, b, k);
}

/// Atom boundaries are at least 0.
proof fn lemma_atom_lower(x: Seq<u32>, b: Seq<int>, k: int)
    requires
        atoms_ok(x, b),
        0 <= k < b.len(),
    ensures
        0 <= b[k],
    decreases k,
{
    lemma_atom(x, b, k);
    if k > 0 {
        lemma_atom_lower(x, b, k - 1);
        lemma_atom(x, b, k - 1);
    }
}

/// A [29] `markupdecl` starts with `<`.
pub proof fn lemma_markupdecl_lt(t: Seq<u32>)
    requires
        p_markupdecl()(t),
    ensures
        t.len() > 0,
        t[0] == 0x3C,
{
    reveal_strlit("<!ELEMENT");
    reveal_strlit("<!ATTLIST");
    reveal_strlit("<!ENTITY");
    reveal_strlit("<!NOTATION");
    reveal_strlit("<?");
    reveal_strlit("<!--");
    lemma_markupdecl_prefixes();
    if p_element_decl()(t) {
        lemma_prefix(str("<!ELEMENT"), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_content_spec(), cat(opt(p_s()), lit(str(">"))))))), t, 0);
    } else if p_attlist_decl()(t) {
        lemma_prefix(str("<!ATTLIST"), cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">")))))), t, 0);
    } else if p_ge_decl()(t) {
        lemma_prefix(str("<!ENTITY"), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_entity_def(), cat(opt(p_s()), lit(str(">"))))))), t, 0);
    } else if p_pe_decl()(t) {
        lemma_prefix(
            str("<!ENTITY"),
            cat(p_s(), cat(lit(str("%")), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_pe_def(), cat(opt(p_s()), lit(str(">"))))))))),
            t,
            0,
        );
    } else if p_notation_decl()(t) {
        lemma_prefix(str("<!NOTATION"), cat(p_s(), cat(p_name_grammar(), cat(p_s(), cat(alt(p_external_id(), p_public_id()), cat(opt(p_s()), lit(str(">"))))))), t, 0);
    } else if p_pi()(t) {
        lemma_prefix(str("<?"), cat(cat(p_pi_target(), opt(cat(p_s(), pi_content()))), lit(str("?>"))), t, 0);
    } else {
        lemma_prefix(str("<!--"), cat(star(comment_piece()), lit(str("-->"))), t, 0);
    }
}

/// From atom `k`, skip the atoms inside white space that ends at `j`.
proof fn lemma_skip_spaces(x: Seq<u32>, b: Seq<int>, k: int, j: int) -> (k2: int)
    requires
        atoms_ok(x, b),
        0 <= k < b.len(),
        b[k] <= j <= x.len(),
        forall|q: int| b[k] <= q < j ==> space()(#[trigger] x[q]),
    ensures
        k <= k2 < b.len(),
        b[k2] <= j,
        b[k2] == j || (k2 + 1 < b.len() && j < b[k2 + 1] && space_atom(x, b[k2], b[k2 + 1])),
    decreases j - b[k],
{
    hide(p_markupdecl);
    lemma_atom(x, b, k);
    lemma_atom_bounds(x, b, k);
    if b[k] == j {
        k
    } else {
        assert(k + 1 < b.len());
        lemma_atom_bounds(x, b, k + 1);
        assert(b[k] < b[k + 1]);
        if p_markupdecl()(x.subrange(b[k], b[k + 1])) {
            lemma_markupdecl_lt(x.subrange(b[k], b[k + 1]));
            assert(x.subrange(b[k], b[k + 1])[0] == x[b[k]]);
            assert(space()(x[b[k]]));
        }
        if j < b[k + 1] {
            k
        } else {
            lemma_atom(x, b, k + 1);
            lemma_skip_spaces(x, b, k + 1, j)
        }
    }
}

/// The walk of `lemma_aligned`: from a common position `i` of the atoms and the declarations
/// up to `p`.
proof fn lemma_walk(x: Seq<u32>, b: Seq<int>, k: int, i: int, p: int, e: int)
    requires
        atoms_ok(x, b),
        0 <= k < b.len(),
        b[k] <= i <= p <= e <= x.len(),
        b[k] == i || (k + 1 < b.len() && i < b[k + 1] && space_atom(x, b[k], b[k + 1])),
        in_star(alt(p_markupdecl(), p_s()), x.subrange(i, p)),
        p_markupdecl()(x.subrange(p, e)),
    ensures
        exists|k2: int| 0 <= k2 && k2 + 1 < b.len() && b[k2] == p && #[trigger] b[k2 + 1] == e,
    decreases p - i,
{
    hide(p_markupdecl);
    hide(p_s);
    lemma_atom(x, b, k);
    lemma_atom_bounds(x, b, k);
    lemma_markupdecl_lt(x.subrange(p, e));
    assert(x.subrange(p, e)[0] == x[p]);
    lemma_markupdecl_det(anything());
    lemma_runs();
    if i == p {
        if b[k] < i {
            assert(space()(x[p]));
        } else {
            assert(k + 1 < b.len());
            lemma_atom_bounds(x, b, k + 1);
            if !p_markupdecl()(x.subrange(b[k], b[k + 1])) {
                assert(space()(x[b[k]]));
            }
            assert(anything()(x.subrange(e, e)));
            assert(anything()(x.subrange(b[k + 1], b[k + 1])));
            lemma_det2(p_markupdecl(), p_markupdecl(), anything(), x, p, e, b[k + 1]);
        }
    } else {
        let u = x.subrange(i, p);
        let m = choose|m: int| 1 <= m <= u.len() && #[trigger] alt(p_markupdecl(), p_s())(u.subrange(0, m)) && in_star(
            alt(p_markupdecl(), p_s()),
            u.subrange(m, u.len() as int),
        );
        assert(u.subrange(0, m) =~= x.subrange(i, i + m));
        assert(u.subrange(m, u.len() as int) =~= x.subrange(i + m, p));
        if p_markupdecl()(x.subrange(i, i + m)) {
            lemma_markupdecl_lt(x.subrange(i, i + m));
            assert(x.subrange(i, i + m)[0] == x[i]);
            if b[k] < i {
                assert(space()(x[i]));
            }
            assert(k + 1 < b.len());
            lemma_atom_bounds(x, b, k + 1);
            if !p_markupdecl()(x.subrange(b[k], b[k + 1])) {
                assert(space()(x[b[k]]));
            }
            assert(anything()(x.subrange(i + m, i + m)));
            assert(anything()(x.subrange(b[k + 1], b[k + 1])));
            lemma_det2(p_markupdecl(), p_markupdecl(), anything(), x, i, i + m, b[k + 1]);
            lemma_walk(x, b, k + 1, i + m, p, e);
        } else {
            let j = i + m;
            assert forall|q: int| b[k] <= q < j implies space()(#[trigger] x[q]) by {
                if q >= i {
                    assert(x.subrange(i, j)[q - i] == x[q]);
                }
            }
            let k2 = lemma_skip_spaces(x, b, k, j);
            lemma_walk(x, b, k2, j, p, e);
        }
    }
}

/// A [29] `markupdecl` that starts after whole declarations and white space, in a text split
/// into atoms, is one of the atoms.
pub proof fn lemma_aligned(x: Seq<u32>, b: Seq<int>, p: int, e: int)
    requires
        atoms_ok(x, b),
        0 <= p <= e <= x.len(),
        star(alt(p_markupdecl(), p_s()))(x.subrange(0, p)),
        p_markupdecl()(x.subrange(p, e)),
    ensures
        exists|k: int| 0 <= k && k + 1 < b.len() && b[k] == p && #[trigger] b[k + 1] == e,
{
    lemma_atom(x, b, 0);
    lemma_walk(x, b, 0, 0, p, e);
}

} // verus!
