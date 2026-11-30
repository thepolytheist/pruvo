//! Generic lemmas for recursive productions written by nesting depth (decision 0004).
//!
//! A recursive production is a function `f` from the language of its inner occurrences to
//! its own language (`element_with`, `cp_with`). `iter_at(f, d)` is the strings nested at
//! most `d` deep and `fix(f)` their union. If every inner occurrence sits behind at least one
//! occurrence of a marker character `c` (`<` for elements), then `f` *nests* in `c`
//! (`nests`), and for any such `f`:
//!
//! - deeper is more (`lemma_iter_mono`);
//! - a string with `p` markers is nested at most `p + 1` deep (`lemma_iter_bound`), so within
//!   an input `s`, depth `count_of(c, s) + 1` decides every part (`lemma_fix_in_input`);
//! - `fix(f)` satisfies the production as written: `fix(f) == f(fix(f))` (`lemma_fix_point`).
//!
//! `sub_within` and its lemmas show that a combinator expression nests: replacing an operand
//! on strings with at most `n` markers changes the expression only on strings with more.

#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

// --- Counting a marker character ------------------------------------------------------------

/// The number of `c` in `s`.
pub open spec fn count_of(c: u32, s: Seq<u32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        count_of(c, s.drop_last()) + if s.last() == c {
            1nat
        } else {
            0nat
        }
    }
}

pub proof fn lemma_count_append(c: u32, a: Seq<u32>, b: Seq<u32>)
    ensures
        count_of(c, a + b) == count_of(c, a) + count_of(c, b),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_count_append(c, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    } else {
        assert(a + b =~= a);
    }
}

pub proof fn lemma_count_split(c: u32, t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        count_of(c, t.subrange(0, i)) + count_of(c, t.subrange(i, t.len() as int)) == count_of(
            c,
            t,
        ),
{
    lemma_count_append(c, t.subrange(0, i), t.subrange(i, t.len() as int));
    assert(t.subrange(0, i) + t.subrange(i, t.len() as int) =~= t);
}

pub proof fn lemma_count_sub(c: u32, s: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        count_of(c, s.subrange(i, j)) <= count_of(c, s),
{
    lemma_count_split(c, s, j);
    lemma_count_split(c, s.subrange(0, j), i);
    assert(s.subrange(0, j).subrange(i, j) =~= s.subrange(i, j));
}

pub proof fn lemma_count_len(c: u32, s: Seq<u32>)
    ensures
        count_of(c, s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_len(c, s.drop_last());
    }
}

/// Every string in `l` contains at least one `c`.
pub open spec fn has_marker(c: u32, l: Lang) -> bool {
    forall|x: Seq<u32>| #[trigger] l(x) ==> count_of(c, x) >= 1
}

/// A language that starts with a literal containing `c` has the marker.
pub proof fn lemma_has_marker_lit(c: u32, t: Seq<u32>, r: Lang)
    requires
        count_of(c, t) >= 1,
    ensures
        has_marker(c, cat(lit(t), r)),
{
    assert forall|x: Seq<u32>| #[trigger] cat(lit(t), r)(x) implies count_of(c, x) >= 1 by {
        let i = choose|i: int|
            0 <= i <= x.len() && lit(t)(x.subrange(0, i)) && r(x.subrange(i, x.len() as int));
        lemma_count_split(c, x, i);
    }
}

// --- Replacing an operand on strings with few markers ---------------------------------------

/// Every string with at most `n` `c` that is in `a` is in `b`.
pub open spec fn sub_within(c: u32, a: Lang, b: Lang, n: int) -> bool {
    forall|t: Seq<u32>| count_of(c, t) <= n && #[trigger] a(t) ==> b(t)
}

pub proof fn lemma_sub_refl(c: u32, a: Lang, n: int)
    ensures
        sub_within(c, a, a, n),
{
}

pub proof fn lemma_sub_alt(c: u32, a1: Lang, a2: Lang, b1: Lang, b2: Lang, n: int)
    requires
        sub_within(c, a1, b1, n),
        sub_within(c, a2, b2, n),
    ensures
        sub_within(c, alt(a1, a2), alt(b1, b2), n),
{
    assert forall|t: Seq<u32>| count_of(c, t) <= n && #[trigger] alt(a1, a2)(t) implies alt(
        b1,
        b2,
    )(t) by {
        if a1(t) {
            assert(b1(t));
        } else {
            assert(b2(t));
        }
    }
}

pub proof fn lemma_sub_opt(c: u32, a: Lang, b: Lang, n: int)
    requires
        sub_within(c, a, b, n),
    ensures
        sub_within(c, opt(a), opt(b), n),
{
    assert forall|t: Seq<u32>| count_of(c, t) <= n && #[trigger] opt(a)(t) implies opt(b)(t) by {
        if t.len() > 0 {
            assert(a(t));
        }
    }
}

pub proof fn lemma_sub_cat(c: u32, a1: Lang, a2: Lang, b1: Lang, b2: Lang, n: int)
    requires
        sub_within(c, a1, b1, n),
        sub_within(c, a2, b2, n),
    ensures
        sub_within(c, cat(a1, a2), cat(b1, b2), n),
{
    assert forall|t: Seq<u32>| count_of(c, t) <= n && #[trigger] cat(a1, a2)(t) implies cat(
        b1,
        b2,
    )(t) by {
        let i = choose|i: int|
            0 <= i <= t.len() && a1(t.subrange(0, i)) && a2(t.subrange(i, t.len() as int));
        lemma_count_split(c, t, i);
        assert(b1(t.subrange(0, i)));
        assert(b2(t.subrange(i, t.len() as int)));
    }
}

proof fn lemma_sub_in_star(c: u32, a: Lang, b: Lang, n: int, t: Seq<u32>)
    requires
        sub_within(c, a, b, n),
        count_of(c, t) <= n,
        in_star(a, t),
    ensures
        in_star(b, t),
    decreases t.len(),
{
    if t.len() > 0 {
        let i = choose|i: int|
            1 <= i <= t.len() && #[trigger] a(t.subrange(0, i)) && in_star(
                a,
                t.subrange(i, t.len() as int),
            );
        lemma_count_split(c, t, i);
        lemma_sub_in_star(c, a, b, n, t.subrange(i, t.len() as int));
        assert(b(t.subrange(0, i)));
    }
}

pub proof fn lemma_sub_star(c: u32, a: Lang, b: Lang, n: int)
    requires
        sub_within(c, a, b, n),
    ensures
        sub_within(c, star(a), star(b), n),
{
    assert forall|t: Seq<u32>| count_of(c, t) <= n && #[trigger] star(a)(t) implies star(b)(t) by {
        lemma_sub_in_star(c, a, b, n, t);
    }
}

pub proof fn lemma_sub_plus(c: u32, a: Lang, b: Lang, n: int)
    requires
        sub_within(c, a, b, n),
    ensures
        sub_within(c, plus(a), plus(b), n),
{
    lemma_sub_star(c, a, b, n);
    lemma_sub_cat(c, a, star(a), b, star(b), n);
}

/// A part with a marker in front of the operand takes one of the string's markers.
pub proof fn lemma_sub_lead(c: u32, l: Lang, ra: Lang, rb: Lang, n: int)
    requires
        has_marker(c, l),
        sub_within(c, ra, rb, n),
    ensures
        sub_within(c, cat(l, ra), cat(l, rb), n + 1),
{
    assert forall|t: Seq<u32>| count_of(c, t) <= n + 1 && #[trigger] cat(l, ra)(t) implies cat(
        l,
        rb,
    )(t) by {
        let i = choose|i: int|
            0 <= i <= t.len() && l(t.subrange(0, i)) && ra(t.subrange(i, t.len() as int));
        lemma_count_split(c, t, i);
        assert(rb(t.subrange(i, t.len() as int)));
    }
}

// --- Depth ----------------------------------------------------------------------------------

/// The strings of the recursive production `f` nested at most `d` deep.
pub open spec fn iter_at(f: spec_fn(Lang) -> Lang, d: nat) -> Lang
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>| false
    } else {
        f(iter_at(f, (d - 1) as nat))
    }
}

/// The strings of the recursive production `f` nested to any depth.
pub open spec fn fix(f: spec_fn(Lang) -> Lang) -> Lang {
    |s: Seq<u32>| exists|d: nat| #[trigger] iter_at(f, d)(s)
}

/// Every inner occurrence in `f` sits behind at least one `c`: replacing the operand on
/// strings with at most `n` markers changes `f` only on strings with more than `n + 1`.
pub open spec fn nests(c: u32, f: spec_fn(Lang) -> Lang) -> bool {
    forall|a: Lang, b: Lang, n: int| #[trigger]
        sub_within(c, a, b, n) ==> sub_within(c, f(a), f(b), n + 1)
}

/// Deeper is more.
pub proof fn lemma_iter_mono(c: u32, f: spec_fn(Lang) -> Lang, d: nat)
    requires
        nests(c, f),
    ensures
        forall|t: Seq<u32>| #[trigger] iter_at(f, d)(t) ==> iter_at(f, d + 1)(t),
    decreases d,
{
    if d > 0 {
        let dm = (d - 1) as nat;
        lemma_iter_mono(c, f, dm);
        assert(iter_at(f, d) == f(iter_at(f, dm)));
        assert(iter_at(f, d + 1) == f(iter_at(f, d)));
        assert forall|t: Seq<u32>| #[trigger] iter_at(f, d)(t) implies iter_at(f, d + 1)(t) by {
            let n = count_of(c, t) as int;
            assert(sub_within(c, iter_at(f, dm), iter_at(f, d), n));
        }
    }
}

pub proof fn lemma_iter_mono_le(c: u32, f: spec_fn(Lang) -> Lang, d1: nat, d2: nat)
    requires
        nests(c, f),
        d1 <= d2,
    ensures
        forall|t: Seq<u32>| #[trigger] iter_at(f, d1)(t) ==> iter_at(f, d2)(t),
    decreases d2 - d1,
{
    if d1 < d2 {
        lemma_iter_mono(c, f, d1);
        lemma_iter_mono_le(c, f, d1 + 1, d2);
    }
}

/// A string with `p` markers is nested at most `p + 1` deep.
pub proof fn lemma_iter_bound(c: u32, f: spec_fn(Lang) -> Lang, d: nat)
    requires
        nests(c, f),
    ensures
        forall|t: Seq<u32>| #[trigger] iter_at(f, d)(t) ==> iter_at(f, count_of(c, t) + 1)(t),
    decreases d,
{
    if d > 0 {
        let dm = (d - 1) as nat;
        lemma_iter_bound(c, f, dm);
        assert(iter_at(f, d) == f(iter_at(f, dm)));
        assert forall|t: Seq<u32>| #[trigger] iter_at(f, d)(t) implies iter_at(
            f,
            count_of(c, t) + 1,
        )(t) by {
            let p = count_of(c, t);
            assert forall|u: Seq<u32>| count_of(c, u) <= p - 1 && #[trigger] iter_at(f, dm)(
                u,
            ) implies iter_at(f, p)(u) by {
                assert(iter_at(f, count_of(c, u) + 1)(u));
                lemma_iter_mono_le(c, f, count_of(c, u) + 1, p);
            }
            assert(sub_within(c, iter_at(f, dm), iter_at(f, p), p - 1));
            assert(iter_at(f, p + 1) == f(iter_at(f, p)));
        }
    }
}

/// A string is in `fix(f)` exactly when it is nested at most `count + 1` deep.
pub proof fn lemma_fix_iff(c: u32, f: spec_fn(Lang) -> Lang, t: Seq<u32>)
    requires
        nests(c, f),
    ensures
        fix(f)(t) == iter_at(f, count_of(c, t) + 1)(t),
{
    if fix(f)(t) {
        let d = choose|d: nat| #[trigger] iter_at(f, d)(t);
        lemma_iter_bound(c, f, d);
    }
}

/// **The production holds as written**: `fix(f) == f(fix(f))`.
pub proof fn lemma_fix_point(c: u32, f: spec_fn(Lang) -> Lang, t: Seq<u32>)
    requires
        nests(c, f),
    ensures
        fix(f)(t) == f(fix(f))(t),
{
    if fix(f)(t) {
        let d = choose|d: nat| #[trigger] iter_at(f, d)(t);
        assert(d > 0);
        let dm = (d - 1) as nat;
        assert(iter_at(f, d) == f(iter_at(f, dm)));
        assert forall|u: Seq<u32>| count_of(c, u) <= count_of(c, t) && #[trigger] iter_at(f, dm)(
            u,
        ) implies fix(f)(u) by {}
        assert(sub_within(c, iter_at(f, dm), fix(f), count_of(c, t) as int));
    }
    if f(fix(f))(t) {
        let p = count_of(c, t);
        assert forall|u: Seq<u32>| count_of(c, u) <= p - 1 && #[trigger] fix(f)(u) implies iter_at(
            f,
            p,
        )(u) by {
            lemma_fix_iff(c, f, u);
            lemma_iter_mono_le(c, f, count_of(c, u) + 1, p);
        }
        assert(sub_within(c, fix(f), iter_at(f, p), p - 1));
        assert(iter_at(f, p + 1) == f(iter_at(f, p)));
        assert(iter_at(f, p + 1)(t));
    }
}

/// Within an input `s`, depth `d > count_of(c, s)` decides `fix(f)` for every part.
pub proof fn lemma_fix_in_input(c: u32, f: spec_fn(Lang) -> Lang, s: Seq<u32>, d: nat)
    requires
        nests(c, f),
        d >= count_of(c, s) + 1,
    ensures
        forall|i: int, j: int|
            0 <= i <= j <= s.len() ==> fix(f)(#[trigger] s.subrange(i, j)) == iter_at(f, d)(
                s.subrange(i, j),
            ),
{
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() implies fix(f)(
        #[trigger] s.subrange(i, j),
    ) == iter_at(f, d)(s.subrange(i, j)) by {
        let t = s.subrange(i, j);
        lemma_fix_iff(c, f, t);
        lemma_count_sub(c, s, i, j);
        lemma_iter_mono_le(c, f, count_of(c, t) + 1, d);
    }
}

// --- Locality: stopping early once a table stops changing -----------------------------------
//
// A combinator expression decides a part of the input `s` from its operands' verdicts on
// parts of `s` only. So if one depth agrees with the next on every part of `s`, every deeper
// depth does too, and a checker can stop iterating as soon as its table repeats.

/// Every part of `s` in `a` is in `b`.
pub open spec fn inside(s: Seq<u32>, a: Lang, b: Lang) -> bool {
    forall|i: int, j: int| 0 <= i <= j <= s.len() && #[trigger] a(s.subrange(i, j)) ==> b(s.subrange(i, j))
}

/// `a` and `b` agree on every part of `s`.
pub open spec fn agree_in(s: Seq<u32>, a: Lang, b: Lang) -> bool {
    inside(s, a, b) && inside(s, b, a)
}

pub proof fn lemma_inside_refl(s: Seq<u32>, a: Lang)
    ensures
        inside(s, a, a),
{
}

pub proof fn lemma_inside_alt(s: Seq<u32>, a1: Lang, a2: Lang, b1: Lang, b2: Lang)
    requires
        inside(s, a1, b1),
        inside(s, a2, b2),
    ensures
        inside(s, alt(a1, a2), alt(b1, b2)),
{
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() && #[trigger] alt(a1, a2)(s.subrange(i, j)) implies alt(b1, b2)(s.subrange(i, j)) by {
        if a1(s.subrange(i, j)) {
            assert(b1(s.subrange(i, j)));
        } else {
            assert(b2(s.subrange(i, j)));
        }
    }
}

pub proof fn lemma_inside_opt(s: Seq<u32>, a: Lang, b: Lang)
    requires
        inside(s, a, b),
    ensures
        inside(s, opt(a), opt(b)),
{
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() && #[trigger] opt(a)(s.subrange(i, j)) implies opt(b)(s.subrange(i, j)) by {
        if s.subrange(i, j).len() > 0 {
            assert(a(s.subrange(i, j)));
        }
    }
}

pub proof fn lemma_inside_cat(s: Seq<u32>, a1: Lang, a2: Lang, b1: Lang, b2: Lang)
    requires
        inside(s, a1, b1),
        inside(s, a2, b2),
    ensures
        inside(s, cat(a1, a2), cat(b1, b2)),
{
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() && #[trigger] cat(a1, a2)(s.subrange(i, j)) implies cat(b1, b2)(s.subrange(i, j)) by {
        let t = s.subrange(i, j);
        let m = choose|m: int| 0 <= m <= t.len() && a1(t.subrange(0, m)) && a2(t.subrange(m, t.len() as int));
        assert(t.subrange(0, m) =~= s.subrange(i, i + m));
        assert(t.subrange(m, t.len() as int) =~= s.subrange(i + m, j));
        assert(b1(s.subrange(i, i + m)));
        assert(b2(s.subrange(i + m, j)));
    }
}

proof fn lemma_inside_in_star(s: Seq<u32>, a: Lang, b: Lang, i: int, j: int)
    requires
        inside(s, a, b),
        0 <= i <= j <= s.len(),
        in_star(a, s.subrange(i, j)),
    ensures
        in_star(b, s.subrange(i, j)),
    decreases j - i,
{
    let t = s.subrange(i, j);
    if t.len() > 0 {
        let m = choose|m: int| 1 <= m <= t.len() && #[trigger] a(t.subrange(0, m)) && in_star(a, t.subrange(m, t.len() as int));
        assert(t.subrange(0, m) =~= s.subrange(i, i + m));
        assert(t.subrange(m, t.len() as int) =~= s.subrange(i + m, j));
        lemma_inside_in_star(s, a, b, i + m, j);
        assert(b(s.subrange(i, i + m)));
        assert(b(t.subrange(0, m)));
    }
}

pub proof fn lemma_inside_star(s: Seq<u32>, a: Lang, b: Lang)
    requires
        inside(s, a, b),
    ensures
        inside(s, star(a), star(b)),
{
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() && #[trigger] star(a)(s.subrange(i, j)) implies star(b)(s.subrange(i, j)) by {
        lemma_inside_in_star(s, a, b, i, j);
    }
}

pub proof fn lemma_inside_plus(s: Seq<u32>, a: Lang, b: Lang)
    requires
        inside(s, a, b),
    ensures
        inside(s, plus(a), plus(b)),
{
    lemma_inside_star(s, a, b);
    lemma_inside_cat(s, a, star(a), b, star(b));
}

/// `f` decides each part of an input from its operand's verdicts on parts of that input.
pub open spec fn local(f: spec_fn(Lang) -> Lang) -> bool {
    forall|s: Seq<u32>, a: Lang, b: Lang| #[trigger] inside(s, a, b) ==> inside(s, f(a), f(b))
}

/// Once two consecutive depths agree on every part of `s`, every deeper depth agrees with
/// them.
pub proof fn lemma_iter_stable(f: spec_fn(Lang) -> Lang, s: Seq<u32>, d: nat, e: nat)
    requires
        local(f),
        agree_in(s, iter_at(f, d), iter_at(f, d + 1)),
        d <= e,
    ensures
        agree_in(s, iter_at(f, d), iter_at(f, e)),
    decreases e - d,
{
    if d < e {
        assert(iter_at(f, d + 1) == f(iter_at(f, d)));
        assert(iter_at(f, d + 2) == f(iter_at(f, d + 1)));
        assert(inside(s, iter_at(f, d + 1), iter_at(f, d + 2)));
        assert(inside(s, iter_at(f, d + 2), iter_at(f, d + 1)));
        lemma_iter_stable(f, s, d + 1, e);
    }
}

} // verus!
