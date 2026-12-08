//! Checkers for XML 1.0 (Fifth Edition) §3.2 element type declarations, and the proofs
//! about the depth-indexed content particles of `crate::element_decl` (decision 0004).
//!
//! Content particles are recursive, so their checker is a table: for every start position
//! in the input, the ends of `cp_at(d)`, computed for `d = 1, 2, ...` from the table one
//! level down. Depth `lparens(s) + 1` decides [48] for every part of the input `s`
//! (`lemma_cp_in_input`), and the productions that contain `cp` use that table as their
//! `cp` operand. No content particle contains `>` (`lemma_cp_avoids_gt`), so
//! `cp_table_full` builds the table window by window between `>`s, each at its own depth.

#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::common::space;
#[cfg(verus_only)]
use crate::element_decl::*;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::common::{ends_opt_s, ends_s, w_opt_s, w_s};
use crate::interp::ends::*;
#[cfg(verus_only)]
use crate::interp::grammar::{
    avoids, free_of, lemma_avoids_alt, lemma_avoids_cat, lemma_avoids_class, lemma_avoids_lit,
    lemma_avoids_opt, lemma_avoids_plus, lemma_avoids_star,
};
use crate::interp::names::{ends_name, w_name};
use crate::interp::wends::*;
#[cfg(verus_only)]
use crate::names::{name_char, name_start_char, p_name_grammar};
use vstd::prelude::*;

verus! {

// --- The number of `(`: the measure that bounds nesting depth ------------------------------

/// The number of `(` in `s`. A content particle nested `d` deep contains at least `d - 1`
/// of them, so `lparens(s) + 1` bounds the depth needed for any part of `s`.
pub open spec fn lparens(s: Seq<u32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        lparens(s.drop_last()) + if s.last() == 0x28 {
            1nat
        } else {
            0nat
        }
    }
}

pub proof fn lemma_lparens_append(a: Seq<u32>, b: Seq<u32>)
    ensures
        lparens(a + b) == lparens(a) + lparens(b),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_lparens_append(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    } else {
        assert(a + b =~= a);
    }
}

pub proof fn lemma_lparens_split(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        lparens(t.subrange(0, i)) + lparens(t.subrange(i, t.len() as int)) == lparens(t),
{
    lemma_lparens_append(t.subrange(0, i), t.subrange(i, t.len() as int));
    assert(t.subrange(0, i) + t.subrange(i, t.len() as int) =~= t);
}

pub proof fn lemma_lparens_sub(s: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        lparens(s.subrange(i, j)) <= lparens(s),
{
    lemma_lparens_split(s, j);
    lemma_lparens_split(s.subrange(0, j), i);
    assert(s.subrange(0, j).subrange(i, j) =~= s.subrange(i, j));
}

pub proof fn lemma_lparens_len(s: Seq<u32>)
    ensures
        lparens(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_lparens_len(s.drop_last());
    }
}

pub proof fn lemma_lparens_open()
    ensures
        lparens(str("(")) == 1,
{
    reveal_strlit("(");
    let x = str("(");
    assert(x.len() == 1);
    assert(x[0] == 0x28u32);
    assert(x.last() == 0x28u32);
    assert(x.drop_last().len() == 0);
    assert(lparens(x.drop_last()) == 0);
}

// --- Replacing an operand on short strings --------------------------------------------------

/// Every string with at most `n` `(` that is in `a` is in `b`.
pub open spec fn sub_upto(a: Lang, b: Lang, n: int) -> bool {
    forall|t: Seq<u32>| lparens(t) <= n && #[trigger] a(t) ==> b(t)
}

pub proof fn lemma_sub_refl(a: Lang, n: int)
    ensures
        sub_upto(a, a, n),
{
}

pub proof fn lemma_sub_alt(a1: Lang, a2: Lang, b1: Lang, b2: Lang, n: int)
    requires
        sub_upto(a1, b1, n),
        sub_upto(a2, b2, n),
    ensures
        sub_upto(alt(a1, a2), alt(b1, b2), n),
{
    assert forall|t: Seq<u32>| lparens(t) <= n && #[trigger] alt(a1, a2)(t) implies alt(b1, b2)(
        t,
    ) by {
        if a1(t) {
            assert(b1(t));
        } else {
            assert(b2(t));
        }
    }
}

pub proof fn lemma_sub_opt(a: Lang, b: Lang, n: int)
    requires
        sub_upto(a, b, n),
    ensures
        sub_upto(opt(a), opt(b), n),
{
    assert forall|t: Seq<u32>| lparens(t) <= n && #[trigger] opt(a)(t) implies opt(b)(t) by {
        if t.len() > 0 {
            assert(a(t));
        }
    }
}

pub proof fn lemma_sub_cat(a1: Lang, a2: Lang, b1: Lang, b2: Lang, n: int)
    requires
        sub_upto(a1, b1, n),
        sub_upto(a2, b2, n),
    ensures
        sub_upto(cat(a1, a2), cat(b1, b2), n),
{
    assert forall|t: Seq<u32>| lparens(t) <= n && #[trigger] cat(a1, a2)(t) implies cat(b1, b2)(
        t,
    ) by {
        let i = choose|i: int|
            0 <= i <= t.len() && a1(t.subrange(0, i)) && a2(t.subrange(i, t.len() as int));
        lemma_lparens_split(t, i);
        assert(b1(t.subrange(0, i)));
        assert(b2(t.subrange(i, t.len() as int)));
    }
}

proof fn lemma_sub_in_star(a: Lang, b: Lang, n: int, t: Seq<u32>)
    requires
        sub_upto(a, b, n),
        lparens(t) <= n,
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
        lemma_lparens_split(t, i);
        lemma_sub_in_star(a, b, n, t.subrange(i, t.len() as int));
        assert(b(t.subrange(0, i)));
    }
}

pub proof fn lemma_sub_star(a: Lang, b: Lang, n: int)
    requires
        sub_upto(a, b, n),
    ensures
        sub_upto(star(a), star(b), n),
{
    assert forall|t: Seq<u32>| lparens(t) <= n && #[trigger] star(a)(t) implies star(b)(t) by {
        lemma_sub_in_star(a, b, n, t);
    }
}

pub proof fn lemma_sub_plus(a: Lang, b: Lang, n: int)
    requires
        sub_upto(a, b, n),
    ensures
        sub_upto(plus(a), plus(b), n),
{
    lemma_sub_star(a, b, n);
    lemma_sub_cat(a, star(a), b, star(b), n);
}

/// The part of [49] and [50] after `(`: `S? cp ( S? sep S? cp )op S? ')'`.
proof fn lemma_sub_group_rest(a: Lang, b: Lang, n: int)
    requires
        sub_upto(a, b, n),
    ensures
        sub_upto(
            cat(opt(p_s()), cat(a, cat(plus(cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), a)))), cat(opt(p_s()), lit(str(")")))))),
            cat(opt(p_s()), cat(b, cat(plus(cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), b)))), cat(opt(p_s()), lit(str(")")))))),
            n,
        ),
        sub_upto(
            cat(opt(p_s()), cat(a, cat(star(cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), a)))), cat(opt(p_s()), lit(str(")")))))),
            cat(opt(p_s()), cat(b, cat(star(cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), b)))), cat(opt(p_s()), lit(str(")")))))),
            n,
        ),
{
    let os = opt(p_s());
    let close = cat(os, lit(str(")")));
    lemma_sub_refl(os, n);
    lemma_sub_refl(close, n);
    lemma_sub_refl(lit(str("|")), n);
    lemma_sub_refl(lit(str(",")), n);
    lemma_sub_cat(os, a, os, b, n);
    lemma_sub_cat(lit(str("|")), cat(os, a), lit(str("|")), cat(os, b), n);
    lemma_sub_cat(os, cat(lit(str("|")), cat(os, a)), os, cat(lit(str("|")), cat(os, b)), n);
    lemma_sub_cat(lit(str(",")), cat(os, a), lit(str(",")), cat(os, b), n);
    lemma_sub_cat(os, cat(lit(str(",")), cat(os, a)), os, cat(lit(str(",")), cat(os, b)), n);
    let ma = cat(os, cat(lit(str("|")), cat(os, a)));
    let mb = cat(os, cat(lit(str("|")), cat(os, b)));
    let ca = cat(os, cat(lit(str(",")), cat(os, a)));
    let cb = cat(os, cat(lit(str(",")), cat(os, b)));
    lemma_sub_plus(ma, mb, n);
    lemma_sub_star(ca, cb, n);
    lemma_sub_cat(plus(ma), close, plus(mb), close, n);
    lemma_sub_cat(star(ca), close, star(cb), close, n);
    lemma_sub_cat(a, cat(plus(ma), close), b, cat(plus(mb), close), n);
    lemma_sub_cat(a, cat(star(ca), close), b, cat(star(cb), close), n);
    lemma_sub_cat(os, cat(a, cat(plus(ma), close)), os, cat(b, cat(plus(mb), close)), n);
    lemma_sub_cat(os, cat(a, cat(star(ca), close)), os, cat(b, cat(star(cb), close)), n);
}

/// `'(' r`: the `(` holds one of the string's `(`, so `r` has one fewer.
proof fn lemma_sub_open(ra: Lang, rb: Lang, n: int)
    requires
        sub_upto(ra, rb, n),
    ensures
        sub_upto(cat(lit(str("(")), ra), cat(lit(str("(")), rb), n + 1),
{
    assert forall|t: Seq<u32>| lparens(t) <= n + 1 && #[trigger] cat(lit(str("(")), ra)(
        t,
    ) implies cat(lit(str("(")), rb)(t) by {
        let i = choose|i: int|
            0 <= i <= t.len() && lit(str("("))(t.subrange(0, i)) && ra(
                t.subrange(i, t.len() as int),
            );
        lemma_lparens_split(t, i);
        lemma_lparens_open();
        assert(rb(t.subrange(i, t.len() as int)));
    }
}

/// Replacing the inner `cp` of [48] on strings with at most `n` `(` changes [48] only on
/// strings with more than `n + 1`: every inner `cp` sits inside a `(`.
pub proof fn lemma_sub_cp_with(a: Lang, b: Lang, n: int)
    requires
        sub_upto(a, b, n),
    ensures
        sub_upto(choice_with(a), choice_with(b), n + 1),
        sub_upto(seq_with(a), seq_with(b), n + 1),
        sub_upto(cp_with(a), cp_with(b), n + 1),
{
    lemma_sub_group_rest(a, b, n);
    let os = opt(p_s());
    let close = cat(os, lit(str(")")));
    lemma_sub_open(
        cat(os, cat(a, cat(plus(cat(os, cat(lit(str("|")), cat(os, a)))), close))),
        cat(os, cat(b, cat(plus(cat(os, cat(lit(str("|")), cat(os, b)))), close))),
        n,
    );
    lemma_sub_open(
        cat(os, cat(a, cat(star(cat(os, cat(lit(str(",")), cat(os, a)))), close))),
        cat(os, cat(b, cat(star(cat(os, cat(lit(str(",")), cat(os, b)))), close))),
        n,
    );
    lemma_sub_refl(p_name_grammar(), n + 1);
    lemma_sub_refl(opt(quantifier()), n + 1);
    lemma_sub_alt(choice_with(a), seq_with(a), choice_with(b), seq_with(b), n + 1);
    lemma_sub_alt(
        p_name_grammar(),
        alt(choice_with(a), seq_with(a)),
        p_name_grammar(),
        alt(choice_with(b), seq_with(b)),
        n + 1,
    );
    lemma_sub_cat(
        alt(p_name_grammar(), alt(choice_with(a), seq_with(a))),
        opt(quantifier()),
        alt(p_name_grammar(), alt(choice_with(b), seq_with(b))),
        opt(quantifier()),
        n + 1,
    );
}

// --- Depth ----------------------------------------------------------------------------------

/// Deeper is more: `cp_at(d)` is contained in `cp_at(d + 1)`.
pub proof fn lemma_cp_at_mono(d: nat)
    ensures
        forall|t: Seq<u32>| #[trigger] cp_at(d)(t) ==> cp_at(d + 1)(t),
    decreases d,
{
    if d > 0 {
        let dm = (d - 1) as nat;
        lemma_cp_at_mono(dm);
        assert(cp_at(d) == cp_with(cp_at(dm)));
        assert(cp_at(d + 1) == cp_with(cp_at(d)));
        assert forall|t: Seq<u32>| #[trigger] cp_at(d)(t) implies cp_at(d + 1)(t) by {
            let n = lparens(t) as int;
            assert(sub_upto(cp_at(dm), cp_at(d), n));
            lemma_sub_cp_with(cp_at(dm), cp_at(d), n);
        }
    }
}

pub proof fn lemma_cp_at_mono_le(d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        forall|t: Seq<u32>| #[trigger] cp_at(d1)(t) ==> cp_at(d2)(t),
    decreases d2 - d1,
{
    if d1 < d2 {
        lemma_cp_at_mono(d1);
        lemma_cp_at_mono_le(d1 + 1, d2);
    }
}

/// A content particle with `p` `(` is nested at most `p + 1` deep.
pub proof fn lemma_cp_at_bound(d: nat)
    ensures
        forall|t: Seq<u32>| #[trigger] cp_at(d)(t) ==> cp_at(lparens(t) + 1)(t),
    decreases d,
{
    if d > 0 {
        let dm = (d - 1) as nat;
        lemma_cp_at_bound(dm);
        assert(cp_at(d) == cp_with(cp_at(dm)));
        assert forall|t: Seq<u32>| #[trigger] cp_at(d)(t) implies cp_at(lparens(t) + 1)(t) by {
            let p = lparens(t);
            assert forall|u: Seq<u32>| lparens(u) <= p - 1 && #[trigger] cp_at(dm)(u) implies cp_at(
                p,
            )(u) by {
                assert(cp_at(lparens(u) + 1)(u));
                lemma_cp_at_mono_le(lparens(u) + 1, p);
            }
            lemma_sub_cp_with(cp_at(dm), cp_at(p), p - 1);
            assert(cp_at(p + 1) == cp_with(cp_at(p)));
        }
    }
}

/// A string is a content particle exactly when it is one nested at most `lparens + 1` deep.
pub proof fn lemma_cp_iff(t: Seq<u32>)
    ensures
        p_cp()(t) == cp_at(lparens(t) + 1)(t),
{
    if p_cp()(t) {
        let d = choose|d: nat| #[trigger] cp_at(d)(t);
        lemma_cp_at_bound(d);
    }
}

/// **[48] holds as written**: the content particles of any depth are exactly the strings
/// that match `(Name | choice | seq) ('?' | '*' | '+')?` with content particles of any depth
/// inside.
pub proof fn lemma_cp_fixpoint(t: Seq<u32>)
    ensures
        p_cp()(t) == cp_with(p_cp())(t),
{
    if p_cp()(t) {
        let d = choose|d: nat| #[trigger] cp_at(d)(t);
        assert(d > 0);
        let dm = (d - 1) as nat;
        assert(cp_at(d) == cp_with(cp_at(dm)));
        assert forall|u: Seq<u32>| lparens(u) <= lparens(t) && #[trigger] cp_at(dm)(u) implies p_cp()(
            u,
        ) by {}
        lemma_sub_cp_with(cp_at(dm), p_cp(), lparens(t) as int);
    }
    if cp_with(p_cp())(t) {
        let p = lparens(t);
        assert forall|u: Seq<u32>| lparens(u) <= p - 1 && #[trigger] p_cp()(u) implies cp_at(p)(
            u,
        ) by {
            lemma_cp_iff(u);
            lemma_cp_at_mono_le(lparens(u) + 1, p);
        }
        lemma_sub_cp_with(p_cp(), cp_at(p), p - 1);
        assert(cp_at(p + 1) == cp_with(cp_at(p)));
        assert(cp_at(p + 1)(t));
    }
}

/// Within an input `s`, every part's content-particle status is decided at depth `d` once
/// `d > lparens(s)`.
pub proof fn lemma_cp_in_input(s: Seq<u32>, d: nat)
    requires
        d >= lparens(s) + 1,
    ensures
        forall|i: int, j: int|
            0 <= i <= j <= s.len() ==> p_cp()(#[trigger] s.subrange(i, j)) == cp_at(d)(
                s.subrange(i, j),
            ),
{
    assert forall|i: int, j: int| 0 <= i <= j <= s.len() implies p_cp()(
        #[trigger] s.subrange(i, j),
    ) == cp_at(d)(s.subrange(i, j)) by {
        let t = s.subrange(i, j);
        lemma_cp_iff(t);
        lemma_lparens_sub(s, i, j);
        lemma_cp_at_mono_le(lparens(t) + 1, d);
    }
}

// --- No content particle contains `>` ----------------------------------------------------

/// `S?` and the one-character literals of [48]-[50] avoid `>`.
proof fn lemma_cp_parts_avoid_gt()
    ensures
        avoids(opt(p_s()), 0x3E),
        avoids(lit(str("(")), 0x3E),
        avoids(lit(str(")")), 0x3E),
        avoids(lit(str("|")), 0x3E),
        avoids(lit(str(",")), 0x3E),
        avoids(quantifier(), 0x3E),
        avoids(opt(quantifier()), 0x3E),
        avoids(p_name_grammar(), 0x3E),
{
    reveal_strlit("(");
    reveal_strlit(")");
    reveal_strlit("|");
    reveal_strlit(",");
    reveal_strlit("?");
    reveal_strlit("*");
    reveal_strlit("+");
    lemma_avoids_class(space(), 0x3E);
    lemma_avoids_plus(class(space()), 0x3E);
    lemma_avoids_opt(p_s(), 0x3E);
    lemma_avoids_lit(str("("), 0x3E);
    lemma_avoids_lit(str(")"), 0x3E);
    lemma_avoids_lit(str("|"), 0x3E);
    lemma_avoids_lit(str(","), 0x3E);
    lemma_avoids_lit(str("?"), 0x3E);
    lemma_avoids_lit(str("*"), 0x3E);
    lemma_avoids_lit(str("+"), 0x3E);
    lemma_avoids_alt(lit(str("*")), lit(str("+")), 0x3E);
    lemma_avoids_alt(lit(str("?")), alt(lit(str("*")), lit(str("+"))), 0x3E);
    lemma_avoids_opt(quantifier(), 0x3E);
    lemma_avoids_class(name_start_char(), 0x3E);
    lemma_avoids_class(name_char(), 0x3E);
    lemma_avoids_star(class(name_char()), 0x3E);
    lemma_avoids_cat(class(name_start_char()), star(class(name_char())), 0x3E);
}

/// `choice_with(a)` and `seq_with(a)` avoid `>` when `a` does.
proof fn lemma_group_avoids_gt(a: Lang)
    requires
        avoids(a, 0x3E),
    ensures
        avoids(choice_with(a), 0x3E),
        avoids(seq_with(a), 0x3E),
{
    lemma_cp_parts_avoid_gt();
    let os = opt(p_s());
    let close = cat(os, lit(str(")")));
    lemma_avoids_cat(os, lit(str(")")), 0x3E);
    // ( S? '|' S? cp )+ and ( S? ',' S? cp )*
    lemma_avoids_cat(os, a, 0x3E);
    lemma_avoids_cat(lit(str("|")), cat(os, a), 0x3E);
    lemma_avoids_cat(os, cat(lit(str("|")), cat(os, a)), 0x3E);
    lemma_avoids_plus(cat(os, cat(lit(str("|")), cat(os, a))), 0x3E);
    lemma_avoids_cat(lit(str(",")), cat(os, a), 0x3E);
    lemma_avoids_cat(os, cat(lit(str(",")), cat(os, a)), 0x3E);
    lemma_avoids_star(cat(os, cat(lit(str(",")), cat(os, a))), 0x3E);
    let more_c = plus(cat(os, cat(lit(str("|")), cat(os, a))));
    let more_s = star(cat(os, cat(lit(str(",")), cat(os, a))));
    lemma_avoids_cat(more_c, close, 0x3E);
    lemma_avoids_cat(a, cat(more_c, close), 0x3E);
    lemma_avoids_cat(os, cat(a, cat(more_c, close)), 0x3E);
    lemma_avoids_cat(lit(str("(")), cat(os, cat(a, cat(more_c, close))), 0x3E);
    lemma_avoids_cat(more_s, close, 0x3E);
    lemma_avoids_cat(a, cat(more_s, close), 0x3E);
    lemma_avoids_cat(os, cat(a, cat(more_s, close)), 0x3E);
    lemma_avoids_cat(lit(str("(")), cat(os, cat(a, cat(more_s, close))), 0x3E);
}

/// [48] with the names `q` and the inner `cp` `a` avoids `>` when `q` and `a` do.
pub proof fn lemma_cp_shape_avoids_gt(q: Lang, a: Lang)
    requires
        avoids(q, 0x3E),
        avoids(a, 0x3E),
    ensures
        avoids(cat(alt(q, alt(choice_with(a), seq_with(a))), opt(quantifier())), 0x3E),
{
    lemma_group_avoids_gt(a);
    lemma_cp_parts_avoid_gt();
    lemma_avoids_alt(choice_with(a), seq_with(a), 0x3E);
    lemma_avoids_alt(q, alt(choice_with(a), seq_with(a)), 0x3E);
    lemma_avoids_cat(alt(q, alt(choice_with(a), seq_with(a))), opt(quantifier()), 0x3E);
}

/// `Name` avoids `>`.
pub proof fn lemma_name_avoids_gt()
    ensures
        avoids(p_name_grammar(), 0x3E),
{
    lemma_cp_parts_avoid_gt();
}

/// No content particle of depth `d` contains `>`.
pub proof fn lemma_cp_at_avoids_gt(d: nat)
    ensures
        avoids(cp_at(d), 0x3E),
    decreases d,
{
    if d > 0 {
        let a = cp_at((d - 1) as nat);
        lemma_cp_at_avoids_gt((d - 1) as nat);
        lemma_name_avoids_gt();
        lemma_cp_shape_avoids_gt(p_name_grammar(), a);
        assert(cp_at(d) == cp_with(a));
    }
}

// --- Windowed content particles (decision 0015) ---------------------------------------------

/// Windowed ends of [49] with the inner `cp` decided by `f`.
pub(crate) fn w_choice_with<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, f: &F, Ghost(a): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, a),
    ensures
        r.wf(),
        is_ends(s@, k as int, choice_with(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let more = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), ga@))), r@),
        {
            w_cat4(
                s,
                k,
                &w_opt_s,
                &w_lit_x7c,
                &w_opt_s,
                f,
                Ghost(opt(p_s())),
                Ghost(lit(str("|"))),
                Ghost(opt(p_s())),
                ga,
            )
        };
    let gm: Ghost<Lang> = Ghost(cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), a))));
    let more_plus = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, plus(gm@), r@),
        { w_plus(s, k, &more, gm) };
    w_cat6(
        s,
        k,
        &w_lit_x28,
        &w_opt_s,
        f,
        &more_plus,
        &w_opt_s,
        &w_lit_x29,
        Ghost(lit(str("("))),
        Ghost(opt(p_s())),
        Ghost(a),
        Ghost(plus(cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), a))))),
        Ghost(opt(p_s())),
        Ghost(lit(str(")"))),
    )
}

/// Windowed ends of [50] with the inner `cp` decided by `f`.
pub(crate) fn w_seq_with<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, f: &F, Ghost(a): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, a),
    ensures
        r.wf(),
        is_ends(s@, k as int, seq_with(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let more = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), ga@))), r@),
        {
            w_cat4(
                s,
                k,
                &w_opt_s,
                &w_lit_x2c,
                &w_opt_s,
                f,
                Ghost(opt(p_s())),
                Ghost(lit(str(","))),
                Ghost(opt(p_s())),
                ga,
            )
        };
    let gm: Ghost<Lang> = Ghost(cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), a))));
    let more_star = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, star(gm@), r@),
        { w_star(s, k, &more, gm) };
    w_cat6(
        s,
        k,
        &w_lit_x28,
        &w_opt_s,
        f,
        &more_star,
        &w_opt_s,
        &w_lit_x29,
        Ghost(lit(str("("))),
        Ghost(opt(p_s())),
        Ghost(a),
        Ghost(star(cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), a))))),
        Ghost(opt(p_s())),
        Ghost(lit(str(")"))),
    )
}

/// Windowed ends of `choice | seq` with the inner `cp` decided by `f`.
pub(crate) fn w_group_with<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, f: &F, Ghost(a): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, a),
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(choice_with(a), seq_with(a)), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let ch = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, choice_with(ga@), r@),
        { w_choice_with(s, k, f, ga) };
    let sq = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, seq_with(ga@), r@),
        { w_seq_with(s, k, f, ga) };
    w_alt(s, k, &ch, &sq, Ghost(choice_with(a)), Ghost(seq_with(a)))
}

/// Windowed ends of the shape of [48], `(q | choice | seq) ('?' | '*' | '+')?`, with the names
/// decided by `fq` and the inner `cp` by `f`: [48] itself when `q` is `Name`, and the
/// namespace-aware particles of `nsnames` when `q` is `QName`.
pub(crate) fn w_cp_shape<FQ: Fn(&[u32], usize) -> Ends, F: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    k: usize,
    fq: &FQ,
    Ghost(q): Ghost<Lang>,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fq, s, q),
        wends_fn_at(f, s, a),
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(alt(q, alt(choice_with(a), seq_with(a))), opt(quantifier())), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let gq: Ghost<Lang> = Ghost(q);
    let group = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(choice_with(ga@), seq_with(ga@)), r@),
        { w_group_with(s, k, f, ga) };
    let head = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fq, s, gq@),
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(gq@, alt(choice_with(ga@), seq_with(ga@))), r@),
        { w_alt(s, k, fq, &group, gq, Ghost(alt(choice_with(ga@), seq_with(ga@)))) };
    proof {
        lemma_quantifier_class();
    }
    w_cat_opt_class(
        s,
        k,
        &head,
        Ghost(alt(q, alt(choice_with(a), seq_with(a)))),
        &is_quantifier_char,
        Ghost(quantifier_char()),
    )
}

/// Windowed ends of [48] with the inner `cp` decided by `f`.
fn w_cp_with<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, f: &F, Ghost(a): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, a),
    ensures
        r.wf(),
        is_ends(s@, k as int, cp_with(a), r@),
{
    w_cp_shape(s, k, &w_name, Ghost(p_name_grammar()), f, Ghost(a))
}

/// For every start position in `s`, the windowed ends of `cp_at(d + 1)`, from the table for
/// `cp_at(d)`.
fn w_cp_table_step(s: &[u32], prev: &[Ends], Ghost(d): Ghost<nat>) -> (t: Vec<Ends>)
    requires
        s@.len() < usize::MAX,
        prev@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] prev@[k]).wf() && is_ends(s@, k, cp_at(d), prev@[k]@),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, cp_at(d + 1), t@[k]@),
{
    let _gd: Ghost<nat> = Ghost(d);
    let look = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            prev@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] prev@[k]).wf() && is_ends(s@, k, cp_at(_gd@), prev@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, cp_at(_gd@), r@),
        { prev[k2].copy() };
    assert(cp_at(d + 1) == cp_with(cp_at(d)));
    assert forall|k2: usize| k2 <= s@.len() implies #[trigger] look.requires((s, k2)) by {}
    assert forall|k2: usize, r: Ends|
        k2 <= s@.len() && #[trigger] look.ensures((s, k2), r) implies r.wf() && is_ends(
            s@,
            k2 as int,
            cp_at(_gd@),
            r@,
        ) by {}
    let mut t: Vec<Ends> = Vec::new();
    let mut k: usize = 0;
    while k < prev.len()
        invariant
            s@.len() < usize::MAX,
            wends_fn_at(&look, s, cp_at(_gd@)),
            k <= prev@.len(),
            t@.len() == k,
            _gd@ == d,
            cp_at(d + 1) == cp_with(cp_at(_gd@)),
            prev@.len() == s@.len() + 1,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, cp_at(d + 1), t@[k2]@),
        decreases prev@.len() - k,
    {
        let e = w_cp_with(s, k, &look, Ghost(cp_at(_gd@)));
        t.push(e);
        k += 1;
    }
    t
}

/// The windowed table of [48] matches for every start position in `s`, at a depth that
/// decides [48] for every part of `s` (`lemma_cp_in_input`). Built one depth at a time in a
/// loop, so stack use does not grow with the depth. `cp_table_full` uses it on each window
/// between `>`s.
fn cp_table_whole(s: &[u32]) -> (t: Vec<Ends>)
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, p_cp(), t@[k]@),
{
    let z = no_ends(s);
    let _zl = z.len();
    let c = count_lparens(s);
    proof {
        lemma_lparens_len(s@);
    }
    let d = c + 1;
    let mut t: Vec<Ends> = Vec::new();
    let mut k: usize = 0;
    while k < z.len()
        invariant
            z@.len() == s@.len() + 1,
            s@.len() < usize::MAX,
            k <= z@.len(),
            t@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, cp_at(0), t@[k2]@),
        decreases z@.len() - k,
    {
        let e = Ends::empty(s.len());
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] e@[j] <==> (k <= j && cp_at(0)(s@.subrange(k as int, j)))) by {}
        t.push(e);
        k += 1;
    }
    let mut i: usize = 0;
    while i < d
        invariant
            i <= d,
            s@.len() < usize::MAX,
            t@.len() == s@.len() + 1,
            forall|k2: int| 0 <= k2 <= s@.len() ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, cp_at(i as nat), t@[k2]@),
        decreases d - i,
    {
        t = w_cp_table_step(s, &t, Ghost(i as nat));
        i += 1;
    }
    proof {
        lemma_cp_in_input(s@, d as nat);
        assert forall|k: int| 0 <= k <= s@.len() implies (#[trigger] t@[k]).wf() && is_ends(s@, k, p_cp(), t@[k]@) by {
            assert(is_ends(s@, k, cp_at(d as nat), t@[k]@));
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] t@[k]@[j] <==> (k <= j
                && p_cp()(s@.subrange(k, j)))) by {
                if k <= j {
                    assert(p_cp()(s@.subrange(k, j)) == cp_at(d as nat)(s@.subrange(k, j)));
                }
            }
        }
    }
    t
}

/// No content particle [48] contains `>`.
pub proof fn lemma_cp_free_of_gt(x: Seq<u32>)
    requires
        p_cp()(x),
    ensures
        free_of(x, 0x3E),
{
    let d = choose|d: nat| #[trigger] cp_at(d)(x);
    lemma_cp_at_avoids_gt(d);
}

// --- Executable -----------------------------------------------------------------------------

/// Executable: the number of `(` in `s`.
pub fn count_lparens(s: &[u32]) -> (r: usize)
    ensures
        r == lparens(s@),
{
    let mut c: usize = 0;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            c <= i,
            c == lparens(s@.subrange(0, i as int)),
        decreases s@.len() - i,
    {
        proof {
            let x = s@.subrange(0, i + 1);
            assert(x.drop_last() =~= s@.subrange(0, i as int));
            assert(x.last() == s@[i as int]);
        }
        if s[i] == 0x28 {
            c += 1;
        }
        i += 1;
    }
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    c
}

/// A copy of an ends vector.
pub fn copy_ends(v: &[bool]) -> (r: Vec<bool>)
    ensures
        r@ == v@,
{
    vstd::slice::slice_to_vec(v)
}

/// Ends of [49] with the inner `cp` decided by `f`.
pub fn ends_choice_with<F: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(f, s, a),
    ensures
        is_ends(s@, k as int, choice_with(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let more = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(s@, k as int, cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), ga@))), r@),
        {
            ends_cat4(
                s,
                k,
                &ends_opt_s,
                &ends_lit_x7c,
                &ends_opt_s,
                f,
                Ghost(opt(p_s())),
                Ghost(lit(str("|"))),
                Ghost(opt(p_s())),
                ga,
            )
        };
    let gm: Ghost<Lang> = Ghost(cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), a))));
    let more_plus = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(s@, k as int, plus(gm@), r@),
        { ends_plus(s, k, &more, gm) };
    ends_cat6(
        s,
        k,
        &ends_lit_x28,
        &ends_opt_s,
        f,
        &more_plus,
        &ends_opt_s,
        &ends_lit_x29,
        Ghost(lit(str("("))),
        Ghost(opt(p_s())),
        Ghost(a),
        Ghost(plus(cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), a))))),
        Ghost(opt(p_s())),
        Ghost(lit(str(")"))),
    )
}

/// Ends of [50] with the inner `cp` decided by `f`.
pub fn ends_seq_with<F: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(f, s, a),
    ensures
        is_ends(s@, k as int, seq_with(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let more = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(s@, k as int, cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), ga@))), r@),
        {
            ends_cat4(
                s,
                k,
                &ends_opt_s,
                &ends_lit_x2c,
                &ends_opt_s,
                f,
                Ghost(opt(p_s())),
                Ghost(lit(str(","))),
                Ghost(opt(p_s())),
                ga,
            )
        };
    let gm: Ghost<Lang> = Ghost(cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), a))));
    let more_star = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(s@, k as int, star(gm@), r@),
        { ends_star(s, k, &more, gm) };
    ends_cat6(
        s,
        k,
        &ends_lit_x28,
        &ends_opt_s,
        f,
        &more_star,
        &ends_opt_s,
        &ends_lit_x29,
        Ghost(lit(str("("))),
        Ghost(opt(p_s())),
        Ghost(a),
        Ghost(star(cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), a))))),
        Ghost(opt(p_s())),
        Ghost(lit(str(")"))),
    )
}

/// Ends of `choice | seq` with the inner `cp` decided by `f`.
pub(crate) fn ends_group_with<F: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(f, s, a),
    ensures
        is_ends(s@, k as int, alt(choice_with(a), seq_with(a)), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let ch = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(s@, k as int, choice_with(ga@), r@),
        { ends_choice_with(s, k, f, ga) };
    let sq = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(s@, k as int, seq_with(ga@), r@),
        { ends_seq_with(s, k, f, ga) };
    ends_alt(s, k, &ch, &sq, Ghost(choice_with(a)), Ghost(seq_with(a)))
}

/// The characters of `('?' | '*' | '+')`.
pub open spec fn quantifier_char() -> spec_fn(u32) -> bool {
    |c: u32| c == 0x3F || c == 0x2A || c == 0x2B
}

/// Executable check for `quantifier_char`.
pub(crate) fn is_quantifier_char(c: u32) -> (r: bool)
    ensures
        r == quantifier_char()(c),
{
    c == 0x3F || c == 0x2A || c == 0x2B
}

/// `('?' | '*' | '+')` is the one-character class `quantifier_char`.
pub(crate) proof fn lemma_quantifier_class()
    ensures
        quantifier() == class(quantifier_char()),
{
    reveal_strlit("?");
    reveal_strlit("*");
    reveal_strlit("+");
    assert forall|x: Seq<u32>| #[trigger] quantifier()(x) == class(quantifier_char())(x) by {
        if x.len() == 1 {
            if x[0] == 0x3F {
                assert(x =~= str("?"));
            }
            if x[0] == 0x2A {
                assert(x =~= str("*"));
            }
            if x[0] == 0x2B {
                assert(x =~= str("+"));
            }
        }
    }
    assert(quantifier() =~= class(quantifier_char()));
}

/// No content particle [48] contains `>`.
pub proof fn lemma_cp_avoids_gt()
    ensures
        avoids(p_cp(), 0x3E),
{
    assert forall|x: Seq<u32>| #[trigger] p_cp()(x) implies free_of(x, 0x3E) by {
        lemma_cp_free_of_gt(x);
    }
}

/// The windowed table of [48] matches for every start position in `s`. No content particle
/// contains `>` (`lemma_cp_avoids_gt`), so the table is built window by window, each window
/// running up to the next `>`, at the depth of its own `(`s; each row is then moved into place
/// over `s` (`embed_w`), keeping its window.
pub fn cp_wtable(s: &[u32]) -> (t: Vec<Ends>)
    ensures
        s@.len() < usize::MAX,
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, p_cp(), t@[k]@),
{
    proof {
        lemma_cp_avoids_gt();
    }
    let z = no_ends(s);
    let _zl = z.len();
    let mut t: Vec<Ends> = Vec::new();
    let mut a: usize = 0;
    let mut done = false;
    while !done
        invariant
            avoids(p_cp(), 0x3E),
            s@.len() < usize::MAX,
            a <= s@.len(),
            done ==> t@.len() == s@.len() + 1,
            !done ==> t@.len() == a,
            forall|k: int| 0 <= k < t@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, p_cp(), t@[k]@),
        decreases s@.len() + 1 - t@.len(),
    {
        let b = next_sep(s, a, 0x3E);
        let w = vstd::slice::slice_subrange(s, a, b);
        let tw = cp_table_whole(w);
        let mut i: usize = 0;
        while i < tw.len()
            invariant
                avoids(p_cp(), 0x3E),
                s@.len() < usize::MAX,
                a <= b <= s@.len(),
                b == s@.len() || s@[b as int] == 0x3E,
                w@ == s@.subrange(a as int, b as int),
                tw@.len() == w@.len() + 1,
                i <= tw@.len(),
                forall|k2: int| 0 <= k2 <= w@.len() ==> (#[trigger] tw@[k2]).wf() && is_ends(w@, k2, p_cp(), tw@[k2]@),
                t@.len() == a + i,
                forall|k2: int| 0 <= k2 < t@.len() ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, p_cp(), t@[k2]@),
            decreases tw@.len() - i,
        {
            let row = embed_w(s, a, &tw[i], Ghost(b), Ghost((a + i) as usize), Ghost(p_cp()), Ghost(0x3E));
            t.push(row);
            i += 1;
        }
        if b == s.len() {
            done = true;
        } else {
            a = b + 1;
        }
    }
    t
}

/// The dense table of [48] matches for every start position in `s`, for callers not yet
/// migrated (decision 0015): `cp_wtable`, each row widened to `s.len() + 1` entries.
pub fn cp_table_full(s: &[u32]) -> (t: Vec<Vec<bool>>)
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
{
    let tw = cp_wtable(s);
    let mut t: Vec<Vec<bool>> = Vec::new();
    let mut k: usize = 0;
    while k < tw.len()
        invariant
            tw@.len() == s@.len() + 1,
            forall|k2: int| 0 <= k2 <= s@.len() ==> (#[trigger] tw@[k2]).wf() && is_ends(s@, k2, p_cp(), tw@[k2]@),
            k <= tw@.len(),
            t@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> is_ends(s@, k2, p_cp(), #[trigger] t@[k2]@),
        decreases tw@.len() - k,
    {
        let row = tw[k].to_dense();
        t.push(row);
        k += 1;
    }
    t
}

// --- Generated: literals, the occurrence indicator, [51] Mixed --------------------------------

/// Ends of `'('`.
pub(crate) fn w_lit_x28(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("(")), r@),
{
    let t: &[u32] = &[0x28];
    proof {
        reveal_strlit("(");
        assert(t@ =~= str("("));
    }
    w_lit(s, k, t)
}

/// Ends of `')'`.
pub(crate) fn w_lit_x29(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str(")")), r@),
{
    let t: &[u32] = &[0x29];
    proof {
        reveal_strlit(")");
        assert(t@ =~= str(")"));
    }
    w_lit(s, k, t)
}

/// Ends of `'|'`.
pub(crate) fn w_lit_x7c(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("|")), r@),
{
    let t: &[u32] = &[0x7C];
    proof {
        reveal_strlit("|");
        assert(t@ =~= str("|"));
    }
    w_lit(s, k, t)
}

/// Ends of `','`.
fn w_lit_x2c(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str(",")), r@),
{
    let t: &[u32] = &[0x2C];
    proof {
        reveal_strlit(",");
        assert(t@ =~= str(","));
    }
    w_lit(s, k, t)
}

/// Ends of `'EMPTY'`.
pub(crate) fn w_lit_empty(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("EMPTY")), r@),
{
    let t: &[u32] = &[0x45, 0x4D, 0x50, 0x54, 0x59];
    proof {
        reveal_strlit("EMPTY");
        assert(t@ =~= str("EMPTY"));
    }
    w_lit(s, k, t)
}

/// Ends of `'ANY'`.
pub(crate) fn w_lit_any(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("ANY")), r@),
{
    let t: &[u32] = &[0x41, 0x4E, 0x59];
    proof {
        reveal_strlit("ANY");
        assert(t@ =~= str("ANY"));
    }
    w_lit(s, k, t)
}

/// Ends of `'<!ELEMENT'`.
pub(crate) fn w_lit_element(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("<!ELEMENT")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x45, 0x4C, 0x45, 0x4D, 0x45, 0x4E, 0x54];
    proof {
        reveal_strlit("<!ELEMENT");
        assert(t@ =~= str("<!ELEMENT"));
    }
    w_lit(s, k, t)
}

/// Ends of `'>'`.
pub(crate) fn w_lit_x3e(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str(">")), r@),
{
    let t: &[u32] = &[0x3E];
    proof {
        reveal_strlit(">");
        assert(t@ =~= str(">"));
    }
    w_lit(s, k, t)
}

/// Ends of `'?'`.
fn w_lit_x3f(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("?")), r@),
{
    let t: &[u32] = &[0x3F];
    proof {
        reveal_strlit("?");
        assert(t@ =~= str("?"));
    }
    w_lit(s, k, t)
}

/// Ends of `'*'`.
fn w_lit_x2a(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("*")), r@),
{
    let t: &[u32] = &[0x2A];
    proof {
        reveal_strlit("*");
        assert(t@ =~= str("*"));
    }
    w_lit(s, k, t)
}

/// Ends of `'+'`.
fn w_lit_x2b(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("+")), r@),
{
    let t: &[u32] = &[0x2B];
    proof {
        reveal_strlit("+");
        assert(t@ =~= str("+"));
    }
    w_lit(s, k, t)
}

/// Ends of `alt(lit(str("*")), lit(str("+")))`.
fn w_quantifier_part_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(lit(str("*")), lit(str("+"))), r@),
{
    w_alt(s, k, &w_lit_x2a, &w_lit_x2b, Ghost(lit(str("*"))), Ghost(lit(str("+"))))
}

/// Ends of `alt(lit(str("?")), alt(lit(str("*")), lit(str("+"))))`.
fn w_quantifier_part_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(lit(str("?")), alt(lit(str("*")), lit(str("+")))), r@),
{
    w_alt(s, k, &w_lit_x3f, &w_quantifier_part_2, Ghost(lit(str("?"))), Ghost(alt(lit(str("*")), lit(str("+")))))
}

/// Ends of `('?' | '*' | '+')`.
fn w_quantifier(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, quantifier(), r@),
{
    w_quantifier_part_1(s, k)
}

/// Ends of `('?' | '*' | '+')?`.
pub(crate) fn w_opt_quantifier(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, opt(quantifier()), r@),
{
    w_opt(s, k, &w_quantifier, Ghost(quantifier()))
}

/// Ends of `cat(opt(p_s()), p_name_grammar())`.
fn w_mixed_more_part_3(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(opt(p_s()), p_name_grammar()), r@),
{
    w_cat(s, k, &w_opt_s, &w_name, Ghost(opt(p_s())), Ghost(p_name_grammar()))
}

/// Ends of `cat(lit(str("|")), cat(opt(p_s()), p_name_grammar()))`.
fn w_mixed_more_part_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("|")), cat(opt(p_s()), p_name_grammar())), r@),
{
    w_cat(s, k, &w_lit_x7c, &w_mixed_more_part_3, Ghost(lit(str("|"))), Ghost(cat(opt(p_s()), p_name_grammar())))
}

/// Ends of `cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_name_grammar())))`.
fn w_mixed_more_part_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), p_name_grammar()))), r@),
{
    w_cat(s, k, &w_opt_s, &w_mixed_more_part_2, Ghost(opt(p_s())), Ghost(cat(lit(str("|")), cat(opt(p_s()), p_name_grammar()))))
}

/// Ends of `S? '|' S? Name`, the repeated part of [51].
fn w_mixed_more(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, mixed_more(), r@),
{
    w_mixed_more_part_1(s, k)
}

/// Ends of `'#PCDATA'`.
pub(crate) fn w_lit_pcdata(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("#PCDATA")), r@),
{
    let t: &[u32] = &[0x23, 0x50, 0x43, 0x44, 0x41, 0x54, 0x41];
    proof {
        reveal_strlit("#PCDATA");
        assert(t@ =~= str("#PCDATA"));
    }
    w_lit(s, k, t)
}

/// Ends of `star(mixed_more())`.
fn w_mixed_part_6(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, star(mixed_more()), r@),
{
    w_star(s, k, &w_mixed_more, Ghost(mixed_more()))
}

/// Ends of `')*'`.
pub(crate) fn w_lit_x29_x2a(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str(")*")), r@),
{
    let t: &[u32] = &[0x29, 0x2A];
    proof {
        reveal_strlit(")*");
        assert(t@ =~= str(")*"));
    }
    w_lit(s, k, t)
}

/// Ends of `cat(opt(p_s()), lit(str(")*")))`.
fn w_mixed_part_7(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(opt(p_s()), lit(str(")*"))), r@),
{
    w_cat(s, k, &w_opt_s, &w_lit_x29_x2a, Ghost(opt(p_s())), Ghost(lit(str(")*"))))
}

/// Ends of `cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))`.
fn w_mixed_part_5(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*")))), r@),
{
    w_cat(s, k, &w_mixed_part_6, &w_mixed_part_7, Ghost(star(mixed_more())), Ghost(cat(opt(p_s()), lit(str(")*")))))
}

/// Ends of `cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*")))))`.
fn w_mixed_part_4(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))), r@),
{
    w_cat(s, k, &w_lit_pcdata, &w_mixed_part_5, Ghost(lit(str("#PCDATA"))), Ghost(cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))))
}

/// Ends of `cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))))`.
fn w_mixed_part_3(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*")))))), r@),
{
    w_cat(s, k, &w_opt_s, &w_mixed_part_4, Ghost(opt(p_s())), Ghost(cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*")))))))
}

/// Ends of `cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*")))))))`.
fn w_mixed_part_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))))), r@),
{
    w_cat(s, k, &w_lit_x28, &w_mixed_part_3, Ghost(lit(str("("))), Ghost(cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))))))
}

/// Ends of `cat(opt(p_s()), lit(str(")")))`.
fn w_mixed_part_11(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(opt(p_s()), lit(str(")"))), r@),
{
    w_cat(s, k, &w_opt_s, &w_lit_x29, Ghost(opt(p_s())), Ghost(lit(str(")"))))
}

/// Ends of `cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")"))))`.
fn w_mixed_part_10(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))), r@),
{
    w_cat(s, k, &w_lit_pcdata, &w_mixed_part_11, Ghost(lit(str("#PCDATA"))), Ghost(cat(opt(p_s()), lit(str(")")))))
}

/// Ends of `cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))))`.
fn w_mixed_part_9(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")"))))), r@),
{
    w_cat(s, k, &w_opt_s, &w_mixed_part_10, Ghost(opt(p_s())), Ghost(cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")"))))))
}

/// Ends of `cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")"))))))`.
fn w_mixed_part_8(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))))), r@),
{
    w_cat(s, k, &w_lit_x28, &w_mixed_part_9, Ghost(lit(str("("))), Ghost(cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))))))
}

/// Ends of `alt(cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))))), cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))))))`.
fn w_mixed_part_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*"))))))), cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")"))))))), r@),
{
    w_alt(s, k, &w_mixed_part_2, &w_mixed_part_8, Ghost(cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more()), cat(opt(p_s()), lit(str(")*")))))))), Ghost(cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")"))))))))
}

/// Ends of [51] `Mixed`.
pub fn w_mixed(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_mixed(), r@),
{
    w_mixed_part_1(s, k)
}

/// Executable check for production [51] `Mixed`.
pub fn is_mixed(s: &[u32]) -> (r: bool)
    ensures
        r == p_mixed()(s@),
{
    matches(s, &ends_mixed, Ghost(p_mixed()))
}

// --- Productions that contain `cp` ----------------------------------------------------------

/// Ends of [47] with the inner `cp` decided by `f`.
pub(crate) fn w_children_with<F: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    k: usize,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, a),
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(alt(choice_with(a), seq_with(a)), opt(quantifier())), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let group = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(choice_with(ga@), seq_with(ga@)), r@),
        { w_group_with(s, k, f, ga) };
    w_cat(
        s,
        k,
        &group,
        &w_opt_quantifier,
        Ghost(alt(choice_with(a), seq_with(a))),
        Ghost(opt(quantifier())),
    )
}

/// [46] with the `cp` of [47] as the parameter `a`.
pub open spec fn content_spec_with(a: Lang) -> Lang {
    alt(
        lit(str("EMPTY")),
        alt(
            lit(str("ANY")),
            alt(p_mixed(), cat(alt(choice_with(a), seq_with(a)), opt(quantifier()))),
        ),
    )
}

/// Ends of [46] with the inner `cp` decided by `f`.
fn w_content_spec_with<F: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    k: usize,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, a),
    ensures
        r.wf(),
        is_ends(s@, k as int, content_spec_with(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let children = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier())), r@),
        { w_children_with(s, k, f, ga) };
    let mixed_or_children = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(
                s@,
                k as int,
                alt(p_mixed(), cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier()))),
                r@,
            ),
        {
            w_alt(
                s,
                k,
                &w_mixed,
                &children,
                Ghost(p_mixed()),
                Ghost(cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier()))),
            )
        };
    let any_or = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(
                s@,
                k as int,
                alt(
                    lit(str("ANY")),
                    alt(p_mixed(), cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier()))),
                ),
                r@,
            ),
        {
            w_alt(
                s,
                k,
                &w_lit_any,
                &mixed_or_children,
                Ghost(lit(str("ANY"))),
                Ghost(alt(p_mixed(), cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier())))),
            )
        };
    w_alt(
        s,
        k,
        &w_lit_empty,
        &any_or,
        Ghost(lit(str("EMPTY"))),
        Ghost(
            alt(
                lit(str("ANY")),
                alt(p_mixed(), cat(alt(choice_with(a), seq_with(a)), opt(quantifier()))),
            ),
        ),
    )
}

/// [45] with the `cp` of [47] as the parameter `a`.
pub open spec fn element_decl_with(a: Lang) -> Lang {
    cat(
        lit(str("<!ELEMENT")),
        cat(
            p_s(),
            cat(
                p_name_grammar(),
                cat(p_s(), cat(content_spec_with(a), cat(opt(p_s()), lit(str(">"))))),
            ),
        ),
    )
}

/// Ends of [45] with the inner `cp` decided by `f`.
pub fn w_element_decl_with<F: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    k: usize,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, a),
    ensures
        r.wf(),
        is_ends(s@, k as int, element_decl_with(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let spec = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, content_spec_with(ga@), r@),
        { w_content_spec_with(s, k, f, ga) };
    w_cat7(
        s,
        k,
        &w_lit_element,
        &w_s,
        &w_name,
        &w_s,
        &spec,
        &w_opt_s,
        &w_lit_x3e,
        Ghost(lit(str("<!ELEMENT"))),
        Ghost(p_s()),
        Ghost(p_name_grammar()),
        Ghost(p_s()),
        Ghost(content_spec_with(a)),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

// --- Checkers -------------------------------------------------------------------------------


// --- Dense entry points for callers not yet migrated (decision 0015) ---------------------

/// Dense ends of `','`, for the dense `ends_seq_with`.
fn ends_lit_x2c(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(",")), r@),
{
    dense_of_fn(s, k, &w_lit_x2c, Ghost(lit(str(","))))
}

/// Dense ends of `lit(str("("))`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_lit_x28(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("(")), r@),
{
    dense_of_fn(s, k, &w_lit_x28, Ghost(lit(str("("))))
}

/// Dense ends of `lit(str(")"))`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_lit_x29(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(")")), r@),
{
    dense_of_fn(s, k, &w_lit_x29, Ghost(lit(str(")"))))
}

/// Dense ends of `lit(str("|"))`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_lit_x7c(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("|")), r@),
{
    dense_of_fn(s, k, &w_lit_x7c, Ghost(lit(str("|"))))
}

/// Dense ends of `lit(str("EMPTY"))`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_lit_empty(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("EMPTY")), r@),
{
    dense_of_fn(s, k, &w_lit_empty, Ghost(lit(str("EMPTY"))))
}

/// Dense ends of `lit(str("ANY"))`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_lit_any(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("ANY")), r@),
{
    dense_of_fn(s, k, &w_lit_any, Ghost(lit(str("ANY"))))
}

/// Dense ends of `lit(str("<!ELEMENT"))`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_lit_element(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<!ELEMENT")), r@),
{
    dense_of_fn(s, k, &w_lit_element, Ghost(lit(str("<!ELEMENT"))))
}

/// Dense ends of `lit(str(">"))`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_lit_x3e(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(">")), r@),
{
    dense_of_fn(s, k, &w_lit_x3e, Ghost(lit(str(">"))))
}

/// Dense ends of `opt(quantifier())`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_opt_quantifier(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(quantifier()), r@),
{
    dense_of_fn(s, k, &w_opt_quantifier, Ghost(opt(quantifier())))
}

/// Dense ends of `lit(str("#PCDATA"))`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_lit_pcdata(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("#PCDATA")), r@),
{
    dense_of_fn(s, k, &w_lit_pcdata, Ghost(lit(str("#PCDATA"))))
}

/// Dense ends of `lit(str(")*"))`, for callers not yet migrated (decision 0015).
pub(crate) fn ends_lit_x29_x2a(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str(")*")), r@),
{
    dense_of_fn(s, k, &w_lit_x29_x2a, Ghost(lit(str(")*"))))
}

/// Dense ends of `p_mixed()`, for callers not yet migrated (decision 0015).
pub fn ends_mixed(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_mixed(), r@),
{
    dense_of_fn(s, k, &w_mixed, Ghost(p_mixed()))
}

/// Ends of [47] with the inner `cp` decided by `f`.
pub(crate) fn ends_children_with<F: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(f, s, a),
    ensures
        is_ends(s@, k as int, cat(alt(choice_with(a), seq_with(a)), opt(quantifier())), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let group = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(s@, k as int, alt(choice_with(ga@), seq_with(ga@)), r@),
        { ends_group_with(s, k, f, ga) };
    ends_cat(
        s,
        k,
        &group,
        &ends_opt_quantifier,
        Ghost(alt(choice_with(a), seq_with(a))),
        Ghost(opt(quantifier())),
    )
}

/// Ends of [46] with the inner `cp` decided by `f`.
fn ends_content_spec_with<F: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(f, s, a),
    ensures
        is_ends(s@, k as int, content_spec_with(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let children = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(s@, k as int, cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier())), r@),
        { ends_children_with(s, k, f, ga) };
    let mixed_or_children = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(
                s@,
                k as int,
                alt(p_mixed(), cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier()))),
                r@,
            ),
        {
            ends_alt(
                s,
                k,
                &ends_mixed,
                &children,
                Ghost(p_mixed()),
                Ghost(cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier()))),
            )
        };
    let any_or = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(
                s@,
                k as int,
                alt(
                    lit(str("ANY")),
                    alt(p_mixed(), cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier()))),
                ),
                r@,
            ),
        {
            ends_alt(
                s,
                k,
                &ends_lit_any,
                &mixed_or_children,
                Ghost(lit(str("ANY"))),
                Ghost(alt(p_mixed(), cat(alt(choice_with(ga@), seq_with(ga@)), opt(quantifier())))),
            )
        };
    ends_alt(
        s,
        k,
        &ends_lit_empty,
        &any_or,
        Ghost(lit(str("EMPTY"))),
        Ghost(
            alt(
                lit(str("ANY")),
                alt(p_mixed(), cat(alt(choice_with(a), seq_with(a)), opt(quantifier()))),
            ),
        ),
    )
}

/// Ends of [45] with the inner `cp` decided by `f`.
pub fn ends_element_decl_with<F: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    f: &F,
    Ghost(a): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(f, s, a),
    ensures
        is_ends(s@, k as int, element_decl_with(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let spec = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(f, s, ga@),
        ensures
            is_ends(s@, k as int, content_spec_with(ga@), r@),
        { ends_content_spec_with(s, k, f, ga) };
    ends_cat7(
        s,
        k,
        &ends_lit_element,
        &ends_s,
        &ends_name,
        &ends_s,
        &spec,
        &ends_opt_s,
        &ends_lit_x3e,
        Ghost(lit(str("<!ELEMENT"))),
        Ghost(p_s()),
        Ghost(p_name_grammar()),
        Ghost(p_s()),
        Ghost(content_spec_with(a)),
        Ghost(opt(p_s())),
        Ghost(lit(str(">"))),
    )
}

/// Executable check for production [48] `cp`.
pub fn is_cp(s: &[u32]) -> (r: bool)
    ensures
        r == p_cp()(s@),
{
    let t = cp_table_full(s);
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    t[0][s.len()]
}

/// Executable check for production [49] `choice`.
pub fn is_choice(s: &[u32]) -> (r: bool)
    ensures
        r == p_choice()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    let e = ends_choice_with(s, 0, &cp, Ghost(p_cp()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check for production [50] `seq`.
pub fn is_seq(s: &[u32]) -> (r: bool)
    ensures
        r == p_seq()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    let e = ends_seq_with(s, 0, &cp, Ghost(p_cp()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check for production [47] `children`.
pub fn is_children(s: &[u32]) -> (r: bool)
    ensures
        r == p_children()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    let e = ends_children_with(s, 0, &cp, Ghost(p_cp()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check for production [46] `contentspec`.
pub fn is_content_spec(s: &[u32]) -> (r: bool)
    ensures
        r == p_content_spec()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    let e = ends_content_spec_with(s, 0, &cp, Ghost(p_cp()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check for production [45] `elementdecl`.
pub fn is_element_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_element_decl()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    let e = ends_element_decl_with(s, 0, &cp, Ghost(p_cp()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// With [48] for `cp`, the parameterized forms are the productions.
pub proof fn lemma_element_decl_with()
    ensures
        content_spec_with(p_cp()) == p_content_spec(),
        element_decl_with(p_cp()) == p_element_decl(),
{
}

} // verus!
