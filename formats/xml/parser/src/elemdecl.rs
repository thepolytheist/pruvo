//! Element type declarations for the recognize stage (decision 0018, step 3c-3): [45]
//! `elementdecl` with [46] `contentspec`, [51] `Mixed` and [47]-[50] the content particles. The
//! particles nest, so the recognizer keeps a stack with one entry per open group, recording
//! whether the group is still undecided, a choice (`|`) or a sequence (`,`). What is left to read
//! is `rem` of that stack.

#[cfg(verus_only)]
use crate::attlist::{item, lemma_item_at, lemma_item_facts, lemma_more_at, lemma_more_bar, more};
#[cfg(verus_only)]
use crate::attlist::{lemma_list_words, rparen};
#[cfg(verus_only)]
use crate::decls::lemma_close_gt_at;
use crate::decls::rec_close_gt;
#[cfg(verus_only)]
use crate::decls::{close_gt_l, lemma_name_class, lemma_s_class, lemma_starts_not_name};
#[cfg(verus_only)]
use crate::decls::{lemma_name_starts, lemma_s_then};
#[cfg(verus_only)]
use crate::decls::{lemma_name_then, lemma_s_span, ws_to};
#[cfg(verus_only)]
use crate::element::starts_outside;
use crate::lex::is_name_char;
#[cfg(verus_only)]
use crate::lex::longest_run;
use crate::lex::run_end;
#[cfg(verus_only)]
use crate::lex::{cost_ok, one_end};
use crate::lex::{has_at, rec_name};
use crate::nsname::name_in;
#[cfg(verus_only)]
use crate::nsname::{lemma_name_sub_run, lemma_nl_of, name_sub, nl_of};
#[cfg(verus_only)]
use crate::seq::*;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::element_decl::*;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
use pruvo_xml_spec::interp::names::is_name_start_char;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::nsnames::{lemma_cp_n_fixpoint, lemma_cp_name};
#[cfg(verus_only)]
use pruvo_xml_spec::names::*;
#[cfg(verus_only)]
use pruvo_xml_spec::nsnames::{children_n, cp_n};
use vstd::prelude::*;

verus! {

// --- The languages of the scan --------------------------------------------------------------------

/// `S? '|' S? cp`.
pub open spec fn bar(q: Lang) -> Lang {
    cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), cp_n(q))))
}

/// `S? ',' S? cp`.
pub open spec fn comma(q: Lang) -> Lang {
    cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), cp_n(q))))
}

/// What follows a particle inside a group: undecided (0), a choice (1) or a sequence (2).
pub open spec fn gt(q: Lang, k: u8) -> Lang {
    if k == 1 {
        star_then(bar(q), rparen())
    } else if k == 2 {
        star_then(comma(q), rparen())
    } else {
        alt(cat(plus(bar(q)), rparen()), star_then(comma(q), rparen()))
    }
}

/// The occurrence indicators `?`, `*` and `+`.
pub open spec fn quant_c() -> spec_fn(u32) -> bool {
    |x: u32| x == 0x3F || x == 0x2A || x == 0x2B
}

/// What is left after a particle, inside the groups of `st` (innermost last): each group's rest,
/// its indicator, and then the outer ones; outside all of them, `S? '>'`.
pub open spec fn rem(q: Lang, st: Seq<u8>) -> Lang
    decreases st.len(),
{
    if st.len() == 0 {
        close_gt_l()
    } else {
        cat(gt(q, st.last()), cat(opt(quantifier()), rem(q, st.drop_last())))
    }
}

/// The group forms of [49] and [50], `choice | seq`.
pub open spec fn group(q: Lang) -> Lang {
    alt(choice_with(cp_n(q)), seq_with(cp_n(q)))
}

/// The punctuation of [47]-[50], as sequences.
pub proof fn lemma_cp_words()
    ensures
        str("(") == seq![0x28u32],
        str(")") == seq![0x29u32],
        str("|") == seq![0x7Cu32],
        str(",") == seq![0x2Cu32],
        str("?") == seq![0x3Fu32],
        str("*") == seq![0x2Au32],
        str("+") == seq![0x2Bu32],
{
    lemma_list_words();
    reveal_strlit(",");
    reveal_strlit("?");
    reveal_strlit("*");
    reveal_strlit("+");
    assert(str(",") =~= seq![0x2Cu32]);
    assert(str("?") =~= seq![0x3Fu32]);
    assert(str("*") =~= seq![0x2Au32]);
    assert(str("+") =~= seq![0x2Bu32]);
}

/// Concatenation distributes over a choice on its right, as languages.
pub proof fn lemma_cat_alt_right(x: Lang, y: Lang, z: Lang)
    ensures
        cat(x, alt(y, z)) == alt(cat(x, y), cat(x, z)),
{
    assert forall|w: Seq<u32>| #[trigger] cat(x, alt(y, z))(w) == alt(cat(x, y), cat(x, z))(w) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        if cat(x, alt(y, z))(w) {
            let q = lemma_mid(x, alt(y, z), w, 0, w.len() as int);
        }
        if cat(x, y)(w) {
            let q = lemma_mid(x, y, w, 0, w.len() as int);
        }
        if cat(x, z)(w) {
            let q = lemma_mid(x, z, w, 0, w.len() as int);
        }
    }
    assert(cat(x, alt(y, z)) =~= alt(cat(x, y), cat(x, z)));
}

/// `A* Z` is `Z`, or a piece of `A` and then `A* Z`, as languages.
pub proof fn lemma_star_then_unfold(a: Lang, z: Lang)
    ensures
        star_then(a, z) == alt(z, cat(a, star_then(a, z))),
{
    assert forall|w: Seq<u32>| #[trigger] star_then(a, z)(w) == alt(z, cat(a, star_then(a, z)))(w) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        if star_then(a, z)(w) {
            let p = lemma_star_split(a, z, w, 0, w.len() as int);
            if !z(w) {
                assert(w.subrange(0, p) =~= w.subrange(0, p));
            }
        }
        if z(w) {
            assert(w.subrange(0, 0).len() == 0);
            assert(in_star(a, w.subrange(0, 0)));
        }
        if cat(a, star_then(a, z))(w) {
            let p = lemma_mid(a, star_then(a, z), w, 0, w.len() as int);
            if p == 0 {
                assert(w.subrange(0, w.len() as int) =~= w.subrange(p, w.len() as int));
            }
            let pz = lemma_mid(star(a), z, w, p, w.len() as int);
            if p > 0 {
                lemma_star_append_front(a, w.subrange(0, p), w.subrange(p, pz));
                assert(w.subrange(0, p) + w.subrange(p, pz) =~= w.subrange(0, pz));
            } else {
                assert(w.subrange(p, pz) =~= w.subrange(0, pz));
            }
        }
    }
    assert(star_then(a, z) =~= alt(z, cat(a, star_then(a, z))));
}

/// A piece of `A`, then a run of them, is a run of them.
pub proof fn lemma_star_append_front(a: Lang, x: Seq<u32>, y: Seq<u32>)
    requires
        a(x),
        x.len() > 0,
        in_star(a, y),
    ensures
        in_star(a, x + y),
{
    let s = x + y;
    assert(s.subrange(0, x.len() as int) =~= x);
    assert(s.subrange(x.len() as int, s.len() as int) =~= y);
}

/// The groups of [49] and [50] share their start: `'(' S? cp`, then the rest of an undecided
/// group.
pub proof fn lemma_group_form(q: Lang)
    ensures
        group(q) == cat(lit(str("(")), cat(opt(p_s()), cat(cp_n(q), gt(q, 0)))),
        cp_n(q) == cat(alt(q, group(q)), opt(quantifier())),
        children_n(q) == cat(group(q), opt(quantifier())),
{
    let x3 = cp_n(q);
    lemma_cat_alt_right(x3, cat(plus(bar(q)), rparen()), star_then(comma(q), rparen()));
    lemma_cat_alt_right(opt(p_s()), cat(x3, cat(plus(bar(q)), rparen())), cat(x3, star_then(comma(q), rparen())));
    lemma_cat_alt_right(
        lit(str("(")),
        cat(opt(p_s()), cat(x3, cat(plus(bar(q)), rparen()))),
        cat(opt(p_s()), cat(x3, star_then(comma(q), rparen()))),
    );
    assert forall|w: Seq<u32>| #[trigger] cp_n(q)(w) == cat(alt(q, group(q)), opt(quantifier()))(w) by {
        lemma_cp_n_fixpoint(q, w);
    }
    assert(cp_n(q) =~= cat(alt(q, group(q)), opt(quantifier())));
}

// --- Where the pieces start ---------------------------------------------------------------------

/// The characters that no rest of a group starts with: neither white space nor `|`, `,`, `)`,
/// `>`.
pub open spec fn avoids_rest(c: spec_fn(u32) -> bool) -> bool {
    &&& forall|x: u32| #[trigger] space()(x) ==> !c(x)
    &&& !c(0x7C) && !c(0x2C) && !c(0x29) && !c(0x3E)
}

/// The rests start with white space, `|`, `,`, `)` or `>`.
pub proof fn lemma_rem_starts(q: Lang, st: Seq<u8>, c: spec_fn(u32) -> bool)
    requires
        avoids_rest(c),
    ensures
        starts_outside(rem(q, st), c),
        starts_outside(gt(q, 0), c),
        starts_outside(gt(q, 1), c),
        starts_outside(gt(q, 2), c),
{
    lemma_cp_words();
    lemma_opt_s_lit_starts(str("|"), cat(opt(p_s()), cp_n(q)), c);
    lemma_opt_s_lit_starts(str(","), cat(opt(p_s()), cp_n(q)), c);
    lemma_close_lit_starts(str(")"), c);
    lemma_star_then_starts(bar(q), rparen(), c);
    lemma_star_then_starts(comma(q), rparen(), c);
    lemma_starts_cat(bar(q), star(bar(q)), c);
    lemma_starts_cat(plus(bar(q)), rparen(), c);
    reveal_strlit(">");
    assert(str(">") =~= seq![0x3Eu32]);
    lemma_close_lit_starts(str(">"), c);
    if st.len() > 0 {
        lemma_starts_cat(gt(q, st.last()), cat(opt(quantifier()), rem(q, st.drop_last())), c);
    }
}

/// A particle starts with a name start character or `(`.
pub proof fn lemma_cp_starts(q: Lang)
    requires
        name_sub(q),
    ensures
        starts_outside(cp_n(q), space()),
        forall|w: Seq<u32>| #[trigger] cp_n(q)(w) ==> w.len() >= 1 && (w[0] == 0x28 || p_name_start_char(w[0])),
{
    lemma_group_form(q);
    lemma_cp_words();
    assert forall|w: Seq<u32>| #[trigger] cp_n(q)(w) implies w.len() >= 1 && (w[0] == 0x28 || p_name_start_char(w[0])) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        let j = lemma_mid(alt(q, group(q)), opt(quantifier()), w, 0, w.len() as int);
        let v = w.subrange(0, j);
        if q(v) {
            lemma_name_grammar(v);
        } else {
            assert(v.subrange(0, v.len() as int) =~= v);
            lemma_cat_lit(str("("), cat(opt(p_s()), cat(cp_n(q), gt(q, 0))), v, 0, v.len() as int);
            assert(v.subrange(0, 1)[0] == v[0]);
        }
        assert(v[0] == w[0]);
    }
}

/// `S? u b` from `k`, with the white space ending at `a` and `u` one non-space character.
pub proof fn lemma_sep_at(u: Seq<u32>, b: Lang, t: Seq<u32>, k: int, a: int, x: int)
    requires
        u.len() == 1,
        !space()(u[0]),
        ws_to(t, k, a),
        k <= x <= t.len(),
    ensures
        cat(opt(p_s()), cat(lit(u), b))(t.subrange(k, x)) == (a < x && t[a] == u[0] && b(t.subrange(a + 1, x))),
{
    lemma_s_class();
    lemma_lit_starts(u, b, space());
    lemma_cat_run(opt(p_s()), cat(lit(u), b), space(), t, k, a, x);
    lemma_s_span(t, k, a);
    if a <= x {
        lemma_cat_lit(u, b, t, a, x);
        if a + 1 <= x {
            assert(t.subrange(a, a + 1)[0] == t[a]);
            if t[a] == u[0] {
                assert(t.subrange(a, a + 1) =~= u);
            }
        }
    }
}

/// [47]-[50]'s indicator: one of `?`, `*`, `+`.
pub proof fn lemma_quant(w: Seq<u32>)
    ensures
        quantifier()(w) == (w.len() == 1 && quant_c()(w[0])),
{
    lemma_cp_words();
    if w.len() == 1 {
        if w[0] == 0x3F {
            assert(w =~= seq![0x3Fu32]);
        } else if w[0] == 0x2A {
            assert(w =~= seq![0x2Au32]);
        } else if w[0] == 0x2B {
            assert(w =~= seq![0x2Bu32]);
        }
    }
}

/// An optional indicator at `n`, then a rest that does not start with one.
pub proof fn lemma_opt_quant(r: Lang, t: Seq<u32>, n: int, e: int)
    requires
        starts_outside(r, quant_c()),
        0 <= n <= e <= t.len(),
    ensures
        cat(opt(quantifier()), r)(t.subrange(n, e)) == (if n < t.len() && quant_c()(t[n]) {
            n + 1 <= e && r(t.subrange(n + 1, e))
        } else {
            r(t.subrange(n, e))
        }),
{
    lemma_cat_opt_eq(quantifier(), r);
    if cat(quantifier(), r)(t.subrange(n, e)) {
        let q = lemma_mid(quantifier(), r, t, n, e);
        lemma_quant(t.subrange(n, q));
        assert(t.subrange(n, q)[0] == t[n]);
    }
    if n < t.len() && quant_c()(t[n]) {
        if r(t.subrange(n, e)) {
            assert(t.subrange(n, e)[0] == t[n]);
        }
        if n + 1 <= e && r(t.subrange(n + 1, e)) {
            lemma_quant(t.subrange(n, n + 1));
            let y = t.subrange(n, e);
            assert(y.subrange(0, 1) =~= t.subrange(n, n + 1));
            assert(y.subrange(1, y.len() as int) =~= t.subrange(n + 1, e));
            assert(cat(quantifier(), r)(y));
        }
    }
}

// --- The scan's steps -----------------------------------------------------------------------------

/// Moving a first part's end: if `g` from `k` is `h` from `j` (when `ok`), then so is `g W`.
pub proof fn lemma_cat_shift(g: Lang, h: Lang, w: Lang, t: Seq<u32>, k: int, j: int, e: int, ok: bool)
    requires
        0 <= k <= j <= t.len(),
        k <= e <= t.len(),
        forall|x: int| k <= x <= t.len() ==> #[trigger] g(t.subrange(k, x)) == (ok && j <= x && h(t.subrange(j, x))),
    ensures
        cat(g, w)(t.subrange(k, e)) == (ok && j <= e && cat(h, w)(t.subrange(j, e))),
{
    if cat(g, w)(t.subrange(k, e)) {
        let q = lemma_mid(g, w, t, k, e);
        assert(g(t.subrange(k, q)));
        let y = t.subrange(j, e);
        assert(y.subrange(0, q - j) =~= t.subrange(j, q));
        assert(y.subrange(q - j, y.len() as int) =~= t.subrange(q, e));
    }
    if ok && j <= e && cat(h, w)(t.subrange(j, e)) {
        let q = lemma_mid(h, w, t, j, e);
        assert(g(t.subrange(k, q)));
        let y = t.subrange(k, e);
        assert(y.subrange(0, q - k) =~= t.subrange(k, q));
        assert(y.subrange(q - k, y.len() as int) =~= t.subrange(q, e));
    }
}

/// The rest of a group from `k`, with the white space ending at `a`: what each of `)`, `|` and
/// `,` at `a` leaves, by the group's kind.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_gt_at(q: Lang, kind: u8, t: Seq<u32>, k: int, a: int, x: int)
    requires
        kind <= 2,
        ws_to(t, k, a),
        k <= x <= t.len(),
    ensures
        a < t.len() && t[a] == 0x29 ==> gt(q, kind)(t.subrange(k, x)) == (x == a + 1),
        a < t.len() && t[a] == 0x7C ==> gt(q, kind)(t.subrange(k, x)) == (kind != 2 && a + 1 <= x && cat(
            opt(p_s()),
            cat(cp_n(q), gt(q, 1)),
        )(t.subrange(a + 1, x))),
        a < t.len() && t[a] == 0x2C ==> gt(q, kind)(t.subrange(k, x)) == (kind != 1 && a + 1 <= x && cat(
            opt(p_s()),
            cat(cp_n(q), gt(q, 2)),
        )(t.subrange(a + 1, x))),
        !(a < t.len() && (t[a] == 0x29 || t[a] == 0x7C || t[a] == 0x2C)) ==> !gt(q, kind)(t.subrange(k, x)),
{
    lemma_cp_words();
    let ob = cat(opt(p_s()), cat(cp_n(q), gt(q, 1)));
    let oc = cat(opt(p_s()), cat(cp_n(q), gt(q, 2)));
    // `bar gt(q, 1)` and `comma gt(q, 2)` read their separator at `a`.
    lemma_assoc(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), cp_n(q))), gt(q, 1));
    lemma_assoc(lit(str("|")), cat(opt(p_s()), cp_n(q)), gt(q, 1));
    lemma_assoc(opt(p_s()), cp_n(q), gt(q, 1));
    lemma_assoc(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), cp_n(q))), gt(q, 2));
    lemma_assoc(lit(str(",")), cat(opt(p_s()), cp_n(q)), gt(q, 2));
    lemma_assoc(opt(p_s()), cp_n(q), gt(q, 2));
    assert(cat(bar(q), gt(q, 1)) == cat(opt(p_s()), cat(lit(str("|")), ob)));
    assert(cat(comma(q), gt(q, 2)) == cat(opt(p_s()), cat(lit(str(",")), oc)));
    lemma_sep_at(str("|"), ob, t, k, a, x);
    lemma_sep_at(str(","), oc, t, k, a, x);
    lemma_sep_at(str("|"), cat(opt(p_s()), cp_n(q)), t, k, a, x);
    lemma_sep_at(str(","), cat(opt(p_s()), cp_n(q)), t, k, a, x);
    // `S? ')'`.
    lemma_close_lit_at(str(")"), t, k, a, x);
    if x == a + 1 && a < t.len() {
        assert(t.subrange(a, x)[0] == t[a]);
        if t[a] == 0x29 {
            assert(t.subrange(a, x) =~= seq![0x29u32]);
        }
    }
    // The three kinds, unfolded one piece.
    lemma_star_then_unfold(bar(q), rparen());
    lemma_star_then_unfold(comma(q), rparen());
    lemma_assoc(bar(q), star(bar(q)), rparen());
    assert(cat(plus(bar(q)), rparen()) == cat(bar(q), gt(q, 1)));
    assert(gt(q, 1) == alt(rparen(), cat(bar(q), gt(q, 1))));
    assert(gt(q, 2) == alt(rparen(), cat(comma(q), gt(q, 2))));
}

/// The rest from `k` inside the groups of `st`, with the white space ending at `a`: a `)` at `a`
/// closes the innermost group, and `|` or `,` goes on in it, deciding its kind.
#[verifier::spinoff_prover]
pub proof fn lemma_rem_at(q: Lang, st: Seq<u8>, t: Seq<u32>, k: int, a: int, e: int)
    requires
        st.len() > 0,
        st.last() <= 2,
        ws_to(t, k, a),
        k <= e <= t.len(),
    ensures
        a < t.len() && t[a] == 0x29 ==> rem(q, st)(t.subrange(k, e)) == (a + 1 <= e && cat(
            opt(quantifier()),
            rem(q, st.drop_last()),
        )(t.subrange(a + 1, e))),
        a < t.len() && t[a] == 0x7C ==> rem(q, st)(t.subrange(k, e)) == (st.last() != 2 && a + 1 <= e && cat(
            opt(p_s()),
            cat(cp_n(q), rem(q, st.drop_last().push(1u8))),
        )(t.subrange(a + 1, e))),
        a < t.len() && t[a] == 0x2C ==> rem(q, st)(t.subrange(k, e)) == (st.last() != 1 && a + 1 <= e && cat(
            opt(p_s()),
            cat(cp_n(q), rem(q, st.drop_last().push(2u8))),
        )(t.subrange(a + 1, e))),
        !(a < t.len() && (t[a] == 0x29 || t[a] == 0x7C || t[a] == 0x2C)) ==> !rem(q, st)(t.subrange(k, e)),
{
    let kind = st.last();
    let w = cat(opt(quantifier()), rem(q, st.drop_last()));
    assert(rem(q, st) == cat(gt(q, kind), w));
    assert(st.drop_last().push(1u8).drop_last() =~= st.drop_last());
    assert(st.drop_last().push(2u8).drop_last() =~= st.drop_last());
    assert(rem(q, st.drop_last().push(1u8)) == cat(gt(q, 1), w));
    assert(rem(q, st.drop_last().push(2u8)) == cat(gt(q, 2), w));
    if a < t.len() && t[a] == 0x29 {
        assert(ends_only(gt(q, kind), t, k, a + 1)) by {
            lemma_gt_at(q, kind, t, k, a, a + 1);
            assert forall|x: int| k <= x <= t.len() && #[trigger] gt(q, kind)(t.subrange(k, x)) implies x == a + 1 by {
                lemma_gt_at(q, kind, t, k, a, x);
            }
        }
        lemma_cat_one(gt(q, kind), w, t, k, a + 1, e);
    } else if a < t.len() && t[a] == 0x7C {
        let h = cat(opt(p_s()), cat(cp_n(q), gt(q, 1)));
        assert forall|x: int| k <= x <= t.len() implies #[trigger] gt(q, kind)(t.subrange(k, x)) == (kind != 2 && a + 1 <= x
            && h(t.subrange(a + 1, x))) by {
            lemma_gt_at(q, kind, t, k, a, x);
        }
        lemma_cat_shift(gt(q, kind), h, w, t, k, a + 1, e, kind != 2);
        lemma_assoc(opt(p_s()), cat(cp_n(q), gt(q, 1)), w);
        lemma_assoc(cp_n(q), gt(q, 1), w);
    } else if a < t.len() && t[a] == 0x2C {
        let h = cat(opt(p_s()), cat(cp_n(q), gt(q, 2)));
        assert forall|x: int| k <= x <= t.len() implies #[trigger] gt(q, kind)(t.subrange(k, x)) == (kind != 1 && a + 1 <= x
            && h(t.subrange(a + 1, x))) by {
            lemma_gt_at(q, kind, t, k, a, x);
        }
        lemma_cat_shift(gt(q, kind), h, w, t, k, a + 1, e, kind != 1);
        lemma_assoc(opt(p_s()), cat(cp_n(q), gt(q, 2)), w);
        lemma_assoc(cp_n(q), gt(q, 2), w);
    } else {
        if rem(q, st)(t.subrange(k, e)) {
            let j = lemma_mid(gt(q, kind), w, t, k, e);
            lemma_gt_at(q, kind, t, k, a, j);
        }
    }
}

/// A particle and then `r` from `b`: a `(` opens a group, a name runs to the end `n` of the name
/// characters, and anything else is no particle.
#[verifier::spinoff_prover]
pub proof fn lemma_cp_at(q: Lang, st: Seq<u8>, t: Seq<u32>, b: int, n: int, e: int)
    requires
        name_sub(q),
        0 <= b <= e <= t.len(),
        longest_run(name_char(), t, b, n),
    ensures
        b < t.len() && t[b] == 0x28 ==> cat(cp_n(q), rem(q, st))(t.subrange(b, e)) == (b + 1 <= e && cat(
            opt(p_s()),
            cat(cp_n(q), rem(q, st.push(0u8))),
        )(t.subrange(b + 1, e))),
        b < t.len() && p_name_start_char(t[b]) ==> cat(cp_n(q), rem(q, st))(t.subrange(b, e)) == (n <= e && q(
            t.subrange(b, n),
        ) && cat(opt(quantifier()), rem(q, st))(t.subrange(n, e))),
        b < t.len() && p_name_start_char(t[b]) ==> b < n && p_name_grammar()(t.subrange(b, n)),
        !(b < t.len() && (t[b] == 0x28 || p_name_start_char(t[b]))) ==> !cat(cp_n(q), rem(q, st))(t.subrange(b, e)),
{
    lemma_group_form(q);
    lemma_cp_words();
    let r = rem(q, st);
    let v = cat(opt(quantifier()), r);
    // `cp r` is `Name v` or `group v`.
    lemma_assoc(alt(q, group(q)), opt(quantifier()), r);
    lemma_cat_alt_eq(q, group(q), v);
    assert(cat(cp_n(q), r) == alt(cat(q, v), cat(group(q), v)));
    // `group v` is `'(' S? cp rem(q, st + [0])`.
    lemma_assoc(lit(str("(")), cat(opt(p_s()), cat(cp_n(q), gt(q, 0))), v);
    lemma_assoc(opt(p_s()), cat(cp_n(q), gt(q, 0)), v);
    lemma_assoc(cp_n(q), gt(q, 0), v);
    assert(st.push(0u8).drop_last() =~= st);
    assert(rem(q, st.push(0u8)) == cat(gt(q, 0), v));
    lemma_cat_lit(str("("), cat(opt(p_s()), cat(cp_n(q), rem(q, st.push(0u8)))), t, b, e);
    if b + 1 <= e {
        assert(t.subrange(b, b + 1)[0] == t[b]);
        if t[b] == 0x28 {
            assert(t.subrange(b, b + 1) =~= seq![0x28u32]);
        }
    }
    // `Name v`: the name ends where the name characters do.
    lemma_name_class();
    lemma_rem_starts(q, st, name_char());
    lemma_cp_name_at(q, r, t, b, n, e);
}

/// A name of `q` and then `[?*+]? r`, from `b`, where `r` starts outside the name characters: the
/// name runs to the end `n` of the name characters.
#[verifier::spinoff_prover]
proof fn lemma_cp_name_at(q: Lang, r: Lang, t: Seq<u32>, b: int, n: int, e: int)
    requires
        name_sub(q),
        starts_outside(r, name_char()),
        0 <= b <= e <= t.len(),
        longest_run(name_char(), t, b, n),
    ensures
        b < t.len() && p_name_start_char(t[b]) ==> cat(q, cat(opt(quantifier()), r))(t.subrange(b, e)) == (n <= e
            && q(t.subrange(b, n)) && cat(opt(quantifier()), r)(t.subrange(n, e))),
        b < t.len() && p_name_start_char(t[b]) ==> b < n && p_name_grammar()(t.subrange(b, n)),
        cat(q, cat(opt(quantifier()), r))(t.subrange(b, e)) ==> b < t.len() && p_name_start_char(t[b]),
{
    let v = cat(opt(quantifier()), r);
    lemma_name_class();
    lemma_cat_opt_eq(quantifier(), r);
    assert forall|w: Seq<u32>| #[trigger] quantifier()(w) implies w.len() >= 1 && !name_char()(w[0]) by {
        lemma_quant(w);
    }
    lemma_starts_cat(quantifier(), r, name_char());
    assert(starts_outside(v, name_char()));
    if cat(q, v)(t.subrange(b, e)) {
        let j = lemma_mid(q, v, t, b, e);
        lemma_name_grammar(t.subrange(b, j));
        assert(t.subrange(b, j)[0] == t[b]);
    }
    if b < t.len() && p_name_start_char(t[b]) {
        assert(name_char()(t[b]));
        let y = t.subrange(b, n);
        assert forall|j: int| 1 <= j < y.len() implies #[trigger] p_name_char(y[j]) by {
            assert(y[j] == t[b + j]);
            assert(name_char()(t[b + j]));
        }
        assert(y[0] == t[b]);
        lemma_name_grammar(y);
        lemma_name_sub_run(q, v);
        lemma_cat_run(q, v, name_char(), t, b, n, e);
    }
}

/// `children S? '>'` from `p`, with `(` at `p`: `S? cp` and then the rest of one undecided group.
pub proof fn lemma_children_at(q: Lang, t: Seq<u32>, p: int, e: int)
    requires
        0 <= p < t.len(),
        t[p] == 0x28,
        p <= e <= t.len(),
    ensures
        cat(children_n(q), close_gt_l())(t.subrange(p, e)) == (p + 1 <= e && cat(
            opt(p_s()),
            cat(cp_n(q), rem(q, seq![0u8])),
        )(t.subrange(p + 1, e))),
{
    lemma_group_form(q);
    lemma_cp_words();
    let v = cat(opt(quantifier()), close_gt_l());
    assert(seq![0u8].drop_last() =~= Seq::<u8>::empty());
    assert(seq![0u8].last() == 0u8);
    assert(rem(q, Seq::<u8>::empty()) == close_gt_l());
    assert(rem(q, seq![0u8]) == cat(gt(q, 0), v));
    lemma_assoc(group(q), opt(quantifier()), close_gt_l());
    lemma_assoc(lit(str("(")), cat(opt(p_s()), cat(cp_n(q), gt(q, 0))), v);
    lemma_assoc(opt(p_s()), cat(cp_n(q), gt(q, 0)), v);
    lemma_assoc(cp_n(q), gt(q, 0), v);
    lemma_cat_lit(str("("), cat(opt(p_s()), cat(cp_n(q), rem(q, seq![0u8]))), t, p, e);
    if p + 1 <= e {
        assert(t.subrange(p, p + 1) =~= seq![0x28u32]);
    }
}

// --- The scan -------------------------------------------------------------------------------------

/// The facts the scan keeps about its stack: every entry is a kind.
pub open spec fn kinds_ok(st: Seq<u8>) -> bool {
    forall|q: int| 0 <= q < st.len() ==> st[q] <= 2
}

/// `children S? '>'` from `p`, where `(` is at `p`. The scan alternates between expecting a
/// particle (after `(` or a separator) and having read one (after a name or `)`, and its
/// indicator); the stack holds the kind of each open group.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn rec_children_close(t: &[u32], p: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        p < t@.len(),
        t@[p as int] == 0x28,
    ensures
        one_end(cat(p_children(), close_gt_l()), t@, p as int, r.0),
        cost_ok(r.0, r.1@, t@, p as int, 12, 24),
{
    proof {
        lemma_children_name();
    }
    rec_children_close_m(t, p, 0)
}

/// `children_n(Name)` is [47] `children`.
pub proof fn lemma_children_name()
    ensures
        children_n(p_name_grammar()) == p_children(),
        nl_of(0) == p_name_grammar(),
{
    lemma_cp_name();
}

/// `children S? '>'` from `p`, with the names of mode `m` (`nl_of`): `rec_children_close`'s scan,
/// checking each name it reads when `m` is not 0.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn rec_children_close_m(t: &[u32], p: usize, m: u8) -> (r: (Option<usize>, Ghost<nat>))
    requires
        p < t@.len(),
        t@[p as int] == 0x28,
    ensures
        one_end(cat(children_n(nl_of(m)), close_gt_l()), t@, p as int, r.0),
        cost_ok(r.0, r.1@, t@, p as int, if m == 0 { 12 } else { 16 }, 24),
{
    let ghost q = nl_of(m);
    proof {
        lemma_nl_of(m);
    }
    let ghost target = cat(children_n(q), close_gt_l());
    let mut st: Vec<u8> = Vec::new();
    st.push(0u8);
    let _n = t.len();
    proof {
        assert(p + 1 <= _n);
    }
    let mut k = p + 1;
    let mut expecting = true;
    // The stack grows as a `Vec<u8>` does: room for 8 entries on the first push, then doubling.
    // Its allocations add up to at most 16 plus 4 per pushed `(`, charged here (16) and at each
    // `(` (4); a pop followed by a push never grows it.
    let ghost mut cost: nat = 18;
    proof {
        assert(st@ =~= seq![0u8]);
        assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (k <= e && cat(
            opt(p_s()),
            cat(cp_n(q), rem(q, st@)),
        )(t@.subrange(k as int, e))) by {
            lemma_children_at(q, t@, p as int, e);
        }
    }
    loop
        invariant
            q == nl_of(m),
            name_sub(q),
            target == cat(children_n(q), close_gt_l()),
            p < k <= t@.len(),
            kinds_ok(st@),
            expecting ==> st@.len() > 0,
            expecting ==> forall|e: int| p <= e <= t@.len() ==> #[trigger] target(t@.subrange(p as int, e)) == (k <= e
                && cat(opt(p_s()), cat(cp_n(q), rem(q, st@)))(t@.subrange(k as int, e))),
            !expecting ==> forall|e: int| p <= e <= t@.len() ==> #[trigger] target(t@.subrange(p as int, e)) == (k <= e
                && rem(q, st@)(t@.subrange(k as int, e))),
            cost <= (if m == 0 { 12 * (k - p) } else { 16 * (k - p) }) + 18,
        decreases t@.len() - k,
    {
        proof {
            lemma_s_class();
            lemma_cp_starts(q);
            lemma_rem_starts(q, st@, quant_c());
        }
        if expecting {
            let (b, Ghost(cb)) = run_end(t, k, &is_space, Ghost(space()));
            let (n, Ghost(cn)) = run_end(t, b, &is_name_char, Ghost(name_char()));
            proof {
                lemma_starts_cat(cp_n(q), rem(q, st@), space());
                assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (b <= e
                    && cat(cp_n(q), rem(q, st@))(t@.subrange(b as int, e))) by {
                    if k <= e {
                        lemma_cat_run(opt(p_s()), cat(cp_n(q), rem(q, st@)), space(), t@, k as int, b as int, e);
                        lemma_s_span(t@, k as int, b as int);
                    }
                }
                assert forall|e: int| b <= e <= t@.len() implies #[trigger] cat(cp_n(q), rem(q, st@))(t@.subrange(b as int, e))
                    == cat(cp_n(q), rem(q, st@))(t@.subrange(b as int, e)) by {
                    lemma_cp_at(q, st@, t@, b as int, n as int, e);
                }
            }
            if b < t.len() && t[b] == 0x28 {
                let ghost old_st = st@;
                st.push(0u8);
                proof {
                    assert(st@ == old_st.push(0u8));
                    assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (b + 1
                        <= e && cat(opt(p_s()), cat(cp_n(q), rem(q, st@)))(t@.subrange(b + 1, e))) by {
                        if b <= e {
                            lemma_cp_at(q, old_st, t@, b as int, n as int, e);
                        }
                    }
                    cost = cost + cb + cn + 6;
                }
                k = b + 1;
            } else if b < t.len() && is_name_start_char(t[b]) {
                let ghost cq: nat = 0;
                if m != 0 {
                    proof {
                        lemma_cp_at(q, st@, t@, b as int, n as int, n as int);
                    }
                    let (okq, Ghost(cq1)) = name_in(t, b, n, m);
                    if !okq {
                        proof {
                            assert forall|e: int| p <= e <= t@.len() implies !#[trigger] target(t@.subrange(p as int, e)) by {
                                if b <= e {
                                    lemma_cp_at(q, st@, t@, b as int, n as int, e);
                                }
                            }
                        }
                        return (None, Ghost(cost + cb + cn + cq1 + 2));
                    }
                    proof {
                        cq = cq1;
                    }
                }
                proof {
                    lemma_cp_at(q, st@, t@, b as int, n as int, n as int);
                    if m == 0 {
                        assert(q(t@.subrange(b as int, n as int)));
                    }
                    assert(q(t@.subrange(b as int, n as int)));
                    assert(cq <= n - b + 3);
                    assert(m == 0 ==> cq == 0);
                    assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (n <= e
                        && cat(opt(quantifier()), rem(q, st@))(t@.subrange(n as int, e))) by {
                        if b <= e {
                            lemma_cp_at(q, st@, t@, b as int, n as int, e);
                        }
                    }
                    assert forall|e: int| n <= e <= t@.len() implies #[trigger] cat(opt(quantifier()), rem(q, st@))(
                        t@.subrange(n as int, e),
                    ) == cat(opt(quantifier()), rem(q, st@))(t@.subrange(n as int, e)) by {
                        lemma_opt_quant(rem(q, st@), t@, n as int, e);
                    }
                }
                if n < t.len() && (t[n] == 0x3F || t[n] == 0x2A || t[n] == 0x2B) {
                    proof {
                        assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (n
                            + 1 <= e && rem(q, st@)(t@.subrange(n + 1, e))) by {
                            if n <= e {
                                lemma_opt_quant(rem(q, st@), t@, n as int, e);
                            }
                        }
                        cost = cost + cb + cn + cq + 2;
                    }
                    k = n + 1;
                } else {
                    proof {
                        assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (n
                            <= e && rem(q, st@)(t@.subrange(n as int, e))) by {
                            if n <= e {
                                lemma_opt_quant(rem(q, st@), t@, n as int, e);
                            }
                        }
                        cost = cost + cb + cn + cq + 2;
                    }
                    k = n;
                }
                expecting = false;
            } else {
                proof {
                    assert forall|e: int| p <= e <= t@.len() implies !#[trigger] target(t@.subrange(p as int, e)) by {
                        if b <= e {
                            lemma_cp_at(q, st@, t@, b as int, n as int, e);
                        }
                    }
                }
                return (None, Ghost(cost + cb + cn + 2));
            }
        } else {
            if st.is_empty() {
                let (rf, Ghost(cf)) = rec_close_gt(t, k);
                proof {
                    assert(rem(q, st@) == close_gt_l());
                    lemma_one_end_from(target, close_gt_l(), t@, p as int, k as int, rf);
                }
                return (rf, Ghost(cost + cf + 1));
            }
            let (a, Ghost(ca)) = run_end(t, k, &is_space, Ghost(space()));
            let top = st[st.len() - 1];
            let ghost old_st = st@;
            proof {
                assert(old_st.last() == top);
                assert forall|e: int| k <= e <= t@.len() implies #[trigger] rem(q, old_st)(t@.subrange(k as int, e)) == rem(q,
                    old_st,
                )(t@.subrange(k as int, e)) by {
                    lemma_rem_at(q, old_st, t@, k as int, a as int, e);
                }
            }
            if a < t.len() && t[a] == 0x29 {
                let _ = st.pop();
                proof {
                    assert(st@ =~= old_st.drop_last());
                    lemma_rem_starts(q, st@, quant_c());
                    assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (a + 1
                        <= e && cat(opt(quantifier()), rem(q, st@))(t@.subrange(a + 1, e))) by {
                        if k <= e {
                            lemma_rem_at(q, old_st, t@, k as int, a as int, e);
                        }
                    }
                }
                let a1 = a + 1;
                if a1 < t.len() && (t[a1] == 0x3F || t[a1] == 0x2A || t[a1] == 0x2B) {
                    proof {
                        assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (a1
                            + 1 <= e && rem(q, st@)(t@.subrange(a1 + 1, e))) by {
                            if a1 <= e {
                                lemma_opt_quant(rem(q, st@), t@, a1 as int, e);
                            }
                        }
                        cost = cost + ca + 3;
                    }
                    k = a1 + 1;
                } else {
                    proof {
                        assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (a1
                            <= e && rem(q, st@)(t@.subrange(a1 as int, e))) by {
                            if a1 <= e {
                                lemma_opt_quant(rem(q, st@), t@, a1 as int, e);
                            }
                        }
                        cost = cost + ca + 3;
                    }
                    k = a1;
                }
            } else if a < t.len() && (t[a] == 0x7C || t[a] == 0x2C) {
                let bar_here = t[a] == 0x7C;
                if (bar_here && top == 2) || (!bar_here && top == 1) {
                    proof {
                        assert forall|e: int| p <= e <= t@.len() implies !#[trigger] target(t@.subrange(p as int, e)) by {
                            if k <= e {
                                lemma_rem_at(q, old_st, t@, k as int, a as int, e);
                            }
                        }
                    }
                    return (None, Ghost(cost + ca + 2));
                }
                let nk: u8 = if bar_here { 1 } else { 2 };
                let _ = st.pop();
                st.push(nk);
                proof {
                    assert(st@ =~= old_st.drop_last().push(nk));
                    assert forall|e: int| p <= e <= t@.len() implies #[trigger] target(t@.subrange(p as int, e)) == (a + 1
                        <= e && cat(opt(p_s()), cat(cp_n(q), rem(q, st@)))(t@.subrange(a + 1, e))) by {
                        if k <= e {
                            lemma_rem_at(q, old_st, t@, k as int, a as int, e);
                        }
                    }
                    cost = cost + ca + 3;
                }
                k = a + 1;
                expecting = true;
            } else {
                proof {
                    assert forall|e: int| p <= e <= t@.len() implies !#[trigger] target(t@.subrange(p as int, e)) by {
                        if k <= e {
                            lemma_rem_at(q, old_st, t@, k as int, a as int, e);
                        }
                    }
                }
                return (None, Ghost(cost + ca + 2));
            }
        }
    }
}

// --- Mixed ([51]) ---------------------------------------------------------------------------------

/// `S? ')*'`.
pub open spec fn rpstar() -> Lang {
    cat(opt(p_s()), lit(str(")*")))
}

/// After `'(' S? '#PCDATA'`, the first form of [51] and the close: `(S? '|' S? Name)* S? ')*' S? '>'`.
pub open spec fn mixed_a() -> Lang {
    star_then(more(true), cat(rpstar(), close_gt_l()))
}

/// After `'(' S? '#PCDATA'`, the second form of [51] and the close: `S? ')' S? '>'`.
pub open spec fn mixed_b() -> Lang {
    cat(rparen(), close_gt_l())
}

/// The literals of [51], as sequences.
pub proof fn lemma_mixed_words()
    ensures
        str("#PCDATA") == seq![0x23u32, 0x50, 0x43, 0x44, 0x41, 0x54, 0x41],
        str(")*") == seq![0x29u32, 0x2A],
{
    reveal_strlit("#PCDATA");
    reveal_strlit(")*");
    assert(str("#PCDATA") =~= seq![0x23u32, 0x50, 0x43, 0x44, 0x41, 0x54, 0x41]);
    assert(str(")*") =~= seq![0x29u32, 0x2A]);
}

/// `Mixed S? '>'` is `'(' S? '#PCDATA'` and then either form.
pub proof fn lemma_mixed_form()
    ensures
        cat(p_mixed(), close_gt_l()) == cat(
            lit(str("(")),
            cat(opt(p_s()), cat(lit(str("#PCDATA")), alt(mixed_a(), mixed_b()))),
        ),
{
    let pc = lit(str("#PCDATA"));
    let c = close_gt_l();
    assert(mixed_more() == more(true));
    let fa = cat(lit(str("(")), cat(opt(p_s()), cat(pc, cat(star(more(true)), rpstar()))));
    let fb = cat(lit(str("(")), cat(opt(p_s()), cat(pc, rparen())));
    assert(p_mixed() == alt(fa, fb));
    lemma_cat_alt_eq(fa, fb, c);
    lemma_assoc(lit(str("(")), cat(opt(p_s()), cat(pc, cat(star(more(true)), rpstar()))), c);
    lemma_assoc(opt(p_s()), cat(pc, cat(star(more(true)), rpstar())), c);
    lemma_assoc(pc, cat(star(more(true)), rpstar()), c);
    lemma_assoc(star(more(true)), rpstar(), c);
    lemma_assoc(lit(str("(")), cat(opt(p_s()), cat(pc, rparen())), c);
    lemma_assoc(opt(p_s()), cat(pc, rparen()), c);
    lemma_assoc(pc, rparen(), c);
    lemma_cat_alt_right(pc, mixed_a(), mixed_b());
    lemma_cat_alt_right(opt(p_s()), cat(pc, mixed_a()), cat(pc, mixed_b()));
    lemma_cat_alt_right(lit(str("(")), cat(opt(p_s()), cat(pc, mixed_a())), cat(opt(p_s()), cat(pc, mixed_b())));
}

/// `'(' S? '#PCDATA' x` from `p`, with the white space after `(` ending at `b`.
pub proof fn lemma_pcdata_at(x: Lang, t: Seq<u32>, p: int, b: int, e: int)
    requires
        0 <= p < t.len(),
        t[p] == 0x28,
        ws_to(t, p + 1, b),
        p <= e <= t.len(),
    ensures
        cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), x)))(t.subrange(p, e)) == (b + 7 <= e
            && t.subrange(b, b + 7) == str("#PCDATA") && x(t.subrange(b + 7, e))),
{
    lemma_cp_words();
    lemma_mixed_words();
    lemma_s_class();
    let y = cat(lit(str("#PCDATA")), x);
    lemma_lit_starts(str("#PCDATA"), x, space());
    lemma_cat_lit(str("("), cat(opt(p_s()), y), t, p, e);
    if p + 1 <= e {
        assert(t.subrange(p, p + 1) =~= seq![0x28u32]);
        lemma_cat_run(opt(p_s()), y, space(), t, p + 1, b, e);
        lemma_s_span(t, p + 1, b);
        if b <= e {
            lemma_cat_lit(str("#PCDATA"), x, t, b, e);
        }
    }
}

/// `S? ')*' S? '>'` from `k`, with the white space ending at `a`.
pub proof fn lemma_rpstar_at(t: Seq<u32>, k: int, a: int, x: int)
    requires
        ws_to(t, k, a),
        k <= x <= t.len(),
    ensures
        rpstar()(t.subrange(k, x)) == (a + 2 <= t.len() && t[a] == 0x29 && t[a + 1] == 0x2A && x == a + 2),
        rparen()(t.subrange(k, x)) == (a < t.len() && t[a] == 0x29 && x == a + 1),
{
    lemma_mixed_words();
    lemma_cp_words();
    lemma_close_lit_at(seq![0x29u32, 0x2A], t, k, a, x);
    lemma_close_lit_at(seq![0x29u32], t, k, a, x);
    if x == a + 2 && a + 2 <= t.len() {
        assert(t.subrange(a, x)[0] == t[a]);
        assert(t.subrange(a, x)[1] == t[a + 1]);
        if t[a] == 0x29 && t[a + 1] == 0x2A {
            assert(t.subrange(a, x) =~= seq![0x29u32, 0x2A]);
        }
    }
    if x == a + 1 && a < t.len() {
        assert(t.subrange(a, x)[0] == t[a]);
        if t[a] == 0x29 {
            assert(t.subrange(a, x) =~= seq![0x29u32]);
        }
    }
}

/// The first form's loop from `q`: `(S? '|' S? Name)*`, then `S? ')*' S? '>'`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn rec_mixed_a(t: &[u32], q: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        q <= t@.len(),
    ensures
        one_end(mixed_a(), t@, q as int, r.0),
        cost_ok(r.0, r.1@, t@, q as int, 8, 6),
{
    let ghost z = cat(rpstar(), close_gt_l());
    let mut k = q;
    let ghost mut cost: nat = 0;
    proof {
        lemma_star_start(more(true), z, t@, q as int);
    }
    loop
        invariant
            z == cat(rpstar(), close_gt_l()),
            q <= k <= t@.len(),
            star_inv(more(true), z, t@, q as int, k as int),
            cost <= 8 * (k - q),
        decreases t@.len() - k,
    {
        proof {
            lemma_item_facts(true);
            lemma_s_class();
        }
        let (a, Ghost(c0)) = run_end(t, k, &is_space, Ghost(space()));
        proof {
            assert forall|x: int| k <= x <= t@.len() implies #[trigger] rpstar()(t@.subrange(k as int, x)) == (a + 2
                <= t@.len() && t@[a as int] == 0x29 && t@[a + 1] == 0x2A && x == a + 2) by {
                lemma_rpstar_at(t@, k as int, a as int, x);
            }
        }
        if a < t.len() && t[a] == 0x29 {
            let a1 = a + 1;
            let (rz, Ghost(c1)) = if a1 < t.len() && t[a1] == 0x2A {
                rec_close_gt(t, a1 + 1)
            } else {
                (None, Ghost(0nat))
            };
            proof {
                let rs: Option<usize> = if a1 < t@.len() && t@[a1 as int] == 0x2A {
                    Some((a1 + 1) as usize)
                } else {
                    None
                };
                if rs is Some {
                    lemma_rpstar_at(t@, k as int, a as int, a + 2);
                }
                lemma_cat_ends(rpstar(), close_gt_l(), t@, k as int, rs, rz);
                assert forall|x: int| k <= x <= t@.len() implies !#[trigger] more(true)(t@.subrange(k as int, x)) by {
                    if more(true)(t@.subrange(k as int, x)) {
                        lemma_more_bar(true, t@, k as int, a as int, x);
                    }
                }
                lemma_star_close(more(true), z, t@, q as int, k as int, rz);
            }
            return (rz, Ghost(cost + c0 + c1 + 2));
        }
        if !(a < t.len() && t[a] == 0x7C) {
            proof {
                assert forall|x: int| k <= x <= t@.len() implies !#[trigger] more(true)(t@.subrange(k as int, x)) by {
                    if more(true)(t@.subrange(k as int, x)) {
                        lemma_more_bar(true, t@, k as int, a as int, x);
                    }
                }
                lemma_cat_ends(rpstar(), close_gt_l(), t@, k as int, None, None);
                lemma_star_close(more(true), z, t@, q as int, k as int, None);
            }
            return (None, Ghost(cost + c0 + 2));
        }
        let (b2, Ghost(c1)) = run_end(t, a + 1, &is_space, Ghost(space()));
        let (n2, Ghost(c2)) = run_end(t, b2, &is_name_char, Ghost(name_char()));
        let ok = n2 > b2 && is_name_start_char(t[b2]);
        proof {
            lemma_cat_ends(rpstar(), close_gt_l(), t@, k as int, None, None);
            assert forall|x: int| k <= x <= t@.len() implies #[trigger] more(true)(t@.subrange(k as int, x)) == (b2 <= x
                && item(true)(t@.subrange(b2 as int, x))) by {
                lemma_more_at(true, t@, k as int, a as int, b2 as int, x);
            }
        }
        if !ok {
            proof {
                assert forall|x: int| k <= x <= t@.len() implies !#[trigger] more(true)(t@.subrange(k as int, x)) by {
                    if b2 <= x {
                        lemma_item_at(true, t@, b2 as int, n2 as int, x);
                    }
                }
                lemma_star_close(more(true), z, t@, q as int, k as int, None);
            }
            return (None, Ghost(cost + c0 + c1 + c2 + 3));
        }
        proof {
            lemma_item_at(true, t@, b2 as int, n2 as int, n2 as int);
            lemma_mixed_words();
            lemma_name_class();
            lemma_close_lit_starts(str(")*"), name_char());
            lemma_starts_not_name();
            lemma_starts_cat(rpstar(), close_gt_l(), name_char());
            lemma_cp_words();
            lemma_opt_s_lit_starts(str("|"), cat(opt(p_s()), item(true)), name_char());
            lemma_star_then_starts(more(true), z, name_char());
            assert forall|p2: int, e: int|
                #![trigger more(true)(t@.subrange(k as int, p2)), star_then(more(true), z)(t@.subrange(p2, e))]
                k < p2 <= e <= t@.len() && more(true)(t@.subrange(k as int, p2)) && star_then(more(true), z)(
                    t@.subrange(p2, e),
                ) implies p2 == n2 by {
                lemma_item_at(true, t@, b2 as int, n2 as int, p2);
                assert(t@.subrange(p2, e)[0] == t@[p2]);
                if p2 < n2 {
                    assert(name_char()(t@[p2]));
                }
            }
            lemma_star_advance(more(true), z, t@, q as int, k as int, n2 as int);
            cost = cost + c0 + c1 + c2 + 3;
        }
        k = n2;
    }
}

/// [51] `Mixed` and the close from `p`, where `(` is at `p` and the white space after it ends at
/// `b`. After `#PCDATA`, a `)` not followed by `*` is the second form; anything else is the first.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn rec_mixed_close(t: &[u32], _p: usize, b: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        _p < t@.len(),
        t@[_p as int] == 0x28,
        ws_to(t@, _p + 1, b as int),
    ensures
        one_end(cat(p_mixed(), close_gt_l()), t@, _p as int, r.0),
        cost_ok(r.0, r.1@, t@, _p as int, 10, 20),
{
    let pc: [u32; 7] = [0x23, 0x50, 0x43, 0x44, 0x41, 0x54, 0x41];
    let ghost both = alt(mixed_a(), mixed_b());
    proof {
        lemma_mixed_words();
        assert(pc@ =~= str("#PCDATA"));
        lemma_mixed_form();
        assert forall|e: int| _p <= e <= t@.len() implies #[trigger] cat(p_mixed(), close_gt_l())(t@.subrange(_p as int, e))
            == (b + 7 <= e && t@.subrange(b as int, b + 7) == str("#PCDATA") && both(t@.subrange(b + 7, e))) by {
            lemma_pcdata_at(both, t@, _p as int, b as int, e);
        }
    }
    let (h, Ghost(c0)) = has_at(t, b, pc.as_slice());
    if !h {
        return (None, Ghost(c0 + 1));
    }
    let _n = t.len();
    proof {
        assert(b + 7 <= _n);
    }
    let q = b + 7;
    let (a0, Ghost(c1)) = run_end(t, q, &is_space, Ghost(space()));
    proof {
        lemma_s_class();
        assert forall|x: int| q <= x <= t@.len() implies #[trigger] rparen()(t@.subrange(q as int, x)) == (a0 < t@.len()
            && t@[a0 as int] == 0x29 && x == a0 + 1) by {
            lemma_rpstar_at(t@, q as int, a0 as int, x);
        }
        assert forall|x: int| q <= x <= t@.len() implies #[trigger] rpstar()(t@.subrange(q as int, x)) == (a0 + 2
            <= t@.len() && t@[a0 as int] == 0x29 && t@[a0 + 1] == 0x2A && x == a0 + 2) by {
            lemma_rpstar_at(t@, q as int, a0 as int, x);
        }
    }
    if a0 < t.len() && t[a0] == 0x29 && !(a0 + 1 < t.len() && t[a0 + 1] == 0x2A) {
        let (rb, Ghost(c2)) = rec_close_gt(t, a0 + 1);
        proof {
            lemma_cat_ends(rparen(), close_gt_l(), t@, q as int, Some((a0 + 1) as usize), rb);
            lemma_star_start(more(true), cat(rpstar(), close_gt_l()), t@, q as int);
            assert forall|x: int| q <= x <= t@.len() implies !#[trigger] more(true)(t@.subrange(q as int, x)) by {
                if more(true)(t@.subrange(q as int, x)) {
                    lemma_more_bar(true, t@, q as int, a0 as int, x);
                }
            }
            lemma_cat_ends(rpstar(), close_gt_l(), t@, q as int, None, None);
            lemma_star_close(more(true), cat(rpstar(), close_gt_l()), t@, q as int, q as int, None);
            lemma_alt_ends(mixed_a(), mixed_b(), t@, q as int, None, rb);
            lemma_one_end_from(cat(p_mixed(), close_gt_l()), both, t@, _p as int, q as int, rb);
        }
        return (rb, Ghost(c0 + c1 + c2 + 2));
    }
    let (ra, Ghost(c2)) = rec_mixed_a(t, q);
    proof {
        if a0 < t@.len() && t@[a0 as int] == 0x29 {
            assert forall|x: int| a0 + 1 <= x <= t@.len() implies !#[trigger] close_gt_l()(t@.subrange(a0 + 1, x)) by {
                lemma_close_gt_at(t@, a0 + 1, a0 + 1, x);
            }
            lemma_cat_ends(rparen(), close_gt_l(), t@, q as int, Some((a0 + 1) as usize), None);
        } else {
            lemma_cat_ends(rparen(), close_gt_l(), t@, q as int, None, None);
        }
        lemma_alt_ends(mixed_a(), mixed_b(), t@, q as int, ra, None);
        lemma_one_end_from(cat(p_mixed(), close_gt_l()), both, t@, _p as int, q as int, ra);
        if let Some(f) = ra {
            // The end is past the white space from `q`.
            let z = cat(rpstar(), close_gt_l());
            let p2 = lemma_star_split(more(true), z, t@, q as int, f as int);
            if z(t@.subrange(q as int, f as int)) {
                let x = lemma_mid(rpstar(), close_gt_l(), t@, q as int, f as int);
                lemma_rpstar_at(t@, q as int, a0 as int, x);
            } else {
                lemma_more_bar(true, t@, q as int, a0 as int, p2);
            }
        }
    }
    (ra, Ghost(c0 + c1 + c2 + 2))
}

// --- contentspec ([46]) and elementdecl ([45]) ----------------------------------------------------

/// The keywords of [45] and [46], as sequences.
pub proof fn lemma_decl_words()
    ensures
        str("EMPTY") == seq![0x45u32, 0x4D, 0x50, 0x54, 0x59],
        str("ANY") == seq![0x41u32, 0x4E, 0x59],
        str("<!ELEMENT") == seq![0x3Cu32, 0x21, 0x45, 0x4C, 0x45, 0x4D, 0x45, 0x4E, 0x54],
{
    reveal_strlit("EMPTY");
    reveal_strlit("ANY");
    reveal_strlit("<!ELEMENT");
    assert(str("EMPTY") =~= seq![0x45u32, 0x4D, 0x50, 0x54, 0x59]);
    assert(str("ANY") =~= seq![0x41u32, 0x4E, 0x59]);
    assert(str("<!ELEMENT") =~= seq![0x3Cu32, 0x21, 0x45, 0x4C, 0x45, 0x4D, 0x45, 0x4E, 0x54]);
}

/// `contentspec S? '>'`.
pub open spec fn cs_close() -> Lang {
    cat(p_content_spec(), close_gt_l())
}

/// The four forms of `contentspec S? '>'`.
pub proof fn lemma_cs_form()
    ensures
        cs_close() == alt(
            cat(lit(str("EMPTY")), close_gt_l()),
            alt(
                cat(lit(str("ANY")), close_gt_l()),
                alt(cat(p_mixed(), close_gt_l()), cat(p_children(), close_gt_l())),
            ),
        ),
{
    lemma_cat_alt_eq(lit(str("EMPTY")), alt(lit(str("ANY")), alt(p_mixed(), p_children())), close_gt_l());
    lemma_cat_alt_eq(lit(str("ANY")), alt(p_mixed(), p_children()), close_gt_l());
    lemma_cat_alt_eq(p_mixed(), p_children(), close_gt_l());
}

/// The keyword forms of `contentspec S? '>'` from `m`.
pub proof fn lemma_cs_words(t: Seq<u32>, m: int, e: int)
    requires
        0 <= m <= e <= t.len(),
    ensures
        cat(lit(str("EMPTY")), close_gt_l())(t.subrange(m, e)) == (m + 5 <= e && t.subrange(m, m + 5) == str("EMPTY")
            && close_gt_l()(t.subrange(m + 5, e))),
        cat(lit(str("ANY")), close_gt_l())(t.subrange(m, e)) == (m + 3 <= e && t.subrange(m, m + 3) == str("ANY")
            && close_gt_l()(t.subrange(m + 3, e))),
{
    lemma_decl_words();
    lemma_cat_lit(str("EMPTY"), close_gt_l(), t, m, e);
    lemma_cat_lit(str("ANY"), close_gt_l(), t, m, e);
}

/// [51] and [47] start with `(`.
#[verifier::spinoff_prover]
pub proof fn lemma_cs_paren(t: Seq<u32>, m: int, e: int)
    requires
        0 <= m <= e <= t.len(),
    ensures
        cat(p_mixed(), close_gt_l())(t.subrange(m, e)) ==> m < t.len() && t[m] == 0x28,
        cat(p_children(), close_gt_l())(t.subrange(m, e)) ==> m < t.len() && t[m] == 0x28,
{
    lemma_cp_words();
    lemma_mixed_form();
    let both = alt(mixed_a(), mixed_b());
    lemma_cat_lit(str("("), cat(opt(p_s()), cat(lit(str("#PCDATA")), both)), t, m, e);
    if m + 1 <= e {
        assert(t.subrange(m, m + 1)[0] == t[m]);
    }
    if cat(p_children(), close_gt_l())(t.subrange(m, e)) {
        let qn = p_name_grammar();
        lemma_children_name();
        lemma_group_form(qn);
        let q = lemma_mid(p_children(), close_gt_l(), t, m, e);
        let g = lemma_mid(group(qn), opt(quantifier()), t, m, q);
        lemma_cat_lit(str("("), cat(opt(p_s()), cat(cp_n(qn), gt(qn, 0))), t, m, g);
        assert(t.subrange(m, m + 1)[0] == t[m]);
    }
}

/// After `(` at `m` and white space to `b`: `#` at `b` starts [51] and never a particle.
#[verifier::spinoff_prover]
pub proof fn lemma_cs_hash(t: Seq<u32>, m: int, b: int, e: int)
    requires
        0 <= m < t.len(),
        t[m] == 0x28,
        ws_to(t, m + 1, b),
        m <= e <= t.len(),
    ensures
        b < t.len() && t[b] == 0x23 ==> !cat(p_children(), close_gt_l())(t.subrange(m, e)),
        !(b < t.len() && t[b] == 0x23) ==> !cat(p_mixed(), close_gt_l())(t.subrange(m, e)),
{
    lemma_mixed_words();
    if b < t.len() && t[b] == 0x23 {
        let qn = p_name_grammar();
        lemma_children_name();
        lemma_nl_of(0);
        lemma_children_at(qn, t, m, e);
        if m + 1 <= e && cat(opt(p_s()), cat(cp_n(qn), rem(qn, seq![0u8])))(t.subrange(m + 1, e)) {
            lemma_s_class();
            lemma_cp_starts(qn);
            lemma_starts_cat(cp_n(qn), rem(qn, seq![0u8]), space());
            lemma_cat_run(opt(p_s()), cat(cp_n(qn), rem(qn, seq![0u8])), space(), t, m + 1, b, e);
            lemma_cp_at(qn, seq![0u8], t, b, b, e);
        }
    } else {
        lemma_mixed_form();
        let both = alt(mixed_a(), mixed_b());
        lemma_pcdata_at(both, t, m, b, e);
        if b + 7 <= e && t.subrange(b, b + 7) == str("#PCDATA") {
            assert(t.subrange(b, b + 7)[0] == t[b]);
        }
    }
}

/// `contentspec S? '>'` starts with `E`, `A` or `(`, so not with white space.
pub proof fn lemma_cs_starts()
    ensures
        starts_outside(cs_close(), space()),
{
    lemma_cs_form();
    lemma_decl_words();
    assert forall|w: Seq<u32>| #[trigger] cs_close()(w) implies w.len() >= 1 && !space()(w[0]) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        lemma_cs_words(w, 0, w.len() as int);
        lemma_cs_paren(w, 0, w.len() as int);
        if w.len() >= 5 && w.subrange(0, 5) == str("EMPTY") {
            assert(w.subrange(0, 5)[0] == w[0]);
        }
        if w.len() >= 3 && w.subrange(0, 3) == str("ANY") {
            assert(w.subrange(0, 3)[0] == w[0]);
        }
    }
}

/// A match of [47] or [51] from `m` ends past the white space after its `(`.
pub proof fn lemma_paren_past(t: Seq<u32>, m: int, b: int, f: int)
    requires
        0 <= m < t.len(),
        t[m] == 0x28,
        ws_to(t, m + 1, b),
        m <= f <= t.len(),
        cat(p_children(), close_gt_l())(t.subrange(m, f)) || cat(p_mixed(), close_gt_l())(t.subrange(m, f)),
    ensures
        b < f,
{
    lemma_s_class();
    if cat(p_children(), close_gt_l())(t.subrange(m, f)) {
        let qn = p_name_grammar();
        lemma_children_name();
        lemma_nl_of(0);
        lemma_children_at(qn, t, m, f);
        lemma_cp_starts(qn);
        lemma_starts_cat(cp_n(qn), rem(qn, seq![0u8]), space());
        lemma_cat_run(opt(p_s()), cat(cp_n(qn), rem(qn, seq![0u8])), space(), t, m + 1, b, f);
        assert(t.subrange(b, f).len() >= 1);
    } else {
        lemma_mixed_form();
        lemma_pcdata_at(alt(mixed_a(), mixed_b()), t, m, b, f);
    }
}

/// `contentspec S? '>'` from `m`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn rec_cs_close(t: &[u32], m: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        m <= t@.len(),
    ensures
        one_end(cs_close(), t@, m as int, r.0),
        cost_ok(r.0, r.1@, t@, m as int, 14, 30),
{
    let ghost ce = cat(lit(str("EMPTY")), close_gt_l());
    let ghost ca = cat(lit(str("ANY")), close_gt_l());
    let ghost cm = cat(p_mixed(), close_gt_l());
    let ghost cc = cat(p_children(), close_gt_l());
    proof {
        lemma_cs_form();
        lemma_decl_words();
        assert forall|e: int| m <= e <= t@.len() implies #[trigger] ce(t@.subrange(m as int, e)) == (m + 5 <= e
            && t@.subrange(m as int, m + 5) == str("EMPTY") && close_gt_l()(t@.subrange(m + 5, e))) by {
            lemma_cs_words(t@, m as int, e);
        }
        assert forall|e: int| m <= e <= t@.len() implies #[trigger] ca(t@.subrange(m as int, e)) == (m + 3 <= e
            && t@.subrange(m as int, m + 3) == str("ANY") && close_gt_l()(t@.subrange(m + 3, e))) by {
            lemma_cs_words(t@, m as int, e);
        }
        assert forall|e: int| m <= e <= t@.len() implies (#[trigger] cm(t@.subrange(m as int, e)) ==> m < t@.len()
            && t@[m as int] == 0x28) && (cc(t@.subrange(m as int, e)) ==> m < t@.len() && t@[m as int] == 0x28) by {
            lemma_cs_paren(t@, m as int, e);
        }
        assert forall|e: int| m <= e <= t@.len() implies (#[trigger] cc(t@.subrange(m as int, e)) ==> m < t@.len()
            && t@[m as int] == 0x28) by {
            lemma_cs_paren(t@, m as int, e);
        }
    }
    if m < t.len() && t[m] == 0x28 {
        let (b, Ghost(c0)) = run_end(t, m + 1, &is_space, Ghost(space()));
        proof {
            assert forall|e: int| m <= e <= t@.len() implies !#[trigger] ce(t@.subrange(m as int, e)) && !ca(
                t@.subrange(m as int, e),
            ) by {
                if m + 5 <= e {
                    assert(t@.subrange(m as int, m + 5)[0] == t@[m as int]);
                }
                if m + 3 <= e {
                    assert(t@.subrange(m as int, m + 3)[0] == t@[m as int]);
                }
            }
            assert forall|e: int| m <= e <= t@.len() implies (#[trigger] ce(t@.subrange(m as int, e))) == false by {
                if m + 5 <= e {
                    assert(t@.subrange(m as int, m + 5)[0] == t@[m as int]);
                }
            }
        }
        if b < t.len() && t[b] == 0x23 {
            let (rx, Ghost(c1)) = rec_mixed_close(t, m, b);
            proof {
                assert forall|e: int| m <= e <= t@.len() implies !#[trigger] cc(t@.subrange(m as int, e)) by {
                    lemma_cs_hash(t@, m as int, b as int, e);
                }
                if let Some(f) = rx {
                    lemma_paren_past(t@, m as int, b as int, f as int);
                }
                lemma_alt_ends(cm, cc, t@, m as int, rx, None);
                lemma_alt_ends(ca, alt(cm, cc), t@, m as int, None, rx);
                lemma_alt_ends(ce, alt(ca, alt(cm, cc)), t@, m as int, None, rx);
            }
            return (rx, Ghost(c0 + c1 + 1));
        }
        let (rc, Ghost(c1)) = rec_children_close(t, m);
        proof {
            assert forall|e: int| m <= e <= t@.len() implies !#[trigger] cm(t@.subrange(m as int, e)) by {
                lemma_cs_hash(t@, m as int, b as int, e);
            }
            if let Some(f) = rc {
                lemma_paren_past(t@, m as int, b as int, f as int);
            }
            lemma_alt_ends(cm, cc, t@, m as int, None, rc);
            lemma_alt_ends(ca, alt(cm, cc), t@, m as int, None, rc);
            lemma_alt_ends(ce, alt(ca, alt(cm, cc)), t@, m as int, None, rc);
        }
        return (rc, Ghost(c0 + c1 + 1));
    }
    let empty: [u32; 5] = [0x45, 0x4D, 0x50, 0x54, 0x59];
    let any: [u32; 3] = [0x41, 0x4E, 0x59];
    proof {
        assert(empty@ =~= str("EMPTY"));
        assert(any@ =~= str("ANY"));
        lemma_alt_ends(cm, cc, t@, m as int, None, None);
    }
    let (he, Ghost(c0)) = has_at(t, m, empty.as_slice());
    if he {
        let (rf, Ghost(c1)) = rec_close_gt(t, m + 5);
        proof {
            lemma_one_end_from(ce, close_gt_l(), t@, m as int, m + 5, rf);
            assert forall|e: int| m <= e <= t@.len() implies !#[trigger] ca(t@.subrange(m as int, e)) by {
                assert(t@.subrange(m as int, m + 5)[0] == t@[m as int]);
                if m + 3 <= e {
                    assert(t@.subrange(m as int, m + 3)[0] == t@[m as int]);
                }
            }
            lemma_alt_ends(ca, alt(cm, cc), t@, m as int, None, None);
            lemma_alt_ends(ce, alt(ca, alt(cm, cc)), t@, m as int, rf, None);
        }
        return (rf, Ghost(c0 + c1 + 1));
    }
    let (ha, Ghost(c1)) = has_at(t, m, any.as_slice());
    let (rf, Ghost(c2)) = if ha {
        rec_close_gt(t, m + 3)
    } else {
        (None, Ghost(0nat))
    };
    proof {
        if ha {
            lemma_one_end_from(ca, close_gt_l(), t@, m as int, m + 3, rf);
        }
        lemma_alt_ends(ca, alt(cm, cc), t@, m as int, rf, None);
        lemma_alt_ends(ce, alt(ca, alt(cm, cc)), t@, m as int, None, rf);
    }
    (rf, Ghost(c0 + c1 + c2 + 1))
}

/// Production [45] `elementdecl` from `i`: `'<!ELEMENT' S Name S contentspec S? '>'`.
#[verifier::spinoff_prover]
pub fn rec_element_decl(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_element_decl(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 14, 50),
{
    let open: [u32; 9] = [0x3C, 0x21, 0x45, 0x4C, 0x45, 0x4D, 0x45, 0x4E, 0x54];
    let ghost rest = cat(p_s(), cs_close());
    let ghost named = cat(p_name_grammar(), rest);
    proof {
        lemma_decl_words();
        assert(open@ =~= str("<!ELEMENT"));
        assert(p_element_decl() == cat(lit(str("<!ELEMENT")), cat(p_s(), named)));
        lemma_name_starts();
        lemma_starts_not_name();
        lemma_starts_cat(p_s(), cs_close(), name_char());
        lemma_starts_cat(p_name_grammar(), rest, space());
        lemma_cs_starts();
    }
    let (h, Ghost(c0)) = has_at(t, i, open.as_slice());
    if !h {
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_element_decl()(t@.subrange(i as int, e)) by {
                lemma_cat_lit(str("<!ELEMENT"), cat(p_s(), named), t@, i as int, e);
            }
        }
        return (None, Ghost(c0));
    }
    let _n = t.len();
    proof {
        assert(i + 9 <= _n);
    }
    let k0 = i + 9;
    let (a, Ghost(c1)) = run_end(t, k0, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_element_decl()(t@.subrange(i as int, e)) == (a > k0
            && a <= e && named(t@.subrange(a as int, e))) by {
            lemma_cat_lit(str("<!ELEMENT"), cat(p_s(), named), t@, i as int, e);
            if k0 <= e {
                lemma_s_then(named, t@, k0 as int, a as int, e);
            }
        }
    }
    if a == k0 {
        return (None, Ghost(c0 + c1 + 1));
    }
    let (nm, Ghost(c2)) = rec_name(t, a);
    let n = match nm {
        Some(n) => n,
        None => {
            proof {
                assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_element_decl()(t@.subrange(i as int, e)) by {
                    if a <= e && named(t@.subrange(a as int, e)) {
                        let z = lemma_mid(p_name_grammar(), rest, t@, a as int, e);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + c2 + 1));
        },
    };
    let (m, Ghost(c3)) = run_end(t, n, &is_space, Ghost(space()));
    let (r, Ghost(c4)) = if m == n {
        (None, Ghost(0nat))
    } else {
        rec_cs_close(t, m)
    };
    proof {
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_element_decl()(t@.subrange(i as int, e)) == (match r {
            Some(f) => e == f,
            None => false,
        }) by {
            if a <= e {
                lemma_name_then(rest, t@, a as int, n as int, e);
                if n <= e {
                    lemma_s_then(cs_close(), t@, n as int, m as int, e);
                }
            }
        }
        if let Some(f) = r {
            assert(p_element_decl()(t@.subrange(i as int, f as int)));
        }
    }
    (r, Ghost(c0 + c1 + c2 + c3 + c4 + 1))
}

} // verus!
