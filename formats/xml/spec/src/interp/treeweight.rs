//! The weight of the raw tree (decision 0022, fact 3; the first half of T4c, decision 0017): a
//! document within budget has a tree whose events weigh at most a constant times its text and its
//! budget's size.
//!
//! This first part bounds normalized attribute values (§3.3.3): a value is at most its text plus
//! the size of its references' measures (`expansion::measure_at`), as an expansion is in T4a
//! (`interp::t4a::exp_bounded`). A reference reads at most its replacement text and what the
//! references in it read (`lemma_norm_bounded`), and normalizing for a declared type other than
//! `CDATA` only drops spaces (`lemma_collapse_len`).

#[cfg(verus_only)]
use crate::expansion::{
    att_text_char, att_text_t, att_value_t, char_of_ref, combine_measures, legal_char_ref,
    measure_at, measure_with, measures_of, name_leaf, nothing, ref_name, reference_t, rt_of,
    rt_refs,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::refscan::{RefT, lemma_refs_scan};
#[cfg(verus_only)]
use crate::interp::simtrace::{lemma_sim_alt, lemma_sim_lang, lemma_sim_star, sim};
#[cfg(verus_only)]
use crate::interp::t4a::{MFn, bound_rel, g_all, lemma_bound_rel_ok, lemma_ref_lens};
#[cfg(verus_only)]
use crate::normalize::{
    att_char, att_collapse, att_item, att_value_norm, collapse_from, norm_at, norm_leaf, norm_with,
};
#[cfg(verus_only)]
use crate::references::p_char_ref;
#[cfg(verus_only)]
use crate::references::p_entity_ref;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

// --- Measures at any fuel ---------------------------------------------------------------------------

/// A measure of the reference `(a, n)` over `x`, at some fuel.
pub open spec fn ma(x: Seq<u32>) -> MFn {
    |a: bool, n: Seq<u32>, m: (nat, nat, nat)| exists|f: nat| #[trigger] measure_at(x, f)(a, n, m)
}

/// Measures at some fuel each are measures at one fuel.
pub proof fn lemma_ma_lift(x: Seq<u32>, ns: Seq<(bool, Seq<u32>)>, ms: Seq<(nat, nat, nat)>) -> (g: nat)
    requires
        ms.len() == ns.len(),
        forall|k: int| 0 <= k < ns.len() ==> ma(x)(ns[k].0, ns[k].1, #[trigger] ms[k]),
    ensures
        forall|k: int| 0 <= k < ns.len() ==> measure_at(x, g)(ns[k].0, ns[k].1, #[trigger] ms[k]),
    decreases ns.len(),
{
    if ns.len() == 0 {
        0
    } else {
        let ns1 = ns.subrange(1, ns.len() as int);
        let ms1 = ms.subrange(1, ms.len() as int);
        assert forall|k: int| 0 <= k < ns1.len() implies ma(x)(ns1[k].0, ns1[k].1, #[trigger] ms1[k]) by {
            assert(ns1[k] == ns[k + 1] && ms1[k] == ms[k + 1]);
            assert(ma(x)(ns[k + 1].0, ns[k + 1].1, ms[k + 1]));
        }
        let g1 = lemma_ma_lift(x, ns1, ms1);
        assert(ma(x)(ns[0].0, ns[0].1, ms[0]));
        let f0 = choose|f: nat| #[trigger] measure_at(x, f)(ns[0].0, ns[0].1, ms[0]);
        let g = if f0 >= g1 {
            f0
        } else {
            g1
        };
        crate::interp::measure::lemma_measure_at_mono(x, f0, g);
        crate::interp::measure::lemma_measure_at_mono(x, g1, g);
        assert forall|k: int| 0 <= k < ns.len() implies measure_at(x, g)(ns[k].0, ns[k].1, #[trigger] ms[k]) by {
            if k == 0 {
                assert(measure_at(x, f0)(ns[0].0, ns[0].1, ms[0]));
            } else {
                assert(ns1[k - 1] == ns[k] && ms1[k - 1] == ms[k]);
                assert(measure_at(x, g1)(ns1[k - 1].0, ns1[k - 1].1, ms1[k - 1]));
            }
        }
        g
    }
}

// --- Normalized texts ---------------------------------------------------------------------------------

/// Every normalized text of a reference at fuel `f` has a measure at fuel `f`, and is at most the
/// reference plus that measure's size.
pub open spec fn norm_bounded(x: Seq<u32>, f: nat) -> bool {
    forall|n: Seq<u32>, t: Seq<u32>|
        #[trigger] norm_at(x, f)(n, t) ==> exists|m: (nat, nat, nat)| #[trigger] measure_at(x, f)(true, n, m) && t.len() <= n.len() + 2 + m.2
}

/// One item of attribute text, normalized, against its references.
proof fn lemma_norm_item(x: Seq<u32>, f: nat)
    requires
        norm_bounded(x, f),
    ensures
        sim(
            att_item(norm_at(x, f)),
            t_alt(t_lang(class(att_text_char()), nothing::<RefT>()), reference_t(nothing::<RefT>(), name_leaf(true))),
            bound_rel(measure_at(x, f)),
            g_all(),
        ),
{
    let mi = measure_at(x, f);
    let r = bound_rel(mi);
    let g = g_all::<u32>();
    let e = Seq::<(nat, nat, nat)>::empty();
    assert(combine_measures(e).2 == 0);
    assert forall|s: Seq<u32>| class(att_text_char())(s) implies #[trigger] r(s, att_char()(s), nothing::<RefT>()(s)) by {
        assert(combine_measures(e).2 == 0);
    }
    lemma_sim_lang(class(att_text_char()), att_char(), nothing::<RefT>(), r, g);
    let nl = norm_leaf(norm_at(x, f));
    assert(sim(nl, name_leaf(true), r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<u32>| #[trigger] nl(s, o) && g(o) implies exists|o2: Seq<RefT>|
            #[trigger] name_leaf(true)(s, o2) && r(s, o, o2) by {
            let n = ref_name(s);
            assert(norm_at(x, f)(n, o));
            let m = choose|m: (nat, nat, nat)| #[trigger] measure_at(x, f)(true, n, m) && o.len() <= n.len() + 2 + m.2;
            lemma_ref_lens(s);
            let o2 = seq![(true, n)];
            let ms = seq![m];
            assert(ms.subrange(1, 1) =~= Seq::<(nat, nat, nat)>::empty());
            assert(combine_measures(ms.subrange(1, 1)).2 == 0);
            assert(combine_measures(ms).2 == m.2);
            assert(name_leaf(true)(s, o2));
            assert(r(s, o, o2));
        }
    }
    let lc = t_lang(legal_char_ref(), char_of_ref());
    let pc = t_lang(p_char_ref(), nothing::<RefT>());
    assert(sim(lc, pc, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<u32>| #[trigger] lc(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] pc(s, o2) && r(s, o, o2) by {
            lemma_ref_lens(s);
            assert(pc(s, Seq::<RefT>::empty()));
            assert(r(s, o, Seq::<RefT>::empty()));
        }
    }
    lemma_sim_alt(nl, lc, name_leaf(true), pc, r, g);
    assert(reference_t(nothing::<RefT>(), name_leaf(true)) == t_alt(name_leaf(true), pc));
    lemma_sim_alt(
        t_lang(class(att_text_char()), att_char()),
        t_alt(nl, lc),
        t_lang(class(att_text_char()), nothing::<RefT>()),
        reference_t(nothing::<RefT>(), name_leaf(true)),
        r,
        g,
    );
}

/// Normalized attribute text, against its references.
pub proof fn lemma_norm_text(x: Seq<u32>, f: nat)
    requires
        norm_bounded(x, f),
    ensures
        sim(
            t_star(att_item(norm_at(x, f))),
            att_text_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)),
            bound_rel(measure_at(x, f)),
            g_all(),
        ),
{
    lemma_bound_rel_ok(measure_at(x, f));
    lemma_norm_item(x, f);
    lemma_sim_star(
        att_item(norm_at(x, f)),
        t_alt(t_lang(class(att_text_char()), nothing::<RefT>()), reference_t(nothing::<RefT>(), name_leaf(true))),
        bound_rel(measure_at(x, f)),
        g_all(),
    );
}

/// One step of `lemma_norm_bounded`.
proof fn lemma_norm_step(x: Seq<u32>, fm: nat, n: Seq<u32>, t: Seq<u32>)
    requires
        norm_bounded(x, fm),
        norm_with(x, norm_at(x, fm))(n, t),
    ensures
        exists|m: (nat, nat, nat)| #[trigger] measure_with(x, measure_at(x, fm))(true, n, m) && t.len() <= n.len() + 2 + m.2,
{
    hide(rt_of);
    hide(p_entity_ref);
    hide(p_char_ref);
    let mi = measure_at(x, fm);
    let r = bound_rel(mi);
    if exists|rr: Seq<u32>| rt_of(x, n, rr) {
        let rr = choose|rr: Seq<u32>| rt_of(x, n, rr) && t_star(att_item(norm_at(x, fm)))(rr, t);
        lemma_norm_text(x, fm);
        assert(t_star(att_item(norm_at(x, fm)))(rr, t) && g_all::<u32>()(t));
        let ns = choose|ns: Seq<RefT>| #[trigger] att_text_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(rr, ns) && r(rr, t, ns);
        assert(rt_refs(true, rr, ns));
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ns.len() && (forall|k: int| 0 <= k < ns.len() ==> mi(ns[k].0, ns[k].1, #[trigger] ms[k])) && t.len()
                <= rr.len() + combine_measures(ms).2;
        let mm = combine_measures(ms);
        assert(measures_of(mi, ns, mm));
        let m = (mm.0 + 1, mm.1 + 1, mm.2 + rr.len());
        assert(rt_of(x, n, rr) && rt_refs(true, rr, ns) && measures_of(mi, ns, mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + rr.len()));
        assert(measure_with(x, mi)(true, n, m));
    } else {
        let m = (0nat, 0nat, 0nat);
        assert(measure_with(x, mi)(true, n, m));
    }
}

/// **Every normalized text of a reference is bounded by a measure** at the same fuel.
pub proof fn lemma_norm_bounded(x: Seq<u32>, f: nat)
    ensures
        norm_bounded(x, f),
    decreases f,
{
    if f > 0 {
        let fm = (f - 1) as nat;
        lemma_norm_bounded(x, fm);
        assert(norm_at(x, f) == norm_with(x, norm_at(x, fm)));
        assert(measure_at(x, f) == measure_with(x, measure_at(x, fm)));
        assert forall|n: Seq<u32>, t: Seq<u32>| #[trigger] norm_at(x, f)(n, t) implies exists|m: (nat, nat, nat)|
            #[trigger] measure_at(x, f)(true, n, m) && t.len() <= n.len() + 2 + m.2 by {
            lemma_norm_step(x, fm, n, t);
        }
    }
}

/// **A normalized attribute value is at most its text plus its references' size**: for the
/// [10] `AttValue` `v` with references `ns`, at one fuel.
pub proof fn lemma_value_bound(x: Seq<u32>, v: Seq<u32>, u: Seq<u32>, ns: Seq<RefT>) -> (r: (nat, Seq<(nat, nat, nat)>))
    requires
        att_value_norm(x, v, u),
        att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, ns),
    ensures
        r.1.len() == ns.len(),
        forall|k: int| 0 <= k < ns.len() ==> measure_at(x, r.0)(ns[k].0, ns[k].1, #[trigger] r.1[k]),
        v.len() >= 2,
        u.len() + 2 <= v.len() + combine_measures(r.1).2,
{
    crate::interp::normexists::lemma_value_inside(nothing::<RefT>(), name_leaf(true), v, ns);
    let inner = v.subrange(1, v.len() - 1);
    let f = choose|f: nat| #![trigger norm_at(x, f)] t_star(att_item(norm_at(x, f)))(inner, u);
    lemma_norm_bounded(x, f);
    lemma_norm_text(x, f);
    let mi = measure_at(x, f);
    assert(t_star(att_item(norm_at(x, f)))(inner, u) && g_all::<u32>()(u));
    let ns2 = choose|ns2: Seq<RefT>| #[trigger] att_text_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(inner, ns2) && bound_rel(mi)(inner, u, ns2);
    assert(rt_refs(true, inner, ns2));
    assert(rt_refs(true, inner, ns));
    lemma_refs_scan();
    assert(ns2 == ns);
    let ms = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == ns.len() && (forall|k: int| 0 <= k < ns.len() ==> mi(ns[k].0, ns[k].1, #[trigger] ms[k])) && u.len()
            <= inner.len() + combine_measures(ms).2;
    (f, ms)
}

/// Collapsing spaces never lengthens a text, but for the space it may owe.
pub proof fn lemma_collapse_from_len(o: Seq<u32>, started: bool, gap: bool)
    ensures
        collapse_from(o, started, gap).len() <= o.len() + if gap {
            1nat
        } else {
            0nat
        },
    decreases o.len(),
{
    if o.len() > 0 {
        let rest = o.subrange(1, o.len() as int);
        if o[0] == 0x20 {
            lemma_collapse_from_len(rest, started, started);
        } else {
            lemma_collapse_from_len(rest, true, false);
        }
    }
}

/// Normalizing for a declared type other than `CDATA` never lengthens a value.
pub proof fn lemma_collapse_len(o: Seq<u32>)
    ensures
        att_collapse(o).len() <= o.len(),
{
    lemma_collapse_from_len(o, false, false);
}

} // verus!
