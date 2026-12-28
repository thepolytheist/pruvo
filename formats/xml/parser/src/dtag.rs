//! The defaults one start tag receives, measured (decision 0018, step 7: the budget over the tree,
//! `defaults::tag_default_measure`), from the table of the DTD's defaults (`dvtab::dflt_table`).
//!
//! A tag receives the defaults of its element type's group that it does not specify. Measures
//! combine by the greatest depth and the sums of counts and sizes (`expansion::combine_measures`),
//! and only whether the depth passes the budget's matters, so depths are read as a flag: whether
//! they reach the cap (`thm`, `tp`). Then all three parts of the summary of the defaults a tag
//! receives are sums over its group, less those over the attributes it specifies: the group's
//! totals are computed once, and each tag costs only a lookup of each name it specifies.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::att_name;
#[cfg(verus_only)]
use crate::firstdef::strict;
use crate::oosbtag::find_att;
#[cfg(verus_only)]
use crate::oosbtag::{ded_ok, gnames, lemma_tb_cost, tb_cost, tnames};
#[cfg(verus_only)]
use crate::sortnames::{clog, lemma_clog_mono, lex_le, spans_ok};
#[cfg(verus_only)]
use crate::treesum::MRel;
use pruvo_xml_spec::interp::measure::Sx;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{cl, comb, combine2, comp, cv, le_c, summ_ok};
use vstd::prelude::*;

verus! {

/// A measure with its depth read as whether it reaches `c0`.
pub open spec fn thm(m: (nat, nat, nat), c0: nat) -> (nat, nat, nat) {
    (if m.0 >= c0 { 1nat } else { 0nat }, m.1, m.2)
}

/// The measures of `p`, their depths read as whether they reach `c0`.
pub open spec fn tp(p: MRel, c0: nat) -> MRel {
    |m: (nat, nat, nat)| exists|m0: (nat, nat, nat)| #[trigger] p(m0) && m == thm(m0, c0)
}

/// The caps of the measures so read.
pub open spec fn tcap(c: (u128, u128, u128)) -> (nat, nat, nat) {
    (1nat, c.1 as nat, c.2 as nat)
}

/// A summary with its depth so read.
pub open spec fn tsum(o: Option<(nat, nat, nat)>, c0: nat) -> Option<(nat, nat, nat)> {
    match o {
        None => None,
        Some(x) => Some(thm(x, c0)),
    }
}

/// **A summary of `p` gives one of `tp(p)`.**
pub proof fn lemma_tp_summ(p: MRel, o: Option<(nat, nat, nat)>, c: (u128, u128, u128))
    requires
        summ_ok(p, o, cv(c)),
        le_c(o, cv(c)),
        c.0 >= 1,
    ensures
        summ_ok(tp(p, c.0 as nat), tsum(o, c.0 as nat), tcap(c)),
        le_c(tsum(o, c.0 as nat), tcap(c)),
{
    let c0 = c.0 as nat;
    let q = tp(p, c0);
    let cc = tcap(c);
    match o {
        None => {
            assert forall|m: (nat, nat, nat)| !#[trigger] q(m) by {
                if q(m) {
                    let m0 = choose|m0: (nat, nat, nat)| #[trigger] p(m0) && m == thm(m0, c0);
                }
            }
        },
        Some(x) => {
            let y = thm(x, c0);
            let m00 = choose|m: (nat, nat, nat)| #[trigger] p(m);
            assert(q(thm(m00, c0)));
            assert forall|k: int| 0 <= k < 3 implies {
                &&& forall|m: (nat, nat, nat)| #[trigger] q(m) ==> cl(comp(m, k), comp(cc, k)) <= comp(y, k)
                &&& exists|m: (nat, nat, nat)| #[trigger] q(m) && cl(comp(m, k), comp(cc, k)) == #[trigger] comp(y, k)
            } by {
                let ma = choose|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(cv(c), k)) == #[trigger] comp(x, k);
                assert(q(thm(ma, c0)));
                assert forall|m: (nat, nat, nat)| #[trigger] q(m) implies cl(comp(m, k), comp(cc, k)) <= comp(y, k) by {
                    let m0 = choose|m0: (nat, nat, nat)| #[trigger] p(m0) && m == thm(m0, c0);
                    assert(cl(comp(m0, k), comp(cv(c), k)) <= comp(x, k));
                }
                assert(cl(comp(thm(ma, c0), k), comp(cc, k)) == comp(y, k));
            }
        },
    }
}

/// Reading depths so commutes with combining.
pub proof fn lemma_thm_combine(a: (nat, nat, nat), b: (nat, nat, nat), c0: nat)
    ensures
        thm(combine2(a, b), c0) == combine2(thm(a, c0), thm(b, c0)),
{
}

/// Reading depths so commutes with combining sets of measures.
pub proof fn lemma_tp_comb(p: MRel, q: MRel, c0: nat, m: (nat, nat, nat))
    ensures
        tp(comb(p, q), c0)(m) == comb(tp(p, c0), tp(q, c0))(m),
{
    if tp(comb(p, q), c0)(m) {
        let m0 = choose|m0: (nat, nat, nat)| #[trigger] comb(p, q)(m0) && m == thm(m0, c0);
        let (a, b) = choose|a: (nat, nat, nat), b: (nat, nat, nat)| #[trigger] p(a) && #[trigger] q(b) && m0 == combine2(a, b);
        lemma_thm_combine(a, b, c0);
        assert(tp(p, c0)(thm(a, c0)) && tp(q, c0)(thm(b, c0)));
    }
    if comb(tp(p, c0), tp(q, c0))(m) {
        let (a, b) = choose|a: (nat, nat, nat), b: (nat, nat, nat)| #[trigger] tp(p, c0)(a) && #[trigger] tp(q, c0)(b) && m == combine2(a, b);
        let a0 = choose|m0: (nat, nat, nat)| #[trigger] p(m0) && a == thm(m0, c0);
        let b0 = choose|m0: (nat, nat, nat)| #[trigger] q(m0) && b == thm(m0, c0);
        lemma_thm_combine(a0, b0, c0);
        assert(comb(p, q)(combine2(a0, b0)));
    }
}

// --- Sums over a group ---------------------------------------------------------------------------------

/// Of the first `k` summaries `es` that `keep` keeps: how many reach the depth cap, how many have no
/// measure, and the sums of their counts and of their sizes.
pub open spec fn gt(es: Seq<Option<(nat, nat, nat)>>, keep: Seq<bool>, k: int) -> (nat, nat, nat, nat)
    decreases k,
{
    if k <= 0 {
        (0nat, 0nat, 0nat, 0nat)
    } else {
        let t = gt(es, keep, k - 1);
        if !keep[k - 1] {
            t
        } else {
            match es[k - 1] {
                None => (t.0, t.1 + 1, t.2, t.3),
                Some(x) => (t.0 + x.0, t.1, t.2 + x.1, t.3 + x.2),
            }
        }
    }
}

/// The summary those sums give.
pub open spec fn res_of(t: (nat, nat, nat, nat), cc: (nat, nat, nat)) -> Option<(nat, nat, nat)> {
    if t.1 > 0 {
        None
    } else {
        Some((if t.0 > 0 { 1nat } else { 0nat }, cl(t.2, cc.1), cl(t.3, cc.2)))
    }
}

/// The names of the first `k` of `nm` that `keep` keeps, in order.
pub open spec fn kept(nm: Seq<Seq<u32>>, keep: Seq<bool>, k: int) -> Seq<Seq<u32>>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else if keep[k - 1] {
        kept(nm, keep, k - 1).push(nm[k - 1])
    } else {
        kept(nm, keep, k - 1)
    }
}

/// Capping a sum once is capping it at the end.
proof fn lemma_cl_absorb(a: nat, b: nat, c: nat)
    ensures
        cl(cl(a, c) + b, c) == cl(a + b, c),
{
}

/// **The summary of the measures of the kept entries, combined, is the one their sums give**, when
/// each entry's summary is that of its measures and its depth is a flag.
pub proof fn lemma_kept_summ(
    p: crate::treesum::PItem,
    nm: Seq<Seq<u32>>,
    es: Seq<Option<(nat, nat, nat)>>,
    keep: Seq<bool>,
    cc: (nat, nat, nat),
    k: int,
)
    requires
        0 <= k <= nm.len(),
        nm.len() == es.len() == keep.len(),
        cc.0 == 1,
        forall|i: int| 0 <= i < nm.len() ==> summ_ok(p(nm[i]), #[trigger] es[i], cc) && le_c(es[i], cc),
    ensures
        summ_ok(crate::treesum::fold_ms(p, kept(nm, keep, k)), res_of(gt(es, keep, k), cc), cc),
        gt(es, keep, k).0 <= k,
    decreases k,
{
    if k == 0 {
        let z = (0nat, 0nat, 0nat);
        assert(res_of(gt(es, keep, 0), cc) == Some(z));
        assert forall|m: (nat, nat, nat)| #[trigger] crate::treesum::fold_ms(p, kept(nm, keep, 0))(m) <==> m == z by {
            crate::treesum::lemma_fold_empty(p, m);
        }
        assert(crate::treesum::fold_ms(p, kept(nm, keep, 0))(z));
        pruvo_xml_spec::interp::entities::lemma_point_summ(z, cc);
        pruvo_xml_spec::interp::entities::lemma_summ_same(pruvo_xml_spec::interp::entities::point_m(z), crate::treesum::fold_ms(p, kept(nm, keep, 0)), Some(z), cc);
    } else {
        lemma_kept_summ(p, nm, es, keep, cc, k - 1);
        let a = kept(nm, keep, k - 1);
        let t = gt(es, keep, k - 1);
        if keep[k - 1] {
            let x = nm[k - 1];
            assert(kept(nm, keep, k) == a.push(x));
            assert(a.push(x) == a + seq![x]);
            assert forall|m: (nat, nat, nat)| #[trigger] crate::treesum::fold_ms(p, kept(nm, keep, k))(m) == comb(crate::treesum::fold_ms(p, a), p(x))(m) by {
                crate::treesum::lemma_fold_cat(p, a, seq![x], m);
                assert forall|y: (nat, nat, nat)| #[trigger] crate::treesum::fold_ms(p, seq![x])(y) == p(x)(y) by {
                    crate::treesum::lemma_fold_one(p, x, y);
                }
                crate::treesum::lemma_comb_ext(crate::treesum::fold_ms(p, a), crate::treesum::fold_ms(p, seq![x]), crate::treesum::fold_ms(p, a), p(x), m);
            }
            pruvo_xml_spec::interp::measure::lemma_comb_summ(crate::treesum::fold_ms(p, a), p(x), res_of(t, cc), es[k - 1], cc);
            let j = pruvo_xml_spec::interp::measure::join_o(res_of(t, cc), es[k - 1], cc);
            match es[k - 1] {
                None => {},
                Some(e) => {
                    if t.1 == 0 {
                        lemma_cl_absorb(t.2, e.1, cc.1);
                        lemma_cl_absorb(t.3, e.2, cc.2);
                        assert(j == res_of(gt(es, keep, k), cc));
                    }
                },
            }
            pruvo_xml_spec::interp::entities::lemma_summ_same(
                comb(crate::treesum::fold_ms(p, a), p(x)),
                crate::treesum::fold_ms(p, kept(nm, keep, k)),
                j,
                cc,
            );
        } else {
            assert(kept(nm, keep, k) == a);
        }
    }
}

// --- One tag's defaults --------------------------------------------------------------------------------

/// The measures of the default of each attribute of the element type `n`.
pub open spec fn pa_n(sa: bool, x0: Seq<u32>, n: Seq<u32>) -> crate::treesum::PItem {
    |a: Seq<u32>| |m: (nat, nat, nat)| pruvo_xml_spec::defaults::att_default_measure(sa, x0, n, a, m)
}

/// **The defaults a tag with the names `ns` receives, measured (`treetags::names_dm`), are those of
/// any list `l` of them, once each, combined in its order.**
pub proof fn lemma_ndm_list(sa: bool, x0: Seq<u32>, ns: Seq<Seq<u32>>, l: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        ns.len() >= 1,
        l.no_duplicates(),
        forall|a: Seq<u32>|
            #[trigger] l.contains(a) <==> (pruvo_xml_spec::defaults::has_default(sa, x0, ns[0], a) && !ns.subrange(1, ns.len() as int).contains(a)),
    ensures
        pruvo_xml_spec::interp::treetags::names_dm(sa, x0, ns, m) == crate::treesum::fold_ms(pa_n(sa, x0, ns[0]), l)(m),
{
    hide(pruvo_xml_spec::defaults::att_default_measure);
    hide(pruvo_xml_spec::defaults::has_default);
    let p = pa_n(sa, x0, ns[0]);
    if pruvo_xml_spec::interp::treetags::names_dm(sa, x0, ns, m) {
        let (as_, ms) = choose|as_: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>|
            #![trigger pruvo_xml_spec::expansion::combine_measures(ms), as_.len()]
            pruvo_xml_spec::interp::treetags::ndm_body(sa, x0, ns, m, as_, ms);
        assert forall|i: int| 0 <= i < as_.len() implies p(as_[i])(#[trigger] ms[i]) by {
            assert(pruvo_xml_spec::defaults::att_default_measure(sa, x0, ns[0], as_[i], ms[i]));
        }
        assert forall|a: Seq<u32>| #[trigger] as_.contains(a) <==> l.contains(a) by {}
        let ml = pruvo_xml_spec::interp::treemeasure::lemma_reorder(p, as_, ms, l);
        assert(crate::treesum::fold_ms(p, l)(pruvo_xml_spec::expansion::combine_measures(ml)));
    }
    if crate::treesum::fold_ms(p, l)(m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger pruvo_xml_spec::expansion::combine_measures(ms)]
            pruvo_xml_spec::interp::treemeasure::ms_for(p, l, ms) && m == pruvo_xml_spec::expansion::combine_measures(ms);
        assert forall|i: int| 0 <= i < l.len() implies #[trigger] pruvo_xml_spec::defaults::att_default_measure(sa, x0, ns[0], l[i], ms[i]) by {
            assert(p(l[i])(ms[i]));
        }
        assert(pruvo_xml_spec::interp::treetags::ndm_body(sa, x0, ns, m, l, ms));
    }
}

/// What one summary adds to the sums.
pub open spec fn contrib(e: Option<(nat, nat, nat)>) -> (nat, nat, nat, nat) {
    match e {
        None => (0nat, 1nat, 0nat, 0nat),
        Some(x) => (x.0, 0nat, x.1, x.2),
    }
}

/// Sums, part by part.
pub open spec fn add4(a: (nat, nat, nat, nat), b: (nat, nat, nat, nat)) -> (nat, nat, nat, nat) {
    (a.0 + b.0, a.1 + b.1, a.2 + b.2, a.3 + b.3)
}

/// Keeping what `f` does not.
pub open spec fn neg(f: Seq<bool>) -> Seq<bool> {
    Seq::new(f.len(), |i: int| !f[i])
}

/// Keeping all `n`.
pub open spec fn all_t(n: nat) -> Seq<bool> {
    Seq::new(n, |i: int| true)
}

/// **All the sums are those of what is kept and of what is not.**
pub proof fn lemma_gt_split(es: Seq<Option<(nat, nat, nat)>>, f: Seq<bool>, k: int)
    requires
        0 <= k <= f.len(),
    ensures
        gt(es, all_t(f.len()), k) == add4(gt(es, neg(f), k), gt(es, f, k)),
    decreases k,
{
    if k > 0 {
        lemma_gt_split(es, f, k - 1);
    }
}

/// Marking one more summary adds it to the sums.
pub proof fn lemma_gt_mark(es: Seq<Option<(nat, nat, nat)>>, f: Seq<bool>, z: int, k: int)
    requires
        0 <= z < f.len(),
        !f[z],
        0 <= k <= f.len(),
    ensures
        gt(es, f.update(z, true), k) == if z < k { add4(gt(es, f, k), contrib(es[z])) } else { gt(es, f, k) },
    decreases k,
{
    if k > 0 {
        lemma_gt_mark(es, f, z, k - 1);
    }
}

/// The kept names are among the names, once each, and every kept name is there.
pub proof fn lemma_kept(nm: Seq<Seq<u32>>, keep: Seq<bool>, k: int)
    requires
        0 <= k <= nm.len(),
        k <= keep.len(),
        nm.no_duplicates(),
    ensures
        kept(nm, keep, k).no_duplicates(),
        forall|a: Seq<u32>| #[trigger] kept(nm, keep, k).contains(a) <==> exists|i: int| 0 <= i < k && keep[i] && nm[i] == a,
    decreases k,
{
    if k > 0 {
        lemma_kept(nm, keep, k - 1);
        let a0 = kept(nm, keep, k - 1);
        if keep[k - 1] {
            let x = nm[k - 1];
            assert(!a0.contains(x)) by {
                if a0.contains(x) {
                    let i = choose|i: int| 0 <= i < k - 1 && keep[i] && nm[i] == x;
                }
            }
            assert(a0.push(x).no_duplicates()) by {
                assert forall|i: int, j: int| 0 <= i < a0.push(x).len() && 0 <= j < a0.push(x).len() && i != j implies a0.push(x)[i] != a0.push(x)[j] by {
                    if i < a0.len() && j < a0.len() {
                    } else if i < a0.len() {
                        assert(a0.contains(a0[i]));
                    } else {
                        assert(a0.contains(a0[j]));
                    }
                }
            }
            assert forall|a: Seq<u32>| #[trigger] a0.push(x).contains(a) <==> exists|i: int| 0 <= i < k && keep[i] && nm[i] == a by {
                if a0.push(x).contains(a) {
                    let j = choose|j: int| 0 <= j < a0.push(x).len() && a0.push(x)[j] == a;
                    if j < a0.len() {
                        assert(a0.contains(a));
                    }
                }
                if exists|i: int| 0 <= i < k && keep[i] && nm[i] == a {
                    let i = choose|i: int| 0 <= i < k && keep[i] && nm[i] == a;
                    if i < k - 1 {
                        assert(a0.contains(a));
                        let j = choose|j: int| 0 <= j < a0.len() && a0[j] == a;
                        assert(a0.push(x)[j] == a);
                    } else {
                        assert(a0.push(x)[a0.len() as int] == a);
                    }
                }
            }
        }
    }
}

// --- The groups' sums -----------------------------------------------------------------------------------

/// The summaries of the entries of `g`, their depths read as flags.
pub open spec fn es_of(sums: Seq<pruvo_xml_spec::interp::measure::Sx>, g: crate::firstdef::BGroup, c: (u128, u128, u128)) -> Seq<Option<(nat, nat, nat)>> {
    Seq::new(g.atts@.len(), |x: int| tsum(pruvo_xml_spec::interp::measure::sv(sums[g.atts@[x].end as int]), c.0 as nat))
}

/// The sums of a group, as numbers.
pub open spec fn t4(t: (u128, u128, u128, u128)) -> (nat, nat, nat, nat) {
    (t.0 as nat, t.1 as nat, t.2 as nat, t.3 as nat)
}

/// How many entries the first `k` groups hold.
pub open spec fn gsize(gs: Seq<crate::firstdef::BGroup>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        gsize(gs, k - 1) + gs[k - 1].atts@.len()
    }
}

/// A summary's contribution, as numbers.
fn contrib_x(e: pruvo_xml_spec::interp::measure::Sx, c0: u128) -> (r: (u128, u128, u128, u128))
    requires
        e matches Some(x) ==> x.0 <= c0,
    ensures
        t4(r) == contrib(tsum(pruvo_xml_spec::interp::measure::sv(e), c0 as nat)),
{
    match e {
        None => (0, 1, 0, 0),
        Some(x) => (if x.0 >= c0 { 1 } else { 0 }, 0, x.1, x.2),
    }
}

/// **The sums of every group** (`gt` over all its entries). Two steps per entry (the iteration and
/// `contrib_x`), and two per group.
#[allow(clippy::type_complexity)]
pub fn group_totals(gs: &[crate::firstdef::BGroup], sums: &[pruvo_xml_spec::interp::measure::Sx], c: (u128, u128, u128)) -> (r: (
    Vec<(u128, u128, u128, u128)>,
    Ghost<nat>,
))
    requires
        pruvo_xml_spec::interp::measure::caps_ok(c),
        forall|i: int, x: int| 0 <= i < gs@.len() && 0 <= x < gs@[i].atts@.len() ==> (#[trigger] gs@[i].atts@[x]).end < sums@.len(),
        forall|i: int, x: int|
            0 <= i < gs@.len() && 0 <= x < gs@[i].atts@.len() ==> le_c(pruvo_xml_spec::interp::measure::sv(sums@[(#[trigger] gs@[i].atts@[x]).end as int]), cv(c)),
    ensures
        r.0@.len() == gs@.len(),
        forall|i: int|
            0 <= i < gs@.len() ==> t4(#[trigger] r.0@[i]) == gt(es_of(sums@, gs@[i], c), all_t(gs@[i].atts@.len()), gs@[i].atts@.len() as int),
        r.1@ <= 2 * gsize(gs@, gs@.len() as int) + 2 * gs@.len() + 1,
{
    let mut out: Vec<(u128, u128, u128, u128)> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    while i < gs.len()
        invariant
            pruvo_xml_spec::interp::measure::caps_ok(c),
            forall|i2: int, x: int| 0 <= i2 < gs@.len() && 0 <= x < gs@[i2].atts@.len() ==> (#[trigger] gs@[i2].atts@[x]).end < sums@.len(),
            forall|i2: int, x: int|
                0 <= i2 < gs@.len() && 0 <= x < gs@[i2].atts@.len() ==> le_c(pruvo_xml_spec::interp::measure::sv(sums@[(#[trigger] gs@[i2].atts@[x]).end as int]), cv(c)),
            i <= gs@.len(),
            out@.len() == i,
            forall|i2: int|
                0 <= i2 < i ==> t4(#[trigger] out@[i2]) == gt(es_of(sums@, gs@[i2], c), all_t(gs@[i2].atts@.len()), gs@[i2].atts@.len() as int),
            cost <= 2 * gsize(gs@, i as int) + 2 * i,
        decreases gs@.len() - i,
    {
        let g = &gs[i];
        let ghost es = es_of(sums@, *g, c);
        let ghost al = all_t(g.atts@.len());
        let mut t: (u128, u128, u128, u128) = (0, 0, 0, 0);
        let mut x: usize = 0;
        while x < g.atts.len()
            invariant
                pruvo_xml_spec::interp::measure::caps_ok(c),
                forall|x2: int| 0 <= x2 < g.atts@.len() ==> (#[trigger] g.atts@[x2]).end < sums@.len(),
                forall|x2: int| 0 <= x2 < g.atts@.len() ==> le_c(pruvo_xml_spec::interp::measure::sv(sums@[(#[trigger] g.atts@[x2]).end as int]), cv(c)),
                es == es_of(sums@, *g, c),
                al == all_t(g.atts@.len()),
                x <= g.atts@.len(),
                t4(t) == gt(es, al, x as int),
                t.0 <= x && t.1 <= x,
                t.2 <= x * 0x1_0000_0000_0000_0000 && t.3 <= x * 0x1_0000_0000_0000_0000,
                cost <= 2 * gsize(gs@, i as int) + 2 * i + 2 * x,
            decreases g.atts@.len() - x,
        {
            let y = g.atts[x].end;
            let e = sums[y];
            proof {
                assert(g.atts@[x as int].end < sums@.len());
                assert(le_c(pruvo_xml_spec::interp::measure::sv(sums@[g.atts@[x as int].end as int]), cv(c)));
            }
            let d = contrib_x(e, c.0);
            proof {
                assert(es[x as int] == tsum(pruvo_xml_spec::interp::measure::sv(e), c.0 as nat));
                assert(al[x as int]);
                assert((x + 1) * 0x1_0000_0000_0000_0000 == x * 0x1_0000_0000_0000_0000 + 0x1_0000_0000_0000_0000) by (nonlinear_arith);
                assert(x * 0x1_0000_0000_0000_0000 <= 0xFFFF_FFFF_FFFF_FFFF * 0x1_0000_0000_0000_0000) by (nonlinear_arith)
                    requires
                        x <= 0xFFFF_FFFF_FFFF_FFFF,
                ;
            }
            t = (t.0 + d.0, t.1 + d.1, t.2 + d.2, t.3 + d.3);
            // The iteration and the call to `contrib_x`.
            proof {
                cost = cost + 2;
            }
            x += 1;
        }
        out.push(t);
        proof {
            assert(gsize(gs@, i + 1) == gsize(gs@, i as int) + g.atts@.len());
            cost = cost + 2;
            assert forall|i2: int| 0 <= i2 < i + 1 implies t4(#[trigger] out@[i2]) == gt(
                es_of(sums@, gs@[i2], c),
                all_t(gs@[i2].atts@.len()),
                gs@[i2].atts@.len() as int,
            ) by {
                if i2 == i {
                    assert(gs@[i2] == *g);
                }
            }
        }
        i += 1;
    }
    (out, Ghost(cost + 1))
}

/// The measures of each item, their depths read as flags.
pub open spec fn tpi(p: crate::treesum::PItem, c0: nat) -> crate::treesum::PItem {
    |a: Seq<u32>| tp(p(a), c0)
}

/// **Reading depths as flags commutes with folding.**
pub proof fn lemma_tp_fold(p: crate::treesum::PItem, l: Seq<Seq<u32>>, c0: nat, m: (nat, nat, nat))
    requires
        c0 >= 1,
    ensures
        tp(crate::treesum::fold_ms(p, l), c0)(m) == crate::treesum::fold_ms(tpi(p, c0), l)(m),
    decreases l.len(),
{
    let q = tpi(p, c0);
    if l.len() == 0 {
        assert(l =~= Seq::<Seq<u32>>::empty());
        crate::treesum::lemma_fold_empty(q, m);
        if tp(crate::treesum::fold_ms(p, l), c0)(m) {
            let m0 = choose|m0: (nat, nat, nat)| #[trigger] crate::treesum::fold_ms(p, l)(m0) && m == thm(m0, c0);
            crate::treesum::lemma_fold_empty(p, m0);
        }
        if m == (0nat, 0nat, 0nat) {
            crate::treesum::lemma_fold_empty(p, (0nat, 0nat, 0nat));
            assert(thm((0nat, 0nat, 0nat), c0) == (0nat, 0nat, 0nat));
            assert(crate::treesum::fold_ms(p, l)((0nat, 0nat, 0nat)));
            assert(tp(crate::treesum::fold_ms(p, l), c0)(m));
        }
    } else {
        let a = l.drop_last();
        let x = l.last();
        assert(l == a + seq![x]);
        assert forall|y: (nat, nat, nat)| #[trigger] tp(crate::treesum::fold_ms(p, a), c0)(y) == crate::treesum::fold_ms(q, a)(y) by {
            lemma_tp_fold(p, a, c0, y);
        }
        assert forall|y: (nat, nat, nat)| #[trigger] crate::treesum::fold_ms(p, seq![x])(y) == p(x)(y) by {
            crate::treesum::lemma_fold_one(p, x, y);
        }
        assert forall|y: (nat, nat, nat)| #[trigger] crate::treesum::fold_ms(q, seq![x])(y) == q(x)(y) by {
            crate::treesum::lemma_fold_one(q, x, y);
        }
        assert forall|y: (nat, nat, nat)| #[trigger] crate::treesum::fold_ms(p, l)(y) == comb(crate::treesum::fold_ms(p, a), p(x))(y) by {
            crate::treesum::lemma_fold_cat(p, a, seq![x], y);
            crate::treesum::lemma_comb_ext(crate::treesum::fold_ms(p, a), crate::treesum::fold_ms(p, seq![x]), crate::treesum::fold_ms(p, a), p(x), y);
        }
        crate::treesum::lemma_fold_cat(q, a, seq![x], m);
        crate::treesum::lemma_comb_ext(crate::treesum::fold_ms(q, a), crate::treesum::fold_ms(q, seq![x]), tp(crate::treesum::fold_ms(p, a), c0), tp(p(x), c0), m);
        lemma_tp_comb(crate::treesum::fold_ms(p, a), p(x), c0, m);
        // `tp` of two sets with the same measures has the same measures.
        if tp(crate::treesum::fold_ms(p, l), c0)(m) {
            let m0 = choose|m0: (nat, nat, nat)| #[trigger] crate::treesum::fold_ms(p, l)(m0) && m == thm(m0, c0);
            assert(comb(crate::treesum::fold_ms(p, a), p(x))(m0));
            assert(tp(comb(crate::treesum::fold_ms(p, a), p(x)), c0)(m));
        }
        if tp(comb(crate::treesum::fold_ms(p, a), p(x)), c0)(m) {
            let m0 = choose|m0: (nat, nat, nat)| #[trigger] comb(crate::treesum::fold_ms(p, a), p(x))(m0) && m == thm(m0, c0);
            assert(crate::treesum::fold_ms(p, l)(m0));
        }
    }
}

// --- One tag ---------------------------------------------------------------------------------------------

/// What a tag's lookup needs: the groups' sums, that the groups hold the attributes with defaults,
/// and that each entry finds its default value's summary.
pub open spec fn tag_ctx(
    o: Seq<u32>,
    gs: Seq<crate::firstdef::BGroup>,
    tots: Seq<(u128, u128, u128, u128)>,
    sums: Seq<pruvo_xml_spec::interp::measure::Sx>,
    c: (u128, u128, u128),
    sa: bool,
    x0: Seq<u32>,
) -> bool {
    &&& tots.len() == gs.len()
    &&& forall|i: int| 0 <= i < gs.len() ==> t4(#[trigger] tots[i]) == gt(es_of(sums, gs[i], c), all_t(gs[i].atts@.len()), gs[i].atts@.len() as int)
    &&& forall|n: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o, gs, n, a) == pruvo_xml_spec::defaults::has_default(sa, x0, n, a)
    &&& forall|i: int, x: int|
        0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() ==> crate::dvtab::entry_ok(o, sa, x0, sums, c, crate::firstdef::gname(o, gs[i]), #[trigger] gs[i].atts@[x])
    &&& pruvo_xml_spec::interp::measure::caps_ok(c)
    &&& c.0 >= 1
}

/// The measures of the defaults a tag with the element type `e` and the specified names `tn`
/// receives, their depths read as flags.
pub open spec fn tag_tp(sa: bool, x0: Seq<u32>, e: Seq<u32>, tn: Seq<Seq<u32>>, c0: nat) -> MRel {
    tp(|m: (nat, nat, nat)| pruvo_xml_spec::interp::treetags::names_dm(sa, x0, seq![e] + tn, m), c0)
}

/// Two sets with the same measures read the same with depths as flags.
pub proof fn lemma_tp_same_pub(p: MRel, q: MRel, c0: nat)
    requires
        forall|m: (nat, nat, nat)| #[trigger] p(m) == q(m),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] tp(p, c0)(m) == tp(q, c0)(m),
{
    lemma_tp_same(p, q, c0);
}

/// Two sets with the same measures read the same with depths as flags.
proof fn lemma_tp_same(p: MRel, q: MRel, c0: nat)
    requires
        forall|m: (nat, nat, nat)| #[trigger] p(m) == q(m),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] tp(p, c0)(m) == tp(q, c0)(m),
{
    assert forall|m: (nat, nat, nat)| #[trigger] tp(p, c0)(m) == tp(q, c0)(m) by {
        if tp(p, c0)(m) {
            let m0 = choose|m0: (nat, nat, nat)| #[trigger] p(m0) && m == thm(m0, c0);
            assert(q(m0));
        }
        if tp(q, c0)(m) {
            let m0 = choose|m0: (nat, nat, nat)| #[trigger] q(m0) && m == thm(m0, c0);
            assert(p(m0));
        }
    }
}

/// **A tag whose element type has a group receives the defaults that `f` does not mark**, when `f`
/// marks exactly the entries it specifies: their summary is the one the unmarked sums give.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_tag_group(
    o: Seq<u32>,
    gs: Seq<crate::firstdef::BGroup>,
    tots: Seq<(u128, u128, u128, u128)>,
    sums: Seq<pruvo_xml_spec::interp::measure::Sx>,
    c: (u128, u128, u128),
    sa: bool,
    x0: Seq<u32>,
    gi: int,
    e: Seq<u32>,
    tn: Seq<Seq<u32>>,
    f: Seq<bool>,
)
    requires
        tag_ctx(o, gs, tots, sums, c, sa, x0),
        crate::oosbtab::groups_sorted(o, gs),
        0 <= gi < gs.len(),
        crate::firstdef::gname(o, gs[gi]) == e,
        f.len() == gs[gi].atts@.len(),
        forall|z: int| 0 <= z < f.len() ==> f[z] == tn.contains(crate::oosbtag::gnames(o, gs[gi])[z]),
    ensures
        summ_ok(
            tag_tp(sa, x0, e, tn, c.0 as nat),
            res_of(gt(es_of(sums, gs[gi], c), neg(f), f.len() as int), tcap(c)),
            tcap(c),
        ),
{
    hide(pruvo_xml_spec::interp::treetags::names_dm);
    hide(crate::dvtab::entry_ok);
    let g = gs[gi];
    let nm = crate::oosbtag::gnames(o, g);
    let es = es_of(sums, g, c);
    let keep = neg(f);
    let gl = g.atts@.len() as int;
    let c0 = c.0 as nat;
    let p = pa_n(sa, x0, e);
    let q = tpi(p, c0);
    let ns = seq![e] + tn;
    assert(nm.no_duplicates()) by {
        assert forall|x: int, y: int| 0 <= x < nm.len() && 0 <= y < nm.len() && x != y implies nm[x] != nm[y] by {
            if x < y {
                assert(crate::atts::att_name(o, g.atts@[x]) != crate::atts::att_name(o, g.atts@[y]));
            } else {
                assert(crate::atts::att_name(o, g.atts@[y]) != crate::atts::att_name(o, g.atts@[x]));
            }
        }
    }
    lemma_kept(nm, keep, gl);
    let l = kept(nm, keep, gl);
    assert(ns[0] == e);
    assert(ns.subrange(1, ns.len() as int) =~= tn);
    assert forall|a: Seq<u32>| #[trigger] l.contains(a) <==> (pruvo_xml_spec::defaults::has_default(sa, x0, ns[0], a) && !ns.subrange(1, ns.len() as int).contains(a)) by {
        if l.contains(a) {
            let i = choose|i: int| 0 <= i < gl && keep[i] && nm[i] == a;
            assert(crate::firstdef::in_groups(o, gs, e, a)) by {
                assert(crate::atts::att_name(o, gs[gi].atts@[i]) == a);
            }
        }
        if pruvo_xml_spec::defaults::has_default(sa, x0, e, a) && !tn.contains(a) {
            assert(crate::firstdef::in_groups(o, gs, e, a));
            let (i2, x) = choose|i2: int, x: int|
                0 <= i2 < gs.len() && 0 <= x < gs[i2].atts@.len() && crate::firstdef::gname(o, gs[i2]) == e && crate::atts::att_name(o, #[trigger] gs[i2].atts@[x]) == a;
            crate::oosbtag::lemma_unique_group_pub(o, gs, i2, gi);
            assert(nm[x] == a);
            assert(keep[x]);
        }
    }
    // The entries' summaries, with depths as flags.
    assert forall|x: int| 0 <= x < nm.len() implies summ_ok(q(nm[x]), #[trigger] es[x], tcap(c)) && le_c(es[x], tcap(c)) by {
        assert(crate::dvtab::entry_ok(o, sa, x0, sums, c, e, g.atts@[x]));
        reveal(crate::dvtab::entry_ok);
        let y = g.atts@[x];
        let a = crate::atts::att_name(o, y);
        assert(nm[x] == a);
        lemma_tp_summ(crate::dvtab::adm(sa, x0, e, a), pruvo_xml_spec::interp::measure::sv(sums[y.end as int]), c);
        assert forall|m: (nat, nat, nat)| #[trigger] tp(crate::dvtab::adm(sa, x0, e, a), c0)(m) == q(a)(m) by {
            lemma_tp_same(crate::dvtab::adm(sa, x0, e, a), p(a), c0);
        }
        pruvo_xml_spec::interp::entities::lemma_summ_same(tp(crate::dvtab::adm(sa, x0, e, a), c0), q(a), es[x], tcap(c));
    }
    lemma_kept_summ(q, nm, es, keep, tcap(c), gl);
    // The tag's measures are the fold's.
    assert forall|m: (nat, nat, nat)| #[trigger] crate::treesum::fold_ms(q, l)(m) == tag_tp(sa, x0, e, tn, c0)(m) by {
        assert forall|y: (nat, nat, nat)| #[trigger] pruvo_xml_spec::interp::treetags::names_dm(sa, x0, ns, y) == crate::treesum::fold_ms(p, l)(y) by {
            lemma_ndm_list(sa, x0, ns, l, y);
        }
        lemma_tp_same(|y: (nat, nat, nat)| pruvo_xml_spec::interp::treetags::names_dm(sa, x0, ns, y), crate::treesum::fold_ms(p, l), c0);
        lemma_tp_fold(p, l, c0, m);
    }
    pruvo_xml_spec::interp::entities::lemma_summ_same(crate::treesum::fold_ms(q, l), tag_tp(sa, x0, e, tn, c0), res_of(gt(es, keep, gl), tcap(c)), tcap(c));
}

/// **A tag whose element type has no group receives no defaults.**
#[verifier::spinoff_prover]
pub proof fn lemma_tag_none(
    o: Seq<u32>,
    gs: Seq<crate::firstdef::BGroup>,
    tots: Seq<(u128, u128, u128, u128)>,
    sums: Seq<pruvo_xml_spec::interp::measure::Sx>,
    c: (u128, u128, u128),
    sa: bool,
    x0: Seq<u32>,
    e: Seq<u32>,
    tn: Seq<Seq<u32>>,
)
    requires
        tag_ctx(o, gs, tots, sums, c, sa, x0),
        forall|i: int| 0 <= i < gs.len() ==> crate::firstdef::gname(o, #[trigger] gs[i]) != e,
    ensures
        summ_ok(tag_tp(sa, x0, e, tn, c.0 as nat), Some((0nat, 0nat, 0nat)), tcap(c)),
{
    hide(pruvo_xml_spec::interp::treetags::names_dm);
    let c0 = c.0 as nat;
    let p = pa_n(sa, x0, e);
    let ns = seq![e] + tn;
    let l = Seq::<Seq<u32>>::empty();
    let z = (0nat, 0nat, 0nat);
    assert(ns[0] == e);
    assert(ns.subrange(1, ns.len() as int) =~= tn);
    assert forall|a: Seq<u32>| #[trigger] l.contains(a) <==> (pruvo_xml_spec::defaults::has_default(sa, x0, ns[0], a) && !ns.subrange(1, ns.len() as int).contains(a)) by {
        if pruvo_xml_spec::defaults::has_default(sa, x0, e, a) {
            assert(crate::firstdef::in_groups(o, gs, e, a));
        }
    }
    let pz = pruvo_xml_spec::interp::entities::point_m(z);
    let cl0 = |y: (nat, nat, nat)| pruvo_xml_spec::interp::treetags::names_dm(sa, x0, seq![e] + tn, y);
    assert forall|y: (nat, nat, nat)| #[trigger] cl0(y) == pz(y) by {
        lemma_ndm_list(sa, x0, ns, l, y);
        crate::treesum::lemma_fold_empty(p, y);
    }
    lemma_tp_same(cl0, pz, c0);
    assert forall|m: (nat, nat, nat)| #[trigger] tag_tp(sa, x0, e, tn, c0)(m) <==> m == z by {
        assert(tag_tp(sa, x0, e, tn, c0)(m) == tp(pz, c0)(m));
        if tp(pz, c0)(m) {
            let m0 = choose|m0: (nat, nat, nat)| #[trigger] pz(m0) && m == thm(m0, c0);
        }
        if m == z {
            assert(pz(z) && z == thm(z, c0));
        }
    }
    pruvo_xml_spec::interp::entities::lemma_point_summ(z, tcap(c));
    pruvo_xml_spec::interp::entities::lemma_summ_same(pruvo_xml_spec::interp::entities::point_m(z), tag_tp(sa, x0, e, tn, c0), Some(z), tcap(c));
}

/// Sums, part by part, less others.
pub open spec fn sub4(a: (nat, nat, nat, nat), b: (nat, nat, nat, nat)) -> (nat, nat, nat, nat) {
    ((a.0 - b.0) as nat, (a.1 - b.1) as nat, (a.2 - b.2) as nat, (a.3 - b.3) as nat)
}

/// Nothing marked: nothing in the marked sums, everything kept.
pub proof fn lemma_gt_none(es: Seq<Option<(nat, nat, nat)>>, f: Seq<bool>, k: int)
    requires
        0 <= k <= f.len(),
        forall|z: int| 0 <= z < f.len() ==> !f[z],
    ensures
        gt(es, f, k) == (0nat, 0nat, 0nat, 0nat),
        gt(es, neg(f), k) == gt(es, all_t(f.len()), k),
    decreases k,
{
    if k > 0 {
        lemma_gt_none(es, f, k - 1);
    }
}

/// **The summary the kept sums give**: the group's sums less the marked ones.
fn finish(t: (u128, u128, u128, u128), f: (u128, u128, u128, u128), c: (u128, u128, u128)) -> (r: Sx)
    requires
        f.0 <= t.0 && f.1 <= t.1 && f.2 <= t.2 && f.3 <= t.3,
    ensures
        pruvo_xml_spec::interp::measure::sv(r) == res_of(sub4(t4(t), t4(f)), tcap(c)),
        le_c(pruvo_xml_spec::interp::measure::sv(r), tcap(c)),
{
    let r = (t.0 - f.0, t.1 - f.1, t.2 - f.2, t.3 - f.3);
    if r.1 > 0 {
        None
    } else {
        Some((if r.0 > 0 { 1 } else { 0 }, if r.2 < c.1 { r.2 } else { c.1 }, if r.3 < c.2 { r.3 } else { c.2 }))
    }
}

/// **The summary of the defaults the tag with element type `t[ns..ne]` and attributes
/// `atts[lo..hi]` receives**, depths as flags: its element type's group, then a lookup of each of
/// its distinct attribute names in the group, whose summaries come off the group's sums.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
// The `None` arm holds only a proof, which normal builds erase.
#[allow(clippy::too_many_arguments, clippy::single_match)]
pub fn tag_summ_x(
    o: &[u32],
    gs: &[crate::firstdef::BGroup],
    ge: &[Att],
    tots: &[(u128, u128, u128, u128)],
    sums: &[Sx],
    c: (u128, u128, u128),
    t: &[u32],
    atts: &[Att],
    lo: usize,
    hi: usize,
    ns: usize,
    ne: usize,
    Ghost(k): Ghost<nat>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
) -> (r: (Sx, Ghost<nat>))
    requires
        tag_ctx(o@, gs@, tots@, sums@, c, sa, x0),
        crate::oosbtab::groups_sorted(o@, gs@),
        ge@.len() == gs@.len(),
        forall|i: int| 0 <= i < gs@.len() ==> #[trigger] ge@[i] == gs@[i].e,
        gs@.len() <= k,
        forall|i: int| 0 <= i < gs@.len() ==> (#[trigger] gs@[i]).atts@.len() <= k,
        lo <= hi <= atts@.len(),
        spans_ok(t@, atts@, lo as int, hi as int),
        ns <= ne <= t@.len(),
    ensures
        summ_ok(
            tp(|m: (nat, nat, nat)| pruvo_xml_spec::interp::treetags::names_dm(sa, x0, seq![t@.subrange(ns as int, ne as int)] + tnames(t@, atts@, lo as int, hi as int), m), c.0 as nat),
            pruvo_xml_spec::interp::measure::sv(r.0),
            tcap(c),
        ),
        le_c(pruvo_xml_spec::interp::measure::sv(r.0), tcap(c)),
        r.1@ <= tb_cost(k, ne - ns, crate::sortnames::wrange(atts@, lo as int, hi as int) as int, hi - lo) + 2 * (hi - lo) + 4,
{
    let ghost e = t@.subrange(ns as int, ne as int);
    let ghost tn = tnames(t@, atts@, lo as int, hi as int);
    let ghost w = crate::sortnames::wrange(atts@, lo as int, hi as int) as int;
    let ghost lg = clog(k);
    proof {
        assert(strict(o@, ge@)) by {
            assert forall|x: int, y: int| 0 <= x < y < ge@.len() implies lex_le(att_name(o@, #[trigger] ge@[x]), att_name(o@, #[trigger] ge@[y]))
                && att_name(o@, ge@[x]) != att_name(o@, ge@[y]) by {
                assert(ge@[x] == gs@[x].e && ge@[y] == gs@[y].e);
            }
        }
        assert(spans_ok(o@, ge@, 0, ge@.len() as int)) by {
            assert forall|x: int| 0 <= x < ge@.len() implies (#[trigger] ge@[x]).start <= ge@[x].name_end <= o@.len() by {
                assert(ge@[x] == gs@[x].e);
            }
        }
        lemma_clog_mono(ge@.len() as nat, k);
        lemma_tb_cost(k, ne - ns, w, hi - lo);
        assert((clog(ge@.len() as nat) + 1) * (ne - ns + 3) <= (lg + 1) * (ne - ns + 3)) by (nonlinear_arith)
            requires
                clog(ge@.len() as nat) <= lg,
                ne - ns + 3 >= 0,
        ;
    }
    let (gi, Ghost(c0)) = find_att(o, ge, t, ns, ne);
    let gi = match gi {
        Some(gi) => gi,
        None => {
            proof {
                assert forall|i: int| 0 <= i < gs@.len() implies crate::firstdef::gname(o@, #[trigger] gs@[i]) != e by {
                    assert(ge@[i] == gs@[i].e);
                }
                lemma_tag_none(o@, gs@, tots@, sums@, c, sa, x0, e, tn);
                assert(tcap(c).1 >= 0 && tcap(c).2 >= 0);
            }
            return (Some((0, 0, 0)), Ghost(c0 + 1));
        },
    };
    let g = &gs[gi];
    let tot = tots[gi];
    let ghost gn = gnames(o@, *g);
    let ghost es = es_of(sums@, *g, c);
    let ghost gl = g.atts@.len() as int;
    proof {
        assert(ge@[gi as int] == gs@[gi as int].e);
        assert(strict(o@, g.atts@) && spans_ok(o@, g.atts@, 0, g.atts@.len() as int));
        assert(gn.no_duplicates()) by {
            assert forall|x: int, y: int| 0 <= x < gn.len() && 0 <= y < gn.len() && x != y implies gn[x] != gn[y] by {
                if x < y {
                    assert(att_name(o@, g.atts@[x]) != att_name(o@, g.atts@[y]));
                } else {
                    assert(att_name(o@, g.atts@[y]) != att_name(o@, g.atts@[x]));
                }
            }
        }
        lemma_clog_mono(g.atts@.len() as nat, k);
    }
    if hi == lo {
        let ghost f = Seq::new(gl as nat, |z: int| false);
        proof {
            assert(tn.len() == 0);
            assert forall|z: int| 0 <= z < f.len() implies f[z] == tn.contains(gn[z]) by {}
            lemma_tag_group(o@, gs@, tots@, sums@, c, sa, x0, gi as int, e, tn, f);
            lemma_gt_split(es, f, gl);
            lemma_gt_none(es, f, gl);
            assert(t4(tot) == gt(es, all_t(gl as nat), gl));
        }
        let r = finish(tot, (0, 0, 0, 0), c);
        return (r, Ghost(c0 + 2));
    }
    let (s, Ghost(cs)) = crate::sortnames::sort_atts(t, atts, lo, hi);
    proof {
        crate::sortnames::lemma_wsum_le(atts@, s@, lo as int, hi as int);
    }
    let n = s.len();
    let mut fx: (u128, u128, u128, u128) = (0, 0, 0, 0);
    let ghost mut f = Seq::new(gl as nat, |z: int| false);
    proof {
        lemma_gt_none(es, f, gl);
    }
    let mut i: usize = 0;
    let ghost mut ded: Seq<Seq<u32>> = Seq::empty();
    let ghost mut cost: int = (c0 + cs + 1) as int;
    while i < n
        invariant
            n == s@.len() == hi - lo,
            lo < hi <= atts@.len(),
            spans_ok(t@, atts@, lo as int, hi as int),
            crate::sortnames::sorted_perm(t@, atts@, s@, lo as int, hi as int),
            strict(o@, g.atts@),
            spans_ok(o@, g.atts@, 0, g.atts@.len() as int),
            gn == gnames(o@, *g),
            i <= n,
            ded_ok(t@, atts@, s@, i as int, ded),
            f.len() == gl,
            gl == g.atts@.len(),
            gn.no_duplicates(),
            es == es_of(sums@, *g, c),
            forall|z: int| 0 <= z < gl ==> f[z] == ded.contains(#[trigger] gn[z]),
            t4(fx) == gt(es, f, gl),
            t4(tot) == gt(es, all_t(gl as nat), gl),
            tag_ctx(o@, gs@, tots@, sums@, c, sa, x0),
            0 <= gi < gs@.len() && *g == gs@[gi as int] && tot == tots@[gi as int],
            lg == clog(k),
            clog(g.atts@.len() as nat) <= lg,
            0 <= cost <= c0 + cs + 1 + (lg + 1) * (crate::sortnames::wsum(atts@, s@.subrange(0, i as int)) + i) + 4 * i
                + crate::sortnames::wsum(atts@, s@.subrange(0, i as int)),
        decreases n - i,
    {
        let x = s[i];
        proof {
            assert(lo <= x < hi);
            assert(atts@[x as int].start <= atts@[x as int].name_end <= t@.len());
            assert(s@.subrange(0, i + 1) =~= s@.subrange(0, i as int).push(s@[i as int]));
            crate::sortnames::lemma_wsum_prefix(atts@, s@, i as int);
        }
        let mut dup = false;
        let ghost mut cd: nat = 0;
        if i > 0 {
            let p = s[i - 1];
            proof {
                assert(lo <= p < hi);
                assert(atts@[p as int].start <= atts@[p as int].name_end <= t@.len());
            }
            let (_le, eq, Ghost(cc)) = crate::sortnames::cmp_text(t, atts[p].start, atts[p].name_end, atts[x].start, atts[x].name_end);
            dup = eq;
            proof {
                cd = cc;
                assert(crate::sortnames::nm(t@, atts@, p as int) == t@.subrange(atts@[p as int].start as int, atts@[p as int].name_end as int));
                assert(crate::sortnames::nm(t@, atts@, x as int) == t@.subrange(atts@[x as int].start as int, atts@[x as int].name_end as int));
            }
        }
        let ghost nx = crate::sortnames::nm(t@, atts@, x as int);
        let ghost lx = atts@[x as int].name_end - atts@[x as int].start;
        proof {
            assert(crate::sortnames::w1(atts@, x as int) == lx + 2);
            assert(cd <= lx + 2);
        }
        if dup {
            proof {
                assert(ded.contains(crate::sortnames::nm(t@, atts@, s@[i - 1] as int)));
                assert forall|m: int| 0 <= m < i + 1 implies #[trigger] ded.contains(crate::sortnames::nm(t@, atts@, s@[m] as int)) by {}
                assert forall|y: int| 0 <= y < ded.len() implies exists|m: int| 0 <= m < i + 1 && #[trigger] ded[y] == crate::sortnames::nm(t@, atts@, s@[m] as int) by {
                    let m = choose|m: int| 0 <= m < i && #[trigger] ded[y] == crate::sortnames::nm(t@, atts@, s@[m] as int);
                }
                cost = cost + cd + 1;
            }
        } else {
            let (fy, Ghost(c1)) = find_att(o, g.atts.as_slice(), t, atts[x].start, atts[x].name_end);
            proof {
                // The name is new.
                assert(!ded.contains(nx)) by {
                    if ded.contains(nx) {
                        let y = choose|y: int| 0 <= y < ded.len() && ded[y] == nx;
                        let m = choose|m: int| 0 <= m < i && #[trigger] ded[y] == crate::sortnames::nm(t@, atts@, s@[m] as int);
                        crate::firstdef::lemma_run_mid(t@, atts@, s@, lo as int, hi as int, m, i as int, i - 1);
                    }
                }
                let ded2 = ded.push(nx);
                assert(ded2.drop_last() =~= ded);
                assert(ded2.no_duplicates()) by {
                    assert forall|a: int, b: int| 0 <= a < ded2.len() && 0 <= b < ded2.len() && a != b implies ded2[a] != ded2[b] by {
                        if a < ded.len() && b < ded.len() {
                            assert(ded2[a] == ded[a] && ded2[b] == ded[b]);
                        } else if a < ded.len() {
                            assert(ded.contains(ded2[a]));
                        } else {
                            assert(ded.contains(ded2[b]));
                        }
                    }
                }
                assert forall|y: int| 0 <= y < ded2.len() implies exists|m: int| 0 <= m < i + 1 && #[trigger] ded2[y] == crate::sortnames::nm(t@, atts@, s@[m] as int) by {
                    if y < ded.len() {
                        assert(ded2[y] == ded[y]);
                        let m = choose|m: int| 0 <= m < i && #[trigger] ded[y] == crate::sortnames::nm(t@, atts@, s@[m] as int);
                    } else {
                        assert(ded2[y] == crate::sortnames::nm(t@, atts@, s@[i as int] as int));
                    }
                }
                assert forall|m: int| 0 <= m < i + 1 implies #[trigger] ded2.contains(crate::sortnames::nm(t@, atts@, s@[m] as int)) by {
                    if m < i {
                        let xm = crate::sortnames::nm(t@, atts@, s@[m] as int);
                        assert(ded.contains(xm));
                        let y = choose|y: int| 0 <= y < ded.len() && ded[y] == xm;
                        assert(ded2[y] == ded[y]);
                    } else {
                        assert(ded2[ded.len() as int] == nx);
                    }
                }
                assert((clog(g.atts@.len() as nat) + 1) * (lx + 3) <= (lg + 1) * (lx + 3)) by (nonlinear_arith)
                    requires
                        clog(g.atts@.len() as nat) <= lg,
                        lx + 3 >= 0,
                ;
                cost = cost + cd + c1 + 1;
            }
            let ghost f0 = f;
            let ghost ded0 = ded;
            match fy {
                Some(z) => {
                    proof {
                        assert(gn[z as int] == att_name(o@, g.atts@[z as int]));
                        assert(gn[z as int] == nx);
                        assert(!f[z as int]);
                        assert(crate::dvtab::entry_ok(o@, sa, x0, sums@, c, crate::firstdef::gname(o@, gs@[gi as int]), gs@[gi as int].atts@[z as int]));
                        reveal(crate::dvtab::entry_ok);
                        assert(es[z as int] == tsum(pruvo_xml_spec::interp::measure::sv(sums@[g.atts@[z as int].end as int]), c.0 as nat));
                    }
                    let y = g.atts[z].end;
                    let d = contrib_x(sums[y], c.0);
                    proof {
                        lemma_gt_mark(es, f, z as int, gl);
                        lemma_gt_split(es, f.update(z as int, true), gl);
                        assert(all_t(f.update(z as int, true).len()) == all_t(gl as nat));
                    }
                    fx = (fx.0 + d.0, fx.1 + d.1, fx.2 + d.2, fx.3 + d.3);
                    proof {
                        f = f.update(z as int, true);
                        cost = cost + 1;
                    }
                },
                None => {
                    proof {
                        assert forall|z: int| 0 <= z < gn.len() implies gn[z] != nx by {
                            assert(gn[z] == att_name(o@, g.atts@[z]));
                        }
                    }
                },
            }
            proof {
                ded = ded.push(nx);
                assert forall|z: int| 0 <= z < gl implies f[z] == ded.contains(#[trigger] gn[z]) by {
                    assert(ded.contains(gn[z]) == (ded0.contains(gn[z]) || gn[z] == nx)) by {
                        if ded.contains(gn[z]) {
                            let y = choose|y: int| 0 <= y < ded.len() && ded[y] == gn[z];
                            if y < ded0.len() {
                                assert(ded0[y] == ded[y]);
                            }
                        }
                        if ded0.contains(gn[z]) {
                            let y = choose|y: int| 0 <= y < ded0.len() && ded0[y] == gn[z];
                            assert(ded[y] == ded0[y]);
                        }
                        if gn[z] == nx {
                            assert(ded[ded0.len() as int] == nx);
                        }
                    }
                    match fy {
                        Some(zz) => {
                            if z != zz {
                                assert(f[z] == f0[z]);
                                if gn[z] == nx {
                                    assert(gn[z] == gn[zz as int]);
                                }
                            }
                        },
                        None => {},
                    }
                }
            }
        }
        proof {
            let ws0 = crate::sortnames::wsum(atts@, s@.subrange(0, i as int));
            let ws1 = crate::sortnames::wsum(atts@, s@.subrange(0, i + 1));
            assert(ws1 == ws0 + lx + 2);
            assert((lg + 1) * (ws0 + i) + (lg + 1) * (lx + 3) == (lg + 1) * (ws1 + i + 1)) by (nonlinear_arith)
                requires
                    ws1 == ws0 + lx + 2,
            ;
            assert((lg + 1) * (lx + 3) >= 0) by (nonlinear_arith)
                requires
                    lg >= 0,
                    lx >= 0,
            ;
        }
        i += 1;
    }
    proof {
        assert(s@.subrange(0, n as int) =~= s@);
        // The distinct names are the tag's.
        assert forall|a: Seq<u32>| ded.contains(a) == tn.contains(a) by {
            if ded.contains(a) {
                let y = choose|y: int| 0 <= y < ded.len() && ded[y] == a;
                let m = choose|m: int| 0 <= m < n && #[trigger] ded[y] == crate::sortnames::nm(t@, atts@, s@[m] as int);
                assert(lo <= s@[m] < hi);
                assert(tn[s@[m] - lo] == a);
            }
            if tn.contains(a) {
                let y = choose|y: int| 0 <= y < tn.len() && tn[y] == a;
                assert(s@.contains((lo + y) as usize));
                let m = choose|m: int| 0 <= m < s@.len() && s@[m] == (lo + y) as usize;
                assert(crate::sortnames::nm(t@, atts@, s@[m] as int) == a);
            }
        }
        assert forall|z: int| 0 <= z < f.len() implies f[z] == tn.contains(crate::oosbtag::gnames(o@, gs@[gi as int])[z]) by {
            assert(f[z] == ded.contains(gn[z]));
        }
        lemma_tag_group(o@, gs@, tots@, sums@, c, sa, x0, gi as int, e, tn, f);
        lemma_gt_split(es, f, gl);
        assert(g.atts@.len() == gn.len());
        let ws = crate::sortnames::wsum(atts@, s@);
        assert(ws <= w);
        assert((lg + 1) * (ws + n) <= (lg + 1) * (w + n)) by (nonlinear_arith)
            requires
                ws <= w,
                lg >= 0,
        ;
        assert((lg + 1) * (ne - ns + 3) + (lg + 1) * (w + n) + w <= (lg + 1) * (ne - ns + 3 + 2 * w + n)) by (nonlinear_arith)
            requires
                w >= 0,
                lg >= 0,
        ;
        assert(c0 <= (lg + 1) * (ne - ns + 3) + 1);
        assert(cs <= crate::sortnames::sort_bound(w as nat, n as nat));
        assert(cost <= c0 + cs + 1 + (lg + 1) * (ws + n) + 4 * n + ws);
    }
    let r = finish(tot, fx, c);
    (r, Ghost((cost + 2) as nat))
}


} // verus!
