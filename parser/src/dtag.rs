//! The defaults one start tag receives, measured (decision 0018, step 7: the budget over the tree,
//! `defaults::tag_default_measure`), from the table of the DTD's defaults (`dvtab::dflt_table`).
//!
//! A tag receives the defaults of its element type's group that it does not specify. Measures
//! combine by the greatest depth and the sums of counts and sizes (`expansion::combine_measures`),
//! and only whether the depth passes the budget's matters, so depths are read as a flag: whether
//! they reach the cap (`thm`, `tp`). Then all three parts of the summary of the defaults a tag
//! receives are sums over its group, less those over the attributes it specifies: the group's
//! totals are computed once, and each tag costs only a lookup of each name it specifies.

#[cfg(verus_only)]
use crate::treesum::MRel;
#[cfg(verus_only)]
use pruvo_spec::interp::measure::{cl, comb, combine2, comp, cv, le_c, summ_ok};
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
        pruvo_spec::interp::entities::lemma_point_summ(z, cc);
        pruvo_spec::interp::entities::lemma_summ_same(pruvo_spec::interp::entities::point_m(z), crate::treesum::fold_ms(p, kept(nm, keep, 0)), Some(z), cc);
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
            pruvo_spec::interp::measure::lemma_comb_summ(crate::treesum::fold_ms(p, a), p(x), res_of(t, cc), es[k - 1], cc);
            let j = pruvo_spec::interp::measure::join_o(res_of(t, cc), es[k - 1], cc);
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
            pruvo_spec::interp::entities::lemma_summ_same(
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
    |a: Seq<u32>| |m: (nat, nat, nat)| pruvo_spec::defaults::att_default_measure(sa, x0, n, a, m)
}

/// **The defaults a tag with the names `ns` receives, measured (`treetags::names_dm`), are those of
/// any list `l` of them, once each, combined in its order.**
pub proof fn lemma_ndm_list(sa: bool, x0: Seq<u32>, ns: Seq<Seq<u32>>, l: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        ns.len() >= 1,
        l.no_duplicates(),
        forall|a: Seq<u32>|
            #[trigger] l.contains(a) <==> (pruvo_spec::defaults::has_default(sa, x0, ns[0], a) && !ns.subrange(1, ns.len() as int).contains(a)),
    ensures
        pruvo_spec::interp::treetags::names_dm(sa, x0, ns, m) == crate::treesum::fold_ms(pa_n(sa, x0, ns[0]), l)(m),
{
    hide(pruvo_spec::defaults::att_default_measure);
    hide(pruvo_spec::defaults::has_default);
    let p = pa_n(sa, x0, ns[0]);
    if pruvo_spec::interp::treetags::names_dm(sa, x0, ns, m) {
        let (as_, ms) = choose|as_: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>|
            #![trigger pruvo_spec::expansion::combine_measures(ms), as_.len()]
            pruvo_spec::interp::treetags::ndm_body(sa, x0, ns, m, as_, ms);
        assert forall|i: int| 0 <= i < as_.len() implies p(as_[i])(#[trigger] ms[i]) by {
            assert(pruvo_spec::defaults::att_default_measure(sa, x0, ns[0], as_[i], ms[i]));
        }
        assert forall|a: Seq<u32>| #[trigger] as_.contains(a) <==> l.contains(a) by {}
        let ml = pruvo_spec::interp::treemeasure::lemma_reorder(p, as_, ms, l);
        assert(crate::treesum::fold_ms(p, l)(pruvo_spec::expansion::combine_measures(ml)));
    }
    if crate::treesum::fold_ms(p, l)(m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger pruvo_spec::expansion::combine_measures(ms)]
            pruvo_spec::interp::treemeasure::ms_for(p, l, ms) && m == pruvo_spec::expansion::combine_measures(ms);
        assert forall|i: int| 0 <= i < l.len() implies #[trigger] pruvo_spec::defaults::att_default_measure(sa, x0, ns[0], l[i], ms[i]) by {
            assert(p(l[i])(ms[i]));
        }
        assert(pruvo_spec::interp::treetags::ndm_body(sa, x0, ns, m, l, ms));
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

} // verus!
