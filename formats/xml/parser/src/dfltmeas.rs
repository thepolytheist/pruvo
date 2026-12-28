//! The measures of the default values (decision 0018, step 5; decision 0020, step 4;
//! `expansion::dflt_measures`): each `AttlistDecl` of the DTD as read expands the references of its
//! default values over the DTD as read before it (`expansion::root_measure`), and the measures of
//! all of them combine as references side by side do. Each root's graph is the one its checks
//! use (`dfltchecks::root_graph`), and its summary is `measures::measure_roots`'. A root whose
//! references reach a cycle has none, and breaks No Recursion (`dfltchecks::lemma_att_norec`).
//! One root is `dmeas_one`; every root, combined in order as `dflt_upto` does, is `dmeas_all`.

#[cfg(verus_only)]
use crate::atroots::lemma_dtd_roots_list;
use crate::bind::Tree;
#[cfg(verus_only)]
use crate::dfltall::{
    lemma_one_trace, lemma_rts_mask, lemma_rw_nonneg, root_ok, root_says, roots_ok,
};
use crate::dfltchecks::root_graph;
#[cfg(verus_only)]
use crate::dfltchecks::{root_graph_cost, root_graph_ok, tree_at};
#[cfg(verus_only)]
use crate::dtree::lens;
#[cfg(verus_only)]
use crate::gepos::gpos_ok;
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::ge_ok_s;
use crate::measures::measure_roots;
#[cfg(verus_only)]
use crate::measures::mr_cost;
#[cfg(verus_only)]
use crate::rgraph::{path_ctx, rw};
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::rtrefs::spans_view;
#[cfg(verus_only)]
use crate::sortnames::{clog, sort_bound};
#[cfg(verus_only)]
use crate::theorems::{root_has_refs, roots_with_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::attlist_default_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::dfltlegal::decls;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::{
    dflt_upto, lemma_dflt_step, lemma_dflt_zero, lemma_point_summ, lemma_root_p, lemma_summ_same,
    point_m, root_p,
};
use pruvo_xml_spec::interp::measure::{Sx, join_sx};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{
    caps_ok, comb, cv, join_o, le_c, lemma_comb_summ, msr, summ_ok, sv,
};
use pruvo_xml_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{RefT, Sc, lemma_attlist_default_refs_scan, sc_view};
use pruvo_xml_spec::params::DefaultRoot;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{ReadB, dtd_read, dtd_read_b, dtd_roots};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// What one root with references may cost: its graph (`root_graph_cost`), and `measure_roots`'.
pub open spec fn dmeas_bound(n: nat, l: nat, t: nat, r: int, d: int) -> int {
    846 * n + 209 * l + 3 * t + 4 * sort_bound(3 * l, l) + (20 * clog(l) + 1128) * r + 2 * (clog(l) + 1) * (5 * d) + 7 * d + 22
}

/// One root's graph and summary are within `dmeas_bound`.
pub proof fn lemma_dmeas_cost(rg: &crate::dfltchecks::RootGraph, n: nat, tv: Seq<Seq<u32>>, r: int, d: int, cg: int, cm: int)
    requires
        rg.gn.names.v@.len() <= lens(tv),
        rg.rts@.len() == n,
        0 <= rw(rg.rts@, rg.rts@.len() as int) <= r,
        0 <= d,
        cg <= root_graph_cost(n, tv, rg),
        cm <= mr_cost(n as int, rw(rg.rts@, rg.rts@.len() as int), d, clog(rg.gn.names.v@.len() as nat) as int),
    ensures
        cg + cm <= dmeas_bound(n, lens(tv), tv.len(), r, d),
{
    let l = lens(tv);
    let lg = clog(rg.gn.names.v@.len() as nat);
    let cl = clog(l);
    crate::sortnames::lemma_clog_mono(rg.gn.names.v@.len() as nat, l);
    let w = rw(rg.rts@, rg.rts@.len() as int);
    assert((10 * lg + 1000) * w <= (10 * cl + 1000) * r) by (nonlinear_arith)
        requires
            0 <= lg <= cl,
            0 <= w <= r,
    ;
    assert((108 + 10 * (lg + 1)) * w <= (10 * cl + 118) * r) by (nonlinear_arith)
        requires
            0 <= lg <= cl,
            0 <= w <= r,
    ;
    assert((10 * cl + 1000) * r + (10 * cl + 118) * r == (20 * cl + 1118) * r) by (nonlinear_arith);
    assert((20 * cl + 1118) * r <= (20 * cl + 1128) * r) by (nonlinear_arith)
        requires
            r >= 0,
    ;
    assert(2 * (lg + 1) * (5 * d) <= 2 * (cl + 1) * (5 * d)) by (nonlinear_arith)
        requires
            0 <= lg <= cl,
            d >= 0,
    ;
}

/// **The summary of the measures of the root `r`, the `AttlistDecl` `o[s..e]`** (`root_p`), over
/// the DTD as read before it, or none when its references reach a cycle, which breaks No
/// Recursion there. A scan of the declaration; when it holds a reference, its graph and
/// `measure_roots` too (`dmeas_bound`).
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn dmeas_one(
    o: &[u32],
    s: usize,
    e: usize,
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    c: (u128, u128, u128),
    Ghost(r): Ghost<DefaultRoot>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Option<Sx>, bool, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        r.0 == o@.subrange(0, s as int),
        r.3 == o@.subrange(s as int, e as int),
        pruvo_xml_spec::attlist::p_attlist_decl()(r.3),
        crate::atroots::att_at(o@, s as int, e as int),
        decls(o@),
        tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] rt_ok(ro, gb, o@, i),
        caps_ok(c),
    ensures
        res.0 is None ==> !root_says(6, r),
        res.0 matches Some(x) ==> summ_ok(root_p(r), sv(x), cv(c)) && le_c(sv(x), cv(c)),
        res.1 == root_has_refs(r),
        res.2@ <= 3 * (e - s) + 2 + if res.1 {
            dmeas_bound(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), e - s)
        } else {
            0
        },
{
    hide(root_graph_ok);
    hide(root_graph_cost);
    hide(dmeas_bound);
    hide(mr_cost);
    hide(attlist_default_refs);
    hide(ge_ok_s);
    hide(gpos_ok);
    hide(tree_at);
    hide(decls);
    hide(crate::getab::ge_ok);
    hide(crate::atroots::att_at);
    let d = slice_subrange(o, s, e);
    let (sp, Ghost(c0)) = scan_p(d, ScX::Tag, false);
    let ghost ns = spans_view(d@, sp@);
    proof {
        lemma_attlist_default_refs_scan();
        assert(sc_view(ScX::Tag, d@, 0) == Sc::Tag);
        assert(d@ =~= r.3);
        assert(attlist_default_refs()(r.3, ns)) by {
            reveal(attlist_default_refs);
        }
        assert forall|ns2: Seq<RefT>| #[trigger] attlist_default_refs()(r.3, ns2) <==> ns2 == ns by {
            if attlist_default_refs()(r.3, ns2) {
                lemma_one_trace(r.3, ns, ns2);
            }
        }
        assert(root_has_refs(r) == (ns.len() > 0)) by {
            if root_has_refs(r) {
                let ns2 = choose|ns2: Seq<(bool, Seq<u32>)>| #[trigger] attlist_default_refs()(r.3, ns2) && ns2.len() > 0;
            }
        }
        lemma_root_p(r, ns);
    }
    if sp.is_empty() {
        proof {
            let z = (0nat, 0nat, 0nat);
            lemma_point_summ(z, cv(c));
            assert forall|m: (nat, nat, nat)| #[trigger] point_m(z)(m) <==> msr(r.0, ns)(m) by {
                if msr(r.0, ns)(m) {
                    let f = choose|f: nat| #[trigger] pruvo_xml_spec::expansion::measures_of(pruvo_xml_spec::expansion::measure_at(r.0, f), ns, m);
                    pruvo_xml_spec::interp::measure::lemma_measures_of_empty(pruvo_xml_spec::expansion::measure_at(r.0, f), ns, m);
                }
                if point_m(z)(m) {
                    pruvo_xml_spec::interp::measure::lemma_measures_of_empty(pruvo_xml_spec::expansion::measure_at(r.0, 0), ns, m);
                    assert(pruvo_xml_spec::expansion::measures_of(pruvo_xml_spec::expansion::measure_at(r.0, 0), ns, m));
                }
            }
            lemma_summ_same(point_m(z), msr(r.0, ns), Some(z), cv(c));
            lemma_summ_same(msr(r.0, ns), root_p(r), Some(z), cv(c));
        }
        return (Some(Some((0, 0, 0))), false, Ghost(c0 + 1));
    }
    let ghost y = o@.subrange(0, s as int);
    let (rg, Ghost(bs), Ghost(c1)) = root_graph(
        tr,
        gb,
        g2,
        gend,
        s,
        Ghost(o@),
        Ghost(e as int),
        Ghost(gk2),
        Ghost(gq2),
        Ghost(gnm2),
        Ghost(gs),
        Ghost(tv),
    );
    proof {
        reveal(root_graph_ok);
    }
    let (m, Ghost(roots), Ghost(marks), Ghost(c2)) = measure_roots(
        d,
        &sp,
        &rg.gr,
        rg.rts.as_slice(),
        &rg.gn.names,
        rg.gn.ids.as_slice(),
        &rg.g,
        c,
        Ghost(y),
        Ghost(bs),
    );
    proof {
        if m is None {
            crate::attonly::lemma_attlist_att();
            assert(forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ns[k]).0) by {
                reveal(attlist_default_refs);
            }
            assert(crate::norec::nr_ctx(&rg.gr, rg.rts@, &rg.g, y, bs, ns, roots, marks)) by {
                reveal(crate::norec::nr_ctx);
                reveal(path_ctx);
            }
            crate::dfltchecks::lemma_att_norec(&rg.gr, rg.rts@, &rg.g, y, bs, ns, roots, marks);
            assert(!root_ok(6, r.0, ns));
            assert(attlist_default_refs()(r.3, ns));
        }
        match m {
            Some(x) => {
                lemma_summ_same(msr(r.0, ns), root_p(r), sv(x), cv(c));
            },
            None => {},
        }
        assert forall|i: int| 0 <= i < rg.rts@.len() implies #[trigger] rt_ok(rg.rts@, &rg.g, y, i) by {
            reveal(path_ctx);
        }
        lemma_rts_mask(rg.rts@, ro, &rg.g, gb, o@, s as int, e as int);
        lemma_rw_nonneg(rg.rts@, rg.rts@.len() as int);
        lemma_dmeas_cost(&rg, gb.gnm@.len() as nat, tv, rw(ro, ro.len() as int), e - s, c1 as int, c2 as int);
    }
    (m, true, Ghost(c0 + c1 + c2 + 1))
}

/// Counting the roots with references is monotone in how many roots are counted.
proof fn lemma_rwr_mono(rs: Seq<DefaultRoot>, a: int, b: int)
    requires
        a <= b,
    ensures
        roots_with_refs(rs, a) <= roots_with_refs(rs, b),
    decreases b - a,
{
    if a < b {
        lemma_rwr_mono(rs, a, b - 1);
    }
}

/// A root among the first `m` that passes constraint `c` passes it on its own.
pub proof fn lemma_roots_ok_at(c: int, rs: Seq<DefaultRoot>, m: int, k: int)
    requires
        roots_ok(c, rs, m),
        0 <= k < m,
    ensures
        root_says(c, rs[k]),
    decreases m,
{
    if k < m - 1 {
        lemma_roots_ok_at(c, rs, m - 1, k);
    }
}

/// **The summary of the measures of every root's default values** (`dflt_upto` over all of
/// `dtd_roots`, that is `expansion::dflt_measures`), each over the DTD as read before it; none
/// when some root's references reach a cycle, which breaks No Recursion. A scan of each declaration,
/// and for each root with a reference its graph and summary (`dmeas_bound`).
#[verifier::spinoff_prover]
#[verifier::rlimit(600)]
// `has` is read only by the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, unused_variables)]
pub fn dmeas_all(
    o: &[u32],
    ss: &[usize],
    es: &[usize],
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    c: (u128, u128, u128),
    Ghost(sa): Ghost<bool>,
    Ghost(lim): Ghost<(nat, nat, nat)>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Option<Sx>, Ghost<nat>))
    requires
        dtd_read_b(sa, lim, x0) matches ReadB::Ok(o2, _, _) && o2 == o@,
        ss@.len() == es@.len(),
        ss@.len() == dtd_roots(sa, x0).len(),
        forall|j: int|
            0 <= j < ss@.len() ==> (#[trigger] ss@[j]) <= es@[j] <= o@.len() && dtd_roots(sa, x0)[j].0 == o@.subrange(0, ss@[j] as int)
                && dtd_roots(sa, x0)[j].3 == o@.subrange(ss@[j] as int, es@[j] as int),
        forall|j: int, k: int| 0 <= j < k < ss@.len() ==> #[trigger] es@[j] <= #[trigger] ss@[k],
        tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] rt_ok(ro, gb, o@, i),
        caps_ok(c),
    ensures
        res.0 is None ==> !roots_ok(6, dtd_roots(sa, x0), ss@.len() as int),
        res.0 matches Some(x) ==> summ_ok(dflt_upto(dtd_roots(sa, x0), ss@.len() as int), sv(x), cv(c)) && le_c(sv(x), cv(c)),
        res.1@ <= 3 * o@.len() + 4 * ss@.len() + 2 + roots_with_refs(dtd_roots(sa, x0), ss@.len() as int) * dmeas_bound(
            gb.gnm@.len() as nat,
            lens(tv),
            tv.len(),
            rw(ro, ro.len() as int),
            o@.len() as int,
        ),
{
    hide(dmeas_bound);
    hide(roots_ok);
    hide(root_says);
    hide(ge_ok_s);
    hide(gpos_ok);
    hide(tree_at);
    hide(rt_ok);
    hide(decls);
    hide(crate::atroots::roots_list);
    hide(crate::getab::ge_ok);
    hide(dflt_upto);
    hide(root_p);
    let ghost rs = dtd_roots(sa, x0);
    let ghost ub = dmeas_bound(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), o@.len() as int);
    proof {
        pruvo_xml_spec::interp::params::lemma_dtd_read_b(sa, lim, x0);
        assert(dtd_read(sa, x0) is Ok && dtd_read(sa, x0)->Ok_0 == o@);
        lemma_dtd_roots_list(sa, x0);
        pruvo_xml_spec::interp::params::lemma_dtd_roots_attlist(sa, x0);
        lemma_rw_nonneg(ro, ro.len() as int);
        let z = (0nat, 0nat, 0nat);
        lemma_dflt_zero(rs);
        lemma_point_summ(z, cv(c));
        lemma_summ_same(point_m(z), dflt_upto(rs, 0), Some(z), cv(c));
        // Stated over `rs` before the loop, so the solver need not rewrite `dtd_roots` there.
        assert forall|j2: int| 0 <= j2 < ss@.len() implies (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(
            0,
            ss@[j2] as int,
        ) && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int) by {
            assert(ss@[j2] <= es@[j2] <= o@.len() && dtd_roots(sa, x0)[j2].0 == o@.subrange(0, ss@[j2] as int));
        }
        assert(ub >= 0) by {
            reveal(dmeas_bound);
            assert((20 * clog(lens(tv)) + 1128) * rw(ro, ro.len() as int) >= 0) by (nonlinear_arith)
                requires
                    clog(lens(tv)) >= 0,
                    rw(ro, ro.len() as int) >= 0,
            ;
            assert(2 * (clog(lens(tv)) + 1) * (5 * (o@.len() as int)) >= 0) by (nonlinear_arith)
                requires
                    clog(lens(tv)) >= 0,
            ;
        }
    }
    let mut acc: Sx = Some((0, 0, 0));
    let n = ss.len();
    let mut j: usize = 0;
    let ghost mut cost: int = 0;
    let ghost mut sumd: int = 0;
    let ghost mut dn: nat = 0;
    while j < n
        invariant
            n == ss@.len() == es@.len() == rs.len(),
            j <= n,
            rs == dtd_roots(sa, x0),
            dtd_read(sa, x0) is Ok && dtd_read(sa, x0)->Ok_0 == o@,
            crate::atroots::roots_list(rs, o@, 0),
            decls(o@),
            forall|k: int| 0 <= k < rs.len() ==> pruvo_xml_spec::attlist::p_attlist_decl()(#[trigger] rs[k].3),
            forall|j2: int|
                0 <= j2 < ss@.len() ==> (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(0, ss@[j2] as int)
                    && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int),
            forall|j2: int, k: int| 0 <= j2 < k < ss@.len() ==> #[trigger] es@[j2] <= #[trigger] ss@[k],
            tree_at(tr, tv),
            crate::getab::ge_ok(tr, gb, o@, tv),
            ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
            gpos_ok(gk2, gnm2, gs, gend@, o@),
            gb.gnm@.len() < usize::MAX / 2,
            ro.len() == gb.gnm@.len(),
            forall|i: int| 0 <= i < ro.len() ==> #[trigger] rt_ok(ro, gb, o@, i),
            caps_ok(c),
            ub == dmeas_bound(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), o@.len() as int),
            rw(ro, ro.len() as int) >= 0,
            ub >= 0,
            summ_ok(dflt_upto(rs, j as int), sv(acc), cv(c)),
            le_c(sv(acc), cv(c)),
            dn == roots_with_refs(rs, j as int),
            dn <= j,
            0 <= sumd <= if j > 0 { es@[j - 1] as int } else { 0 },
            0 <= cost <= 3 * sumd + 4 * j + dn * ub,
        decreases n - j,
    {
        let s = ss[j];
        let e = es[j];
        proof {
            assert(s <= e <= o@.len() && rs[j as int].0 == o@.subrange(0, s as int) && rs[j as int].3 == o@.subrange(s as int, e as int));
            if j > 0 {
                assert(es@[j - 1] <= ss@[j as int]);
            }
            assert(crate::atroots::att_at(o@, s as int, e as int)) by {
                reveal(crate::atroots::roots_list);
                assert(rs[j as int].0.len() == s);
                assert(rs[j as int].3.len() == e - s);
            }
        }
        let (m, has, Ghost(cm)) = dmeas_one(
            o,
            s,
            e,
            tr,
            gb,
            g2,
            gend,
            c,
            Ghost(rs[j as int]),
            Ghost(gk2),
            Ghost(gq2),
            Ghost(gnm2),
            Ghost(gs),
            Ghost(ro),
            Ghost(tv),
        );
        proof {
            assert(roots_with_refs(rs, j + 1) == roots_with_refs(rs, j as int) + if root_has_refs(rs[j as int]) { 1nat } else { 0nat });
            lemma_rwr_mono(rs, j + 1, n as int);
            if has {
                assert(dmeas_bound(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), e - s) <= ub) by {
                    reveal(dmeas_bound);
                    assert(2 * (clog(lens(tv)) + 1) * (5 * (e - s)) <= 2 * (clog(lens(tv)) + 1) * (5 * (o@.len() as int))) by (nonlinear_arith)
                        requires
                            clog(lens(tv)) >= 0,
                            0 <= e - s <= o@.len(),
                    ;
                }
                dn = dn + 1;
                assert(dn * ub == (dn - 1) * ub + ub) by (nonlinear_arith);
            }
            assert(dn == roots_with_refs(rs, j + 1));
            assert(dn * ub <= roots_with_refs(rs, n as int) * ub) by (nonlinear_arith)
                requires
                    dn <= roots_with_refs(rs, n as int),
                    ub >= 0,
            ;
            // The iteration and the join (`join_sx`, a leaf).
            cost = cost + cm + 2;
            sumd = es@[j as int] as int;
        }
        match m {
            None => {
                proof {
                    if roots_ok(6, rs, n as int) {
                        lemma_roots_ok_at(6, rs, n as int, j as int);
                    }
                }
                return (None, Ghost(cost as nat));
            },
            Some(x) => {
                let ghost a0 = acc;
                acc = join_sx(acc, x, c);
                proof {
                    lemma_comb_summ(dflt_upto(rs, j as int), root_p(rs[j as int]), sv(a0), sv(x), cv(c));
                    lemma_dflt_step(rs, j as int);
                    lemma_summ_same(comb(dflt_upto(rs, j as int), root_p(rs[j as int])), dflt_upto(rs, j + 1), sv(acc), cv(c));
                }
            },
        }
        j += 1;
    }
    proof {
        assert(j == n);
        assert(sumd <= o@.len()) by {
            if j > 0 {
                let k = j - 1;
                assert(ss@[k] <= es@[k] <= o@.len());
            }
        }
        assert(dn * ub == roots_with_refs(dtd_roots(sa, x0), n as int) * ub);
    }
    (Some(acc), Ghost((cost + 1) as nat))
}

} // verus!
