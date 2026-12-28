//! The measures of each default value of an attribute-list declaration (decision 0018, step 7: the
//! budget over the tree, `defaults::default_measure`).
//!
//! An element that receives a default value is charged that value's measure: its references
//! expanded over the DTD as read before its declaration, and its length between the quotes. The
//! declaration's graph (`dfltchecks::root_graph`) is built once, the search from all its
//! references (`reach::reach_marks`) is ordered (`cycles::topo_order`) and summarized node by node
//! (`measures::summaries`) once, and each value's summary is read off its own references
//! (`measures::roots_summ`). A value's references are among its declaration's
//! (`dvrefs::lemma_value_refs_in`), so their nodes are marked; and a declaration that passes No
//! Recursion has no cycle among them (`dfltchecks::lemma_att_norec`).

use crate::attdefs::{ADef, def_value};
#[cfg(verus_only)]
use crate::attdefs::{decl_ok, def_ok, val_at};
use crate::bind::Tree;
#[cfg(verus_only)]
use crate::dfltall::{root_ok, root_says};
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
#[cfg(verus_only)]
use crate::measures::sums_at;
use crate::measures::{roots_summ, summaries};
use crate::reach::reach_marks;
use crate::rgraph::span_nodes;
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, names_ok, node, path_ctx, rw, tab_ok};
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use crate::theorems::root_has_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    att_value_t, attlist_default_refs, measure_at, measures_of, name_leaf, nothing,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::dfltlegal::decls;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::{lemma_point_summ, lemma_summ_same, point_m};
use pruvo_xml_spec::interp::measure::Sx;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{caps_ok, cl, cv, le_c, msr, summ_ok, sv};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::reach_from;
use pruvo_xml_spec::interp::refscan::{RefT, ScX};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{
    Sc, lemma_att_value_refs_scan, lemma_attlist_default_refs_scan, sc_view, scan,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treemeasure::{dm_p, lemma_size_shift, size_shift, size_shifted};
use pruvo_xml_spec::params::DefaultRoot;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The default value of `x` starts at `vs` and its measures are summarized by `o`, over `y`.
pub open spec fn dv0_ok(t: Seq<u32>, x: ADef, y: Seq<u32>, o: Sx, c: (u128, u128, u128)) -> bool {
    forall|vs: int| #[trigger] val_at(t, x, vs) ==> summ_ok(dm_p(y, t.subrange(vs, x.end as int)), sv(o), cv(c)) && le_c(sv(o), cv(c))
}

/// The default value of `x` starts at `vs` and the measures of applying it are summarized by `o`,
/// over `y`: its value's, with `x`'s name added to the size (ledger 0062).
pub open spec fn dv_ok(t: Seq<u32>, x: ADef, y: Seq<u32>, o: Sx, c: (u128, u128, u128)) -> bool {
    forall|vs: int|
        #[trigger] val_at(t, x, vs) ==> summ_ok(size_shifted(dm_p(y, t.subrange(vs, x.end as int)), (x.ne - x.ns) as nat), sv(o), cv(c))
            && le_c(sv(o), cv(c))
}

/// The name of `x` added to a summary of its value's measures.
// `t` and `y` are read only by the contract and the proof, which normal builds erase.
#[allow(unused_variables)]
fn name_shift(t: &[u32], x: ADef, y: Ghost<Seq<u32>>, o: Sx, c: (u128, u128, u128)) -> (r: Sx)
    requires
        caps_ok(c),
        x.ns <= x.ne,
        le_c(sv(o), cv(c)),
        dv0_ok(t@, x, y@, o, c),
    ensures
        dv_ok(t@, x, y@, r, c),
{
    let r = shift_size(o, x.ne - x.ns, c);
    proof {
        reveal(dv0_ok);
        reveal(dv_ok);
        assert forall|vs: int| #[trigger] val_at(t@, x, vs) implies summ_ok(
            size_shifted(dm_p(y@, t@.subrange(vs, x.end as int)), (x.ne - x.ns) as nat),
            sv(r),
            cv(c),
        ) && le_c(sv(r), cv(c)) by {
            lemma_size_shift(dm_p(y@, t@.subrange(vs, x.end as int)), sv(o), (x.ne - x.ns) as nat, cv(c));
        }
    }
    r
}

/// With its references `ns` (its one trace), a default value's measures are those of `ns`, with
/// the value's length between its quotes, and one for its application, added to the size.
proof fn lemma_dm_refs(y: Seq<u32>, v: Seq<u32>, ns: Seq<RefT>)
    requires
        v.len() >= 2,
        forall|ns2: Seq<RefT>| #[trigger] att_value_t(nothing(), nothing(), name_leaf(true))(v, ns2) <==> ns2 == ns,
    ensures
        forall|m: (nat, nat, nat)| #[trigger] dm_p(y, v)(m) <==> size_shifted(msr(y, ns), (v.len() - 1) as nat)(m),
{
    let d = (v.len() - 1) as nat;
    assert forall|m: (nat, nat, nat)| #[trigger] dm_p(y, v)(m) <==> size_shifted(msr(y, ns), d)(m) by {
        if dm_p(y, v)(m) {
            let (ns2, f, mm) = choose|ns2: Seq<(bool, Seq<u32>)>, f: nat, mm: (nat, nat, nat)|
                #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v, ns2), measures_of(measure_at(y, f), ns2, mm)]
                v.len() >= 2 && att_value_t(nothing(), nothing(), name_leaf(true))(v, ns2) && measures_of(measure_at(y, f), ns2, mm)
                    && m == (mm.0, mm.1, d + mm.2);
            assert(ns2 == ns);
            assert(msr(y, ns)(mm));
        }
        if size_shifted(msr(y, ns), d)(m) {
            let mm = choose|mm: (nat, nat, nat)| #[trigger] msr(y, ns)(mm) && m == (mm.0, mm.1, mm.2 + d);
            let f = choose|f: nat| #[trigger] measures_of(measure_at(y, f), ns, mm);
            assert(att_value_t(nothing(), nothing(), name_leaf(true))(v, ns));
        }
    }
}

/// A summary with `d` more characters, capped (`treemeasure::size_shift`).
fn shift_size(o: Sx, d: usize, c: (u128, u128, u128)) -> (r: Sx)
    requires
        caps_ok(c),
        le_c(sv(o), cv(c)),
    ensures
        sv(r) == size_shift(sv(o), d as nat, cv(c)),
{
    match o {
        None => None,
        Some(u) => {
            let z = u.2 + d as u128;
            Some((u.0, u.1, if z < c.2 { z } else { c.2 }))
        },
    }
}

/// The value `t[vs..e]` of a definition: its references are the scan's, its one trace.
pub proof fn lemma_value_trace(t: Seq<u32>, x: ADef, vs: int)
    requires
        def_ok(t, x),
        val_at(t, x, vs),
    ensures
        pruvo_xml_spec::common::p_att_value()(t.subrange(vs, x.end as int)),
        forall|ns2: Seq<RefT>| #[trigger] att_value_t(nothing(), nothing(), name_leaf(true))(t.subrange(vs, x.end as int), ns2) <==> ns2
            == scan(false, Sc::Tag, t.subrange(vs, x.end as int)).1,
{
    let (vs2, ty) = crate::attdefs::lemma_val_exists(t, x);
    crate::attdefs::lemma_val_unique(t, x, vs, vs2);
    lemma_att_value_refs_scan();
    assert(pruvo_xml_spec::interp::refscan::np() == nothing::<RefT>());
}

/// What one value may cost: its scan, its nodes, its summary, and two steps.
pub open spec fn value_cost(l: int, lg: int) -> int {
    2 * (lg + 1) * (5 * l) + 9 * l + 5
}

/// **The summary of the measures of the default value `v`** (`treemeasure::dm_p`, so
/// `defaults::default_measure`) over `y`, from the node summaries `sm` of its declaration's search:
/// its references, their nodes, which the search marked, and their summary, with its length
/// between the quotes added.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
// `gr`, `rts` and the nodes are read only by the contract and the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, unused_variables)]
pub fn value_meas(
    v: &[u32],
    gr: &crate::rgraph::RGraph,
    rts: &[Option<Vec<u32>>],
    nl: &crate::badnames::Names,
    ids: &[usize],
    g: &GeTab,
    sm: &[Sx],
    c: (u128, u128, u128),
    Ghost(y): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(f): Ghost<nat>,
    Ghost(marks): Ghost<Seq<bool>>,
    Ghost(ord): Ghost<Seq<usize>>,
    Ghost(ns): Ghost<Seq<RefT>>,
    Ghost(roots): Ghost<Seq<usize>>,
) -> (res: (Sx, Ghost<nat>))
    requires
        path_ctx(gr, rts@, g, y, bs),
        names_ok(nl, ids@, g, y),
        caps_ok(c),
        sums_at(y, g, ord, sm@, c, ord.len() as int, f),
        f >= 1,
        crate::cycles::topo_ok(gr.adj@, marks, ord),
        gr.adj@.len() == 2 * g.gnm@.len(),
        marks.len() == gr.adj@.len(),
        forall|w: int| 0 <= w < gr.adj@.len() ==> (#[trigger] marks[w] <==> reach_from(gr.adj@, roots, w)),
        edges_ok(roots, ns, g),
        v@.len() >= 2,
        forall|ns2: Seq<RefT>| #[trigger] att_value_t(nothing(), nothing(), name_leaf(true))(v@, ns2) <==> ns2 == scan(false, Sc::Tag, v@).1,
        exists|a: Seq<RefT>, b: Seq<RefT>| ns == a + scan(false, Sc::Tag, v@).1 + b,
    ensures
        summ_ok(dm_p(y, v@), sv(res.0), cv(c)),
        le_c(sv(res.0), cv(c)),
        res.1@ <= value_cost(v@.len() as int, clog(nl.v@.len() as nat) as int),
{
    hide(path_ctx);
    hide(sums_at);
    hide(crate::cycles::topo_ok);
    proof {
        reveal(path_ctx);
    }
    let (sp, Ghost(c0)) = scan_p(v, ScX::Tag, false);
    let ghost vn = spans_view(v@, sp@);
    proof {
        assert(sc_view(ScX::Tag, v@, 0) == Sc::Tag);
    }
    let (vr, _, Ghost(c1)) = span_nodes(v, &sp, nl, ids, g, Ghost(y));
    proof {
        let (a, b) = choose|a: Seq<RefT>, b: Seq<RefT>| ns == a + scan(false, Sc::Tag, v@).1 + b;
        assert forall|t: int| 0 <= t < vr@.len() implies marks[#[trigger] vr@[t] as int] by {
            let w = vr@[t] as int;
            let j = w / 2;
            let bb = w % 2 == 1;
            assert(w == node(j, bb));
            assert(g.gk@[j] != crate::bind::NONE);
            assert(vr@.contains(node(j, bb) as usize));
            let k = choose|k: int| 0 <= k < vn.len() && #[trigger] vn[k] == (bb, g.gnm@[j]);
            assert(ns[a.len() + k] == vn[k]);
            assert(roots.contains(node(j, bb) as usize));
            let i = choose|i: int| 0 <= i < roots.len() && roots[i] == node(j, bb) as usize;
            assert(reach_from(gr.adj@, roots, w));
        }
    }
    let (acc, Ghost(c2)) = roots_summ(
        v,
        &sp,
        None,
        sm,
        nl,
        ids,
        g,
        c,
        Ghost(y),
        Ghost(bs),
        Ghost(f),
        Ghost(gr.adj@),
        Ghost(marks),
        Ghost(ord),
        Ghost(vr@),
    );
    let d = v.len() - 1;
    let r = shift_size(acc, d, c);
    proof {
        lemma_size_shift(msr(y, vn), sv(acc), d as nat, cv(c));
        lemma_dm_refs(y, v@, vn);
        lemma_summ_same(size_shifted(msr(y, vn), d as nat), dm_p(y, v@), sv(r), cv(c));
        let lg = clog(nl.v@.len() as nat) as int;
        let l = v@.len() as int;
        assert(c1 + c2 <= 2 * ((lg + 1) * (ssum(sp@) + 4 * sp@.len()) + 3 * sp@.len() + 1));
        assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) <= (lg + 1) * (5 * l)) by (nonlinear_arith)
            requires
                lg >= 0,
                ssum(sp@) <= l,
                sp@.len() <= l,
        ;
        assert(2 * (lg + 1) * (5 * l) == 2 * ((lg + 1) * (5 * l))) by (nonlinear_arith);
        assert(c0 + c1 + c2 + 1 <= value_cost(l, lg));
    }
    (r, Ghost(c0 + c1 + c2 + 1))
}

/// A value with no references: nothing but its length.
proof fn lemma_no_refs(y: Seq<u32>, v: Seq<u32>, c: (u128, u128, u128))
    requires
        v.len() >= 2,
        caps_ok(c),
        forall|ns2: Seq<RefT>| #[trigger] att_value_t(nothing(), nothing(), name_leaf(true))(v, ns2) <==> ns2 == Seq::<RefT>::empty(),
    ensures
        summ_ok(dm_p(y, v), size_shift(Some((0nat, 0nat, 0nat)), (v.len() - 1) as nat, cv(c)), cv(c)),
        le_c(size_shift(Some((0nat, 0nat, 0nat)), (v.len() - 1) as nat, cv(c)), cv(c)),
{
    let ns = Seq::<RefT>::empty();
    let z = (0nat, 0nat, 0nat);
    lemma_point_summ(z, cv(c));
    assert forall|m: (nat, nat, nat)| #[trigger] point_m(z)(m) <==> msr(y, ns)(m) by {
        if msr(y, ns)(m) {
            let f = choose|f: nat| #[trigger] measures_of(measure_at(y, f), ns, m);
            pruvo_xml_spec::interp::measure::lemma_measures_of_empty(measure_at(y, f), ns, m);
        }
        if point_m(z)(m) {
            pruvo_xml_spec::interp::measure::lemma_measures_of_empty(measure_at(y, 0), ns, m);
            assert(measures_of(measure_at(y, 0), ns, m));
        }
    }
    lemma_summ_same(point_m(z), msr(y, ns), Some(z), cv(c));
    lemma_size_shift(msr(y, ns), Some(z), (v.len() - 1) as nat, cv(c));
    lemma_dm_refs(y, v, ns);
    lemma_summ_same(size_shifted(msr(y, ns), (v.len() - 1) as nat), dm_p(y, v), size_shift(Some(z), (v.len() - 1) as nat, cv(c)), cv(c));
}

/// Where the definitions before `q` end.
pub open spec fn dpos(v: Seq<ADef>, en1: int, q: int) -> int {
    if q == 0 {
        en1
    } else {
        v[q - 1].end as int
    }
}

/// What the definitions before `q` may cost, `p` characters long, with lookups in `lg` steps.
pub open spec fn defs_cost(lg: int, p: int, q: int) -> int {
    2 * (lg + 1) * (5 * p) + 11 * p + 8 * q
}

/// One more definition, `l` characters long, of which the value is at most all.
proof fn lemma_defs_step(lg: int, p: int, q: int, l: int, lv: int, k: int, cv0: int, cz: int)
    requires
        lg >= 0,
        0 <= lv <= l,
        l >= 1,
        p >= 0,
        k <= defs_cost(lg, p, q),
        0 <= cv0 <= l + 1,
        0 <= cz <= value_cost(lv, lg) || cz == 1,
    ensures
        k + cv0 + cz + 3 <= defs_cost(lg, p + l, q + 1),
{
    assert(2 * (lg + 1) * (5 * (p + l)) == 2 * (lg + 1) * (5 * p) + 2 * (lg + 1) * (5 * l)) by (nonlinear_arith);
    assert(2 * (lg + 1) * (5 * lv) <= 2 * (lg + 1) * (5 * l)) by (nonlinear_arith)
        requires
            lg >= 0,
            0 <= lv <= l,
    ;
    assert(2 * (lg + 1) * (5 * l) >= 0) by (nonlinear_arith)
        requires
            lg >= 0,
            l >= 0,
    ;
}

/// The definitions' cost is monotone in the steps of a lookup and in their length.
proof fn lemma_defs_mono(lg: int, cl: int, p: int, d: int, q: int)
    requires
        0 <= lg <= cl,
        0 <= p <= d,
        q >= 0,
    ensures
        defs_cost(lg, p, q) <= 2 * (cl + 1) * (5 * d) + 11 * d + 8 * q,
{
    assert(2 * (lg + 1) * (5 * p) <= 2 * (cl + 1) * (5 * d)) by (nonlinear_arith)
        requires
            0 <= lg <= cl,
            0 <= p <= d,
    ;
}

/// The next definition starts where the ones before it end.
pub proof fn lemma_dpos_next_pub(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, q: int)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
        0 <= q < v.len(),
    ensures
        v[q].start == dpos(v, en1, q),
        dpos(v, en1, q + 1) == v[q].end,
        v[q].start < v[q].end,
{
    lemma_dpos_next(t, s, e, en0, en1, c, v, q);
}

/// The next definition starts where the ones before it end.
proof fn lemma_dpos_next(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, q: int)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
        0 <= q < v.len(),
    ensures
        v[q].start == dpos(v, en1, q),
        dpos(v, en1, q + 1) == v[q].end,
        v[q].start < v[q].end,
{
    hide(def_ok);
    hide(decl_ok);
    crate::dvrefs::lemma_decl_facts_all(t, s, e, en0, en1, c, v);
    if q > 0 {
        assert(v[q - 1].end == v[q].start);
    }
    assert(def_ok(t, v[q]));
    assert(v[q].start < v[q].end) by {
        reveal(def_ok);
    }
}

/// The definitions end within the declaration.
pub proof fn lemma_dpos_end_pub(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
    ensures
        s <= en1 <= dpos(v, en1, v.len() as int) <= e,
{
    lemma_dpos_end(t, s, e, en0, en1, c, v);
}

/// The definitions end within the declaration.
proof fn lemma_dpos_end(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
    ensures
        s <= en1 <= dpos(v, en1, v.len() as int) <= e,
{
    hide(def_ok);
    crate::dvrefs::lemma_decl_facts_all(t, s, e, en0, en1, c, v);
    if v.len() > 0 {
        assert(v[v.len() - 1].end <= c);
    }
}

/// Without a graph, the declaration's values cost no more than `dv_cost`.
proof fn lemma_dv_cost_zero(n: nat, l: nat, t: nat, r: int, d: int, nv: int)
    requires
        r >= 0,
        d >= 0,
    ensures
        crate::dfltmeas::dmeas_bound(n, l, t, r, d) >= 0,
{
    reveal(crate::dfltmeas::dmeas_bound);
    assert((20 * clog(l) + 1128) * r >= 0) by (nonlinear_arith)
        requires
            r >= 0,
    ;
    assert(2 * (clog(l) + 1) * (5 * d) >= 0) by (nonlinear_arith)
        requires
            d >= 0,
    ;
}

/// What one declaration's values may cost: its scan, its graph and search, and each definition's
/// value.
pub open spec fn dv_cost(n: nat, l: nat, t: nat, r: int, d: int, nv: int, has: bool) -> int {
    3 * d + 4 + (if has {
        crate::dfltmeas::dmeas_bound(n, l, t, r, d)
    } else {
        0
    }) + 2 * (clog(l) + 1) * (5 * d) + 11 * d + 8 * nv
}

/// **The summary of each default value of the `AttlistDecl` `o[s..e]`** with the definitions `v`
/// (`attdefs::att_defs`), over the DTD as read before it (`dv_ok`); for a definition without a
/// value, a summary that means nothing. The declaration must pass No Recursion, which the
/// expansion stage has checked.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
#[allow(clippy::too_many_arguments)]
pub fn dv_root(
    o: &[u32],
    s: usize,
    e: usize,
    v: &[ADef],
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    c: (u128, u128, u128),
    Ghost(r): Ghost<DefaultRoot>,
    Ghost(en0): Ghost<int>,
    Ghost(en1): Ghost<int>,
    Ghost(cc): Ghost<int>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Vec<Sx>, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        decl_ok(o@, s as int, e as int, en0, en1, cc, v@),
        r.0 == o@.subrange(0, s as int),
        r.3 == o@.subrange(s as int, e as int),
        pruvo_xml_spec::attlist::p_attlist_decl()(r.3),
        root_says(6, r),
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
        res.0@.len() == v@.len(),
        forall|q: int| 0 <= q < v@.len() ==> dv_ok(o@, #[trigger] v@[q], r.0, res.0@[q], c),
        res.1@ <= dv_cost(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), e - s, v@.len() as int, root_has_refs(r)),
{
    hide(decl_ok);
    hide(def_ok);
    hide(crate::dfltmeas::dmeas_bound);
    hide(attlist_default_refs);
    hide(ge_ok_s);
    hide(gpos_ok);
    hide(tree_at);
    hide(decls);
    hide(crate::getab::ge_ok);
    hide(crate::atroots::att_at);
    hide(dv_ok);
    hide(dv0_ok);
    hide(scan);
    let d = slice_subrange(o, s, e);
    let (sp, Ghost(c0)) = scan_p(d, ScX::Tag, false);
    let ghost ns = spans_view(d@, sp@);
    proof {
        assert(sc_view(ScX::Tag, d@, 0) == Sc::Tag);
        assert(d@ =~= r.3);
        lemma_attlist_default_refs_scan();
        assert(attlist_default_refs()(r.3, ns)) by {
            reveal(attlist_default_refs);
        }
        assert(root_ok(6, r.0, ns));
        assert(e as int - s as int >= 0);
        crate::dfltall::lemma_rw_nonneg(ro, ro.len() as int);
    }
    let mut out: Vec<Sx> = Vec::new();
    let mut q: usize = 0;
    let ghost mut cost: int = c0 as int + 1;
    if sp.is_empty() {
        while q < v.len()
            invariant
                decl_ok(o@, s as int, e as int, en0, en1, cc, v@),
                d@ == o@.subrange(s as int, e as int),
                ns == scan(false, Sc::Tag, d@).1,
                ns.len() == 0,
                caps_ok(c),
                q <= v@.len(),
                out@.len() == q,
                forall|q2: int| 0 <= q2 < q ==> dv_ok(o@, #[trigger] v@[q2], r.0, out@[q2], c),
                en1 <= dpos(v@, en1, q as int),
                cost - (c0 + 1) <= defs_cost(0, dpos(v@, en1, q as int) - en1, q as int),
                cost >= 0,
                c0 <= 3 * (e - s) + 1,
            decreases v@.len() - q,
        {
            let x = v[q];
            let ghost k0 = cost;
            proof {
                crate::dvrefs::lemma_decl_facts_pub(o@, s as int, e as int, en0, en1, cc, v@);
                assert(def_ok(o@, x));
            }
            let (ov, Ghost(cv0)) = def_value(o, x);
            let sx: Sx = match ov {
                Some(vs) => {
                    let ghost val = o@.subrange(vs as int, x.end as int);
                    proof {
                        lemma_value_trace(o@, x, vs as int);
                        crate::dvrefs::lemma_value_refs_in(o@, s as int, e as int, en0, en1, cc, v@, q as int, vs as int);
                        let (a, b) = choose|a: Seq<RefT>, b: Seq<RefT>|
                            scan(false, Sc::Tag, o@.subrange(s as int, e as int)).1 == a + scan(false, Sc::Tag, val).1 + b;
                        assert(scan(false, Sc::Tag, val).1.len() == 0);
                        assert(scan(false, Sc::Tag, val).1 =~= Seq::<RefT>::empty());
                        reveal(def_ok);
                        assert(val.len() >= 2);
                        lemma_no_refs(r.0, val, c);
                    }
                    let z = shift_size(Some((0, 0, 0)), x.end - vs - 1, c);
                    proof {
                        cost = cost + cv0 + 1;
                    }
                    proof {
                        assert(sv(Some((0u128, 0u128, 0u128))) == Some((0nat, 0nat, 0nat)));
                        assert forall|vs2: int| #[trigger] val_at(o@, x, vs2) implies summ_ok(dm_p(r.0, o@.subrange(vs2, x.end as int)), sv(z), cv(c))
                            && le_c(sv(z), cv(c)) by {
                            crate::attdefs::lemma_val_unique(o@, x, vs as int, vs2);
                        }
                        reveal(dv0_ok);
                    }
                    z
                },
                None => {
                    proof {
                        assert forall|vs2: int| #[trigger] val_at(o@, x, vs2) implies false by {}
                        reveal(dv0_ok);
                        cost = cost + cv0 + 1;
                    }
                    Some((0, 0, 0))
                },
            };
            proof {
                assert(x.ns <= x.ne) by {
                    reveal(def_ok);
                }
            }
            let sx = name_shift(o, x, Ghost(r.0), sx, c);
            out.push(sx);
            proof {
                // `name_shift`, the push and the iteration.
                cost = cost + 3;
                crate::dvrefs::lemma_decl_facts_pub(o@, s as int, e as int, en0, en1, cc, v@);
                lemma_dpos_next(o@, s as int, e as int, en0, en1, cc, v@, q as int);
                lemma_defs_step(0, dpos(v@, en1, q as int) - en1, q as int, x.end - x.start, 0, k0 - (c0 + 1), cv0 as int, 1);
            }
            q += 1;
        }
        proof {
            lemma_dpos_end(o@, s as int, e as int, en0, en1, cc, v@);
            lemma_defs_mono(0, clog(lens(tv)) as int, dpos(v@, en1, v@.len() as int) - en1, e - s, v@.len() as int);
            lemma_dv_cost_zero(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), e - s, v@.len() as int);
            assert(!root_has_refs(r)) by {
                if root_has_refs(r) {
                    let ns2 = choose|ns2: Seq<RefT>| #[trigger] attlist_default_refs()(r.3, ns2) && ns2.len() > 0;
                    crate::dfltall::lemma_one_trace(r.3, ns, ns2);
                }
            }
            let dd = e - s;
            let nv = v@.len() as int;
            let cl = clog(lens(tv)) as int;
            assert(cost <= c0 + 1 + defs_cost(0, dpos(v@, en1, nv) - en1, nv));
            assert(cost <= 3 * dd + 2 + 2 * (cl + 1) * (5 * dd) + 11 * dd + 8 * nv);
            assert(2 * (cl + 1) * (5 * dd) == 2 * (clog(lens(tv)) + 1) * (5 * dd));
            assert(cost <= dv_cost(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), dd, nv, root_has_refs(r)));
        }
        return (out, Ghost(cost as nat));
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
    let (roots, _, Ghost(c2)) = span_nodes(d, &sp, &rg.gn.names, rg.gn.ids.as_slice(), &rg.g, Ghost(y));
    proof {
        reveal(path_ctx);
        assert forall|t: int| 0 <= t < roots@.len() implies (#[trigger] roots@[t] as int) < rg.gr.adj@.len() by {}
    }
    let (marks, Ghost(c3)) = reach_marks(rg.gr.adj.as_slice(), roots.as_slice());
    proof {
        crate::norec::lemma_marks_closed(rg.gr.adj@, roots@, marks@);
    }
    let (ord0, Ghost(c4)) = crate::cycles::topo_order(rg.gr.adj.as_slice(), marks.as_slice());
    let ord = match ord0 {
        Some(ord) => ord,
        None => {
            proof {
                crate::attonly::lemma_attlist_att();
                assert(forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ns[k]).0) by {
                    reveal(attlist_default_refs);
                }
                assert(crate::norec::nr_ctx(&rg.gr, rg.rts@, &rg.g, y, bs, ns, roots@, marks@)) by {
                    reveal(crate::norec::nr_ctx);
                }
                crate::dfltchecks::lemma_att_norec(&rg.gr, rg.rts@, &rg.g, y, bs, ns, roots@, marks@);
                assert(false);
            }
            return (out, Ghost(0));
        },
    };
    let (sm, Ghost(f), Ghost(c5)) = summaries(
        &rg.gr,
        rg.rts.as_slice(),
        &rg.gn.names,
        rg.gn.ids.as_slice(),
        &rg.g,
        &ord,
        c,
        Ghost(y),
        Ghost(bs),
        Ghost(marks@),
    );
    let ghost base: int = (c0 + 1 + c1 + c2 + c3 + c4 + c5 + 1) as int;
    proof {
        cost = base;
    }
    while q < v.len()
        invariant
            decl_ok(o@, s as int, e as int, en0, en1, cc, v@),
            s <= e <= o@.len(),
            y == o@.subrange(0, s as int),
            y == r.0,
            d@ == o@.subrange(s as int, e as int),
            ns == scan(false, Sc::Tag, d@).1,
            caps_ok(c),
            path_ctx(&rg.gr, rg.rts@, &rg.g, y, bs),
            names_ok(&rg.gn.names, rg.gn.ids@, &rg.g, y),
            sums_at(y, &rg.g, ord@, sm@, c, ord@.len() as int, f),
            f >= 1,
            crate::cycles::topo_ok(rg.gr.adj@, marks@, ord@),
            rg.gr.adj@.len() == 2 * rg.g.gnm@.len(),
            marks@.len() == rg.gr.adj@.len(),
            forall|w: int| 0 <= w < rg.gr.adj@.len() ==> (#[trigger] marks@[w] <==> reach_from(rg.gr.adj@, roots@, w)),
            edges_ok(roots@, ns, &rg.g),
            q <= v@.len(),
            out@.len() == q,
            forall|q2: int| 0 <= q2 < q ==> dv_ok(o@, #[trigger] v@[q2], r.0, out@[q2], c),
            en1 <= dpos(v@, en1, q as int),
            cost - base <= defs_cost(clog(rg.gn.names.v@.len() as nat) as int, dpos(v@, en1, q as int) - en1, q as int),
            cost >= 0,
            base >= 0,
        decreases v@.len() - q,
    {
        let x = v[q];
        let ghost k0 = cost;
        let ghost mut lv: int = 0;
        let ghost mut cz0: int = 1;
        proof {
            crate::dvrefs::lemma_decl_facts_pub(o@, s as int, e as int, en0, en1, cc, v@);
            assert(def_ok(o@, x));
        }
        let (ov, Ghost(cv0)) = def_value(o, x);
        let sx: Sx = match ov {
            Some(vs) => {
                proof {
                    reveal(def_ok);
                }
                let val = slice_subrange(o, vs, x.end);
                proof {
                    lemma_value_trace(o@, x, vs as int);
                    crate::dvrefs::lemma_value_refs_in(o@, s as int, e as int, en0, en1, cc, v@, q as int, vs as int);
                    assert(val@ == o@.subrange(vs as int, x.end as int));
                }
                let (z, Ghost(cz)) = value_meas(
                    val,
                    &rg.gr,
                    rg.rts.as_slice(),
                    &rg.gn.names,
                    rg.gn.ids.as_slice(),
                    &rg.g,
                    sm.as_slice(),
                    c,
                    Ghost(y),
                    Ghost(bs),
                    Ghost(f),
                    Ghost(marks@),
                    Ghost(ord@),
                    Ghost(ns),
                    Ghost(roots@),
                );
                proof {
                    assert forall|vs2: int| #[trigger] val_at(o@, x, vs2) implies summ_ok(dm_p(r.0, o@.subrange(vs2, x.end as int)), sv(z), cv(c))
                        && le_c(sv(z), cv(c)) by {
                        crate::attdefs::lemma_val_unique(o@, x, vs as int, vs2);
                    }
                    reveal(dv0_ok);
                    lv = x.end - vs;
                    cz0 = cz as int;
                    cost = cost + cv0 + cz;
                }
                z
            },
            None => {
                proof {
                    assert forall|vs2: int| #[trigger] val_at(o@, x, vs2) implies false by {}
                    reveal(dv0_ok);
                    cost = cost + cv0 + 1;
                }
                Some((0, 0, 0))
            },
        };
        proof {
            assert(x.ns <= x.ne) by {
                reveal(def_ok);
            }
        }
        let sx = name_shift(o, x, Ghost(r.0), sx, c);
        out.push(sx);
        proof {
            // `name_shift`, the push and the iteration.
            cost = cost + 3;
            lemma_dpos_next(o@, s as int, e as int, en0, en1, cc, v@, q as int);
            assert(0 <= lv <= x.end - x.start);
            lemma_defs_step(
                clog(rg.gn.names.v@.len() as nat) as int,
                dpos(v@, en1, q as int) - en1,
                q as int,
                x.end - x.start,
                lv,
                k0 - base,
                cv0 as int,
                cz0,
            );
        }
        q += 1;
    }
    proof {
        let n = gb.gnm@.len() as int;
        let w = rw(rg.rts@, rg.rts@.len() as int);
        let lg = clog(rg.gn.names.v@.len() as nat) as int;
        let dd = e - s;
        let nv = v@.len() as int;
        let cl = clog(lens(tv)) as int;
        crate::dfltall::lemma_rw_nonneg(rg.rts@, rg.rts@.len() as int);
        assert(forall|i: int| 0 <= i < rg.rts@.len() ==> #[trigger] rt_ok(rg.rts@, &rg.g, y, i)) by {
            reveal(path_ctx);
        }
        crate::dfltall::lemma_rts_mask(rg.rts@, ro, &rg.g, gb, o@, s as int, e as int);
        assert(c3 <= 4 * (2 * n) + sp@.len() + 2 * w + 1);
        assert(c4 <= 7 * (2 * n) + 2 * w + 1);
        assert(ord@.len() <= 2 * n) by {
            reveal(crate::cycles::topo_ok);
        }
        crate::measures::lemma_mr_parts(sp@, dd, n, w, lg, c2 as int, c3 as int, c4 as int, c5 as int, 0, ord@.len() as int);
        crate::dfltmeas::lemma_dmeas_cost(&rg, gb.gnm@.len() as nat, tv, rw(ro, ro.len() as int), dd, c1 as int, (c2 + c3 + c4 + c5 + 1) as int);
        lemma_dpos_end(o@, s as int, e as int, en0, en1, cc, v@);
        crate::sortnames::lemma_clog_mono(rg.gn.names.v@.len() as nat, lens(tv));
        lemma_defs_mono(lg, cl, dpos(v@, en1, nv) - en1, dd, nv);
        assert(2 * (cl + 1) * (5 * dd) == 2 * (clog(lens(tv)) + 1) * (5 * dd));
        assert(root_has_refs(r)) by {
            assert(attlist_default_refs()(r.3, ns) && ns.len() > 0);
        }
        assert(cost <= dv_cost(gb.gnm@.len() as nat, lens(tv), tv.len(), rw(ro, ro.len() as int), dd, nv, root_has_refs(r)));
    }
    (out, Ghost(cost as nat))
}

} // verus!
