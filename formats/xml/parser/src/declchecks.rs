//! WFC Entity Declared on the references the document element reaches (decision 0018, step 5d;
//! decision 0020; `expansion::entities_declared`, its document-element part): every reference the
//! element reaches through the replacement texts of the internal subset's own declarations names
//! an entity the subset declares, or a predefined one. The graph is built over the table of the
//! subset as written (`rawtab`); the check reads the element's references and those of the
//! replacement texts of the nodes the search marks, against the sorted list of declared names.
//!
//! The result is that statement alone. The WFC applies only where the prolog is one of
//! `entities::prolog_declaring`'s (no external subset and no parameter-entity reference, or
//! `standalone='yes'`); that exemption is applied where the results are put together into the
//! outcome of expansion, not here.

#[cfg(verus_only)]
use crate::atts::att_name;
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
use crate::bind::Tree;
#[cfg(verus_only)]
use crate::docroots::{lemma_bound_entry, lemma_doc_reach, root_reach};
#[cfg(verus_only)]
use crate::dtree::info_ok;
#[cfg(verus_only)]
use crate::dtree::lens;
#[cfg(verus_only)]
use crate::entdecl::in_list;
use crate::entdecl::{find_pos, is_predef};
#[cfg(verus_only)]
use crate::gebinds::{ge_bound, ge_declares};
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::gerts::{GeNames, ge_names, ge_rts};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::ge_ok_s;
use crate::rawtab::raw_table;
#[cfg(verus_only)]
use crate::rawtab::{lemma_raw_declared, lemma_raw_rt, lemma_same_paths, raw_ok, root_ok};
use crate::reach::reach_marks;
use crate::rgraph::RGraph;
use crate::rgraph::build_graph;
#[cfg(verus_only)]
pub use crate::rgraph::dn;
#[cfg(verus_only)]
use crate::rgraph::esum;
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, graph_at, lemma_refs_unique, lemma_rt_of, node, path_ctx, rw};
#[cfg(verus_only)]
use crate::rgraph::{miss_ok, refs_dn};
use crate::rtrefs::Spans;
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::sort_bound;
#[cfg(verus_only)]
use crate::sortnames::{clog, sorted_perm, spans_ok};
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::declared_names;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::ge_decl_def;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::predefined_entity;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::element_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{ref_edge, ref_path, rt_of, rt_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::atoms;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{graph_ok, reach_from};
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::lemma_refs_scan;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Every reference of the spans `sp` of `r` names a declared or predefined entity: a lookup per
/// reference, and the test for a predefined name.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn refs_declared(r: &[u32], sp: &Spans, nl: &Names) -> (res: (bool, Ghost<nat>))
    requires
        sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
        spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
        forall|k: int| 0 <= k < sp@.len() ==> (#[trigger] sp@[k]).1 <= sp@[k].2 <= r@.len(),
    ensures
        res.0 == forall|k: int| 0 <= k < sp@.len() ==> dn(nl, #[trigger] spans_view(r@, sp@)[k].1),
        res.1@ <= (clog(nl.v@.len() as nat) + 1) * (ssum(sp@) + 4 * sp@.len()) + 3 * sp@.len() + 1,
{
    let ghost ns = spans_view(r@, sp@);
    let ghost lg = clog(nl.v@.len() as nat);
    let ghost mut cost: int = 0;
    let mut k: usize = 0;
    while k < sp.len()
        invariant
            sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
            spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
            forall|k2: int| 0 <= k2 < sp@.len() ==> (#[trigger] sp@[k2]).1 <= sp@[k2].2 <= r@.len(),
            ns == spans_view(r@, sp@),
            lg == clog(nl.v@.len() as nat),
            k <= sp@.len(),
            forall|q: int| 0 <= q < k ==> dn(nl, #[trigger] ns[q].1),
            0 <= cost <= (lg + 1) * (ssum(sp@.subrange(0, k as int)) + 4 * k) + 3 * k,
        decreases sp@.len() - k,
    {
        let (_, s, e) = sp[k];
        proof {
            assert(sp@[k as int].1 <= sp@[k as int].2 <= r@.len());
        }
        let (p, Ghost(c1)) = find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), r, s, e);
        // Only a name not found is read again.
        let pd = p.is_none() && is_predef(r, s, e);
        proof {
            assert(ns[k as int].1 == r@.subrange(s as int, e as int));
            let p0 = sp@.subrange(0, k as int);
            let p1 = sp@.subrange(0, k + 1);
            assert(p1.drop_last() =~= p0);
            assert(p1.last() == sp@[k as int]);
            assert(ssum(p1) == ssum(p0) + (e - s));
            assert((lg + 1) * (ssum(p0) + 4 * k) + (lg + 1) * (e - s + 4) == (lg + 1) * (ssum(p1) + 4 * (k + 1))) by (nonlinear_arith)
                requires
                    ssum(p1) == ssum(p0) + (e - s),
            ;
            // The iteration with its lookup, and the leaf `is_predef`.
            cost = cost + c1 + 2;
        }
        if p.is_none() && !pd {
            proof {
                assert(!dn(nl, ns[k as int].1));
                let p1 = sp@.subrange(0, k + 1);
                crate::rtchecks::lemma_ssum_prefix(sp@, k + 1);
                assert((lg + 1) * (ssum(p1) + 4 * (k + 1)) <= (lg + 1) * (ssum(sp@) + 4 * sp@.len())) by (nonlinear_arith)
                    requires
                        ssum(p1) <= ssum(sp@),
                        k + 1 <= sp@.len(),
                        lg >= 0,
                ;
            }
            return (false, Ghost((cost + 1) as nat));
        }
        k += 1;
    }
    proof {
        assert(sp@.subrange(0, sp@.len() as int) =~= sp@);
    }
    (true, Ghost((cost + 1) as nat))
}

/// As `refs_declared`, from the references' lookups `rs` (`rgraph::rs_ok`) already made: the test
/// for a predefined name only, where a reference's name is not in `nl`.
#[verifier::spinoff_prover]
#[allow(unused_variables)] // `nl` is read by the contract and the proofs only
pub fn refs_declared_rs(r: &[u32], sp: &Spans, nl: &Names, rs: &[Option<usize>]) -> (res: (bool, Ghost<nat>))
    requires
        forall|k: int| 0 <= k < sp@.len() ==> (#[trigger] sp@[k]).1 <= sp@[k].2 <= r@.len(),
        crate::rgraph::rs_ok(nl, r@, sp@, rs@),
    ensures
        res.0 == forall|k: int| 0 <= k < sp@.len() ==> dn(nl, #[trigger] spans_view(r@, sp@)[k].1),
        res.1@ <= 3 * sp@.len() + 1,
        res.1@ <= (clog(nl.v@.len() as nat) + 1) * (ssum(sp@) + 4 * sp@.len()) + 3 * sp@.len() + 1,
{
    let ghost ns = spans_view(r@, sp@);
    let mut k: usize = 0;
    while k < sp.len()
        invariant
            forall|k2: int| 0 <= k2 < sp@.len() ==> (#[trigger] sp@[k2]).1 <= sp@[k2].2 <= r@.len(),
            crate::rgraph::rs_ok(nl, r@, sp@, rs@),
            ns == spans_view(r@, sp@),
            k <= sp@.len(),
            forall|q: int| 0 <= q < k ==> dn(nl, #[trigger] ns[q].1),
        decreases sp@.len() - k,
    {
        let (_, s, e) = sp[k];
        proof {
            assert(sp@[k as int].1 <= sp@[k as int].2 <= r@.len());
            assert(ns[k as int].1 == r@.subrange(s as int, e as int));
        }
        let found = rs[k].is_some();
        // Only a name not found is read again.
        let pd = !found && is_predef(r, s, e);
        proof {
            match rs@[k as int] {
                Some(x) => {
                    assert(att_name(nl.u@, nl.v@[x as int]) == ns[k as int].1);
                    assert(in_list(nl.u@, nl.v@, ns[k as int].1));
                },
                None => {},
            }
        }
        if !found && !pd {
            proof {
                assert(!dn(nl, ns[k as int].1));
            }
            proof {
                let lg = clog(nl.v@.len() as nat);
                crate::rtchecks::lemma_ssum_prefix(sp@, 0);
                assert(sp@.subrange(0, 0) =~= Seq::<(bool, usize, usize)>::empty());
                assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) >= 0) by (nonlinear_arith)
                    requires
                        ssum(sp@) >= 0,
                        lg >= 0,
                ;
            }
            // This iteration counted too.
            return (false, Ghost((3 * (k + 1) + 1) as nat));
        }
        k += 1;
    }
    proof {
        let lg = clog(nl.v@.len() as nat);
        crate::rtchecks::lemma_ssum_prefix(sp@, 0);
        assert(sp@.subrange(0, 0) =~= Seq::<(bool, usize, usize)>::empty());
        assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) >= 0) by (nonlinear_arith)
            requires
                ssum(sp@) >= 0,
                lg >= 0,
        ;
    }
    (true, Ghost((3 * sp.len() + 1) as nat))
}

// --- Paths, at their last edge ------------------------------------------------------------------------

/// A path followed by an edge is a path one longer.
pub proof fn lemma_path_snoc(x: Seq<u32>, a: bool, n: Seq<u32>, a2: bool, n2: Seq<u32>, b: bool, m: Seq<u32>, k: nat)
    requires
        ref_path(x, a, n, a2, n2, k),
        ref_edge(x, a2, n2, b, m),
    ensures
        ref_path(x, a, n, b, m, k + 1),
    decreases k,
{
    if k <= 1 {
        assert(ref_edge(x, a, n, a2, n2));
        assert(ref_path(x, a2, n2, b, m, 1));
    } else {
        let (a3, n3) = choose|a3: bool, n3: Seq<u32>| ref_edge(x, a, n, a3, n3) && ref_path(x, a3, n3, a2, n2, (k - 1) as nat);
        lemma_path_snoc(x, a3, n3, a2, n2, b, m, (k - 1) as nat);
        assert(ref_edge(x, a, n, a3, n3) && ref_path(x, a3, n3, b, m, k));
    }
}

/// A path ends with an edge from its start or from a place the path reaches.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_path_last(x: Seq<u32>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>, k: nat) -> (r: (bool, Seq<u32>))
    requires
        ref_path(x, a, n, b, m, k),
    ensures
        ref_edge(x, r.0, r.1, b, m),
        (r.0, r.1) == (a, n) || exists|kk: nat| ref_path(x, a, n, r.0, r.1, kk),
    decreases k,
{
    hide(ref_edge);
    if k <= 1 {
        (a, n)
    } else {
        let (a3, n3) = choose|a3: bool, n3: Seq<u32>| ref_edge(x, a, n, a3, n3) && ref_path(x, a3, n3, b, m, (k - 1) as nat);
        let r = lemma_path_last(x, a3, n3, b, m, (k - 1) as nat);
        if (r.0, r.1) == (a3, n3) {
            assert(ref_path(x, a, n, a3, n3, 1));
        } else {
            let kk = choose|kk: nat| ref_path(x, a3, n3, r.0, r.1, kk);
            assert(kk >= 1) by {
                if kk == 0 {
                    assert(!ref_path(x, a3, n3, r.0, r.1, 0));
                }
            }
            assert(ref_path(x, a, n, r.0, r.1, kk + 1));
        }
        r
    }
}

/// The weight of the table grows with its entries.
pub proof fn lemma_rw_mono(rts: Seq<Option<Vec<u32>>>, a: int, b: int)
    requires
        0 <= a <= b <= rts.len(),
    ensures
        rw(rts, a) <= rw(rts, b),
    decreases b - a,
{
    if a < b {
        lemma_rw_mono(rts, a, b - 1);
        crate::rtchecks::lemma_rw_step(rts, b - 1);
    }
}

// --- The marked nodes ---------------------------------------------------------------------------------

/// The references of every marked node's replacement text, read in its context, are declared or
/// predefined.
pub open spec fn nodes_declared(rts: Seq<Option<Vec<u32>>>, marks: Seq<bool>, nl: &Names) -> bool {
    forall|j: int, b: bool, ns: Seq<RefT>, k: int|
        0 <= j < rts.len() && #[trigger] marks[node(j, b)] && rts[j] is Some && #[trigger] rt_refs(b, rts[j]->Some_0@, ns) && 0 <= k
            < ns.len() ==> dn(nl, #[trigger] ns[k].1)
}

/// Whether `nodes_declared`: whether no marked node is one that building the graph listed for a name
/// neither declared nor predefined (`RGraph::miss`). A step per listed node.
#[verifier::spinoff_prover]
#[allow(unused_variables)] // `rts` and `nl` are read by the contract and the proofs only
pub fn nodes_declared_x(miss: &[usize], rts: &[Option<Vec<u32>>], marks: &[bool], nl: &Names) -> (res: (bool, Ghost<nat>))
    requires
        marks@.len() == 2 * rts@.len(),
        miss_ok(miss@, rts@, nl, rts@.len() as int),
    ensures
        res.0 == nodes_declared(rts@, marks@, nl),
        res.1@ <= 2 * rw(rts@, rts@.len() as int) + 1,
{
    let m = miss.len();
    // So that the proof knows that a node's number fits.
    let _nodes = marks.len();
    proof {
        reveal(miss_ok);
    }
    let mut t: usize = 0;
    while t < m
        invariant
            m == miss@.len(),
            m <= 2 * rw(rts@, rts@.len() as int),
            t <= m,
            marks@.len() == 2 * rts@.len(),
            marks@.len() <= usize::MAX,
            miss_ok(miss@, rts@, nl, rts@.len() as int),
            forall|u: int| 0 <= u < m ==> (#[trigger] miss@[u]) < 2 * rts@.len(),
            forall|u: int| 0 <= u < t ==> !marks@[#[trigger] miss@[u] as int],
        decreases m - t,
    {
        let v = miss[t];
        if marks[v] {
            proof {
                let j = (v / 2) as int;
                let b = v % 2 == 1;
                assert(node(j, b) == v);
                assert(miss@.contains(node(j, b) as usize));
                assert(crate::rgraph::miss_node(miss@, rts@, nl, j, b)) by {
                    reveal(miss_ok);
                }
                assert(!refs_dn(b, rts@[j]->Some_0@, nl));
                assert(!nodes_declared(rts@, marks@, nl));
            }
            return (false, Ghost((t + 1) as nat));
        }
        t += 1;
    }
    proof {
        assert forall|j: int, b: bool, ns: Seq<RefT>, k: int|
            0 <= j < rts@.len() && #[trigger] marks@[node(j, b)] && rts@[j] is Some && #[trigger] rt_refs(b, rts@[j]->Some_0@, ns) && 0 <= k
                < ns.len() implies dn(nl, #[trigger] ns[k].1) by {
            assert(crate::rgraph::miss_node(miss@, rts@, nl, j, b)) by {
                reveal(miss_ok);
            }
            if miss@.contains(node(j, b) as usize) {
                let u = choose|u: int| 0 <= u < miss@.len() && miss@[u] == node(j, b) as usize;
                assert(0 <= node(j, b) < marks@.len() <= usize::MAX);
                assert(miss@[u] as int == node(j, b));
                assert(!marks@[miss@[u] as int]);
                assert(false);
            }
            assert(refs_dn(b, rts@[j]->Some_0@, nl));
        }
    }
    (true, Ghost((m + 1) as nat))
}

/// Every reference the document element reaches names a declared or predefined entity.
pub open spec fn all_declared(o: Seq<u32>, ns: Seq<RefT>, nl: &Names) -> bool {
    forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) ==> dn(nl, n)
}

/// **The element's references and the marked nodes' decide `all_declared`**, when the marks are the
/// search's from the element's references.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_all_declared(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
    nl: &Names,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        edges_ok(roots, ns, g),
        marks.len() == 2 * rts.len(),
        forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> reach_from(gr.adj@, roots, v)),
    ensures
        ((forall|k: int| 0 <= k < ns.len() ==> dn(nl, #[trigger] ns[k].1)) && nodes_declared(rts, marks, nl)) == all_declared(o, ns, nl),
{
    hide(ref_path);
    hide(ref_edge);
    hide(graph_at);
    if (forall|k: int| 0 <= k < ns.len() ==> dn(nl, #[trigger] ns[k].1)) && nodes_declared(rts, marks, nl) {
        assert forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) implies dn(nl, n) by {
            let k = choose|k: int|
                0 <= k < ns.len() && (#[trigger] ns[k] == (a, n) || exists|kk: nat| ref_path(o, ns[k].0, ns[k].1, a, n, kk));
            if ns[k] == (a, n) {
                assert(dn(nl, ns[k].1));
            } else {
                let kk = choose|kk: nat| ref_path(o, ns[k].0, ns[k].1, a, n, kk);
                let (a2, n2) = lemma_path_last(o, ns[k].0, ns[k].1, a, n, kk);
                assert(root_reach(o, ns, a2, n2));
                reveal(ref_edge);
                let (r, ns2, k2) = choose|r: Seq<u32>, ns2: Seq<RefT>, k2: int|
                    rt_of(o, n2, r) && #[trigger] rt_refs(a2, r, ns2) && 0 <= k2 < ns2.len() && #[trigger] ns2[k2] == (a, n);
                crate::rtchecks::lemma_rt_declared(o, bs, n2, r);
                let j = lemma_bound_entry(g, o, n2);
                lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, a2);
                assert(rt_ok(rts, g, o, j));
                lemma_rt_of(rts, g, o, bs, j, r);
                assert(reach_from(gr.adj@, roots, node(j, a2)));
                assert(0 <= node(j, a2) < 2 * rts.len());
                assert(marks[node(j, a2)]);
                assert(rts[j] is Some && rts[j]->Some_0@ == r);
                assert(rt_refs(a2, rts[j]->Some_0@, ns2));
                assert(dn(nl, ns2[k2].1));
                assert(ns2[k2].1 == n);
            }
        }
    }
    if all_declared(o, ns, nl) {
        assert forall|k: int| 0 <= k < ns.len() implies dn(nl, #[trigger] ns[k].1) by {
            assert(root_reach(o, ns, ns[k].0, ns[k].1));
        }
        assert forall|j: int, b: bool, ns2: Seq<RefT>, k: int|
            0 <= j < rts.len() && #[trigger] marks[node(j, b)] && rts[j] is Some && #[trigger] rt_refs(b, rts[j]->Some_0@, ns2) && 0 <= k
                < ns2.len() implies dn(nl, #[trigger] ns2[k].1) by {
            let r = rts[j]->Some_0@;
            assert(rt_ok(rts, g, o, j));
            lemma_rt_of(rts, g, o, bs, j, r);
            crate::rtchecks::lemma_rt_declared(o, bs, g.gnm@[j], r);
            assert(g.gk@[j] != NONE);
            lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, b);
            assert(root_reach(o, ns, b, g.gnm@[j]));
            assert(ref_edge(o, b, g.gnm@[j], ns2[k].0, ns2[k].1)) by {
                reveal(ref_edge);
            }
            let k0 = choose|k0: int|
                0 <= k0 < ns.len() && (#[trigger] ns[k0] == (b, g.gnm@[j]) || exists|kk: nat| ref_path(o, ns[k0].0, ns[k0].1, b, g.gnm@[j], kk));
            if ns[k0] == (b, g.gnm@[j]) {
                assert(ref_path(o, ns[k0].0, ns[k0].1, ns2[k].0, ns2[k].1, 1)) by {
                    reveal(ref_path);
                }
            } else {
                let kk = choose|kk: nat| ref_path(o, ns[k0].0, ns[k0].1, b, g.gnm@[j], kk);
                lemma_path_snoc(o, ns[k0].0, ns[k0].1, b, g.gnm@[j], ns2[k].0, ns2[k].1, kk);
            }
            assert(root_reach(o, ns, ns2[k].0, ns2[k].1));
        }
    }
}

/// The element's references reach over the subset as written what they reach over `x1`.
proof fn lemma_reach_eq(tr: &Tree, g: &GeTab, x1: Seq<u32>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, ns: Seq<RefT>)
    requires
        raw_ok(tr, g, x1, gnm, tv),
    ensures
        forall|a: bool, m: Seq<u32>| #[trigger] root_reach(tv[0], ns, a, m) == root_reach(x1, ns, a, m),
{
    lemma_raw_rt(tr, g, x1, gnm, tv);
    let x0 = tv[0];
    assert forall|a: bool, m: Seq<u32>| #[trigger] root_reach(x0, ns, a, m) == root_reach(x1, ns, a, m) by {
        lemma_reach_eq1(x0, x1, ns, a, m);
        lemma_reach_eq1(x1, x0, ns, a, m);
    }
}

/// One direction of `lemma_reach_eq`.
proof fn lemma_reach_eq1(x: Seq<u32>, y: Seq<u32>, ns: Seq<RefT>, a: bool, m: Seq<u32>)
    requires
        forall|n2: Seq<u32>, r: Seq<u32>| #[trigger] rt_of(x, n2, r) == rt_of(y, n2, r),
    ensures
        root_reach(x, ns, a, m) ==> root_reach(y, ns, a, m),
{
    if !root_reach(x, ns, a, m) {
        return;
    }
    let k = choose|k: int| 0 <= k < ns.len() && (#[trigger] ns[k] == (a, m) || exists|kk: nat| ref_path(x, ns[k].0, ns[k].1, a, m, kk));
    if ns[k] != (a, m) {
        let kk = choose|kk: nat| ref_path(x, ns[k].0, ns[k].1, a, m, kk);
        lemma_same_paths(x, y, ns[k].0, ns[k].1, a, m, kk);
    }
}

/// The names the list of `x1`'s declared names allows are those WFC Entity Declared allows.
proof fn lemma_dn_eq(tr: &Tree, g: &GeTab, x1: Seq<u32>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>, nl: &Names)
    requires
        raw_ok(tr, g, x1, gnm, tv),
        forall|m: Seq<u32>| #[trigger] in_list(nl.u@, nl.v@, m) == crate::gebinds::ge_declares(x1, m),
    ensures
        forall|m: Seq<u32>| #[trigger] declared_names(tv[0])(m) == dn(nl, m),
{
    assert forall|m: Seq<u32>| #[trigger] declared_names(tv[0])(m) == dn(nl, m) by {
        lemma_raw_declared(tr, g, x1, gnm, tv, m);
    }
}

// --- WFC Entity Declared from the document element ---------------------------------------------------

/// The tree as Bind leaves it: its texts, its nodes' descriptions, and its root the subset `tv[0]`,
/// tiled by its items, with the general-entity names numbered as `gnm`.
pub open spec fn tree_in(tr: &Tree, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    &&& root_ok(tr, gnm, tv)
    &&& tr.texts@.len() == tv.len()
    &&& forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k]
    &&& forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv)
    &&& gnm.len() < usize::MAX / 2
}

/// Every reference the document element's references `ns` reach through the internal subset
/// `x0`'s replacement texts names an entity `x0` declares, or a predefined one: the statement of
/// `expansion::entities_declared`, its document-element part, without the exemption of
/// `entities::prolog_declaring`.
pub open spec fn declared_all(x0: Seq<u32>, ns: Seq<RefT>) -> bool {
    forall|a: bool, m: Seq<u32>| #[trigger] root_reach(x0, ns, a, m) ==> declared_names(x0)(m)
}

/// `raw_cost` covers the table alone, and the comparison with the table of the DTD as read.
proof fn lemma_raw_cost_floor(tr: &Tree, n: nat, tv: Seq<Seq<u32>>, rg: &RawGraph)
    requires
        rw(rg.rts@, rg.rts@.len() as int) >= 0,
    ensures
        3 * n + tr.infos@[0].items@.len() + 1 <= raw_cost(tr, n, tv, rg),
{
    let w = rw(rg.rts@, rg.rts@.len() as int);
    let lg = clog(rg.gn.names.v@.len() as nat);
    assert((10 * lg + 1000) * w >= 0) by (nonlinear_arith)
        requires
            lg >= 0,
            w >= 0,
    ;
}

/// The graph over the subset as written: its table, its sorted names, its replacement texts and
/// the graph (`rgraph::build_graph`).
pub struct RawGraph {
    pub g: GeTab,
    pub gn: GeNames,
    pub rts: Vec<Option<Vec<u32>>>,
    pub gr: RGraph,
}

/// What `raw_graph` ensures of its graph `rg` over `x1`, the subset's own declarations, with `bs`
/// their split into declarations and white space.
pub open spec fn raw_graph_ok(tr: &Tree, rg: &RawGraph, x1: Seq<u32>, bs: Seq<int>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    &&& raw_ok(tr, &rg.g, x1, gnm, tv)
    &&& path_ctx(&rg.gr, rg.rts@, &rg.g, x1, bs)
    &&& crate::rgraph::names_ok(&rg.gn.names, rg.gn.ids@, &rg.g, x1)
    &&& rg.gr.adj@.len() == 2 * rg.rts@.len()
    &&& graph_ok(rg.gr.adj@)
    &&& esum(rg.gr.adj@, rg.gr.adj@.len() as int) <= 2 * rw(rg.rts@, rg.rts@.len() as int)
    &&& rg.rts@.len() == gnm.len()
    &&& rw(rg.rts@, rg.rts@.len() as int) <= lens(tv)
    &&& rg.gn.names.v@.len() <= lens(tv)
}

/// The cost of `raw_graph`: the table, the names and their sort, the replacement texts, and the graph.
pub open spec fn raw_cost(tr: &Tree, n: nat, tv: Seq<Seq<u32>>, rg: &RawGraph) -> int {
    11 * n + tr.infos@[0].items@.len() + 148 * lens(tv) + 2 * tv.len() + sort_bound(3 * lens(tv), lens(tv)) + (10 * clog(
        rg.gn.names.v@.len() as nat,
    ) + 1000) * rw(rg.rts@, rg.rts@.len() as int) + 10
}

/// Whether two tables over the same names hold the same declarations: at most `n + 1` steps.
fn same_tab(a: &GeTab, b: &GeTab, n: usize) -> (r: (bool, Ghost<nat>))
    requires
        a.gk@.len() == n,
        a.gq@.len() == n,
        b.gk@.len() == n,
        b.gq@.len() == n,
    ensures
        r.0 ==> a.gk@ == b.gk@ && a.gq@ == b.gq@,
        r.1@ <= n + 1,
{
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            a.gk@.len() == n,
            a.gq@.len() == n,
            b.gk@.len() == n,
            b.gq@.len() == n,
            forall|k: int| 0 <= k < i ==> a.gk@[k] == b.gk@[k] && a.gq@[k] == b.gq@[k],
        decreases n - i,
    {
        if a.gk[i] != b.gk[i] || a.gq[i] != b.gq[i] {
            return (false, Ghost((i + 1) as nat));
        }
        i += 1;
    }
    proof {
        assert(a.gk@ =~= b.gk@);
        assert(a.gq@ =~= b.gq@);
    }
    (true, Ghost((n + 1) as nat))
}

/// The graph over the DTD as read, as the stage before this one built it (`xresult::doc_graph`):
/// its table, names, replacement texts and graph.
pub struct GraphRef<'a> {
    pub g: &'a GeTab,
    pub gn: &'a GeNames,
    pub rts: &'a Vec<Option<Vec<u32>>>,
    pub gr: &'a RGraph,
}

/// What `doc_declared` needs of the graph over the DTD as read `o`, with `bs` its split into
/// declarations and white space.
pub open spec fn gref_ok(tr: &Tree, x: GraphRef<'_>, o: Seq<u32>, bs: Seq<int>, gnm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    &&& crate::getab::ge_ok(tr, x.g, o, tv)
    &&& x.g.gnm@ == gnm
    &&& path_ctx(x.gr, x.rts@, x.g, o, bs)
    &&& crate::rgraph::names_ok(&x.gn.names, x.gn.ids@, x.g, o)
    &&& esum(x.gr.adj@, x.gr.adj@.len() as int) <= 2 * rw(x.rts@, x.rts@.len() as int)
    &&& miss_ok(x.gr.miss@, x.rts@, &x.gn.names, x.rts@.len() as int)
    &&& rw(x.rts@, x.rts@.len() as int) <= lens(tv)
    &&& x.gn.names.v@.len() <= lens(tv)
}

/// **The graph over the DTD as read is the graph over the subset as written** when Bind bound every
/// entity to the subset's own declaration of it, as it does when no parameter entity declares one
/// first: a replacement text depends on the binding declaration alone, and the graph on those texts
/// and the names bound.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_same_graph(
    tr: &Tree,
    x: GraphRef<'_>,
    g: &GeTab,
    o: Seq<u32>,
    bo: Seq<int>,
    x1: Seq<u32>,
    bs: Seq<int>,
    gnm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
)
    requires
        gref_ok(tr, x, o, bo, gnm, tv),
        raw_ok(tr, g, x1, gnm, tv),
        atoms_ok(x1, bs),
        g.gk@ == x.g.gk@,
        g.gq@ == x.g.gq@,
    ensures
        path_ctx(x.gr, x.rts@, g, x1, bs),
        crate::rgraph::names_ok(&x.gn.names, x.gn.ids@, g, x1),
{
    hide(crate::gebinds::ge_bound);
    hide(ge_declares);
    hide(ge_decl_def);
    let rts = x.rts@;
    crate::rgraph::lemma_tab_ok(tr, g, x1, tv);
    assert(crate::rgraph::tab_ok(x.g, o));
    assert forall|i: int| 0 <= i < rts.len() implies #[trigger] rt_ok(rts, g, x1, i) by {
        assert(rt_ok(rts, x.g, o, i));
        assert forall|r: Seq<u32>| #[trigger] ge_bound(x1, gnm[i], crate::gerts::rt_def(r)) == (rts[i] is Some && rts[i]->Some_0@ == r) by {
            assert(ge_bound(o, gnm[i], crate::gerts::rt_def(r)) == (rts[i] is Some && rts[i]->Some_0@ == r));
            if g.gk@[i] == NONE {
                crate::gerts::lemma_no_rt(g, x1, i, tr, tv);
                crate::gerts::lemma_no_rt(x.g, o, i, tr, tv);
            }
        }
    }
    assert forall|i: int, a: bool| 0 <= i < rts.len() implies #[trigger] crate::rgraph::node_ok(x.gr, rts, g, i, a) by {
        assert(crate::rgraph::node_ok(x.gr, rts, x.g, i, a));
        assert forall|adj: Seq<usize>, ns: Seq<RefT>| edges_ok(adj, ns, x.g) implies #[trigger] edges_ok(adj, ns, g) by {}
        if rts[i] is Some && x.gr.ok@[node(i, a)] {
            let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(a, rts[i]->Some_0@, ns) && edges_ok(x.gr.adj@[node(i, a)]@, ns, x.g);
            assert(rt_refs(a, rts[i]->Some_0@, ns) && edges_ok(x.gr.adj@[node(i, a)]@, ns, g));
        }
    }
    let nl = &x.gn.names;
    assert forall|n: Seq<u32>| #[trigger] in_list(nl.u@, nl.v@, n) == ge_declares(x1, n) by {
        assert(in_list(nl.u@, nl.v@, n) == ge_declares(o, n));
        if ge_declares(o, n) {
            let j = choose|j: int| 0 <= j < gnm.len() && x.g.gnm@[j] == n;
            assert(x.g.gk@[j] != NONE);
            assert(g.gk@[j] != NONE);
        }
        if ge_declares(x1, n) {
            let j = choose|j: int| 0 <= j < gnm.len() && g.gnm@[j] == n;
            assert(g.gk@[j] != NONE);
            assert(x.g.gk@[j] != NONE);
        }
    }
}

/// The graph over the subset as written, from Bind's tree and the subset's table `g`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
#[allow(clippy::type_complexity)]
fn raw_graph(tr: &Tree, g: &GeTab, Ghost(x1): Ghost<Seq<u32>>, Ghost(gnm): Ghost<Seq<Seq<u32>>>, Ghost(tv): Ghost<Seq<Seq<u32>>>) -> (res: (
    (GeNames, Vec<Option<Vec<u32>>>, RGraph),
    Ghost<nat>,
))
    requires
        tree_in(tr, gnm, tv),
        raw_ok(tr, g, x1, gnm, tv),
    ensures
        ({
            let rg = RawGraph { g: *g, gn: res.0.0, rts: res.0.1, gr: res.0.2 };
            &&& forall|bs: Seq<int>| #[trigger] atoms_ok(x1, bs) ==> raw_graph_ok(tr, &rg, x1, bs, gnm, tv)
            &&& miss_ok(rg.gr.miss@, rg.rts@, &rg.gn.names, rg.rts@.len() as int)
            &&& res.1@ + 3 * gnm.len() + tr.infos@[0].items@.len() + 1 <= raw_cost(tr, gnm.len(), tv, &rg)
        }),
{
    hide(info_ok);
    hide(graph_at);
    hide(rt_ok);
    hide(raw_ok);
    hide(ge_ok_s);
    proof {
        assert(g.gnm@ == gnm && crate::getab::ge_ok(tr, g, x1, tv)) by {
            reveal(raw_ok);
        }
        crate::rgraph::lemma_tab_ok(tr, g, x1, tv);
    }
    let (gn, Ghost(c1)) = ge_names(tr, g, Ghost(x1), Ghost(tv));
    let (rts, Ghost(c2)) = ge_rts(tr, g, Ghost(x1), Ghost(tv));
    let (gr, Ghost(c3)) = build_graph(rts.as_slice(), &gn.names, gn.ids.as_slice(), g, Ghost(x1));
    proof {
        reveal(rt_ok);
        assert forall|bs: Seq<int>| #[trigger] atoms_ok(x1, bs) implies path_ctx(&gr, rts@, g, x1, bs) by {}
        crate::docroots::lemma_graph_ok(&gr, rts@, g);
        assert(gr.adj@.len() == 2 * rts@.len()) by {
            reveal(graph_at);
        }
        assert(tr.infos@.len() == tv.len()) by {
            reveal(raw_ok);
        }
    }
    ((gn, rts, gr), Ghost((c1 + c2 + c3 + 1) as nat))
}

/// **WFC Entity Declared on the references the document element `t[i..j]` reaches through the
/// replacement texts of the internal subset's own declarations `tv[0]`** (`declared_all`), with
/// `res.1` the element's references and `res.3` the graph over the subset as written (`raw_graph`),
/// whose size bounds the cost. The graph, the search from the element's references, and the two checks.
/// `pg` is the graph over the DTD as read, and `look` the element's references looked up in its
/// names. When its table is the subset's own, as it is when no parameter entity declares an entity,
/// that graph is the subset's own too (`lemma_same_graph`) and none is built.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub fn doc_declared(
    t: &[u32],
    i: usize,
    j: usize,
    sp: &Spans,
    pg: GraphRef<'_>,
    look: &[Option<usize>],
    Ghost(go): Ghost<(Seq<u32>, Seq<int>)>,
    tr: &Tree,
    n: usize,
    Ghost(gnm): Ghost<Seq<Seq<u32>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (
    bool,
    Ghost<Seq<RefT>>,
    Ghost<nat>,
    Ghost<RawGraph>,
))
    requires
        i <= j <= t@.len(),
        p_element()(t@.subrange(i as int, j as int)),
        crate::rtrefs::el_spans(t@.subrange(i as int, j as int), sp@),
        gref_ok(tr, pg, go.0, go.1, gnm, tv),
        crate::rgraph::rs_ok(&pg.gn.names, t@.subrange(i as int, j as int), sp@, look@),
        tree_in(tr, gnm, tv),
        n == gnm.len(),
    ensures
        element_refs()(t@.subrange(i as int, j as int), res.1@),
        res.0 == declared_all(tv[0], res.1@),
        exists|x1: Seq<u32>, bs: Seq<int>| #[trigger] raw_graph_ok(tr, &res.3@, x1, bs, gnm, tv),
        res.2@ <= raw_cost(tr, n as nat, tv, &res.3@) + (clog(res.3@.gn.names.v@.len() as nat) + 1) * (10 * (j - i)) + 15 * (j - i) + (10
            * clog(res.3@.gn.names.v@.len() as nat) + 807) * rw(res.3@.rts@, res.3@.rts@.len() as int) + 11 * n + 10,
{
    hide(raw_graph_ok);
    hide(path_ctx);
    hide(raw_ok);
    hide(root_reach);
    hide(ge_ok_s);
    hide(gref_ok);
    let (g, Ghost(x1), Ghost(ct)) = raw_table(tr, n, Ghost(gnm), Ghost(tv));
    proof {
        assert(raw_ok(tr, &g, x1, gnm, tv)) by {
            reveal(raw_ok);
        }
        assert(g.gk@.len() == n && g.gq@.len() == n && pg.g.gk@.len() == n && pg.g.gq@.len() == n) by {
            reveal(ge_ok_s);
            reveal(gref_ok);
        }
    }
    let ghost bs = choose|b: Seq<int>| #[trigger] atoms_ok(x1, b);
    let (shared, Ghost(cs)) = same_tab(&g, pg.g, n);
    let (own, Ghost(cg)) = if shared {
        (None, Ghost(0nat))
    } else {
        let (own, Ghost(cg)) = raw_graph(tr, &g, Ghost(x1), Ghost(gnm), Ghost(tv));
        (Some(own), Ghost(cg))
    };
    let (gn, rts, gr) = match &own {
        Some(w) => (&w.0, &w.1, &w.2),
        None => (pg.gn, pg.rts, pg.gr),
    };
    let ghost rg = RawGraph { g, gn: *gn, rts: *rts, gr: *gr };
    let ghost c0 = ct + cg;
    proof {
        crate::dfltall::lemma_rw_nonneg(rg.rts@, rg.rts@.len() as int);
        if shared {
            assert(raw_graph_ok(tr, &rg, x1, bs, gnm, tv)) by {
                reveal(gref_ok);
                reveal(raw_graph_ok);
                lemma_same_graph(tr, pg, &g, go.0, go.1, x1, bs, gnm, tv);
                reveal(path_ctx);
                crate::docroots::lemma_graph_ok(&rg.gr, rg.rts@, &g);
                reveal(graph_at);
            }
            assert(miss_ok(gr.miss@, rts@, &gn.names, rts@.len() as int)) by {
                reveal(gref_ok);
            }
            lemma_raw_cost_floor(tr, n as nat, tv, &rg);
        }
        assert(c0 <= raw_cost(tr, n as nat, tv, &rg));
        reveal(raw_graph_ok);
        assert(crate::rgraph::tab_ok(&rg.g, x1) && rg.g.gnm@.len() < usize::MAX / 2) by {
            reveal(path_ctx);
        }
    }
    let el = slice_subrange(t, i, j);
    // The element's spans, as `docroots::doc_roots` found them.
    let ghost c1: nat = 0;
    let ghost ns = spans_view(el@, sp@);
    proof {
        lemma_refs_scan();
        assert(element_refs()(el@, ns));
    }
    // Each reference looked up at most once, the lookups read again by `refs_declared_rs`.
    let made = if shared {
        Some(look)
    } else {
        None
    };
    let (roots, rs, Ghost(c2)) = crate::rgraph::span_nodes_rs(el, sp, &gn.names, gn.ids.as_slice(), &g, Ghost(x1), made);
    proof {
        assert forall|q: int| 0 <= q < roots@.len() implies (#[trigger] roots@[q] as int) < rg.gr.adj@.len() by {
            reveal(path_ctx);
        }
    }
    let (marks, Ghost(c3)) = reach_marks(gr.adj.as_slice(), roots.as_slice());
    let (r0, Ghost(c4)) = refs_declared_rs(el, sp, &gn.names, rs.as_slice());
    let (r1, Ghost(c5)) = nodes_declared_x(gr.miss.as_slice(), rts.as_slice(), marks.as_slice(), &gn.names);
    proof {
        lemma_all_declared(&rg.gr, rg.rts@, &rg.g, x1, bs, ns, roots@, marks@, &rg.gn.names);
        lemma_reach_eq(tr, &rg.g, x1, gnm, tv, ns);
        lemma_dn_eq(tr, &rg.g, x1, gnm, tv, &rg.gn.names);
        assert(ns.len() == sp@.len());
        assert(r0 == forall|k: int| 0 <= k < ns.len() ==> dn(&rg.gn.names, #[trigger] ns[k].1));
        assert((r0 && r1) == all_declared(x1, ns, &rg.gn.names));
        assert(all_declared(x1, ns, &rg.gn.names) == forall|a: bool, m: Seq<u32>|
            #[trigger] root_reach(tv[0], ns, a, m) ==> declared_names(tv[0])(m)) by {
            if all_declared(x1, ns, &rg.gn.names) {
                assert forall|a: bool, m: Seq<u32>| #[trigger] root_reach(tv[0], ns, a, m) implies declared_names(tv[0])(m) by {
                    assert(root_reach(x1, ns, a, m));
                }
            } else {
                let (a, m) = choose|a: bool, m: Seq<u32>| #[trigger] root_reach(x1, ns, a, m) && !dn(&rg.gn.names, m);
                assert(root_reach(tv[0], ns, a, m));
                assert(!declared_names(tv[0])(m));
            }
        }
    }
    let ok = r0 && r1;
    proof {
        assert(ok == declared_all(tv[0], ns));
        reveal(raw_graph_ok);
        let lg = clog(rg.gn.names.v@.len() as nat);
        let l = j - i;
        assert(el@.len() == l);
        assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) <= (lg + 1) * (5 * l)) by (nonlinear_arith)
            requires
                ssum(sp@) <= l,
                sp@.len() <= l,
                lg >= 0,
        ;
        assert((lg + 1) * (5 * l) + (lg + 1) * (5 * l) == (lg + 1) * (10 * l)) by (nonlinear_arith);
        assert(roots@.len() <= l);
        let w = rw(rg.rts@, rg.rts@.len() as int);
        assert(4 * w <= (10 * lg + 807) * w) by (nonlinear_arith)
            requires
                lg >= 0,
                w >= 0,
        ;
        assert(c0 + c1 + cs + c2 + c3 + c4 + c5 + 1 <= raw_cost(tr, n as nat, tv, &rg) + (lg + 1) * (10 * l) + 15 * l + (10 * lg + 807) * w + 11
            * n + 10);
    }
    let res = (ok, Ghost(ns), Ghost((c0 + c1 + cs + c2 + c3 + c4 + c5 + 1) as nat), Ghost(rg));
    proof {
        assert(raw_graph_ok(tr, &res.3@, x1, bs, gnm, tv));
    }
    res
}

} // verus!
