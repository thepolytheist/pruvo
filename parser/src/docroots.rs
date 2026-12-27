//! The document element's entity references as the starting points of the search of the reference
//! graph (decision 0018, step 5d; decision 0020): the references of the element in document order
//! (`expansion::element_refs`), each to a bound entity taken to its node, and the nodes the graph
//! reaches from them. A bound entity's node is marked exactly when the spec reaches it from the
//! document element: it is one of the element's references, or a path of replacement texts leads
//! to it from one (`root_reach`, the document element's part of `expansion::reachable`).

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
#[cfg(verus_only)]
use crate::gebinds::ge_declares;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::rgraph::RGraph;
use crate::rgraph::span_nodes_rs;
#[cfg(verus_only)]
use crate::rgraph::{
    edges_ok, esum, graph_at, lemma_edge_declared, lemma_graph_path, lemma_node_inj, lemma_node_of,
    names_ok, node, node_ok, path_ctx, rw, tab_ok,
};
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::rtrefs::{el_spans, spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_spec::expansion::{element_refs, ref_edge, ref_path};
#[cfg(verus_only)]
use pruvo_spec::interp::refgraph::{graph_ok, ipath, reach_from};
use pruvo_spec::interp::refscan::RefT;
use pruvo_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_spec::interp::refscan::lemma_refs_scan;
#[cfg(verus_only)]
use pruvo_spec::interp::unique::atoms_ok;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The reference `(a, n)` is one of the document element's references `ns`, or a path of
/// replacement texts of the DTD as read `o` leads to it from one: the document element's part of
/// `expansion::reachable`.
pub open spec fn root_reach(o: Seq<u32>, ns: Seq<RefT>, a: bool, n: Seq<u32>) -> bool {
    exists|k: int| 0 <= k < ns.len() && (#[trigger] ns[k] == (a, n) || exists|kk: nat| ref_path(o, ns[k].0, ns[k].1, a, n, kk))
}

/// The document element `el` has exactly one trace of references.
pub proof fn lemma_element_refs_unique(el: Seq<u32>, ns1: Seq<RefT>, ns2: Seq<RefT>)
    requires
        element_refs()(el, ns1),
        element_refs()(el, ns2),
    ensures
        ns1 == ns2,
{
    lemma_refs_scan();
}

/// The nodes of the document element `t[i..j]`'s references to bound entities (`edges_ok`), and its
/// references: a scan of the element, and a lookup per reference. The scan's spans are handed back
/// for the stages that read the element's references again.
#[allow(unused_variables)]
#[allow(clippy::type_complexity)]
pub fn doc_roots(
    t: &[u32],
    i: usize,
    j: usize,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(pre): Ghost<Seq<u32>>,
) -> (res: (Vec<usize>, Ghost<Seq<RefT>>, Ghost<nat>, crate::rtrefs::Spans, Vec<Option<usize>>))
    requires
        i <= j <= t@.len(),
        p_element()(t@.subrange(i as int, j as int)),
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        g.gnm@.len() < usize::MAX / 2,
    ensures
        element_refs()(t@.subrange(i as int, j as int), res.1@),
        el_spans(t@.subrange(i as int, j as int), res.3@),
        res.1@ == spans_view(t@.subrange(i as int, j as int), res.3@),
        edges_ok(res.0@, res.1@, g),
        res.0@.len() <= j - i,
        res.0@.len() <= res.3@.len(),
        crate::rgraph::rs_ok(nl, t@.subrange(i as int, j as int), res.3@, res.4@),
        res.2@ <= (clog(nl.v@.len() as nat) + 1) * (5 * (j - i)) + 6 * (j - i) + 3,
{
    let el = slice_subrange(t, i, j);
    let (sp, Ghost(c0)) = scan_p(el, ScX::Content, false);
    let ghost ns = spans_view(el@, sp@);
    proof {
        lemma_refs_scan();
        assert(element_refs()(el@, ns));
    }
    let (roots, rs, Ghost(c1)) = span_nodes_rs(el, &sp, nl, ids, g, Ghost(pre), None);
    proof {
        let lg = clog(nl.v@.len() as nat);
        let k = sp@.len();
        let l = el@.len();
        // Each reference also takes its `&` (`scan_p`), which pays for its lookup's push.
        assert((lg + 1) * (ssum(sp@) + 4 * k) + k <= (lg + 1) * (5 * l)) by (nonlinear_arith)
            requires
                ssum(sp@) + k <= l,
                k <= l,
                lg >= 0,
        ;
    }
    (roots, Ghost(ns), Ghost((c0 + c1 + 1) as nat), sp, rs)
}

/// The graph's edges end at its nodes.
pub proof fn lemma_graph_ok(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab)
    requires
        rts.len() == g.gnm@.len(),
        graph_at(gr, rts, g, rts.len() as int),
    ensures
        graph_ok(gr.adj@),
{
    assert forall|u: int, t: int| 0 <= u < gr.adj@.len() && 0 <= t < gr.adj@[u]@.len() implies (#[trigger] gr.adj@[u]@[t] as int) < gr.adj@.len() by {
        lemma_node_of(u);
        let i = u / 2;
        let a = u % 2 == 1;
        assert(node_ok(gr, rts, g, i, a));
    }
}

/// A reference to an entity the DTD as read binds is one to a bound entry.
pub proof fn lemma_bound_entry(g: &GeTab, o: Seq<u32>, n: Seq<u32>) -> (j: int)
    requires
        tab_ok(g, o),
        ge_declares(o, n),
    ensures
        0 <= j < g.gnm@.len(),
        g.gnm@[j] == n,
        g.gk@[j] != NONE,
{
    choose|j: int| 0 <= j < g.gnm@.len() && g.gnm@[j] == n
}

/// **The search marks exactly the bound entities the spec reaches from the document element**
/// (`root_reach`), in each context.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_doc_reach(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    j: int,
    b: bool,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        edges_ok(roots, ns, g),
        0 <= j < rts.len(),
        g.gk@[j] != NONE,
    ensures
        reach_from(gr.adj@, roots, node(j, b)) == root_reach(o, ns, b, g.gnm@[j]),
{
    hide(ref_path);
    hide(graph_at);
    let adj = gr.adj@;
    let v = node(j, b);
    if reach_from(adj, roots, v) {
        let i = choose|i: int| 0 <= i < roots.len() && (roots[i] as int == v || exists|k: int| #[trigger] ipath(adj, roots[i] as int, v, k));
        let w = roots[i] as int;
        assert(w < 2 * g.gnm@.len() && g.gk@[w / 2] != NONE);
        let j2 = w / 2;
        let b2 = w % 2 == 1;
        lemma_node_of(w);
        assert(roots.contains(node(j2, b2) as usize));
        let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (b2, g.gnm@[j2]);
        if w == v {
            lemma_node_inj(j2, b2, j, b);
            assert(ns[k] == (b, g.gnm@[j]));
        } else {
            let kk = choose|kk: int| #[trigger] ipath(adj, w, v, kk);
            assert(kk >= 1) by {
                if kk < 1 {
                    reveal_with_fuel(ipath, 1);
                }
            }
            lemma_graph_path(gr, rts, g, o, bs, j2, b2, j, b, kk as nat);
            assert(ref_path(o, ns[k].0, ns[k].1, b, g.gnm@[j], kk as nat));
        }
        assert(root_reach(o, ns, b, g.gnm@[j]));
    }
    if root_reach(o, ns, b, g.gnm@[j]) {
        let k = choose|k: int|
            0 <= k < ns.len() && (#[trigger] ns[k] == (b, g.gnm@[j]) || exists|kk: nat| ref_path(o, ns[k].0, ns[k].1, b, g.gnm@[j], kk));
        if ns[k] == (b, g.gnm@[j]) {
            assert(roots.contains(node(j, b) as usize));
            let i = choose|i: int| 0 <= i < roots.len() && roots[i] == node(j, b) as usize;
            assert(roots[i] as int == v);
        } else {
            let kk = choose|kk: nat| ref_path(o, ns[k].0, ns[k].1, b, g.gnm@[j], kk);
            reveal_with_fuel(ref_path, 1);
            if kk <= 1 {
                lemma_edge_declared(o, bs, ns[k].0, ns[k].1, b, g.gnm@[j]);
            } else {
                let (a3, n3) = choose|a3: bool, n3: Seq<u32>| ref_edge(o, ns[k].0, ns[k].1, a3, n3) && ref_path(o, a3, n3, b, g.gnm@[j], (kk - 1) as nat);
                lemma_edge_declared(o, bs, ns[k].0, ns[k].1, a3, n3);
            }
            let j2 = lemma_bound_entry(g, o, ns[k].1);
            let b2 = ns[k].0;
            assert(ns[k] == (b2, g.gnm@[j2]));
            assert(roots.contains(node(j2, b2) as usize));
            let i = choose|i: int| 0 <= i < roots.len() && roots[i] == node(j2, b2) as usize;
            lemma_graph_path(gr, rts, g, o, bs, j2, b2, j, b, kk);
            assert(ipath(adj, roots[i] as int, v, kk as int));
        }
    }
}

} // verus!
