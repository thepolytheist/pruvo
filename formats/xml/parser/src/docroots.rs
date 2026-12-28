//! The document element's entity references as the starting points of the search of the reference
//! graph (decision 0018, step 5d; decision 0020): the references of the element in document order
//! (`expansion::element_refs`), each to a bound entity taken to its node, and the nodes the graph
//! reaches from them. A bound entity's node is marked exactly when the spec reaches it from the
//! document element: it is one of the element's references, or a path of replacement texts leads
//! to it from one (`root_reach`, the document element's part of `expansion::reachable`).

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
use crate::element::Event;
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
use crate::rtrefs::scan_ev;
#[cfg(verus_only)]
use crate::rtrefs::{cd_quiet, el_spans, spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{element_refs, ref_edge, ref_path};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{graph_ok, ipath, reach_from};
use pruvo_xml_spec::interp::refscan::RefT;
use pruvo_xml_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{Sc, lemma_refs_scan, scan};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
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

/// Over a text with no `&`, the scan for references finds none, and is never inside one.
proof fn lemma_scan_no_amp(s: Seq<u32>)
    requires
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] != 0x26,
    ensures
        scan(false, Sc::Content, s).1 == Seq::<RefT>::empty(),
        !(scan(false, Sc::Content, s).0 is Rf),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies #[trigger] p[k] != 0x26 by {
            assert(p[k] == s[k]);
        }
        lemma_scan_no_amp(p);
        let st = pruvo_xml_spec::interp::refscan::step(false, scan(false, Sc::Content, p).0, s.last());
        assert(scan(false, Sc::Content, s) == (st.0, Seq::<RefT>::empty() + st.1));
        assert(st.1 =~= Seq::<RefT>::empty());
        assert(Seq::<RefT>::empty() + st.1 =~= Seq::<RefT>::empty());
    }
}

/// Whether `s` has a `&`, read a thousand characters at a time up to the first run with one.
fn has_amp(s: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        !r.0 ==> forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] != 0x26,
        r.1@ <= 2 * s@.len(),
{
    let n = s.len();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    while i < n
        invariant
            n == s@.len(),
            i <= n,
            forall|k: int| 0 <= k < i ==> #[trigger] s@[k] != 0x26,
            cost <= 2 * i,
        decreases n - i,
    {
        let e = if n - i > 1024 {
            i + 1024
        } else {
            n
        };
        let b = slice_subrange(s, i, e);
        let (h, Ghost(c)) = crate::bulk::has_char(b, 0x26);
        proof {
            cost = cost + c + 1;
        }
        if h {
            return (true, Ghost(cost));
        }
        proof {
            assert forall|k: int| 0 <= k < e implies #[trigger] s@[k] != 0x26 by {
                if k >= i {
                    assert(b@[k - i] == s@[k]);
                }
            }
        }
        i = e;
    }
    (false, Ghost(cost))
}

/// The document element's references, as spans (`scan_p`): none when it has no `&`, which a search
/// for one that compares several characters at a time finds sooner than the scan. The scan passes over
/// the character data among the element's events `evs`, whose text starts at place `i`. Without `out.1`
/// the element has no character reference either.
fn el_refs(el: &[u32], evs: &[Event], i: usize) -> (out: (crate::rtrefs::Spans, bool, Ghost<nat>))
    requires
        cd_quiet(el@, evs@, i as int),
        evs@.len() <= el@.len(),
        i + el@.len() <= usize::MAX,
    ensures
        spans_view(el@, out.0@) == scan(false, Sc::Content, el@).1,
        forall|k: int| 0 <= k < out.0@.len() ==> (#[trigger] out.0@[k]).1 <= out.0@[k].2 <= el@.len(),
        out.0@.len() <= el@.len(),
        0 <= ssum(out.0@) && ssum(out.0@) + out.0@.len() <= el@.len(),
        !out.1 ==> scan(true, Sc::Content, el@).1 == Seq::<RefT>::empty(),
        out.2@ <= 6 * el@.len() + 1,
{
    let (amp, Ghost(c)) = has_amp(el);
    if !amp {
        let sp: crate::rtrefs::Spans = Vec::new();
        proof {
            lemma_scan_no_amp(el@);
            crate::legal::lemma_scan_no_cr(el@);
            assert(spans_view(el@, sp@) =~= Seq::<RefT>::empty());
        }
        return (sp, false, Ghost(c + 1));
    }
    let (sp, chr, Ghost(c0)) = scan_ev(el, ScX::Content, false, evs, i);
    (sp, chr, Ghost(c + c0))
}

/// The nodes of the document element `t[i..j]`'s references to bound entities (`edges_ok`), and its
/// references: a scan of the element, and a lookup per reference. The scan's spans are handed back
/// for the stages that read the element's references again, and `res.5` says whether the element may
/// have a character reference.
#[allow(unused_variables)]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn doc_roots(
    t: &[u32],
    i: usize,
    j: usize,
    evs: &[Event],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(pre): Ghost<Seq<u32>>,
) -> (res: (Vec<usize>, Ghost<Seq<RefT>>, Ghost<nat>, crate::rtrefs::Spans, Vec<Option<usize>>, bool))
    requires
        i <= j <= t@.len(),
        p_element()(t@.subrange(i as int, j as int)),
        crate::element::tiles(t@, evs@, i as int, j as int),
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
        !res.5 ==> scan(true, Sc::Content, t@.subrange(i as int, j as int)).1 == Seq::<RefT>::empty(),
        res.2@ <= (clog(nl.v@.len() as nat) + 1) * (5 * (j - i)) + 14 * (j - i) + 3,
{
    let el = slice_subrange(t, i, j);
    proof {
        crate::rtrefs::lemma_cd_quiet(t@, evs@, i as int, j as int);
    }
    let (sp, chr, Ghost(c0)) = el_refs(el, evs, i);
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
    (roots, Ghost(ns), Ghost((c0 + c1 + 1) as nat), sp, rs, chr)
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
