//! The reference graph of the DTD as read (decision 0018, step 5d; decision 0020): a node for each
//! general entity bound in it and each context, in content or in an attribute value, and an edge
//! for each reference of the entity's replacement text read in that context to a bound entity
//! (`expansion::ref_edge`). Node `2 * i + a` is entry `i` of Bind's table (`getab::GeTab`) in
//! context `a`, 1 for an attribute value. A reference to a name the DTD does not bind has no node:
//! such a reference reads nothing, so it breaks none of the constraints the graph serves.

#[cfg(verus_only)]
use crate::atts::att_name;
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
use crate::entdecl::find_pos;
#[cfg(verus_only)]
use crate::entdecl::in_list;
#[cfg(verus_only)]
use crate::gebinds::ge_declares;
#[cfg(verus_only)]
use crate::gerts::ids_ok;
#[cfg(verus_only)]
use crate::gerts::{rt_def, rt_ok};
use crate::getab::GeTab;
use crate::rtrefs::refs_of;
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::{clog, sorted_perm, spans_ok};
#[cfg(verus_only)]
use pruvo_spec::expansion::{ref_edge, replacement_text, rt_of, rt_refs};
#[cfg(verus_only)]
use pruvo_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_spec::interp::refscan::lemma_refs_scan;
#[cfg(verus_only)]
use pruvo_spec::interp::unique::atoms_ok;
use vstd::prelude::*;

verus! {

/// What the graph needs of Bind's table for `pre`: an entry's name is its own, and an entry has a
/// binding declaration exactly when `pre` declares its name.
pub open spec fn tab_ok(g: &GeTab, pre: Seq<u32>) -> bool {
    &&& g.gk@.len() == g.gnm@.len()
    &&& forall|j: int, l: int| 0 <= j < g.gnm@.len() && 0 <= l < g.gnm@.len() && #[trigger] g.gnm@[j] == #[trigger] g.gnm@[l] ==> j == l
    &&& forall|j: int| 0 <= j < g.gnm@.len() ==> ((#[trigger] g.gk@[j] != NONE) == ge_declares(pre, g.gnm@[j]))
}

/// Bind's table meets `tab_ok`.
pub proof fn lemma_tab_ok(tr: &crate::bind::Tree, g: &GeTab, pre: Seq<u32>, tv: Seq<Seq<u32>>)
    requires
        crate::getab::ge_ok(tr, g, pre, tv),
    ensures
        tab_ok(g, pre),
{
}

/// The sorted list of names bound in `pre`, with their entries of `g`.
pub open spec fn names_ok(nl: &Names, ids: Seq<usize>, g: &GeTab, pre: Seq<u32>) -> bool {
    &&& sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int)
    &&& spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int)
    &&& forall|n: Seq<u32>| #[trigger] in_list(nl.u@, nl.v@, n) == ge_declares(pre, n)
    &&& ids_ok(nl.u@, nl.v@, ids, g)
}

/// The node of entry `j` in context `b`.
pub open spec fn node(j: int, b: bool) -> int {
    2 * j + if b { 1int } else { 0int }
}

/// Each node is one entry in one context.
pub proof fn lemma_node_inj(j1: int, b1: bool, j2: int, b2: bool)
    requires
        node(j1, b1) == node(j2, b2),
    ensures
        j1 == j2 && b1 == b2,
{
    if b1 != b2 {
        assert(2 * j1 - 2 * j2 == 1 || 2 * j1 - 2 * j2 == -1);
        assert(false) by (nonlinear_arith)
            requires
                2 * j1 - 2 * j2 == 1 || 2 * j1 - 2 * j2 == -1,
        ;
    }
}

/// The edges `adj` of a node whose replacement text, read in its context, has the references `ns`:
/// one to each bound entity some reference names, in the reference's context, and no other.
pub open spec fn edges_ok(adj: Seq<usize>, ns: Seq<RefT>, g: &GeTab) -> bool {
    &&& forall|t: int| 0 <= t < adj.len() ==> (#[trigger] adj[t]) < 2 * g.gnm@.len()
    &&& forall|j: int, b: bool|
        #![trigger g.gk@[j], node(j, b)]
        0 <= j < g.gnm@.len() && g.gk@[j] != NONE ==> (adj.contains(node(j, b) as usize) <==> exists|k: int|
            0 <= k < ns.len() && #[trigger] ns[k] == (b, g.gnm@[j]))
}

/// The edges of a node whose replacement text is `r`, read in an attribute value (`a`) or in
/// content: `None` when `r` is not in that context's grammar.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(unused_variables, clippy::single_match)]
pub fn node_edges(
    r: &[u32],
    a: bool,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(pre): Ghost<Seq<u32>>,
) -> (res: (Option<Vec<usize>>, Ghost<nat>))
    requires
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        g.gnm@.len() < usize::MAX / 2,
    ensures
        match res.0 {
            None => forall|ns: Seq<RefT>| !#[trigger] rt_refs(a, r@, ns),
            Some(adj) => exists|ns: Seq<RefT>| #[trigger] rt_refs(a, r@, ns) && edges_ok(adj@, ns, g),
        },
        res.1@ <= (clog(nl.v@.len() as nat) + 1) * (5 * r@.len()) + 50 * r@.len() + 402,
{
    let (sp, Ghost(c0)) = refs_of(a, false, r);
    let sp = match sp {
        None => {
            proof {
                assert((clog(nl.v@.len() as nat) + 1) * (5 * r@.len()) >= 0) by (nonlinear_arith);
            }
            return (None, Ghost(c0 + 1));
        },
        Some(sp) => sp,
    };
    let ghost ns = spans_view(r@, sp@);
    proof {
        assert(rt_refs(a, r@, ns));
    }
    let glen = g.gk.len();
    let mut adj: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    let ghost mut cost: int = 0;
    let ghost lg = clog(nl.v@.len() as nat);
    proof {
        assert(sp@.subrange(0, 0).len() == 0);
    }
    while k < sp.len()
        invariant
            tab_ok(g, pre),
            names_ok(nl, ids@, g, pre),
            glen == g.gk@.len() == g.gnm@.len(),
            glen < usize::MAX / 2,
            ns == spans_view(r@, sp@),
            sp@.len() <= r@.len(),
            forall|k: int| 0 <= k < sp@.len() ==> (#[trigger] sp@[k]).1 <= sp@[k].2 <= r@.len(),
            k <= sp@.len(),
            forall|t: int| 0 <= t < adj@.len() ==> (#[trigger] adj@[t]) < 2 * glen,
            forall|j: int, b: bool|
                #![trigger g.gk@[j], node(j, b)]
                0 <= j < glen && g.gk@[j] != NONE ==> (adj@.contains(node(j, b) as usize) <==> exists|q: int|
                    0 <= q < k && #[trigger] ns[q] == (b, g.gnm@[j])),
            ssum(sp@) <= r@.len(),
            lg == clog(nl.v@.len() as nat),
            0 <= cost <= (lg + 1) * (ssum(sp@.subrange(0, k as int)) + 4 * k) + 2 * k,
        decreases sp@.len() - k,
    {
        let (b, s, e) = sp[k];
        let ghost adj0 = adj@;
        let ghost nm = r@.subrange(s as int, e as int);
        proof {
            assert(ns[k as int] == (b, nm));
        }
        let (p, Ghost(c1)) = find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), r, s, e);
        match p {
            Some(x) => {
                let j = ids[x];
                proof {
                    assert(ids@[x as int] < glen);
                    assert(att_name(nl.u@, nl.v@[x as int]) == g.gnm@[j as int]);
                    assert(j < usize::MAX / 2);
                }
                let t = 2 * j + if b { 1 } else { 0 };
                adj.push(t);
                proof {
                    assert forall|j2: int, b2: bool|
                        #![trigger g.gk@[j2], node(j2, b2)]
                        0 <= j2 < glen && g.gk@[j2] != NONE implies (adj@.contains(node(j2, b2) as usize) <==> exists|q: int|
                            0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2])) by {
                        if adj@.contains(node(j2, b2) as usize) {
                            let t2 = choose|t2: int| 0 <= t2 < adj@.len() && adj@[t2] == node(j2, b2) as usize;
                            if t2 < adj0.len() {
                                assert(adj0.contains(node(j2, b2) as usize));
                            } else {
                                assert(node(j2, b2) == node(j as int, b));
                                lemma_node_inj(j2, b2, j as int, b);
                                assert(ns[k as int] == (b2, g.gnm@[j2]));
                            }
                        }
                        if exists|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]) {
                            let q = choose|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]);
                            if q < k {
                                let t2 = choose|t2: int| 0 <= t2 < adj0.len() && adj0[t2] == node(j2, b2) as usize;
                                assert(adj@[t2] == adj0[t2]);
                            } else {
                                assert(g.gnm@[j2] == g.gnm@[j as int]);
                                assert(j2 == j);
                                assert(adj@[adj0.len() as int] == node(j2, b2) as usize);
                            }
                        }
                    }
                }
            },
            None => {
                proof {
                    assert forall|j2: int, b2: bool|
                        #![trigger g.gk@[j2], node(j2, b2)]
                        0 <= j2 < glen && g.gk@[j2] != NONE implies (adj@.contains(node(j2, b2) as usize) <==> exists|q: int|
                            0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2])) by {
                        if exists|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]) {
                            let q = choose|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]);
                            if q == k {
                                assert(nm == g.gnm@[j2]);
                                assert(ge_declares(pre, nm));
                                assert(in_list(nl.u@, nl.v@, nm));
                                assert(false);
                            }
                        }
                    }
                }
            },
        }
        proof {
            let p0 = sp@.subrange(0, k as int);
            let p1 = sp@.subrange(0, k + 1);
            assert(p1.drop_last() =~= p0);
            assert(p1.last() == sp@[k as int]);
            assert(ssum(p1) == ssum(p0) + (e - s));
            assert(c1 <= (lg + 1) * (e - s + 4) + 1);
            assert((lg + 1) * (ssum(p0) + 4 * k) + (lg + 1) * (e - s + 4) == (lg + 1) * (ssum(p1) + 4 * (k + 1))) by (nonlinear_arith)
                requires
                    ssum(p1) == ssum(p0) + (e - s),
            ;
            cost = cost + c1 + 1;
        }
        k += 1;
    }
    proof {
        assert(edges_ok(adj@, ns, g));
        assert(sp@.subrange(0, sp@.len() as int) =~= sp@);
        assert((lg + 1) * (ssum(sp@) + 4 * k) <= (lg + 1) * (5 * r@.len())) by (nonlinear_arith)
            requires
                ssum(sp@) <= r@.len(),
                k <= r@.len(),
        ;
        assert(k == sp@.len());
        assert(c0 + cost + 1 <= (lg + 1) * (5 * r@.len()) + 50 * r@.len() + 402);
        assert(rt_refs(a, r@, ns) && edges_ok(adj@, ns, g));
    }
    (Some(adj), Ghost((c0 + cost + 1) as nat))
}

// --- The graph ------------------------------------------------------------------------------------

/// The weight of the first `n` entries of the table of replacement texts: each text's length, and
/// one, for the entries that have one.
pub open spec fn rw(rts: Seq<Option<Vec<u32>>>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        rw(rts, n - 1) + match rts[n - 1] {
            Some(r) => r@.len() + 1,
            None => 0,
        }
    }
}

/// The reference graph: the edges of each node, and whether its replacement text, read in its
/// context, is in that context's grammar.
pub struct RGraph {
    pub adj: Vec<Vec<usize>>,
    pub ok: Vec<bool>,
}

/// Node `v` of the graph is right for the table of replacement texts `rts`: no replacement text, no
/// edges; one in its context's grammar, the edges of its references; one not in it, no edges.
pub open spec fn node_ok(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, i: int, a: bool) -> bool {
    let v = node(i, a);
    match rts[i] {
        None => gr.adj@[v]@.len() == 0 && gr.ok@[v],
        Some(r) => if gr.ok@[v] {
            exists|ns: Seq<RefT>| #[trigger] rt_refs(a, r@, ns) && edges_ok(gr.adj@[v]@, ns, g)
        } else {
            gr.adj@[v]@.len() == 0 && forall|ns: Seq<RefT>| !#[trigger] rt_refs(a, r@, ns)
        },
    }
}

/// The graph is right for `rts`, its first `n` entries done.
pub open spec fn graph_at(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, n: int) -> bool {
    &&& gr.adj@.len() == 2 * n
    &&& gr.ok@.len() == 2 * n
    &&& forall|i: int, a: bool| 0 <= i < n ==> #[trigger] node_ok(gr, rts, g, i, a)
}

/// The reference graph of the replacement texts `rts`, entry by entry: at most
/// `(10 * clog(|names|) + 1000) * rw(rts) + 2 * |rts| + 2` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn build_graph(rts: &[Option<Vec<u32>>], nl: &Names, ids: &[usize], g: &GeTab, Ghost(pre): Ghost<Seq<u32>>) -> (res: (
    RGraph,
    Ghost<nat>,
))
    requires
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        g.gnm@.len() < usize::MAX / 2,
        rts@.len() == g.gnm@.len(),
    ensures
        graph_at(&res.0, rts@, g, rts@.len() as int),
        res.1@ <= (10 * clog(nl.v@.len() as nat) + 1000) * rw(rts@, rts@.len() as int) + 2 * rts@.len() + 2,
{
    let n = rts.len();
    let mut gr = RGraph { adj: Vec::new(), ok: Vec::new() };
    let ghost lg = clog(nl.v@.len() as nat);
    let ghost mut cost: int = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            tab_ok(g, pre),
            names_ok(nl, ids@, g, pre),
            g.gnm@.len() < usize::MAX / 2,
            n == rts@.len() == g.gnm@.len(),
            lg == clog(nl.v@.len() as nat),
            i <= n,
            graph_at(&gr, rts@, g, i as int),
            0 <= cost <= (10 * lg + 1000) * rw(rts@, i as int) + 2 * i,
        decreases n - i,
    {
        let ghost gr0 = gr;
        let ghost w0 = rw(rts@, i as int);
        match &rts[i] {
            None => {
                gr.adj.push(Vec::new());
                gr.ok.push(true);
                gr.adj.push(Vec::new());
                gr.ok.push(true);
                proof {
                    assert(rw(rts@, i + 1) == w0);
                    cost = cost + 2;
                }
            },
            Some(r) => {
                let (e0, Ghost(c0)) = node_edges(r.as_slice(), false, nl, ids, g, Ghost(pre));
                let (e1, Ghost(c1)) = node_edges(r.as_slice(), true, nl, ids, g, Ghost(pre));
                match e0 {
                    Some(adj) => {
                        gr.adj.push(adj);
                        gr.ok.push(true);
                    },
                    None => {
                        gr.adj.push(Vec::new());
                        gr.ok.push(false);
                    },
                }
                match e1 {
                    Some(adj) => {
                        gr.adj.push(adj);
                        gr.ok.push(true);
                    },
                    None => {
                        gr.adj.push(Vec::new());
                        gr.ok.push(false);
                    },
                }
                proof {
                    let l = r@.len();
                    assert(rw(rts@, i + 1) == w0 + l + 1);
                    assert(c0 + c1 + 2 <= (10 * lg + 1000) * (l + 1)) by (nonlinear_arith)
                        requires
                            c0 <= (lg + 1) * (5 * l) + 50 * l + 402,
                            c1 <= (lg + 1) * (5 * l) + 50 * l + 402,
                            lg >= 0,
                            l >= 0,
                    ;
                    assert((10 * lg + 1000) * w0 + (10 * lg + 1000) * (l + 1) == (10 * lg + 1000) * (w0 + l + 1)) by (nonlinear_arith);
                    cost = cost + c0 + c1 + 2;
                }
            },
        }
        proof {
            assert forall|i2: int, a: bool| 0 <= i2 < i + 1 implies #[trigger] node_ok(&gr, rts@, g, i2, a) by {
                if i2 < i {
                    assert(node_ok(&gr0, rts@, g, i2, a));
                    assert(node(i2, a) < 2 * i);
                    assert(gr.adj@[node(i2, a)] == gr0.adj@[node(i2, a)]);
                    assert(gr.ok@[node(i2, a)] == gr0.ok@[node(i2, a)]);
                }
            }
        }
        i += 1;
    }
    (gr, Ghost((cost + 2) as nat))
}

// --- The graph is the spec's ---------------------------------------------------------------------------

/// A replacement text has at most one trace of references in a context.
pub proof fn lemma_refs_unique(a: bool, r: Seq<u32>, ns1: Seq<RefT>, ns2: Seq<RefT>)
    requires
        rt_refs(a, r, ns1),
        rt_refs(a, r, ns2),
    ensures
        ns1 == ns2,
{
    lemma_refs_scan();
}

/// In the DTD as read `o`, an entry's replacement text is the one `rt_of` gives.
pub proof fn lemma_rt_of(rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, i: int, r: Seq<u32>)
    requires
        atoms_ok(o, bs),
        rts.len() == g.gnm@.len(),
        0 <= i < g.gnm@.len(),
        rt_ok(rts, g, o, i),
    ensures
        rt_of(o, g.gnm@[i], r) == (rts[i] is Some && rts[i]->Some_0@ == r),
{
    crate::gebinds::lemma_ge_bridge(o, bs, g.gnm@[i], rt_def(r));
    assert(rt_def(r) == (|t: Seq<u32>| replacement_text(t, r)));
}

/// **The graph's edges are the spec's** (`expansion::ref_edge`) between bound entities of the DTD
/// as read `o`.
pub proof fn lemma_graph_edge(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    i: int,
    a: bool,
    j: int,
    b: bool,
)
    requires
        atoms_ok(o, bs),
        tab_ok(g, o),
        rts.len() == g.gnm@.len(),
        graph_at(gr, rts, g, rts.len() as int),
        forall|i2: int| 0 <= i2 < rts.len() ==> #[trigger] rt_ok(rts, g, o, i2),
        0 <= i < rts.len(),
        0 <= j < rts.len(),
        g.gk@[j] != NONE,
    ensures
        gr.adj@[node(i, a)]@.contains(node(j, b) as usize) == ref_edge(o, a, g.gnm@[i], b, g.gnm@[j]),
{
    let v = node(i, a);
    assert(node_ok(gr, rts, g, i, a));
    assert(rt_ok(rts, g, o, i));
    if gr.adj@[v]@.contains(node(j, b) as usize) {
        let r = rts[i]->Some_0;
        assert(rts[i] is Some);
        assert(gr.ok@[v]);
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(a, r@, ns) && edges_ok(gr.adj@[v]@, ns, g);
        let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (b, g.gnm@[j]);
        lemma_rt_of(rts, g, o, bs, i, r@);
        assert(rt_of(o, g.gnm@[i], r@) && rt_refs(a, r@, ns) && 0 <= k < ns.len() && ns[k] == (b, g.gnm@[j]));
    }
    if ref_edge(o, a, g.gnm@[i], b, g.gnm@[j]) {
        let (r2, ns2, k) = choose|r2: Seq<u32>, ns2: Seq<RefT>, k: int|
            rt_of(o, g.gnm@[i], r2) && #[trigger] rt_refs(a, r2, ns2) && 0 <= k < ns2.len() && #[trigger] ns2[k] == (b, g.gnm@[j]);
        lemma_rt_of(rts, g, o, bs, i, r2);
        let r = rts[i]->Some_0;
        assert(r@ == r2);
        assert(gr.ok@[v]);
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(a, r@, ns) && edges_ok(gr.adj@[v]@, ns, g);
        lemma_refs_unique(a, r2, ns, ns2);
        assert(ns[k] == (b, g.gnm@[j]));
    }
}

} // verus!
