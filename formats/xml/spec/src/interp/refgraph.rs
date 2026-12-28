//! The entity reference graph of a document, executable (decision 0006, step 3).
//!
//! The spec says which entity references a document reaches (`expansion::reachable`) through
//! paths of `ref_edge`s (`ref_path`). Here the references that can occur, the roots (the
//! document element's references) and the references of every replacement text in both
//! contexts, are numbered, the edges between them are computed, and a graph search over the
//! numbers decides reachability and recursion. Each step is proven to agree with the spec.

#[cfg(verus_only)]
use crate::element::p_content;
#[cfg(verus_only)]
use crate::entities::{
    declared_names, external_def, ge_binds, ge_declared_in, predefined_entity, unparsed_def,
};
#[cfg(verus_only)]
use crate::expansion::{ref_edge, ref_path, rt_char_refs, rt_of, rt_refs};
use crate::interp::entities::{copy_slice, in_names, is_predefined, seq_eq};
use crate::interp::references::legal_char_of_ref;
#[cfg(verus_only)]
use crate::interp::refscan::{
    RefT, att_text, items_ok, lemma_att_refs_iff, lemma_char_refs_are_char_refs,
    lemma_content_refs_iff, refs_view,
};
use crate::interp::refscan::{rt_char_refs_of, rt_refs_of};
#[cfg(verus_only)]
use crate::references::wfc_legal_character;
use vstd::prelude::*;

verus! {

/// The references of a string, executable (`refscan::refs_view` gives their spec view).
pub type Trace = Vec<(bool, Vec<u32>)>;

// --- Graphs over indices ----------------------------------------------------------------------

/// `g` has an edge from `u` to `v`.
pub open spec fn edge(g: Seq<Vec<usize>>, u: int, v: int) -> bool {
    0 <= u < g.len() && exists|t: int| 0 <= t < g[u]@.len() && #[trigger] g[u]@[t] as int == v
}

/// A path of `k >= 1` edges from `u` to `v` in `g`.
pub open spec fn ipath(g: Seq<Vec<usize>>, u: int, v: int, k: int) -> bool
    decreases k,
{
    if k <= 1 {
        k == 1 && edge(g, u, v)
    } else {
        exists|w: int| #[trigger] edge(g, u, w) && ipath(g, w, v, k - 1)
    }
}

/// Every edge of `g` ends at a node of `g`.
pub open spec fn graph_ok(g: Seq<Vec<usize>>) -> bool {
    forall|u: int, t: int| 0 <= u < g.len() && 0 <= t < g[u]@.len() ==> (#[trigger] g[u]@[t] as int) < g.len()
}

/// `v` is one of `starts` or reached from one by a path.
pub open spec fn reach_from(g: Seq<Vec<usize>>, starts: Seq<usize>, v: int) -> bool {
    exists|i: int|
        0 <= i < starts.len() && (starts[i] as int == v || exists|k: int| #[trigger] ipath(g, starts[i] as int, v, k))
}

/// The number of `true`s in `m`.
pub open spec fn count_true(m: Seq<bool>) -> nat
    decreases m.len(),
{
    if m.len() == 0 {
        0
    } else {
        count_true(m.drop_last()) + if m.last() { 1nat } else { 0nat }
    }
}

pub proof fn lemma_count_le(m: Seq<bool>)
    ensures
        count_true(m) <= m.len(),
    decreases m.len(),
{
    if m.len() > 0 {
        lemma_count_le(m.drop_last());
    }
}

pub proof fn lemma_count_set(m: Seq<bool>, i: int)
    requires
        0 <= i < m.len(),
        !m[i],
    ensures
        count_true(m.update(i, true)) == count_true(m) + 1,
    decreases m.len(),
{
    let m2 = m.update(i, true);
    if i == m.len() - 1 {
        assert(m2.drop_last() =~= m.drop_last());
    } else {
        lemma_count_set(m.drop_last(), i);
        assert(m2.drop_last() =~= m.drop_last().update(i, true));
    }
}

pub proof fn lemma_count_false(n: nat)
    ensures
        count_true(Seq::new(n, |_i: int| false)) == 0,
    decreases n,
{
    if n > 0 {
        lemma_count_false((n - 1) as nat);
        assert(Seq::new(n, |_i: int| false).drop_last() =~= Seq::new((n - 1) as nat, |_i: int| false));
    }
}

/// A path followed by an edge is a path one longer.
pub proof fn lemma_ipath_snoc(g: Seq<Vec<usize>>, u: int, w: int, v: int, k: int)
    requires
        ipath(g, u, w, k),
        edge(g, w, v),
    ensures
        ipath(g, u, v, k + 1),
    decreases k,
{
    if k <= 1 {
        assert(ipath(g, w, v, 1));
    } else {
        let w2 = choose|w2: int| #[trigger] edge(g, u, w2) && ipath(g, w2, w, k - 1);
        lemma_ipath_snoc(g, w2, w, v, k - 1);
        assert(edge(g, u, w2) && ipath(g, w2, v, k));
    }
}

/// A set closed under the edges of `g` holds everything a path reaches from its members.
pub proof fn lemma_closed_reach(g: Seq<Vec<usize>>, m: Seq<bool>, u: int, v: int, k: int)
    requires
        m.len() == g.len(),
        0 <= u < m.len(),
        m[u],
        graph_ok(g),
        forall|a: int, t: int| 0 <= a < g.len() && m[a] && 0 <= t < g[a]@.len() ==> m[#[trigger] g[a]@[t] as int],
        ipath(g, u, v, k),
    ensures
        0 <= v < m.len() && m[v],
    decreases k,
{
    if k <= 1 {
        let t = choose|t: int| 0 <= t < g[u]@.len() && #[trigger] g[u]@[t] as int == v;
        assert(m[g[u]@[t] as int]);
    } else {
        let w = choose|w: int| #[trigger] edge(g, u, w) && ipath(g, w, v, k - 1);
        let t = choose|t: int| 0 <= t < g[u]@.len() && #[trigger] g[u]@[t] as int == w;
        assert(m[g[u]@[t] as int]);
        lemma_closed_reach(g, m, w, v, k - 1);
    }
}

/// Executable: the nodes of `g` reached from `starts` (`reach_from`), as marks.
pub fn reach_idx(g: &[Vec<usize>], starts: &[usize]) -> (m: Vec<bool>)
    requires
        graph_ok(g@),
        forall|i: int| 0 <= i < starts@.len() ==> (#[trigger] starts@[i] as int) < g@.len(),
    ensures
        m@.len() == g@.len(),
        forall|v: int| 0 <= v < g@.len() ==> (m@[v] <==> reach_from(g@, starts@, v)),
{
    let n = g.len();
    let mut m: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == g@.len(),
            i <= n,
            m@ =~= Seq::new(i as nat, |_i: int| false),
        decreases n - i,
    {
        m.push(false);
        i += 1;
    }
    proof {
        lemma_count_false(n as nat);
    }
    let mut order: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < starts.len()
        invariant
            n == g@.len(),
            graph_ok(g@),
            forall|i: int| 0 <= i < starts@.len() ==> (#[trigger] starts@[i] as int) < g@.len(),
            i <= starts@.len(),
            m@.len() == n,
            order@.len() == count_true(m@),
            forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q] as int) < n && m@[order@[q] as int],
            forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> exists|q: int| 0 <= q < order@.len() && order@[q] as int == v,
            forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> reach_from(g@, starts@, v),
            forall|q: int| 0 <= q < i ==> m@[#[trigger] starts@[q] as int],
        decreases starts@.len() - i,
    {
        let s = starts[i];
        if !m[s] {
            proof {
                lemma_count_set(m@, s as int);
            }
            let ghost m0 = m@;
            let ghost o0 = order@;
            m.set(s, true);
            order.push(s);
            proof {
                assert(order@[order@.len() - 1] == s);
                assert forall|v2: int| 0 <= v2 < n && #[trigger] m@[v2] implies exists|q: int| 0 <= q < order@.len() && order@[q] as int == v2 by {
                    if v2 != s as int {
                        assert(m0[v2]);
                        let q = choose|q: int| 0 <= q < o0.len() && o0[q] as int == v2;
                        assert(order@[q] == o0[q]);
                    }
                }
                assert(starts@[i as int] == s);
                assert(reach_from(g@, starts@, s as int));
            }
        }
        i += 1;
    }
    let mut p: usize = 0;
    proof {
        lemma_count_le(m@);
    }
    while p < order.len()
        invariant
            n == g@.len(),
            graph_ok(g@),
            m@.len() == n,
            p <= order@.len(),
            order@.len() == count_true(m@),
            order@.len() <= n,
            forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q] as int) < n && m@[order@[q] as int],
            forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> exists|q: int| 0 <= q < order@.len() && order@[q] as int == v,
            forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> reach_from(g@, starts@, v),
            forall|q: int| 0 <= q < starts@.len() ==> m@[#[trigger] starts@[q] as int],
            forall|q: int, t: int| 0 <= q < p && 0 <= t < g@[order@[q] as int]@.len() ==> m@[#[trigger] g@[order@[q] as int]@[t] as int],
        decreases n - p,
    {
        let u = order[p];
        let ghost p0 = p;
        let mut t: usize = 0;
        while t < g[u].len()
            invariant
                n == g@.len(),
                graph_ok(g@),
                u < n,
                m@[u as int],
                reach_from(g@, starts@, u as int),
                u == order@[p0 as int],
                p0 == p,
                p < order@.len(),
                m@.len() == n,
                t <= g@[u as int]@.len(),
                order@.len() == count_true(m@),
                forall|q: int| 0 <= q < order@.len() ==> (#[trigger] order@[q] as int) < n && m@[order@[q] as int],
                forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> exists|q: int| 0 <= q < order@.len() && order@[q] as int == v,
                forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> reach_from(g@, starts@, v),
                forall|q: int| 0 <= q < starts@.len() ==> m@[#[trigger] starts@[q] as int],
                forall|q: int, t2: int| 0 <= q < p && 0 <= t2 < g@[order@[q] as int]@.len() ==> m@[#[trigger] g@[order@[q] as int]@[t2] as int],
                forall|t2: int| 0 <= t2 < t ==> m@[#[trigger] g@[u as int]@[t2] as int],
            decreases g@[u as int]@.len() - t,
        {
            let v = g[u][t];
            proof {
                assert(g@[u as int]@[t as int] as int == v);
                assert((v as int) < n);
            }
            if !m[v] {
                proof {
                    lemma_count_set(m@, v as int);
                    // `v` is reached: one edge after `u`.
                    assert(edge(g@, u as int, v as int));
                    let i = choose|i: int|
                        0 <= i < starts@.len() && (starts@[i] as int == u as int || exists|k: int| #[trigger] ipath(g@, starts@[i] as int, u as int, k));
                    if starts@[i] as int == u as int {
                        assert(ipath(g@, starts@[i] as int, v as int, 1));
                    } else {
                        let k = choose|k: int| #[trigger] ipath(g@, starts@[i] as int, u as int, k);
                        lemma_ipath_snoc(g@, starts@[i] as int, u as int, v as int, k);
                    }
                    assert(reach_from(g@, starts@, v as int));
                }
                let ghost m0 = m@;
                let ghost o0 = order@;
                m.set(v, true);
                order.push(v);
                proof {
                    assert(order@[order@.len() - 1] == v);
                    assert forall|v2: int| 0 <= v2 < n && #[trigger] m@[v2] implies exists|q: int| 0 <= q < order@.len() && order@[q] as int == v2 by {
                        if v2 != v as int {
                            assert(m0[v2]);
                            let q = choose|q: int| 0 <= q < o0.len() && o0[q] as int == v2;
                            assert(order@[q] == o0[q]);
                        }
                    }
                }
            }
            t += 1;
        }
        proof {
            lemma_count_le(m@);
        }
        p += 1;
    }
    proof {
        assert forall|v: int| 0 <= v < g@.len() implies (m@[v] <==> reach_from(g@, starts@, v)) by {
            if reach_from(g@, starts@, v) {
                let i = choose|i: int|
                    0 <= i < starts@.len() && (starts@[i] as int == v || exists|k: int| #[trigger] ipath(g@, starts@[i] as int, v, k));
                if starts@[i] as int != v {
                    let k = choose|k: int| #[trigger] ipath(g@, starts@[i] as int, v, k);
                    assert forall|a: int, t: int| 0 <= a < g@.len() && m@[a] && 0 <= t < g@[a]@.len() implies m@[#[trigger] g@[a]@[t] as int] by {
                        let q = choose|q: int| 0 <= q < order@.len() && order@[q] as int == a;
                        assert(m@[g@[order@[q] as int]@[t] as int]);
                    }
                    lemma_closed_reach(g@, m@, starts@[i] as int, v, k);
                }
            }
        }
    }
    m
}

// --- The reference graph -----------------------------------------------------------------------

/// `names` and `rts` list the internal entities of the internal subset `x` with their
/// replacement texts (`rt_of`), as `interp::entities::internal_entities_of` returns them.
pub open spec fn rt_table(x: Seq<u32>, names: Seq<Vec<u32>>, rts: Seq<Vec<u32>>) -> bool {
    &&& names.len() == rts.len()
    &&& forall|n: Seq<u32>, r: Seq<u32>|
        #[trigger] rt_of(x, n, r) <==> exists|k: int| 0 <= k < names.len() && names[k]@ == n && rts[k]@ == r
}

/// `rf[k]` is the trace of `rts[k]` read in context `a` (`rt_refs`), if it has one.
pub open spec fn refs_table(rts: Seq<Vec<u32>>, a: bool, rf: Seq<Option<Trace>>) -> bool {
    &&& rf.len() == rts.len()
    &&& forall|k: int, ns: Seq<RefT>|
        0 <= k < rts.len() ==> (#[trigger] rt_refs(a, rts[k]@, ns) <==> (rf[k] is Some && refs_view(rf[k]->Some_0@) == ns))
}

/// The references an optional trace holds (none for no trace).
pub open spec fn out(o: Option<Trace>) -> Seq<RefT> {
    match o {
        Some(v) => refs_view(v@),
        None => Seq::empty(),
    }
}

/// `e` is one of the nodes `nv`.
pub open spec fn in_nodes(nv: Seq<RefT>, e: RefT) -> bool {
    exists|v: int| 0 <= v < nv.len() && #[trigger] nv[v] == e
}

/// `(b, m)` is a reference of a replacement text of `n` among the first `k` of the tables.
pub open spec fn kedge_upto(names: Seq<Vec<u32>>, rf: Seq<Option<Trace>>, n: Seq<u32>, k: int, b: bool, m: Seq<u32>) -> bool {
    exists|k2: int, t: int| 0 <= k2 < k && names[k2]@ == n && 0 <= t < out(rf[k2]).len() && #[trigger] out(rf[k2])[t] == (b, m)
}

/// `(b, m)` is a reference of a replacement text of `n`, by the tables.
pub open spec fn kedge(names: Seq<Vec<u32>>, rf: Seq<Option<Trace>>, n: Seq<u32>, b: bool, m: Seq<u32>) -> bool {
    kedge_upto(names, rf, n, names.len() as int, b, m)
}

/// One of the indices `sc` is a node `(b, m)`.
pub open spec fn sc_has(nv: Seq<RefT>, sc: Seq<usize>, b: bool, m: Seq<u32>) -> bool {
    exists|t: int| 0 <= t < sc.len() && nv[#[trigger] sc[t] as int] == (b, m)
}

/// The tables give the edges of the spec.
pub proof fn lemma_kedge(
    x: Seq<u32>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    a: bool,
    rf: Seq<Option<Trace>>,
    n: Seq<u32>,
    b: bool,
    m: Seq<u32>,
)
    requires
        rt_table(x, names, rts),
        refs_table(rts, a, rf),
    ensures
        ref_edge(x, a, n, b, m) <==> kedge(names, rf, n, b, m),
{
    if ref_edge(x, a, n, b, m) {
        let (r, ns, kk) = choose|r: Seq<u32>, ns: Seq<RefT>, kk: int|
            rt_of(x, n, r) && #[trigger] rt_refs(a, r, ns) && 0 <= kk < ns.len() && #[trigger] ns[kk] == (b, m);
        let k = choose|k: int| 0 <= k < names.len() && names[k]@ == n && rts[k]@ == r;
        assert(rt_refs(a, rts[k]@, ns));
        assert(out(rf[k])[kk] == (b, m));
    }
    if kedge(names, rf, n, b, m) {
        let (k, t) = choose|k: int, t: int| 0 <= k < names.len() && names[k]@ == n && 0 <= t < out(rf[k]).len() && #[trigger] out(rf[k])[t] == (b, m);
        assert(out(rf[k])[t] == (b, m));
        let ns = refs_view(rf[k]->Some_0@);
        assert(rt_refs(a, rts[k]@, ns));
        assert(rt_of(x, n, rts[k]@));
        assert(ns[t] == (b, m));
    }
}

/// `g` over the nodes `nv` has exactly the edges of the spec.
pub open spec fn graph_of(x: Seq<u32>, nv: Seq<RefT>, g: Seq<Vec<usize>>) -> bool {
    &&& g.len() == nv.len()
    &&& graph_ok(g)
    &&& forall|u: int, b: bool, m: Seq<u32>|
        0 <= u < nv.len() ==> (#[trigger] ref_edge(x, nv[u].0, nv[u].1, b, m) <==> exists|v: int| edge(g, u, v) && nv[v] == (b, m))
}

/// Executable: where `(a, n)` is among the nodes, if it is.
pub fn find_ref(nodes: &[(bool, Vec<u32>)], a: bool, n: &[u32]) -> (r: Option<usize>)
    ensures
        r is Some ==> (r->Some_0 as int) < nodes@.len() && refs_view(nodes@)[r->Some_0 as int] == (a, n@),
        r is None ==> !in_nodes(refs_view(nodes@), (a, n@)),
{
    let mut i: usize = 0;
    while i < nodes.len()
        invariant
            i <= nodes@.len(),
            forall|j: int| 0 <= j < i ==> refs_view(nodes@)[j] != (a, n@),
        decreases nodes@.len() - i,
    {
        if nodes[i].0 == a && seq_eq(nodes[i].1.as_slice(), n) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// No two nodes hold the same reference.
pub open spec fn distinct(nv: Seq<RefT>) -> bool {
    forall|i: int, j: int| 0 <= i < nv.len() && 0 <= j < nv.len() && i != j ==> #[trigger] nv[i] != #[trigger] nv[j]
}

/// Executable: the index of `(a, n)` among the nodes, adding it if it is not there.
fn add_ref(nodes: &mut Vec<(bool, Vec<u32>)>, a: bool, n: &[u32]) -> (i: usize)
    requires
        distinct(refs_view(old(nodes)@)),
    ensures
        distinct(refs_view(final(nodes)@)),
        final(nodes)@.len() >= old(nodes)@.len(),
        forall|j: int| 0 <= j < old(nodes)@.len() ==> #[trigger] refs_view(final(nodes)@)[j] == refs_view(old(nodes)@)[j],
        (i as int) < final(nodes)@.len(),
        refs_view(final(nodes)@)[i as int] == (a, n@),
{
    match find_ref(nodes.as_slice(), a, n) {
        Some(i) => i,
        None => {
            nodes.push((a, copy_slice(n)));
            proof {
                assert(refs_view(nodes@)[nodes@.len() - 1] == (a, n@));
                assert forall|i: int, j: int| 0 <= i < refs_view(nodes@).len() && 0 <= j < refs_view(nodes@).len() && i != j implies #[trigger] refs_view(nodes@)[i] != #[trigger] refs_view(nodes@)[j] by {
                    let last = nodes@.len() - 1;
                    if i < last && j < last {
                        assert(refs_view(nodes@)[i] == refs_view(old(nodes)@)[i]);
                        assert(refs_view(nodes@)[j] == refs_view(old(nodes)@)[j]);
                    } else if i == last {
                        assert(refs_view(nodes@)[j] == refs_view(old(nodes)@)[j]);
                        assert(!in_nodes(refs_view(old(nodes)@), (a, n@)));
                    } else {
                        assert(refs_view(nodes@)[i] == refs_view(old(nodes)@)[i]);
                        assert(!in_nodes(refs_view(old(nodes)@), (a, n@)));
                    }
                }
                assert forall|j: int| 0 <= j < old(nodes)@.len() implies #[trigger] refs_view(nodes@)[j] == refs_view(old(nodes)@)[j] by {
                    assert(nodes@[j] == old(nodes)@[j]);
                }
            }
            nodes.len() - 1
        },
    }
}

/// Executable: adds the references of `o` to the nodes.
fn add_refs(nodes: &mut Vec<(bool, Vec<u32>)>, o: &Option<Trace>)
    requires
        distinct(refs_view(old(nodes)@)),
    ensures
        distinct(refs_view(final(nodes)@)),
        final(nodes)@.len() >= old(nodes)@.len(),
        forall|j: int| 0 <= j < old(nodes)@.len() ==> #[trigger] refs_view(final(nodes)@)[j] == refs_view(old(nodes)@)[j],
        forall|t: int| 0 <= t < out(*o).len() ==> in_nodes(refs_view(final(nodes)@), #[trigger] out(*o)[t]),
{
    if let Some(v) = o {
        let mut t: usize = 0;
        while t < v.len()
            invariant
                out(*o) == refs_view(v@),
                t <= v@.len(),
                distinct(refs_view(nodes@)),
                nodes@.len() >= old(nodes)@.len(),
                forall|j: int| 0 <= j < old(nodes)@.len() ==> #[trigger] refs_view(nodes@)[j] == refs_view(old(nodes)@)[j],
                forall|t2: int| 0 <= t2 < t ==> in_nodes(refs_view(nodes@), #[trigger] out(*o)[t2]),
            decreases v@.len() - t,
        {
            let ghost before = nodes@;
            let _i = add_ref(nodes, v[t].0, v[t].1.as_slice());
            proof {
                assert(out(*o)[t as int] == (v@[t as int].0, v@[t as int].1@));
                assert(refs_view(nodes@)[_i as int] == out(*o)[t as int]);
                assert forall|t2: int| 0 <= t2 < t + 1 implies in_nodes(refs_view(nodes@), #[trigger] out(*o)[t2]) by {
                    if t2 < t {
                        assert(in_nodes(refs_view(before), out(*o)[t2]));
                        let w = choose|w: int| 0 <= w < refs_view(before).len() && #[trigger] refs_view(before)[w] == out(*o)[t2];
                        assert(refs_view(nodes@)[w] == refs_view(before)[w]);
                    }
                }
            }
            t += 1;
        }
    }
}

/// Executable: the successors among the nodes of `(a, n)`: an index for each reference of each
/// replacement text of `n`, read in context `a`.
#[allow(clippy::collapsible_if)]
fn succ_of(nodes: &[(bool, Vec<u32>)], names: &[Vec<u32>], rf: &[Option<Trace>], n: &[u32]) -> (sc: Vec<usize>)
    requires
        rf@.len() == names@.len(),
        forall|k: int, t: int| 0 <= k < rf@.len() && 0 <= t < out(rf@[k]).len() ==> in_nodes(refs_view(nodes@), #[trigger] out(rf@[k])[t]),
    ensures
        forall|t: int| 0 <= t < sc@.len() ==> (#[trigger] sc@[t] as int) < nodes@.len(),
        forall|b: bool, m: Seq<u32>| #[trigger] kedge(names@, rf@, n@, b, m) <==> sc_has(refs_view(nodes@), sc@, b, m),
{
    let mut sc: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < names.len()
        invariant
            rf@.len() == names@.len(),
            k <= names@.len(),
            forall|k: int, t: int| 0 <= k < rf@.len() && 0 <= t < out(rf@[k]).len() ==> in_nodes(refs_view(nodes@), #[trigger] out(rf@[k])[t]),
            forall|t: int| 0 <= t < sc@.len() ==> (#[trigger] sc@[t] as int) < nodes@.len(),
            forall|b: bool, m: Seq<u32>| #[trigger] kedge_upto(names@, rf@, n@, k as int, b, m) <==> sc_has(refs_view(nodes@), sc@, b, m),
        decreases names@.len() - k,
    {
        let ghost sc0 = sc@;
        if seq_eq(names[k].as_slice(), n) {
            if let Some(v) = &rf[k] {
                let mut t: usize = 0;
                while t < v.len()
                    invariant
                        rf@.len() == names@.len(),
                        k < names@.len(),
                        names@[k as int]@ == n@,
                        out(rf@[k as int]) == refs_view(v@),
                        t <= v@.len(),
                        forall|k: int, t: int| 0 <= k < rf@.len() && 0 <= t < out(rf@[k]).len() ==> in_nodes(refs_view(nodes@), #[trigger] out(rf@[k])[t]),
                        sc@.len() == sc0.len() + t,
                        forall|j: int| 0 <= j < sc0.len() ==> #[trigger] sc@[j] == sc0[j],
                        forall|t: int| 0 <= t < sc@.len() ==> (#[trigger] sc@[t] as int) < nodes@.len(),
                        forall|j: int| 0 <= j < t ==> refs_view(nodes@)[#[trigger] sc@[sc0.len() + j] as int] == out(rf@[k as int])[j],
                    decreases v@.len() - t,
                {
                    proof {
                        assert(in_nodes(refs_view(nodes@), out(rf@[k as int])[t as int]));
                        assert(out(rf@[k as int])[t as int] == (v@[t as int].0, v@[t as int].1@));
                    }
                    let i = find_ref(nodes, v[t].0, v[t].1.as_slice());
                    let i = i.unwrap();
                    sc.push(i);
                    proof {
                        assert(sc@[sc0.len() + t] == i);
                    }
                    t += 1;
                }
            }
        }
        proof {
            lemma_succ_step(refs_view(nodes@), names@, rf@, n@, k as int, sc0, sc@);
        }
        k += 1;
    }
    sc
}

/// One more replacement text in `succ_of`.
proof fn lemma_succ_step(
    nv: Seq<RefT>,
    names: Seq<Vec<u32>>,
    rf: Seq<Option<Trace>>,
    n: Seq<u32>,
    k: int,
    sc0: Seq<usize>,
    sc: Seq<usize>,
)
    requires
        0 <= k < names.len(),
        rf.len() == names.len(),
        sc.len() == sc0.len() + if names[k]@ == n { out(rf[k]).len() } else { 0 },
        forall|j: int| 0 <= j < sc0.len() ==> #[trigger] sc[j] == sc0[j],
        forall|j: int| 0 <= j < sc.len() - sc0.len() ==> nv[#[trigger] sc[sc0.len() + j] as int] == out(rf[k])[j],
        forall|b: bool, m: Seq<u32>| #[trigger] kedge_upto(names, rf, n, k, b, m) <==> sc_has(nv, sc0, b, m),
    ensures
        forall|b: bool, m: Seq<u32>| #[trigger] kedge_upto(names, rf, n, k + 1, b, m) <==> sc_has(nv, sc, b, m),
{
    assert forall|b: bool, m: Seq<u32>| #[trigger] kedge_upto(names, rf, n, k + 1, b, m) <==> sc_has(nv, sc, b, m) by {
        let lk = out(rf[k]);
        if kedge_upto(names, rf, n, k + 1, b, m) {
            let (k2, t2) = choose|k2: int, t: int| 0 <= k2 < k + 1 && names[k2]@ == n && 0 <= t < out(rf[k2]).len() && #[trigger] out(rf[k2])[t] == (b, m);
            if k2 < k {
                assert(kedge_upto(names, rf, n, k, b, m));
                assert(sc_has(nv, sc0, b, m));
                let t3 = choose|t: int| 0 <= t < sc0.len() && nv[#[trigger] sc0[t] as int] == (b, m);
                assert(sc[t3] == sc0[t3]);
                assert(nv[sc[t3] as int] == (b, m));
            } else {
                assert(names[k]@ == n);
                assert(nv[sc[sc0.len() + t2] as int] == out(rf[k])[t2]);
                assert(nv[sc[sc0.len() + t2] as int] == (b, m));
            }
            assert(sc_has(nv, sc, b, m));
        }
        if sc_has(nv, sc, b, m) {
            let t2 = choose|t: int| 0 <= t < sc.len() && nv[#[trigger] sc[t] as int] == (b, m);
            if t2 < sc0.len() {
                assert(sc[t2] == sc0[t2]);
                assert(sc_has(nv, sc0, b, m));
                assert(kedge_upto(names, rf, n, k, b, m));
                let (k2, t3) = choose|k2: int, t: int| 0 <= k2 < k && names[k2]@ == n && 0 <= t < out(rf[k2]).len() && #[trigger] out(rf[k2])[t] == (b, m);
                assert(out(rf[k2])[t3] == (b, m));
            } else {
                let j = t2 - sc0.len();
                assert(nv[sc[sc0.len() + j] as int] == lk[j]);
                assert(lk[j] == (b, m));
                assert(names[k]@ == n);
                assert(out(rf[k])[j] == (b, m));
            }
            assert(kedge_upto(names, rf, n, k + 1, b, m));
        }
    }
}

/// The edges of node `u` are those of the spec.
pub open spec fn node_edges(x: Seq<u32>, nv: Seq<RefT>, g: Seq<Vec<usize>>, u: int) -> bool {
    forall|b: bool, m: Seq<u32>| #[trigger] ref_edge(x, nv[u].0, nv[u].1, b, m) <==> exists|v: int| edge(g, u, v) && nv[v] == (b, m)
}

/// Growing the nodes keeps what they hold.
proof fn lemma_grow(old: Seq<RefT>, new: Seq<RefT>)
    requires
        new.len() >= old.len(),
        forall|j: int| 0 <= j < old.len() ==> #[trigger] new[j] == old[j],
    ensures
        forall|e: RefT| #[trigger] in_nodes(old, e) ==> in_nodes(new, e),
{
    assert forall|e: RefT| #[trigger] in_nodes(old, e) implies in_nodes(new, e) by {
        let v = choose|v: int| 0 <= v < old.len() && #[trigger] old[v] == e;
        assert(new[v] == e);
    }
}

/// The reference graph: its nodes, its edges, and where each root is.
pub struct RefGraph {
    pub nodes: Vec<(bool, Vec<u32>)>,
    pub g: Vec<Vec<usize>>,
    pub starts: Vec<usize>,
}

/// Executable: the reference graph over the roots and the references of every replacement
/// text in both contexts, with exactly the edges of the spec.
pub fn build_graph(Ghost(x): Ghost<Seq<u32>>, t: &Tables, roots: &[(bool, Vec<u32>)]) -> (res: RefGraph)
    requires
        tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
    ensures
        graph_of(x, refs_view(res.nodes@), res.g@),
        distinct(refs_view(res.nodes@)),
        forall|k: int, j: int| 0 <= k < t.rc@.len() && 0 <= j < out(t.rc@[k]).len() ==> in_nodes(refs_view(res.nodes@), #[trigger] out(t.rc@[k])[j]),
        forall|k: int, j: int| 0 <= k < t.ra@.len() && 0 <= j < out(t.ra@[k]).len() ==> in_nodes(refs_view(res.nodes@), #[trigger] out(t.ra@[k])[j]),
        res.starts@.len() == roots@.len(),
        forall|i: int| 0 <= i < roots@.len() ==> (#[trigger] res.starts@[i] as int) < res.nodes@.len(),
        forall|i: int| 0 <= i < roots@.len() ==> refs_view(res.nodes@)[#[trigger] res.starts@[i] as int] == refs_view(roots@)[i],
{
    let names = &t.names;
    let rts = &t.rts;
    let rc = &t.rc;
    let ra = &t.ra;
    let mut nodes: Vec<(bool, Vec<u32>)> = Vec::new();
    let mut starts: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < roots.len()
        invariant
            i <= roots@.len(),
            starts@.len() == i,
            distinct(refs_view(nodes@)),
            forall|q: int| 0 <= q < i ==> (#[trigger] starts@[q] as int) < nodes@.len(),
            forall|q: int| 0 <= q < i ==> refs_view(nodes@)[#[trigger] starts@[q] as int] == refs_view(roots@)[q],
        decreases roots@.len() - i,
    {
        let ghost before = nodes@;
        let v = add_ref(&mut nodes, roots[i].0, roots[i].1.as_slice());
        starts.push(v);
        proof {
            assert forall|q: int| 0 <= q < i + 1 implies refs_view(nodes@)[#[trigger] starts@[q] as int] == refs_view(roots@)[q] by {
                if q < i {
                    assert(refs_view(nodes@)[starts@[q] as int] == refs_view(before)[starts@[q] as int]);
                }
            }
        }
        i += 1;
    }
    let mut k: usize = 0;
    while k < rts.len()
        invariant
            k <= rts@.len(),
            rc@.len() == rts@.len(),
            ra@.len() == rts@.len(),
            starts@.len() == roots@.len(),
            distinct(refs_view(nodes@)),
            forall|q: int| 0 <= q < roots@.len() ==> (#[trigger] starts@[q] as int) < nodes@.len(),
            forall|q: int| 0 <= q < roots@.len() ==> refs_view(nodes@)[#[trigger] starts@[q] as int] == refs_view(roots@)[q],
            forall|k2: int, t: int| 0 <= k2 < k && 0 <= t < out(rc@[k2]).len() ==> in_nodes(refs_view(nodes@), #[trigger] out(rc@[k2])[t]),
            forall|k2: int, t: int| 0 <= k2 < k && 0 <= t < out(ra@[k2]).len() ==> in_nodes(refs_view(nodes@), #[trigger] out(ra@[k2])[t]),
        decreases rts@.len() - k,
    {
        let ghost n0 = nodes@;
        add_refs(&mut nodes, &rc[k]);
        let ghost n1 = nodes@;
        add_refs(&mut nodes, &ra[k]);
        proof {
            lemma_grow(refs_view(n0), refs_view(n1));
            lemma_grow(refs_view(n1), refs_view(nodes@));
            assert forall|q: int| 0 <= q < roots@.len() implies refs_view(nodes@)[#[trigger] starts@[q] as int] == refs_view(roots@)[q] by {
                assert(refs_view(n1)[starts@[q] as int] == refs_view(n0)[starts@[q] as int]);
            }
            assert forall|k2: int, t: int| 0 <= k2 < k + 1 && 0 <= t < out(rc@[k2]).len() implies in_nodes(refs_view(nodes@), #[trigger] out(rc@[k2])[t]) by {
                if k2 < k {
                    assert(in_nodes(refs_view(n0), out(rc@[k2])[t]));
                } else {
                    assert(in_nodes(refs_view(n1), out(rc@[k2])[t]));
                }
            }
            assert forall|k2: int, t: int| 0 <= k2 < k + 1 && 0 <= t < out(ra@[k2]).len() implies in_nodes(refs_view(nodes@), #[trigger] out(ra@[k2])[t]) by {
                if k2 < k {
                    assert(in_nodes(refs_view(n0), out(ra@[k2])[t]));
                }
            }
        }
        k += 1;
    }
    let ghost nv = refs_view(nodes@);
    let mut g: Vec<Vec<usize>> = Vec::new();
    let mut u: usize = 0;
    while u < nodes.len()
        invariant
            nv == refs_view(nodes@),
            distinct(nv),
            rt_table(x, names@, rts@),
            refs_table(rts@, false, rc@),
            refs_table(rts@, true, ra@),
            rc@.len() == names@.len(),
            ra@.len() == names@.len(),
            u <= nodes@.len(),
            g@.len() == u,
            forall|k2: int, t: int| 0 <= k2 < rc@.len() && 0 <= t < out(rc@[k2]).len() ==> in_nodes(nv, #[trigger] out(rc@[k2])[t]),
            forall|k2: int, t: int| 0 <= k2 < ra@.len() && 0 <= t < out(ra@[k2]).len() ==> in_nodes(nv, #[trigger] out(ra@[k2])[t]),
            forall|u2: int, t: int| 0 <= u2 < u && 0 <= t < g@[u2]@.len() ==> (#[trigger] g@[u2]@[t] as int) < nodes@.len(),
            forall|u2: int| 0 <= u2 < u ==> #[trigger] node_edges(x, nv, g@, u2),
        decreases nodes@.len() - u,
    {
        let a = nodes[u].0;
        let sc = if a {
            succ_of(nodes.as_slice(), names.as_slice(), ra.as_slice(), nodes[u].1.as_slice())
        } else {
            succ_of(nodes.as_slice(), names.as_slice(), rc.as_slice(), nodes[u].1.as_slice())
        };
        let ghost g0 = g@;
        g.push(sc);
        proof {
            assert(nv[u as int] == (a, nodes@[u as int].1@));
            assert forall|u2: int| 0 <= u2 < u + 1 implies #[trigger] node_edges(x, nv, g@, u2) by {
                assert(g@[u2] == if u2 < u { g0[u2] } else { sc });
                assert forall|w: int| #[trigger] edge(g@, u2, w) <==> (u2 < u && edge(g0, u2, w)) || (u2 == u && exists|t: int| 0 <= t < sc@.len() && #[trigger] sc@[t] as int == w) by {}
                if u2 < u {
                    assert(node_edges(x, nv, g0, u2));
                    assert forall|b: bool, m: Seq<u32>| #[trigger] ref_edge(x, nv[u2].0, nv[u2].1, b, m) <==> exists|v: int| edge(g@, u2, v) && nv[v] == (b, m) by {
                        if ref_edge(x, nv[u2].0, nv[u2].1, b, m) {
                            let v = choose|v: int| edge(g0, u2, v) && nv[v] == (b, m);
                            assert(edge(g@, u2, v));
                        }
                    }
                } else {
                    assert forall|b: bool, m: Seq<u32>| #[trigger] ref_edge(x, nv[u2].0, nv[u2].1, b, m) <==> exists|v: int| edge(g@, u2, v) && nv[v] == (b, m) by {
                        if a {
                            lemma_kedge(x, names@, rts@, true, ra@, nodes@[u as int].1@, b, m);
                        } else {
                            lemma_kedge(x, names@, rts@, false, rc@, nodes@[u as int].1@, b, m);
                        }
                        if ref_edge(x, nv[u2].0, nv[u2].1, b, m) {
                            assert(sc_has(nv, sc@, b, m));
                            let t = choose|t: int| 0 <= t < sc@.len() && nv[#[trigger] sc@[t] as int] == (b, m);
                            assert(edge(g@, u2, sc@[t] as int));
                        }
                        if exists|v: int| edge(g@, u2, v) && nv[v] == (b, m) {
                            let v = choose|v: int| edge(g@, u2, v) && nv[v] == (b, m);
                            let t = choose|t: int| 0 <= t < sc@.len() && #[trigger] sc@[t] as int == v;
                            assert(sc_has(nv, sc@, b, m));
                        }
                    }
                }
            }
            assert forall|u2: int, t: int| 0 <= u2 < u + 1 && 0 <= t < g@[u2]@.len() implies (#[trigger] g@[u2]@[t] as int) < nodes@.len() by {
                if u2 < u {
                    assert(g@[u2] == g0[u2]);
                }
            }
        }
        u += 1;
    }
    proof {
        assert forall|u2: int, b: bool, m: Seq<u32>| 0 <= u2 < nv.len() implies (#[trigger] ref_edge(x, nv[u2].0, nv[u2].1, b, m) <==> exists|v: int| edge(g@, u2, v) && nv[v] == (b, m)) by {
            assert(node_edges(x, nv, g@, u2));
        }
    }
    RefGraph { nodes, g, starts }
}

/// A path of more than one edge starts with an edge.
proof fn lemma_ref_path_step(x: Seq<u32>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>, k: nat)
    requires
        k > 1,
        ref_path(x, a, n, b, m, k),
    ensures
        exists|a2: bool, n2: Seq<u32>| ref_edge(x, a, n, a2, n2) && ref_path(x, a2, n2, b, m, (k - 1) as nat),
{
}

/// A path ends at a node.
proof fn lemma_ipath_end(g: Seq<Vec<usize>>, u: int, v: int, k: int)
    requires
        graph_ok(g),
        ipath(g, u, v, k),
    ensures
        0 <= v < g.len(),
    decreases k,
{
    if k <= 1 {
        let t = choose|t: int| 0 <= t < g[u]@.len() && #[trigger] g[u]@[t] as int == v;
        assert((g[u]@[t] as int) < g.len());
    } else {
        let w = choose|w: int| #[trigger] edge(g, u, w) && ipath(g, w, v, k - 1);
        lemma_ipath_end(g, w, v, k - 1);
    }
}

/// Paths in a graph with the edges of the spec are the spec's paths.
proof fn lemma_path(x: Seq<u32>, nv: Seq<RefT>, g: Seq<Vec<usize>>, u: int, b: bool, m: Seq<u32>, k: nat)
    requires
        graph_of(x, nv, g),
        0 <= u < nv.len(),
    ensures
        ref_path(x, nv[u].0, nv[u].1, b, m, k) <==> exists|v: int| ipath(g, u, v, k as int) && nv[v] == (b, m),
    decreases k,
{
    if k <= 1 {
        if k == 1 {
            assert(ref_edge(x, nv[u].0, nv[u].1, b, m) <==> exists|v: int| edge(g, u, v) && nv[v] == (b, m));
            if exists|v: int| edge(g, u, v) && nv[v] == (b, m) {
                let v = choose|v: int| edge(g, u, v) && nv[v] == (b, m);
                assert(ipath(g, u, v, 1));
            }
        }
    } else {
        let k1 = (k - 1) as nat;
        if ref_path(x, nv[u].0, nv[u].1, b, m, k) {
            let (a0, n0) = nv[u];
            assert(ref_path(x, a0, n0, b, m, k));
            lemma_ref_path_step(x, a0, n0, b, m, k);
            let (a2, n2) = choose|a2: bool, n2: Seq<u32>| ref_edge(x, nv[u].0, nv[u].1, a2, n2) && ref_path(x, a2, n2, b, m, k1);
            let w = choose|w: int| edge(g, u, w) && nv[w] == (a2, n2);
            let t = choose|t: int| 0 <= t < g[u]@.len() && #[trigger] g[u]@[t] as int == w;
            assert(graph_ok(g));
            assert((g[u]@[t] as int) < g.len());
            assert(w < nv.len());
            lemma_path(x, nv, g, w, b, m, k1);
            let v = choose|v: int| ipath(g, w, v, k1 as int) && nv[v] == (b, m);
            assert(ipath(g, u, v, k as int));
        }
        if exists|v: int| ipath(g, u, v, k as int) && nv[v] == (b, m) {
            let v = choose|v: int| ipath(g, u, v, k as int) && nv[v] == (b, m);
            let w = choose|w: int| #[trigger] edge(g, u, w) && ipath(g, w, v, k - 1);
            let t = choose|t: int| 0 <= t < g[u]@.len() && #[trigger] g[u]@[t] as int == w;
            assert(graph_ok(g));
            assert((g[u]@[t] as int) < g.len());
            assert(w < nv.len());
            lemma_path(x, nv, g, w, b, m, k1);
            assert(ref_path(x, nv[w].0, nv[w].1, b, m, k1));
            assert(ref_edge(x, nv[u].0, nv[u].1, nv[w].0, nv[w].1));
        }
    }
}

/// The references of the roots `roots`, and those reached from them: what `reachable` says of
/// one split of the document.
pub open spec fn from_roots(x: Seq<u32>, roots: Seq<RefT>, a: bool, n: Seq<u32>) -> bool {
    exists|k: int| 0 <= k < roots.len() && (roots[k] == (a, n) || exists|kk: nat| #[trigger] ref_path(x, roots[k].0, roots[k].1, a, n, kk))
}

/// The marks of a search from the roots are the references `from_roots` reaches.
pub(crate) proof fn lemma_reach(x: Seq<u32>, nv: Seq<RefT>, g: Seq<Vec<usize>>, roots: Seq<RefT>, starts: Seq<usize>, mk: Seq<bool>)
    requires
        graph_of(x, nv, g),
        starts.len() == roots.len(),
        forall|i: int| 0 <= i < roots.len() ==> (#[trigger] starts[i] as int) < nv.len(),
        forall|i: int| 0 <= i < roots.len() ==> nv[#[trigger] starts[i] as int] == roots[i],
        mk.len() == g.len(),
        forall|v: int| 0 <= v < g.len() ==> (mk[v] <==> reach_from(g, starts, v)),
    ensures
        forall|a: bool, n: Seq<u32>| #[trigger] from_roots(x, roots, a, n) <==> exists|v: int| 0 <= v < nv.len() && mk[v] && nv[v] == (a, n),
{
    assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(x, roots, a, n) <==> exists|v: int| 0 <= v < nv.len() && mk[v] && nv[v] == (a, n) by {
        if from_roots(x, roots, a, n) {
            let k = choose|k: int| 0 <= k < roots.len() && (roots[k] == (a, n) || exists|kk: nat| #[trigger] ref_path(x, roots[k].0, roots[k].1, a, n, kk));
            let s = starts[k] as int;
            if roots[k] == (a, n) {
                assert(reach_from(g, starts, s));
                assert(mk[s]);
            } else {
                let kk = choose|kk: nat| #[trigger] ref_path(x, roots[k].0, roots[k].1, a, n, kk);
                lemma_path(x, nv, g, s, a, n, kk);
                let v = choose|v: int| ipath(g, s, v, kk as int) && nv[v] == (a, n);
                assert(ipath(g, starts[k] as int, v, kk as int));
                lemma_ipath_end(g, s, v, kk as int);
                assert(reach_from(g, starts, v));
                assert(mk[v]);
            }
        }
        if exists|v: int| 0 <= v < nv.len() && mk[v] && nv[v] == (a, n) {
            let v = choose|v: int| 0 <= v < nv.len() && mk[v] && nv[v] == (a, n);
            assert(reach_from(g, starts, v));
            let i = choose|i: int| 0 <= i < starts.len() && (starts[i] as int == v || exists|k: int| #[trigger] ipath(g, starts[i] as int, v, k));
            if starts[i] as int == v {
                assert(roots[i] == (a, n));
            } else {
                let k = choose|k: int| #[trigger] ipath(g, starts[i] as int, v, k);
                assert(k >= 1) by {
                    if k < 1 {
                        assert(!ipath(g, starts[i] as int, v, k));
                    }
                }
                lemma_path(x, nv, g, starts[i] as int, a, n, k as nat);
                assert(ref_path(x, roots[i].0, roots[i].1, a, n, k as nat));
            }
            assert(from_roots(x, roots, a, n));
        }
    }
}

// --- The constraints at one reference -----------------------------------------------------------

/// The step-3 constraint `w` holds at the reference `(a, n)` (decision 0006): 0 No Recursion,
/// 2 replacement text is `content` (in content), 3 no `<` (in an attribute value), 4
/// replacement text is attribute value text (in an attribute value), 5 Entity Declared (where
/// it applies, `interp::entities::x_refs_ok`), 6 Parsed Entity, 7 No External Entity
/// References (in an attribute value). Constraint 1, Legal
/// Character in entity values, is about the whole internal subset, not one reference (ledger
/// 0011), so it holds at every reference here and is checked per subset
/// (`interp::entities::x_first_broken`). `lemma_reach_ok` and `lemma_x_ok` tie the others to
/// the spec's constraints.
pub open spec fn node_ok(w: int, x: Seq<u32>, y: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    if w == 0 {
        forall|b: bool, k: nat| !#[trigger] ref_path(x, a, n, b, n, k)
    } else if w == 1 {
        forall|r: Seq<u32>, cs: Seq<RefT>| #[trigger] rt_of(x, n, r) && #[trigger] rt_char_refs(a, r, cs) ==> cs_legal(cs)
    } else if w == 2 {
        !a ==> forall|r: Seq<u32>| #[trigger] rt_of(x, n, r) ==> p_content()(r)
    } else if w == 3 {
        a ==> forall|r: Seq<u32>, k: int| #[trigger] rt_of(x, n, r) && 0 <= k < r.len() ==> #[trigger] r[k] != 0x3C
    } else if w == 4 {
        a ==> forall|r: Seq<u32>| #[trigger] rt_of(x, n, r) ==> exists|ns: Seq<RefT>| rt_refs(true, r, ns)
    } else if w == 5 {
        declared_names(y)(n)
    } else if w == 6 {
        !ge_binds(x, n, unparsed_def())
    } else {
        a ==> !ge_binds(x, n, external_def())
    }
}

/// The nodes reached from the successors of `v` are those reached from `v` by a path.
proof fn lemma_reach_succ(g: Seq<Vec<usize>>, v: int, q: int)
    requires
        graph_ok(g),
        0 <= v < g.len(),
    ensures
        reach_from(g, g[v]@, q) <==> exists|k: int| #[trigger] ipath(g, v, q, k),
{
    if reach_from(g, g[v]@, q) {
        let i = choose|i: int| 0 <= i < g[v]@.len() && (g[v]@[i] as int == q || exists|k: int| #[trigger] ipath(g, g[v]@[i] as int, q, k));
        let s = g[v]@[i] as int;
        assert(edge(g, v, s));
        if s == q {
            assert(ipath(g, v, q, 1));
        } else {
            let k = choose|k: int| #[trigger] ipath(g, s, q, k);
            assert(k >= 1) by {
                if k < 1 {
                    assert(!ipath(g, s, q, k));
                }
            }
            assert(ipath(g, v, q, k + 1));
        }
    }
    if exists|k: int| #[trigger] ipath(g, v, q, k) {
        let k = choose|k: int| #[trigger] ipath(g, v, q, k);
        if k <= 1 {
            let t = choose|t: int| 0 <= t < g[v]@.len() && #[trigger] g[v]@[t] as int == q;
            assert(g[v]@[t] as int == q);
        } else {
            let w = choose|w: int| #[trigger] edge(g, v, w) && ipath(g, w, q, k - 1);
            let t = choose|t: int| 0 <= t < g[v]@.len() && #[trigger] g[v]@[t] as int == w;
            assert(ipath(g, g[v]@[t] as int, q, k - 1));
        }
    }
}

/// Executable check of No Recursion at the node `v`.
fn no_recursion_at(Ghost(x): Ghost<Seq<u32>>, Ghost(y): Ghost<Seq<u32>>, nodes: &[(bool, Vec<u32>)], g: &[Vec<usize>], v: usize) -> (r: bool)
    requires
        graph_of(x, refs_view(nodes@), g@),
        v < nodes@.len(),
    ensures
        r == node_ok(0, x, y, refs_view(nodes@)[v as int].0, refs_view(nodes@)[v as int].1),
{
    let ghost nv = refs_view(nodes@);
    proof {
        assert forall|i: int| 0 <= i < g@[v as int]@.len() implies (#[trigger] g@[v as int]@[i] as int) < g@.len() by {}
    }
    let mk = reach_idx(g, g[v].as_slice());
    let mut q: usize = 0;
    while q < nodes.len()
        invariant
            nv == refs_view(nodes@),
            graph_of(x, nv, g@),
            v < nodes@.len(),
            q <= nodes@.len(),
            mk@.len() == g@.len(),
            forall|q2: int| 0 <= q2 < g@.len() ==> (mk@[q2] <==> reach_from(g@, g@[v as int]@, q2)),
            forall|q2: int| 0 <= q2 < q ==> !(mk@[q2] && nv[q2].1 == nv[v as int].1),
        decreases nodes@.len() - q,
    {
        if mk[q] && seq_eq(nodes[q].1.as_slice(), nodes[v].1.as_slice()) {
            proof {
                lemma_reach_succ(g@, v as int, q as int);
                let k = choose|k: int| #[trigger] ipath(g@, v as int, q as int, k);
                assert(k >= 1) by {
                    if k < 1 {
                        assert(!ipath(g@, v as int, q as int, k));
                    }
                }
                lemma_path(x, nv, g@, v as int, nv[q as int].0, nv[v as int].1, k as nat);
                assert(nv[q as int] == (nv[q as int].0, nv[v as int].1));
                assert(ref_path(x, nv[v as int].0, nv[v as int].1, nv[q as int].0, nv[v as int].1, k as nat));
            }
            return false;
        }
        q += 1;
    }
    proof {
        assert forall|b: bool, k: nat| !#[trigger] ref_path(x, nv[v as int].0, nv[v as int].1, b, nv[v as int].1, k) by {
            lemma_path(x, nv, g@, v as int, b, nv[v as int].1, k);
            if ref_path(x, nv[v as int].0, nv[v as int].1, b, nv[v as int].1, k) {
                let q2 = choose|q2: int| ipath(g@, v as int, q2, k as int) && nv[q2] == (b, nv[v as int].1);
                lemma_ipath_end(g@, v as int, q2, k as int);
                lemma_reach_succ(g@, v as int, q2);
                assert(mk@[q2]);
            }
        }
    }
    true
}

/// Executable: `r` has a `<`.
fn has_lt(r: &[u32]) -> (b: bool)
    ensures
        b == exists|k: int| 0 <= k < r@.len() && #[trigger] r@[k] == 0x3C,
{
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] r@[k] != 0x3C,
        decreases r@.len() - i,
    {
        if r[i] == 0x3C {
            return true;
        }
        i += 1;
    }
    false
}

/// The constraint `w` (2 to 4) on one replacement text `r` of a reference in context `a`.
pub open spec fn rt_flag(w: int, a: bool, r: Seq<u32>) -> bool {
    if w == 2 {
        !a ==> p_content()(r)
    } else if w == 3 {
        a ==> forall|j: int| 0 <= j < r.len() ==> #[trigger] r[j] != 0x3C
    } else {
        a ==> exists|ns: Seq<RefT>| rt_refs(true, r, ns)
    }
}

/// Every [66] `CharRef` of the trace `cs` refers to a legal character (§4.1, WFC Legal
/// Character; decision 0010).
pub open spec fn cs_legal(cs: Seq<RefT>) -> bool {
    forall|k: int| 0 <= k < cs.len() ==> wfc_legal_character(#[trigger] cs[k].1)
}

/// Executable: `cs_legal`, for a trace of `CharRef`s.
pub fn char_refs_ok(cs: &[(bool, Vec<u32>)]) -> (r: bool)
    requires
        items_ok(true, refs_view(cs@)),
    ensures
        r == cs_legal(refs_view(cs@)),
{
    let ghost v = refs_view(cs@);
    let mut k: usize = 0;
    while k < cs.len()
        invariant
            v == refs_view(cs@),
            items_ok(true, v),
            k <= cs@.len(),
            forall|k2: int| 0 <= k2 < k ==> wfc_legal_character(#[trigger] v[k2].1),
        decreases cs@.len() - k,
    {
        proof {
            assert(v[k as int].1 == cs@[k as int].1@);
            assert(crate::references::p_char_ref()(v[k as int].1));
        }
        if legal_char_of_ref(cs[k].1.as_slice()).is_none() {
            return false;
        }
        k += 1;
    }
    true
}

/// Executable check of Legal Character (1) at the reference `(a, n)`: every `CharRef` of a
/// replacement text of `n`, read in context `a`, is legal (decision 0010).
fn chars_ok_at(Ghost(x): Ghost<Seq<u32>>, Ghost(y): Ghost<Seq<u32>>, t: &Tables, a: bool, n: &[u32]) -> (r: bool)
    requires
        tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
    ensures
        r == node_ok(1, x, y, a, n@),
{
    proof {
        lemma_char_refs_are_char_refs();
    }
    let names = &t.names;
    let rts = &t.rts;
    let mut k: usize = 0;
    while k < names.len()
        invariant
            rt_table(x, names@, rts@),
            k <= names@.len(),
            forall|a2: bool, r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_char_refs(a2, r, ns) ==> items_ok(true, ns),
            forall|k2: int, cs: Seq<RefT>| 0 <= k2 < k && names@[k2]@ == n@ && #[trigger] rt_char_refs(a, rts@[k2]@, cs) ==> cs_legal(cs),
        decreases names@.len() - k,
    {
        if seq_eq(names[k].as_slice(), n) {
            let ghost r = rts@[k as int]@;
            proof {
                assert(rt_of(x, n@, r));
            }
            if let Some(cs) = rt_char_refs_of(a, rts[k].as_slice()) {
                proof {
                    assert(rt_char_refs(a, r, refs_view(cs@)));
                }
                if !char_refs_ok(cs.as_slice()) {
                    return false;
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|r: Seq<u32>, cs: Seq<RefT>| #[trigger] rt_of(x, n@, r) && #[trigger] rt_char_refs(a, r, cs) implies cs_legal(cs) by {
            let k2 = choose|k2: int| 0 <= k2 < names@.len() && names@[k2]@ == n@ && rts@[k2]@ == r;
            assert(rt_char_refs(a, rts@[k2]@, cs));
        }
    }
    true
}

/// Executable check of the constraints 2 to 4 at the reference `(a, n)`, which are about the
/// replacement texts of `n`.
fn rt_ok_at(Ghost(x): Ghost<Seq<u32>>, Ghost(y): Ghost<Seq<u32>>, w: u8, t: &Tables, a: bool, n: &[u32]) -> (r: bool)
    requires
        2 <= w <= 4,
        tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
    ensures
        r == node_ok(w as int, x, y, a, n@),
{
    let names = &t.names;
    let rts = &t.rts;
    let rc = &t.rc;
    let ra = &t.ra;
    let mut k: usize = 0;
    while k < names.len()
        invariant
            2 <= w <= 4,
            rt_table(x, names@, rts@),
            refs_table(rts@, false, rc@),
            refs_table(rts@, true, ra@),
            k <= names@.len(),
            forall|k2: int| 0 <= k2 < k && names@[k2]@ == n@ ==> rt_flag(w as int, a, #[trigger] rts@[k2]@),
        decreases names@.len() - k,
    {
        if seq_eq(names[k].as_slice(), n) {
            let ghost r = rts@[k as int]@;
            proof {
                assert(rt_of(x, n@, r));
            }
            let bad = if w == 2 {
                if a {
                    false
                } else {
                    proof {
                        lemma_content_refs_iff(r);
                        if rc@[k as int] is Some {
                            assert(rt_refs(false, r, refs_view(rc@[k as int]->Some_0@)));
                        }
                    }
                    rc[k].is_none()
                }
            } else if w == 3 {
                a && has_lt(rts[k].as_slice())
            } else {
                proof {
                    if ra@[k as int] is Some {
                        assert(rt_refs(true, r, refs_view(ra@[k as int]->Some_0@)));
                    }
                }
                a && ra[k].is_none()
            };
            if bad {
                proof {
                    if w == 3 {
                        let j = choose|j: int| 0 <= j < r.len() && #[trigger] r[j] == 0x3C;
                        assert(r[j] == 0x3C);
                    }
                }
                return false;
            }
        }
        k += 1;
    }
    proof {
        assert forall|r: Seq<u32>| #[trigger] rt_of(x, n@, r) implies rt_flag(w as int, a, r) by {
            let k2 = choose|k2: int| 0 <= k2 < names@.len() && names@[k2]@ == n@ && rts@[k2]@ == r;
            assert(rt_flag(w as int, a, rts@[k2]@));
        }
        if w == 3 && a {
            assert forall|r: Seq<u32>, j: int| #[trigger] rt_of(x, n@, r) && 0 <= j < r.len() implies #[trigger] r[j] != 0x3C by {
                assert(rt_flag(3, a, r));
            }
        }
    }
    true
}

// --- One split of the document ----------------------------------------------------------------

/// The constraint `w` holds at every reference reached from the roots `roots`.
pub open spec fn split_ok(w: int, x: Seq<u32>, y: Seq<u32>, roots: Seq<RefT>) -> bool {
    forall|a: bool, n: Seq<u32>| #[trigger] from_roots(x, roots, a, n) ==> node_ok(w, x, y, a, n)
}

/// The tables `split_first_broken` needs for an internal subset `x`: its internal entities
/// and the traces of their replacement texts in both contexts.
pub open spec fn tables_ok(
    x: Seq<u32>,
    names: Seq<Vec<u32>>,
    rts: Seq<Vec<u32>>,
    rc: Seq<Option<Trace>>,
    ra: Seq<Option<Trace>>,
) -> bool {
    &&& rt_table(x, names, rts)
    &&& refs_table(rts, false, rc)
    &&& refs_table(rts, true, ra)
}

/// The tables of the internal subset `x`.
pub struct Tables {
    pub names: Vec<Vec<u32>>,
    pub rts: Vec<Vec<u32>>,
    pub rc: Vec<Option<Trace>>,
    pub ra: Vec<Option<Trace>>,
}

/// Executable: the tables of `x`, from its internal entities.
pub fn tables_of(Ghost(x): Ghost<Seq<u32>>, names: Vec<Vec<u32>>, rts: Vec<Vec<u32>>) -> (t: Tables)
    requires
        rt_table(x, names@, rts@),
    ensures
        tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
{
    let mut rc: Vec<Option<Trace>> = Vec::new();
    let mut ra: Vec<Option<Trace>> = Vec::new();
    let mut k: usize = 0;
    while k < rts.len()
        invariant
            k <= rts@.len(),
            rc@.len() == k,
            ra@.len() == k,
            forall|k2: int, ns: Seq<RefT>| 0 <= k2 < k ==> (#[trigger] rt_refs(false, rts@[k2]@, ns) <==> (rc@[k2] is Some && refs_view(rc@[k2]->Some_0@) == ns)),
            forall|k2: int, ns: Seq<RefT>| 0 <= k2 < k ==> (#[trigger] rt_refs(true, rts@[k2]@, ns) <==> (ra@[k2] is Some && refs_view(ra@[k2]->Some_0@) == ns)),
        decreases rts@.len() - k,
    {
        rc.push(rt_refs_of(false, rts[k].as_slice()));
        ra.push(rt_refs_of(true, rts[k].as_slice()));
        k += 1;
    }
    Tables { names, rts, rc, ra }
}

/// The names the internal subset `x` declares (`ge_declared_in`), binds to an unparsed entity
/// and binds to an external entity, for the constraints 5 to 7.
pub struct Lists {
    pub decl: Vec<Vec<u32>>,
    pub unp: Vec<Vec<u32>>,
    pub ext: Vec<Vec<u32>>,
}

/// `l` holds exactly the names `p` holds of.
pub open spec fn names_are(l: Seq<Vec<u32>>, p: spec_fn(Seq<u32>) -> bool) -> bool {
    forall|n: Seq<u32>| #[trigger] p(n) <==> exists|j: int| 0 <= j < l.len() && #[trigger] l[j]@ == n
}

/// The lists of `x`.
pub open spec fn lists_ok(x: Seq<u32>, y: Seq<u32>, decl: Seq<Vec<u32>>, unp: Seq<Vec<u32>>, ext: Seq<Vec<u32>>) -> bool {
    &&& names_are(decl, |n: Seq<u32>| ge_declared_in(y, n))
    &&& names_are(unp, |n: Seq<u32>| ge_binds(x, n, unparsed_def()))
    &&& names_are(ext, |n: Seq<u32>| ge_binds(x, n, external_def()))
}

/// Executable check of the constraint `w` at the node `v`.
#[allow(clippy::too_many_arguments)]
fn node_check(Ghost(x): Ghost<Seq<u32>>, Ghost(y): Ghost<Seq<u32>>, w: u8, t: &Tables, l: &Lists, nodes: &[(bool, Vec<u32>)], g: &[Vec<usize>], v: usize) -> (r: bool)
    requires
        w < 8,
        tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
        lists_ok(x, y, l.decl@, l.unp@, l.ext@),
        graph_of(x, refs_view(nodes@), g@),
        v < nodes@.len(),
    ensures
        r == node_ok(w as int, x, y, refs_view(nodes@)[v as int].0, refs_view(nodes@)[v as int].1),
{
    let ghost n = refs_view(nodes@)[v as int].1;
    proof {
        assert(nodes@[v as int].1@ == n);
    }
    if w == 0 {
        no_recursion_at(Ghost(x), Ghost(y), nodes, g, v)
    } else if w == 1 {
        chars_ok_at(Ghost(x), Ghost(y), t, nodes[v].0, nodes[v].1.as_slice())
    } else if w < 5 {
        rt_ok_at(Ghost(x), Ghost(y), w, t, nodes[v].0, nodes[v].1.as_slice())
    } else if w == 5 {
        let r = is_predefined(nodes[v].1.as_slice()) || in_names(l.decl.as_slice(), nodes[v].1.as_slice());
        proof {
            assert((|n: Seq<u32>| ge_declared_in(y, n))(n) == ge_declared_in(y, n));
        }
        r
    } else if w == 6 {
        let r = !in_names(l.unp.as_slice(), nodes[v].1.as_slice());
        proof {
            assert((|n: Seq<u32>| ge_binds(x, n, unparsed_def()))(n) == ge_binds(x, n, unparsed_def()));
        }
        r
    } else {
        let r = !nodes[v].0 || !in_names(l.ext.as_slice(), nodes[v].1.as_slice());
        proof {
            assert((|n: Seq<u32>| ge_binds(x, n, external_def()))(n) == ge_binds(x, n, external_def()));
        }
        r
    }
}

/// `split_ok`, or the constraint is Entity Declared (5) and the split's prolog does not make it
/// apply (`wd` false).
pub open spec fn split_ok_where(w: int, x: Seq<u32>, y: Seq<u32>, roots: Seq<RefT>, wd: bool) -> bool {
    (w == 5 && !wd) || split_ok(w, x, y, roots)
}

/// Executable: the first constraint from `lo` to 7 that fails at some reference reached from
/// the roots `roots` with the internal subset `x`, or 8 when none does. Entity Declared (5) is
/// checked only when `wd`.
pub fn split_first_broken(Ghost(x): Ghost<Seq<u32>>, Ghost(y): Ghost<Seq<u32>>, t: &Tables, l: &Lists, roots: &[(bool, Vec<u32>)], lo: u8, wd: bool) -> (r: u8)
    requires
        lo <= 8,
        tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
        lists_ok(x, y, l.decl@, l.unp@, l.ext@),
    ensures
        lo <= r <= 8,
        forall|w: int| lo <= w < r ==> #[trigger] split_ok_where(w, x, y, refs_view(roots@), wd),
        r < 8 ==> !split_ok_where(r as int, x, y, refs_view(roots@), wd),
{
    let gr = build_graph(Ghost(x), t, roots);
    let ghost nv = refs_view(gr.nodes@);
    proof {
        assert forall|i: int| 0 <= i < gr.starts@.len() implies (#[trigger] gr.starts@[i] as int) < gr.g@.len() by {}
    }
    let mk = reach_idx(gr.g.as_slice(), gr.starts.as_slice());
    proof {
        lemma_reach(x, nv, gr.g@, refs_view(roots@), gr.starts@, mk@);
    }
    let mut w: u8 = lo;
    while w < 8
        invariant
            nv == refs_view(gr.nodes@),
            tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
            lists_ok(x, y, l.decl@, l.unp@, l.ext@),
            graph_of(x, nv, gr.g@),
            mk@.len() == nv.len(),
            forall|a: bool, n: Seq<u32>| #[trigger] from_roots(x, refs_view(roots@), a, n) <==> exists|v: int| 0 <= v < nv.len() && mk@[v] && nv[v] == (a, n),
            lo <= w <= 8,
            forall|w2: int| lo <= w2 < w ==> #[trigger] split_ok_where(w2, x, y, refs_view(roots@), wd),
        decreases 8 - w,
    {
        if w == 5 && !wd {
            w += 1;
            continue;
        }
        let mut v: usize = 0;
        while v < gr.nodes.len()
            invariant
                nv == refs_view(gr.nodes@),
                tables_ok(x, t.names@, t.rts@, t.rc@, t.ra@),
                lists_ok(x, y, l.decl@, l.unp@, l.ext@),
                graph_of(x, nv, gr.g@),
                mk@.len() == nv.len(),
                forall|a: bool, n: Seq<u32>| #[trigger] from_roots(x, refs_view(roots@), a, n) <==> exists|v: int| 0 <= v < nv.len() && mk@[v] && nv[v] == (a, n),
                lo <= w < 8,
                !(w == 5 && !wd),
                v <= nv.len(),
                forall|w2: int| lo <= w2 < w ==> #[trigger] split_ok_where(w2, x, y, refs_view(roots@), wd),
                forall|v2: int| 0 <= v2 < v && mk@[v2] ==> node_ok(w as int, x, y, #[trigger] nv[v2].0, nv[v2].1),
            decreases nv.len() - v,
        {
            if mk[v] && !node_check(Ghost(x), Ghost(y), w, t, l, gr.nodes.as_slice(), gr.g.as_slice(), v) {
                proof {
                    assert(from_roots(x, refs_view(roots@), nv[v as int].0, nv[v as int].1));
                    assert(!split_ok(w as int, x, y, refs_view(roots@)));
                }
                return w;
            }
            v += 1;
        }
        proof {
            assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(x, refs_view(roots@), a, n) implies node_ok(w as int, x, y, a, n) by {
                let v2 = choose|v: int| 0 <= v < nv.len() && mk@[v] && nv[v] == (a, n);
                assert(node_ok(w as int, x, y, nv[v2].0, nv[v2].1));
            }
            assert(split_ok(w as int, x, y, refs_view(roots@)));
        }
        w += 1;
    }
    8
}

} // verus!
