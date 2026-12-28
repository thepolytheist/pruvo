//! The search of a graph from a set of nodes (decision 0018, step 5d; decision 0020): the nodes
//! the reference graph reaches from the document's references. A breadth-first search, as the
//! spec's checker (`interp::refgraph::reach_idx`) does it, with its cost: each node is marked and
//! queued at most once, and each queued node's edges are read once, so at most
//! `4 * |g| + |starts| + esum(g) + 1` steps.

#[cfg(verus_only)]
use crate::rgraph::esum;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{
    count_true, edge, graph_ok, ipath, lemma_closed_reach, lemma_count_false, lemma_count_le,
    lemma_count_set, lemma_ipath_snoc, reach_from,
};
use vstd::prelude::*;

verus! {

/// The edges of the nodes `v < n` with `d[v]`.
pub open spec fn msum(g: Seq<Vec<usize>>, d: Seq<bool>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        msum(g, d, n - 1) + if d[n - 1] {
            g[n - 1]@.len() as int
        } else {
            0int
        }
    }
}

/// Setting a mark adds its node's edges.
proof fn lemma_msum_set(g: Seq<Vec<usize>>, d: Seq<bool>, i: int, n: int)
    requires
        0 <= i < n <= d.len(),
        !d[i],
    ensures
        msum(g, d.update(i, true), n) == msum(g, d, n) + g[i]@.len(),
    decreases n,
{
    if i < n - 1 {
        lemma_msum_set(g, d, i, n - 1);
    } else {
        lemma_msum_same(g, d, d.update(i, true), n - 1);
    }
}

/// Marks that agree below `n` sum alike.
proof fn lemma_msum_same(g: Seq<Vec<usize>>, d1: Seq<bool>, d2: Seq<bool>, n: int)
    requires
        n <= d1.len(),
        n <= d2.len(),
        forall|v: int| 0 <= v < n ==> d1[v] == d2[v],
    ensures
        msum(g, d1, n) == msum(g, d2, n),
    decreases n,
{
    if n > 0 {
        lemma_msum_same(g, d1, d2, n - 1);
    }
}

/// The marked nodes have at most all the edges.
proof fn lemma_msum_le(g: Seq<Vec<usize>>, d: Seq<bool>, n: int)
    requires
        n <= d.len(),
    ensures
        0 <= msum(g, d, n) <= esum(g, n),
    decreases n,
{
    if n > 0 {
        lemma_msum_le(g, d, n - 1);
    }
}

/// No marks, no edges.
proof fn lemma_msum_none(g: Seq<Vec<usize>>, n: nat)
    ensures
        msum(g, Seq::new(n, |_i: int| false), n as int) == 0,
    decreases n,
{
    if n > 0 {
        lemma_msum_same(g, Seq::new(n, |_i: int| false), Seq::new((n - 1) as nat, |_i: int| false), n - 1);
        lemma_msum_none(g, (n - 1) as nat);
    }
}

/// The nodes of `g` reached from `starts`, as marks: `v` is marked exactly when it is one of
/// `starts` or a path reaches it from one (`reach_from`). At most `4 * |g| + |starts| + esum(g) + 1`
/// steps: the marks' initialization, its iterations and pushes, one per start, one per node queued, one per node taken
/// from the queue and one per edge read.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn reach_marks(g: &[Vec<usize>], starts: &[usize]) -> (res: (Vec<bool>, Ghost<nat>))
    requires
        graph_ok(g@),
        forall|i: int| 0 <= i < starts@.len() ==> (#[trigger] starts@[i] as int) < g@.len(),
    ensures
        res.0@.len() == g@.len(),
        forall|v: int| 0 <= v < g@.len() ==> (res.0@[v] <==> reach_from(g@, starts@, v)),
        res.1@ <= 4 * g@.len() + starts@.len() + esum(g@, g@.len() as int) + 1,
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
            forall|q1: int, q2: int| 0 <= q1 < q2 < order@.len() ==> #[trigger] order@[q1] != #[trigger] order@[q2],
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
                assert forall|q1: int, q2: int| 0 <= q1 < q2 < order@.len() implies #[trigger] order@[q1] != #[trigger] order@[q2] by {
                    if q2 == o0.len() {
                        assert(m0[o0[q1] as int]);
                    } else {
                        assert(o0[q1] != o0[q2]);
                    }
                }
                assert(starts@[i as int] == s);
                assert(reach_from(g@, starts@, s as int));
            }
        }
        i += 1;
    }
    let mut p: usize = 0;
    let ghost mut done: Seq<bool> = Seq::new(n as nat, |_i: int| false);
    let ghost mut cost: int = 2 * n + starts@.len() + order@.len();
    proof {
        lemma_count_le(m@);
        lemma_msum_none(g@, n as nat);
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
            forall|q1: int, q2: int| 0 <= q1 < q2 < order@.len() ==> #[trigger] order@[q1] != #[trigger] order@[q2],
            forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> exists|q: int| 0 <= q < order@.len() && order@[q] as int == v,
            forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> reach_from(g@, starts@, v),
            forall|q: int| 0 <= q < starts@.len() ==> m@[#[trigger] starts@[q] as int],
            forall|q: int, t: int| 0 <= q < p && 0 <= t < g@[order@[q] as int]@.len() ==> m@[#[trigger] g@[order@[q] as int]@[t] as int],
            done.len() == n,
            forall|v: int| 0 <= v < n ==> (#[trigger] done[v] <==> exists|q: int| 0 <= q < p && order@[q] as int == v),
            cost == 2 * n + starts@.len() + order@.len() + p + msum(g@, done, n as int),
        decreases n - p,
    {
        let u = order[p];
        let ghost p0 = p;
        let mut t: usize = 0;
        proof {
            // `u` is not yet done: the queue holds each node once.
            if done[u as int] {
                let q = choose|q: int| 0 <= q < p && order@[q] as int == u as int;
                assert(order@[q] == order@[p as int]);
            }
            lemma_msum_set(g@, done, u as int, n as int);
        }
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
                forall|q1: int, q2: int| 0 <= q1 < q2 < order@.len() ==> #[trigger] order@[q1] != #[trigger] order@[q2],
                forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> exists|q: int| 0 <= q < order@.len() && order@[q] as int == v,
                forall|v: int| 0 <= v < n && #[trigger] m@[v] ==> reach_from(g@, starts@, v),
                forall|q: int| 0 <= q < starts@.len() ==> m@[#[trigger] starts@[q] as int],
                forall|q: int, t2: int| 0 <= q < p && 0 <= t2 < g@[order@[q] as int]@.len() ==> m@[#[trigger] g@[order@[q] as int]@[t2] as int],
                forall|t2: int| 0 <= t2 < t ==> m@[#[trigger] g@[u as int]@[t2] as int],
                done.len() == n,
                forall|v: int| 0 <= v < n ==> (#[trigger] done[v] <==> exists|q: int| 0 <= q < p && order@[q] as int == v),
                cost == 2 * n + starts@.len() + order@.len() + p + msum(g@, done, n as int) + t,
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
                    cost = cost + 1;
                    assert(order@[order@.len() - 1] == v);
                    assert forall|v2: int| 0 <= v2 < n && #[trigger] m@[v2] implies exists|q: int| 0 <= q < order@.len() && order@[q] as int == v2 by {
                        if v2 != v as int {
                            assert(m0[v2]);
                            let q = choose|q: int| 0 <= q < o0.len() && o0[q] as int == v2;
                            assert(order@[q] == o0[q]);
                        }
                    }
                    assert forall|q1: int, q2: int| 0 <= q1 < q2 < order@.len() implies #[trigger] order@[q1] != #[trigger] order@[q2] by {
                        if q2 == o0.len() {
                            assert(m0[o0[q1] as int]);
                        } else {
                            assert(o0[q1] != o0[q2]);
                        }
                    }
                    assert forall|v2: int| 0 <= v2 < n implies (#[trigger] done[v2] <==> exists|q: int| 0 <= q < p && order@[q] as int == v2) by {
                        if exists|q: int| 0 <= q < p && order@[q] as int == v2 {
                            let q = choose|q: int| 0 <= q < p && order@[q] as int == v2;
                            assert(order@[q] == o0[q]);
                        }
                        if done[v2] {
                            let q = choose|q: int| 0 <= q < p && o0[q] as int == v2;
                            assert(order@[q] == o0[q]);
                        }
                    }
                }
            }
            proof {
                cost = cost + 1;
            }
            t += 1;
        }
        proof {
            lemma_count_le(m@);
            let d0 = done;
            done = done.update(u as int, true);
            assert(msum(g@, done, n as int) == msum(g@, d0, n as int) + g@[u as int]@.len());
            assert forall|v2: int| 0 <= v2 < n implies (#[trigger] done[v2] <==> exists|q: int| 0 <= q < p + 1 && order@[q] as int == v2) by {
                if v2 == u as int {
                    assert(order@[p as int] as int == v2);
                } else {
                    if exists|q: int| 0 <= q < p + 1 && order@[q] as int == v2 {
                        let q = choose|q: int| 0 <= q < p + 1 && order@[q] as int == v2;
                        assert(q != p);
                        assert(d0[v2]);
                    }
                }
            }
            cost = cost + 1;
        }
        p += 1;
    }
    proof {
        lemma_msum_le(g@, done, n as int);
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
    (m, Ghost((cost + 1) as nat))
}

} // verus!
