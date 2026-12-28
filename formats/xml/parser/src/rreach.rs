//! The nodes of a graph from which a path reaches a marked node (decision 0018, step 6c; decision
//! 0020): a search of the reversed graph from the marked nodes (`reach::reach_marks`). It serves
//! part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY`, which asks which default values reach an unread
//! reference: one pass for all of a declaration's values.

use crate::reach::reach_marks;
#[cfg(verus_only)]
use crate::rgraph::esum;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{edge, graph_ok, ipath, lemma_ipath_snoc, reach_from};
use vstd::prelude::*;

verus! {

/// `r` is `g` with its edges reversed.
pub open spec fn rev_ok(g: Seq<Vec<usize>>, r: Seq<Vec<usize>>) -> bool {
    &&& r.len() == g.len()
    &&& forall|u: int, v: int| #[trigger] edge(r, u, v) == edge(g, v, u)
}

/// A node marked in `src`, or one from which a path of `g` reaches a marked node.
pub open spec fn co_reach(g: Seq<Vec<usize>>, src: Seq<bool>, v: int) -> bool {
    ||| (0 <= v < src.len() && src[v])
    ||| exists|u: int, k: int| 0 <= u < src.len() && src[u] && #[trigger] ipath(g, v, u, k)
}

/// A path of more than one edge ends with an edge.
pub proof fn lemma_ipath_last(g: Seq<Vec<usize>>, u: int, v: int, k: int) -> (w: int)
    requires
        ipath(g, u, v, k),
        k > 1,
    ensures
        ipath(g, u, w, k - 1),
        edge(g, w, v),
    decreases k,
{
    let w1 = choose|w1: int| #[trigger] edge(g, u, w1) && ipath(g, w1, v, k - 1);
    if k == 2 {
        assert(ipath(g, u, w1, 1));
        w1
    } else {
        let w = lemma_ipath_last(g, w1, v, k - 1);
        assert(edge(g, u, w1) && ipath(g, w1, w, k - 2));
        assert(ipath(g, u, w, k - 1));
        w
    }
}

/// A path of the reversed graph is a path of the graph, backwards.
pub proof fn lemma_rev_path(g: Seq<Vec<usize>>, r: Seq<Vec<usize>>, a: int, b: int, k: int)
    requires
        rev_ok(g, r),
    ensures
        ipath(r, a, b, k) == ipath(g, b, a, k),
    decreases k,
{
    if k <= 1 {
        assert(edge(r, a, b) == edge(g, b, a));
    } else {
        if ipath(r, a, b, k) {
            let w = choose|w: int| #[trigger] edge(r, a, w) && ipath(r, w, b, k - 1);
            lemma_rev_path(g, r, w, b, k - 1);
            assert(edge(g, w, a));
            lemma_ipath_snoc(g, b, w, a, k - 1);
        }
        if ipath(g, b, a, k) {
            let w = lemma_ipath_last(g, b, a, k);
            lemma_rev_path(g, r, w, b, k - 1);
            assert(edge(r, a, w));
        }
    }
}

/// One more edge in node `a`'s list adds one to the edge count of the nodes below `n > a`.
proof fn lemma_esum_push(r: Seq<Vec<usize>>, r2: Seq<Vec<usize>>, a: int, n: int)
    requires
        0 <= a < n <= r.len(),
        r2.len() == r.len(),
        r2[a]@.len() == r[a]@.len() + 1,
        forall|i: int| 0 <= i < r.len() && i != a ==> r2[i] == r[i],
    ensures
        esum(r2, n) == esum(r, n) + 1,
    decreases n,
{
    if n - 1 > a {
        lemma_esum_push(r, r2, a, n - 1);
    } else {
        lemma_esum_same(r, r2, n - 1);
    }
}

/// Lists that agree below `n` count alike.
proof fn lemma_esum_same(r: Seq<Vec<usize>>, r2: Seq<Vec<usize>>, n: int)
    requires
        n <= r.len(),
        n <= r2.len(),
        forall|i: int| 0 <= i < n ==> r2[i] == r[i],
    ensures
        esum(r2, n) == esum(r, n),
    decreases n,
{
    if n > 0 {
        lemma_esum_same(r, r2, n - 1);
    }
}

/// Empty lists have no edges.
proof fn lemma_esum_empty(r: Seq<Vec<usize>>, n: int)
    requires
        n <= r.len(),
        forall|i: int| 0 <= i < n ==> r[i]@.len() == 0,
    ensures
        esum(r, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_esum_empty(r, n - 1);
    }
}

/// Node `a`'s list in `r` holds `b`.
pub open spec fn rin(r: Seq<Vec<usize>>, a: int, b: int) -> bool {
    exists|x: int| 0 <= x < r[a]@.len() && #[trigger] r[a]@[x] as int == b
}

/// An edge from `b` to `a` among those of `g` read so far.
pub open spec fn gin(g: Seq<Vec<usize>>, i: int, j: int, a: int, b: int) -> bool {
    exists|t: int| #[trigger] seen(g, i, j, b, t) && g[b]@[t] as int == a
}

/// The edges of `g` read so far: those of the nodes before `i`, and the first `j` of node `i`.
pub open spec fn seen(g: Seq<Vec<usize>>, i: int, j: int, b: int, t: int) -> bool {
    ||| (0 <= b < i && 0 <= t < g[b]@.len())
    ||| (b == i && 0 <= t < j)
}

/// **The reversed graph** of `g`. At most `3 * |g| + 2 * esum(g) + 1` steps: an iteration and a push
/// per node, an iteration per node, and an iteration and a push per edge.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn reverse_graph(g: &[Vec<usize>]) -> (res: (Vec<Vec<usize>>, Ghost<nat>))
    requires
        graph_ok(g@),
    ensures
        rev_ok(g@, res.0@),
        graph_ok(res.0@),
        esum(res.0@, res.0@.len() as int) == esum(g@, g@.len() as int),
        res.1@ <= 3 * g@.len() + 2 * esum(g@, g@.len() as int) + 1,
{
    let n = g.len();
    let mut r: Vec<Vec<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == g@.len(),
            i <= n,
            r@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] r@[q])@.len() == 0,
        decreases n - i,
    {
        r.push(Vec::new());
        i += 1;
    }
    proof {
        lemma_esum_empty(r@, n as int);
    }
    // The first loop: an iteration and a push per node.
    let ghost mut cost: nat = (2 * n) as nat;
    let mut i: usize = 0;
    while i < n
        invariant
            n == g@.len(),
            graph_ok(g@),
            i <= n,
            r@.len() == n,
            forall|a: int, x: int| 0 <= a < n && 0 <= x < r@[a]@.len() ==> (#[trigger] r@[a]@[x] as int) < i,
            forall|a: int, b: int| 0 <= a < n ==> (#[trigger] rin(r@, a, b) <==> gin(g@, i as int, 0, a, b)),
            esum(r@, n as int) == esum(g@, i as int),
            cost <= 2 * n + i + 2 * esum(g@, i as int),
        decreases n - i,
    {
        let gi = &g[i];
        let mut j: usize = 0;
        while j < gi.len()
            invariant
                n == g@.len(),
                graph_ok(g@),
                i < n,
                gi@ == g@[i as int]@,
                j <= gi@.len(),
                r@.len() == n,
                forall|a: int, x: int| 0 <= a < n && 0 <= x < r@[a]@.len() ==> (#[trigger] r@[a]@[x] as int) <= i,
                forall|a: int, b: int| 0 <= a < n ==> (#[trigger] rin(r@, a, b) <==> gin(g@, i as int, j as int, a, b)),
                esum(r@, n as int) == esum(g@, i as int) + j,
                cost <= 2 * n + i + 2 * esum(g@, i as int) + 2 * j,
            decreases gi@.len() - j,
        {
            let a = gi[j];
            let ghost r0 = r@;
            proof {
                assert(seen(g@, i as int, j as int + 1, i as int, j as int));
            }
            r[a].push(i);
            proof {
                assert(r@[a as int]@ == r0[a as int]@.push(i));
                assert(forall|a2: int| 0 <= a2 < n && a2 != a ==> r@[a2] == r0[a2]);
                lemma_esum_push(r0, r@, a as int, n as int);
                assert forall|a2: int, b: int| 0 <= a2 < n implies (#[trigger] rin(r@, a2, b) <==> gin(g@, i as int, j as int + 1, a2, b)) by {
                    if rin(r@, a2, b) {
                        let x = choose|x: int| 0 <= x < r@[a2]@.len() && #[trigger] r@[a2]@[x] as int == b;
                        if a2 == a && x == r0[a2]@.len() {
                            assert(seen(g@, i as int, j as int + 1, b, j as int) && g@[b]@[j as int] as int == a2);
                        } else {
                            assert(r0[a2]@[x] as int == b);
                            assert(rin(r0, a2, b));
                            let t = choose|t: int| #[trigger] seen(g@, i as int, j as int, b, t) && g@[b]@[t] as int == a2;
                            assert(seen(g@, i as int, j as int + 1, b, t));
                        }
                    }
                    if gin(g@, i as int, j as int + 1, a2, b) {
                        let t = choose|t: int| #[trigger] seen(g@, i as int, j as int + 1, b, t) && g@[b]@[t] as int == a2;
                        if b == i && t == j {
                            assert(r@[a2]@[r0[a2]@.len() as int] as int == b);
                        } else {
                            assert(seen(g@, i as int, j as int, b, t));
                            assert(gin(g@, i as int, j as int, a2, b));
                            assert(rin(r0, a2, b));
                            let x = choose|x: int| 0 <= x < r0[a2]@.len() && #[trigger] r0[a2]@[x] as int == b;
                            assert(r@[a2]@[x] as int == b);
                        }
                    }
                }
                // The iteration and the push.
                cost = cost + 2;
            }
            j += 1;
        }
        proof {
            assert forall|a: int, b: int| 0 <= a < n implies (#[trigger] rin(r@, a, b) <==> gin(g@, i as int + 1, 0, a, b)) by {
                if gin(g@, i as int, gi@.len() as int, a, b) {
                    let t = choose|t: int| #[trigger] seen(g@, i as int, gi@.len() as int, b, t) && g@[b]@[t] as int == a;
                    assert(seen(g@, i as int + 1, 0, b, t));
                }
                if gin(g@, i as int + 1, 0, a, b) {
                    let t = choose|t: int| #[trigger] seen(g@, i as int + 1, 0, b, t) && g@[b]@[t] as int == a;
                    assert(seen(g@, i as int, gi@.len() as int, b, t));
                }
            }
            cost = cost + 1;
        }
        i += 1;
    }
    proof {
        assert forall|u: int, v: int| #[trigger] edge(r@, u, v) == edge(g@, v, u) by {
            if edge(r@, u, v) {
                assert(rin(r@, u, v));
                assert(gin(g@, n as int, 0, u, v));
                let t = choose|t: int| #[trigger] seen(g@, n as int, 0, v, t) && g@[v]@[t] as int == u;
            }
            if edge(g@, v, u) {
                let t = choose|t: int| 0 <= t < g@[v]@.len() && #[trigger] g@[v]@[t] as int == u;
                assert(seen(g@, n as int, 0, v, t));
                assert(0 <= u < n);
                assert(gin(g@, n as int, 0, u, v));
                assert(rin(r@, u, v));
            }
        }
    }
    (r, Ghost(cost + 1))
}

/// **The nodes from which a path reaches a node of `src`** (`co_reach`): a search of the reversed
/// graph from them. At most `10 * |g| + 3 * esum(g) + 4` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn co_reach_marks(g: &[Vec<usize>], src: &[bool]) -> (res: (Vec<bool>, Ghost<nat>))
    requires
        graph_ok(g@),
        src@.len() == g@.len(),
    ensures
        res.0@.len() == g@.len(),
        forall|v: int| 0 <= v < g@.len() ==> (res.0@[v] <==> co_reach(g@, src@, v)),
        res.1@ <= 10 * g@.len() + 3 * esum(g@, g@.len() as int) + 4,
{
    let (r, Ghost(c1)) = reverse_graph(g);
    let mut starts: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < src.len()
        invariant
            i <= src@.len(),
            src@.len() == g@.len(),
            starts@.len() <= i,
            forall|q: int| 0 <= q < starts@.len() ==> (#[trigger] starts@[q] as int) < i && src@[starts@[q] as int],
            forall|v: int| 0 <= v < i && src@[v] ==> exists|q: int| 0 <= q < starts@.len() && #[trigger] starts@[q] as int == v,
        decreases src@.len() - i,
    {
        if src[i] {
            let ghost s0 = starts@;
            starts.push(i);
            proof {
                assert(starts@[starts@.len() - 1] == i);
                assert forall|v: int| 0 <= v < i && src@[v] implies exists|q: int| 0 <= q < starts@.len() && #[trigger] starts@[q] as int == v by {
                    let q = choose|q: int| 0 <= q < s0.len() && #[trigger] s0[q] as int == v;
                    assert(starts@[q] == s0[q]);
                }
            }
        }
        i += 1;
    }
    let (m, Ghost(c2)) = reach_marks(r.as_slice(), starts.as_slice());
    proof {
        assert forall|v: int| 0 <= v < g@.len() implies (m@[v] <==> co_reach(g@, src@, v)) by {
            if reach_from(r@, starts@, v) {
                let q = choose|q: int| 0 <= q < starts@.len() && (starts@[q] as int == v || exists|k: int| #[trigger] ipath(r@, starts@[q] as int, v, k));
                let u = starts@[q] as int;
                if u != v {
                    let k = choose|k: int| #[trigger] ipath(r@, u, v, k);
                    lemma_rev_path(g@, r@, u, v, k);
                    assert(ipath(g@, v, u, k));
                }
            }
            if co_reach(g@, src@, v) {
                if src@[v] {
                    let q = choose|q: int| 0 <= q < starts@.len() && #[trigger] starts@[q] as int == v;
                    assert(starts@[q] as int == v);
                } else {
                    let (u, k) = choose|u: int, k: int| 0 <= u < src@.len() && src@[u] && #[trigger] ipath(g@, v, u, k);
                    let q = choose|q: int| 0 <= q < starts@.len() && #[trigger] starts@[q] as int == u;
                    lemma_rev_path(g@, r@, u, v, k);
                    assert(ipath(r@, starts@[q] as int, v, k));
                }
            }
        }
    }
    // The scan, and a push per start.
    (m, Ghost(c1 + c2 + src.len() as nat + starts.len() as nat + 1))
}

} // verus!
