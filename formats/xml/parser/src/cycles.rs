//! Cycles among the nodes the search marks (decision 0018, step 5d; decision 0020, section 1): an
//! iterative depth-first search with an explicit stack. A node is white before it is visited, gray
//! while it is on the stack and black once all its edges are done. An edge to a gray node closes a
//! cycle along the stack; when the search ends without one, the order in which nodes turned black
//! decreases along every edge between black nodes, so no marked node lies on a cycle. Each step of
//! the search lowers a potential (`pot_sum`) by one, which bounds its cost by
//! `2 * |g| + esum(g)` and its steps.

#[cfg(verus_only)]
use crate::rgraph::esum;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{edge, graph_ok, ipath, lemma_ipath_snoc};
use vstd::prelude::*;

verus! {

/// Node `v` lies on a cycle of `g`.
pub open spec fn on_cycle(g: Seq<Vec<usize>>, v: int) -> bool {
    exists|k: int| #[trigger] ipath(g, v, v, k)
}

/// Some marked node lies on a cycle.
pub open spec fn marked_cycle(g: Seq<Vec<usize>>, marks: Seq<bool>) -> bool {
    exists|v: int| 0 <= v < marks.len() && #[trigger] marks[v] && on_cycle(g, v)
}

/// The potential of node `v`: two and its edges while white, one and the edges after its cursor
/// while gray, nothing once black.
pub open spec fn pot(g: Seq<Vec<usize>>, color: Seq<u8>, cur: Seq<int>, v: int) -> int {
    if color[v] == 0 {
        2 + g[v]@.len() as int
    } else if color[v] == 1 {
        1 + g[v]@.len() as int - cur[v]
    } else {
        0
    }
}

/// The potential of the first `m` nodes.
pub open spec fn pot_sum(g: Seq<Vec<usize>>, color: Seq<u8>, cur: Seq<int>, m: int) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        pot_sum(g, color, cur, m - 1) + pot(g, color, cur, m - 1)
    }
}

/// The number of the first `m` nodes that are not white: each turned gray once, by a push.
pub open spec fn nw(color: Seq<u8>, m: int) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        nw(color, m - 1) + if color[m - 1] != 0 {
            1int
        } else {
            0int
        }
    }
}

/// Changing one node's color changes the count by that node's change.
proof fn lemma_nw_update(c: Seq<u8>, k: int, x: u8, m: int)
    requires
        0 <= k < c.len(),
        0 <= m <= c.len(),
    ensures
        nw(c.update(k, x), m) == nw(c, m) + if k < m {
            (if x != 0 {
                1int
            } else {
                0int
            }) - (if c[k] != 0 {
                1int
            } else {
                0int
            })
        } else {
            0int
        },
    decreases m,
{
    if m > 0 {
        lemma_nw_update(c, k, x, m - 1);
    }
}

/// The count is between 0 and `m`.
proof fn lemma_nw_bounds(c: Seq<u8>, m: int)
    requires
        0 <= m <= c.len(),
    ensures
        0 <= nw(c, m) <= m,
    decreases m,
{
    if m > 0 {
        lemma_nw_bounds(c, m - 1);
    }
}

/// No node is gray or black at first.
proof fn lemma_nw_white(c: Seq<u8>, m: int)
    requires
        0 <= m <= c.len(),
        forall|v: int| 0 <= v < c.len() ==> c[v] == 0,
    ensures
        nw(c, m) == 0,
    decreases m,
{
    if m > 0 {
        lemma_nw_white(c, m - 1);
    }
}

/// The number of the first `m` nodes that are black.
pub open spec fn nbk(color: Seq<u8>, m: int) -> int
    decreases m,
{
    if m <= 0 {
        0
    } else {
        nbk(color, m - 1) + if color[m - 1] == 2 {
            1int
        } else {
            0int
        }
    }
}

/// Changing one node's color changes the black count by that node's change.
proof fn lemma_nbk_update(c: Seq<u8>, k: int, x: u8, m: int)
    requires
        0 <= k < c.len(),
        0 <= m <= c.len(),
    ensures
        nbk(c.update(k, x), m) == nbk(c, m) + if k < m {
            (if x == 2 {
                1int
            } else {
                0int
            }) - (if c[k] == 2 {
                1int
            } else {
                0int
            })
        } else {
            0int
        },
    decreases m,
{
    if m > 0 {
        lemma_nbk_update(c, k, x, m - 1);
    }
}

/// The black count is between 0 and `m`.
proof fn lemma_nbk_bounds(c: Seq<u8>, m: int)
    requires
        0 <= m <= c.len(),
    ensures
        0 <= nbk(c, m) <= m,
    decreases m,
{
    if m > 0 {
        lemma_nbk_bounds(c, m - 1);
    }
}

/// No node is black at first.
proof fn lemma_nbk_white(c: Seq<u8>, m: int)
    requires
        0 <= m <= c.len(),
        forall|v: int| 0 <= v < c.len() ==> c[v] == 0,
    ensures
        nbk(c, m) == 0,
    decreases m,
{
    if m > 0 {
        lemma_nbk_white(c, m - 1);
    }
}

/// Black counts agree when the black nodes do.
proof fn lemma_nbk_same(c1: Seq<u8>, c2: Seq<u8>, m: int)
    requires
        0 <= m <= c1.len(),
        c1.len() == c2.len(),
        forall|v: int| 0 <= v < c1.len() ==> (#[trigger] c2[v] == 2) == (c1[v] == 2),
    ensures
        nbk(c1, m) == nbk(c2, m),
    decreases m,
{
    if m > 0 {
        lemma_nbk_same(c1, c2, m - 1);
    }
}

/// Changing one node changes the potential by that node's change.
proof fn lemma_pot_update(g: Seq<Vec<usize>>, c1: Seq<u8>, u1: Seq<int>, c2: Seq<u8>, u2: Seq<int>, k: int, m: int)
    requires
        0 <= k,
        m <= c1.len(),
        m <= c2.len(),
        m <= u1.len(),
        m <= u2.len(),
        forall|v: int| 0 <= v < m && v != k ==> c1[v] == c2[v] && u1[v] == u2[v],
    ensures
        pot_sum(g, c2, u2, m) == pot_sum(g, c1, u1, m) + if k < m {
            pot(g, c2, u2, k) - pot(g, c1, u1, k)
        } else {
            0
        },
    decreases m,
{
    if m > 0 {
        lemma_pot_update(g, c1, u1, c2, u2, k, m - 1);
    }
}

/// The potential is never negative while cursors stay within their nodes' edges.
proof fn lemma_pot_nonneg(g: Seq<Vec<usize>>, color: Seq<u8>, cur: Seq<int>, m: int)
    requires
        m <= color.len(),
        m <= cur.len(),
        m <= g.len(),
        forall|v: int| 0 <= v < m && #[trigger] color[v] == 1 ==> cur[v] <= g[v]@.len(),
    ensures
        pot_sum(g, color, cur, m) >= 0,
    decreases m,
{
    if m > 0 {
        lemma_pot_nonneg(g, color, cur, m - 1);
    }
}

/// With every node white, the potential is twice the nodes and the edges.
proof fn lemma_pot_white(g: Seq<Vec<usize>>, color: Seq<u8>, cur: Seq<int>, m: int)
    requires
        0 <= m <= color.len(),
        m <= cur.len(),
        m <= g.len(),
        forall|v: int| 0 <= v < m ==> #[trigger] color[v] == 0,
    ensures
        pot_sum(g, color, cur, m) == 2 * m + esum(g, m),
    decreases m,
{
    if m > 0 {
        lemma_pot_white(g, color, cur, m - 1);
    }
}

/// The stack's nodes are joined by edges.
proof fn lemma_stack_path(g: Seq<Vec<usize>>, st: Seq<(usize, usize)>, i: int, j: int)
    requires
        0 <= i < j < st.len(),
        forall|q: int| 0 <= q < st.len() - 1 ==> #[trigger] edge(g, st[q].0 as int, st[q + 1].0 as int),
    ensures
        ipath(g, st[i].0 as int, st[j].0 as int, j - i),
    decreases j - i,
{
    if j == i + 1 {
        assert(edge(g, st[i].0 as int, st[i + 1].0 as int));
    } else {
        lemma_stack_path(g, st, i, j - 1);
        let q = j - 1;
        assert(edge(g, st[q].0 as int, st[q + 1].0 as int));
        assert(q + 1 == j);
        lemma_ipath_snoc(g, st[i].0 as int, st[j - 1].0 as int, st[j].0 as int, j - 1 - i);
    }
}

/// Along a path from a black node, the finishing order decreases.
proof fn lemma_black_path(g: Seq<Vec<usize>>, color: Seq<u8>, fin: Seq<int>, v: int, w: int, k: int)
    requires
        color.len() == g.len(),
        fin.len() == g.len(),
        0 <= v < g.len(),
        color[v] == 2,
        forall|u: int, t: int|
            0 <= u < g.len() && color[u] == 2 && 0 <= t < g[u]@.len() ==> color[#[trigger] g[u]@[t] as int] == 2 && fin[g[u]@[t] as int]
                < fin[u],
        graph_ok(g),
        ipath(g, v, w, k),
    ensures
        0 <= w < g.len(),
        color[w] == 2,
        fin[w] < fin[v],
    decreases k,
{
    if k <= 1 {
        let t = choose|t: int| 0 <= t < g[v]@.len() && #[trigger] g[v]@[t] as int == w;
        assert(color[g[v]@[t] as int] == 2);
    } else {
        let x = choose|x: int| #[trigger] edge(g, v, x) && ipath(g, x, w, k - 1);
        let t = choose|t: int| 0 <= t < g[v]@.len() && #[trigger] g[v]@[t] as int == x;
        assert(color[g[v]@[t] as int] == 2);
        lemma_black_path(g, color, fin, x, w, k - 1);
    }
}

/// The marks are closed under the edges of `g`.
pub open spec fn closed(g: Seq<Vec<usize>>, marks: Seq<bool>) -> bool {
    &&& graph_ok(g)
    &&& marks.len() == g.len()
    &&& forall|u: int, t: int| 0 <= u < g.len() && marks[u] && 0 <= t < g[u]@.len() ==> marks[#[trigger] g[u]@[t] as int]
}

/// The state of the search: colors, the stack of nodes with their cursors, and in ghost the cursor
/// of each node, the finishing order of the black nodes and the next one. Black nodes have black
/// successors that finished earlier; gray nodes are on the stack once each, joined by the edges at
/// their cursors; the edges before a cursor end at black nodes.
pub open spec fn dfs_inv(
    g: Seq<Vec<usize>>,
    marks: Seq<bool>,
    color: Seq<u8>,
    stack: Seq<(usize, usize)>,
    cur: Seq<int>,
    fin: Seq<int>,
    counter: int,
) -> bool {
    let n = g.len() as int;
    &&& closed(g, marks)
    &&& color.len() == n
    &&& cur.len() == n
    &&& fin.len() == n
    &&& forall|v: int| 0 <= v < n ==> #[trigger] color[v] <= 2
    &&& forall|v: int| 0 <= v < n && #[trigger] color[v] != 0 ==> marks[v]
    &&& forall|u: int, t: int|
        0 <= u < n && color[u] == 2 && 0 <= t < g[u]@.len() ==> color[#[trigger] g[u]@[t] as int] == 2 && fin[g[u]@[t] as int] < fin[u]
    &&& forall|v: int| 0 <= v < n && #[trigger] color[v] == 2 ==> fin[v] < counter
    &&& forall|i: int|
        0 <= i < stack.len() ==> (#[trigger] stack[i]).0 < n && color[stack[i].0 as int] == 1 && stack[i].1 as int == cur[stack[i].0 as int]
            && stack[i].1 <= g[stack[i].0 as int]@.len()
    &&& forall|v: int| 0 <= v < n && #[trigger] color[v] == 1 ==> exists|i: int| 0 <= i < stack.len() && stack[i].0 == v
    &&& forall|i: int, j: int| 0 <= i < j < stack.len() ==> (#[trigger] stack[i]).0 != (#[trigger] stack[j]).0
    &&& forall|i: int|
        0 <= i < stack.len() - 1 ==> (#[trigger] stack[i]).1 < g[stack[i].0 as int]@.len() && g[stack[i].0 as int]@[stack[i].1 as int]
            == stack[i + 1].0
    &&& forall|i: int, t: int| 0 <= i < stack.len() && 0 <= t < stack[i].1 ==> color[#[trigger] g[stack[i].0 as int]@[t] as int] == 2
    &&& forall|v: int| 0 <= v < n && #[trigger] color[v] == 1 ==> cur[v] <= g[v]@.len()
}

/// Advancing the top cursor past a black successor keeps the state right.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
proof fn lemma_step_black(
    g: Seq<Vec<usize>>,
    marks: Seq<bool>,
    color: Seq<u8>,
    st0: Seq<(usize, usize)>,
    st1: Seq<(usize, usize)>,
    cur: Seq<int>,
    fin: Seq<int>,
    counter: int,
)
    requires
        dfs_inv(g, marks, color, st0, cur, fin, counter),
        st0.len() > 0,
        st0.last().1 < g[st0.last().0 as int]@.len(),
        color[g[st0.last().0 as int]@[st0.last().1 as int] as int] == 2,
        st0.last().1 < usize::MAX,
        st1 == st0.update(st0.len() - 1, (st0.last().0, (st0.last().1 + 1) as usize)),
    ensures
        dfs_inv(g, marks, color, st1, cur.update(st0.last().0 as int, st0.last().1 + 1), fin, counter),
{
    let n = g.len() as int;
    let top = st0.len() - 1;
    let (u, t) = st0[top];
    let cur2 = cur.update(u as int, t + 1);
    let w = g[u as int]@[t as int];
    assert forall|i: int, j: int| 0 <= i < j < st1.len() implies (#[trigger] st1[i]).0 != (#[trigger] st1[j]).0 by {
        assert(st1[i].0 == st0[i].0 && st1[j].0 == st0[j].0);
    }
    assert forall|i: int, t2: int| 0 <= i < st1.len() && 0 <= t2 < st1[i].1 implies color[#[trigger] g[st1[i].0 as int]@[t2] as int] == 2 by {
        if i == top && t2 == t {
            assert(g[u as int]@[t2] == w);
        } else if i != top {
            assert(st1[i] == st0[i]);
        }
    }
    assert forall|v: int| 0 <= v < n && #[trigger] color[v] == 1 implies exists|i: int| 0 <= i < st1.len() && st1[i].0 == v by {
        let i = choose|i: int| 0 <= i < st0.len() && st0[i].0 == v;
        assert(st1[i].0 == v);
    }
    assert forall|i: int| 0 <= i < st1.len() implies (#[trigger] st1[i]).0 < n && color[st1[i].0 as int] == 1 && st1[i].1 as int == cur2[st1[i].0 as int]
        && st1[i].1 <= g[st1[i].0 as int]@.len() by {
        if i != top {
            assert(st1[i] == st0[i]);
            assert(st0[i].0 != st0[top].0);
        } else {
            assert(st0.last() == st0[top]);
            assert(t < g[u as int]@.len());
            assert(st1[i].0 == u && st1[i].1 as int == t + 1);
            assert(color[st0[top].0 as int] == 1);
            assert(cur2[u as int] == t + 1);
        }
    }
    assert forall|i: int| 0 <= i < st1.len() - 1 implies (#[trigger] st1[i]).1 < g[st1[i].0 as int]@.len() && g[st1[i].0 as int]@[st1[i].1 as int]
        == st1[i + 1].0 by {
        assert(st1[i] == st0[i]);
        assert(st1[i + 1].0 == st0[i + 1].0);
    }
    assert forall|v: int| 0 <= v < n && #[trigger] color[v] == 1 implies cur2[v] <= g[v]@.len() by {
        if v == u as int {
            assert(st0[top].1 == cur[u as int]);
        }
    }
}

/// Advancing the top cursor lowers the potential by one.
proof fn lemma_step_black_pot(g: Seq<Vec<usize>>, marks: Seq<bool>, color: Seq<u8>, st0: Seq<(usize, usize)>, cur: Seq<int>, fin: Seq<int>, counter: int)
    requires
        dfs_inv(g, marks, color, st0, cur, fin, counter),
        st0.len() > 0,
    ensures
        pot_sum(g, color, cur.update(st0.last().0 as int, st0.last().1 + 1), g.len() as int) == pot_sum(g, color, cur, g.len() as int) - 1,
{
    let top = st0.len() - 1;
    let (u, t) = st0[top];
    assert(st0[top].1 as int == cur[u as int]);
    lemma_pot_update(g, color, cur, color, cur.update(u as int, t + 1), u as int, g.len() as int);
}

/// Pushing a white successor keeps the state right.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_step_white(
    g: Seq<Vec<usize>>,
    marks: Seq<bool>,
    c0: Seq<u8>,
    st0: Seq<(usize, usize)>,
    cur: Seq<int>,
    fin: Seq<int>,
    counter: int,
    w: usize,
)
    requires
        dfs_inv(g, marks, c0, st0, cur, fin, counter),
        st0.len() > 0,
        st0.last().1 < g[st0.last().0 as int]@.len(),
        w == g[st0.last().0 as int]@[st0.last().1 as int],
        c0[w as int] == 0,
    ensures
        dfs_inv(g, marks, c0.update(w as int, 1), st0.push((w, 0usize)), cur.update(w as int, 0), fin, counter),
        pot_sum(g, c0.update(w as int, 1), cur.update(w as int, 0), g.len() as int) == pot_sum(g, c0, cur, g.len() as int) - 1,
{
    let n = g.len() as int;
    let top = st0.len() - 1;
    let u = st0[top].0;
    let color = c0.update(w as int, 1);
    let stack = st0.push((w, 0usize));
    let cur2 = cur.update(w as int, 0);
    assert((w as int) < n);
    lemma_pot_update(g, c0, cur, color, cur2, w as int, n);
    assert(marks[u as int]);
    assert forall|i: int, j: int| 0 <= i < j < stack.len() implies (#[trigger] stack[i]).0 != (#[trigger] stack[j]).0 by {
        if j == stack.len() - 1 {
            assert(c0[st0[i].0 as int] == 1);
        } else {
            assert(stack[i] == st0[i] && stack[j] == st0[j]);
        }
    }
    assert forall|i: int| 0 <= i < stack.len() - 1 implies (#[trigger] stack[i]).1 < g[stack[i].0 as int]@.len() && g[stack[i].0 as int]@[stack[i].1 as int]
        == stack[i + 1].0 by {
        if i < top {
            assert(stack[i] == st0[i] && stack[i + 1] == st0[i + 1]);
        }
    }
    assert forall|v: int| 0 <= v < n && #[trigger] color[v] == 1 implies exists|i: int| 0 <= i < stack.len() && stack[i].0 == v by {
        if v == w {
            assert(stack[stack.len() - 1].0 == v);
        } else {
            let i = choose|i: int| 0 <= i < st0.len() && st0[i].0 == v;
            assert(stack[i].0 == v);
        }
    }
    assert forall|i: int, t2: int| 0 <= i < stack.len() && 0 <= t2 < stack[i].1 implies color[#[trigger] g[stack[i].0 as int]@[t2] as int] == 2 by {
        if i < stack.len() - 1 {
            assert(stack[i] == st0[i]);
            assert(c0[g[stack[i].0 as int]@[t2] as int] == 2);
        }
    }
    assert forall|i: int| 0 <= i < stack.len() implies (#[trigger] stack[i]).0 < n && color[stack[i].0 as int] == 1 && stack[i].1 as int == cur2[stack[i].0 as int]
        && stack[i].1 <= g[stack[i].0 as int]@.len() by {
        if i < stack.len() - 1 {
            assert(stack[i] == st0[i]);
        }
    }
    assert forall|uu: int, t2: int|
        0 <= uu < n && color[uu] == 2 && 0 <= t2 < g[uu]@.len() implies color[#[trigger] g[uu]@[t2] as int] == 2 && fin[g[uu]@[t2] as int] < fin[uu] by {
        assert(c0[g[uu]@[t2] as int] == 2);
    }
}

/// Finishing the top node keeps the state right.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_step_pop(
    g: Seq<Vec<usize>>,
    marks: Seq<bool>,
    c0: Seq<u8>,
    st0: Seq<(usize, usize)>,
    cur: Seq<int>,
    fin: Seq<int>,
    counter: int,
)
    requires
        dfs_inv(g, marks, c0, st0, cur, fin, counter),
        st0.len() > 0,
        st0.last().1 >= g[st0.last().0 as int]@.len(),
    ensures
        dfs_inv(g, marks, c0.update(st0.last().0 as int, 2), st0.drop_last(), cur, fin.update(st0.last().0 as int, counter), counter + 1),
        pot_sum(g, c0.update(st0.last().0 as int, 2), cur, g.len() as int) == pot_sum(g, c0, cur, g.len() as int) - 1,
{
    let n = g.len() as int;
    let top = st0.len() - 1;
    let u = st0[top].0;
    let color = c0.update(u as int, 2);
    let stack = st0.drop_last();
    let fin2 = fin.update(u as int, counter);
    lemma_pot_update(g, c0, cur, color, cur, u as int, n);
    assert forall|i: int, j: int| 0 <= i < j < stack.len() implies (#[trigger] stack[i]).0 != (#[trigger] stack[j]).0 by {
        assert(stack[i] == st0[i] && stack[j] == st0[j]);
    }
    assert forall|v: int| 0 <= v < n && #[trigger] color[v] == 1 implies exists|i: int| 0 <= i < stack.len() && stack[i].0 == v by {
        let i = choose|i: int| 0 <= i < st0.len() && st0[i].0 == v;
        assert(stack[i].0 == v);
    }
    assert forall|i: int| 0 <= i < stack.len() implies (#[trigger] stack[i]).0 < n && color[stack[i].0 as int] == 1 && stack[i].1 as int == cur[stack[i].0 as int]
        && stack[i].1 <= g[stack[i].0 as int]@.len() by {
        assert(stack[i] == st0[i]);
        assert(st0[i].0 != st0[top].0);
    }
    assert forall|uu: int, t2: int|
        0 <= uu < n && color[uu] == 2 && 0 <= t2 < g[uu]@.len() implies color[#[trigger] g[uu]@[t2] as int] == 2 && fin2[g[uu]@[t2] as int] < fin2[uu] by {
        if uu == u {
            assert(c0[g[uu]@[t2] as int] == 2);
        }
    }
    assert forall|i: int| 0 <= i < stack.len() - 1 implies (#[trigger] stack[i]).1 < g[stack[i].0 as int]@.len() && g[stack[i].0 as int]@[stack[i].1 as int]
        == stack[i + 1].0 by {
        assert(stack[i] == st0[i] && stack[i + 1] == st0[i + 1]);
    }
    assert forall|i: int, t2: int| 0 <= i < stack.len() && 0 <= t2 < stack[i].1 implies color[#[trigger] g[stack[i].0 as int]@[t2] as int] == 2 by {
        assert(stack[i] == st0[i]);
    }
}

/// An edge from the top to a gray node closes a cycle.
#[verifier::spinoff_prover]
proof fn lemma_step_gray(g: Seq<Vec<usize>>, marks: Seq<bool>, c0: Seq<u8>, st0: Seq<(usize, usize)>, cur: Seq<int>, fin: Seq<int>, counter: int, w: usize)
    requires
        dfs_inv(g, marks, c0, st0, cur, fin, counter),
        st0.len() > 0,
        st0.last().1 < g[st0.last().0 as int]@.len(),
        w == g[st0.last().0 as int]@[st0.last().1 as int],
        c0[w as int] == 1,
    ensures
        marked_cycle(g, marks),
{
    let top = st0.len() - 1;
    let u = st0[top].0;
    assert((w as int) < g.len());
    let i = choose|i: int| 0 <= i < st0.len() && st0[i].0 == w;
    assert(edge(g, u as int, w as int));
    if i == top {
        assert(ipath(g, w as int, w as int, 1));
    } else {
        assert forall|q: int| 0 <= q < st0.len() - 1 implies #[trigger] edge(g, st0[q].0 as int, st0[q + 1].0 as int) by {
            assert(g[st0[q].0 as int]@[st0[q].1 as int] == st0[q + 1].0);
        }
        lemma_stack_path(g, st0, i, top);
        lemma_ipath_snoc(g, w as int, u as int, w as int, top - i);
    }
    assert(marks[w as int]);
    assert(on_cycle(g, w as int));
}

/// One step of the search from the top of the stack: advance past a black successor, push a white
/// one, report a cycle at a gray one, or finish the top node. Each step that finds no cycle lowers
/// the potential by one.
#[verifier::spinoff_prover]
#[allow(clippy::type_complexity)]
fn dfs_step(
    g: &[Vec<usize>],
    Ghost(marks): Ghost<Seq<bool>>,
    color: &mut Vec<u8>,
    stack: &mut Vec<(usize, usize)>,
    Ghost(cur): Ghost<Seq<int>>,
    Ghost(fin): Ghost<Seq<int>>,
    Ghost(counter): Ghost<int>,
) -> (res: (bool, Ghost<Seq<int>>, Ghost<Seq<int>>, Ghost<int>))
    requires
        dfs_inv(g@, marks, old(color)@, old(stack)@, cur, fin, counter),
        old(stack)@.len() > 0,
    ensures
        res.0 ==> marked_cycle(g@, marks),
        !res.0 ==> dfs_inv(g@, marks, final(color)@, final(stack)@, res.1@, res.2@, res.3@),
        !res.0 ==> pot_sum(g@, final(color)@, res.1@, g@.len() as int) == pot_sum(g@, old(color)@, cur, g@.len() as int) - 1,
        !res.0 ==> forall|v: int| 0 <= v < g@.len() && #[trigger] old(color)@[v] != 0 ==> final(color)@[v] != 0,
        !res.0 && final(stack)@.len() < old(stack)@.len() ==> final(color)@ == old(color)@.update(old(stack)@.last().0 as int, 2) && res.2@
            == fin.update(old(stack)@.last().0 as int, counter) && res.3@ == counter + 1 && old(color)@[old(stack)@.last().0 as int] == 1,
        !res.0 && final(stack)@.len() >= old(stack)@.len() ==> res.2@ == fin && res.3@ == counter && forall|v: int|
            0 <= v < g@.len() ==> (#[trigger] final(color)@[v] == 2) == (old(color)@[v] == 2),
        !res.0 ==> forall|v: int| 0 <= v < g@.len() && #[trigger] old(color)@[v] == 2 ==> final(color)@[v] == 2,
        !res.0 ==> (final(stack)@.len() > 0 ==> final(stack)@[0].0 == old(stack)@[0].0),
        !res.0 ==> nw(final(color)@, g@.len() as int) == nw(old(color)@, g@.len() as int) + if final(stack)@.len() > old(stack)@.len() {
            1int
        } else {
            0int
        },
        final(color)@.len() == old(color)@.len(),
{
    hide(dfs_inv);
    let top = stack.len() - 1;
    let (u, t) = stack[top];
    let ghost c0 = color@;
    let ghost st0 = stack@;
    proof {
        reveal(dfs_inv);
        assert(st0[top as int] == (u, t));
        assert((u as int) < g@.len());
    }
    if t < g[u].len() {
        let w = g[u][t];
        proof {
            reveal(dfs_inv);
            assert((w as int) < g@.len());
        }
        if color[w] == 2 {
            stack.set(top, (u, t + 1));
            proof {
                lemma_step_black(g@, marks, c0, st0, stack@, cur, fin, counter);
                lemma_step_black_pot(g@, marks, c0, st0, cur, fin, counter);
                assert(stack@.len() > 0 ==> stack@[0].0 == st0[0].0);
            }
            (false, Ghost(cur.update(u as int, t + 1)), Ghost(fin), Ghost(counter))
        } else if color[w] == 1 {
            proof {
                lemma_step_gray(g@, marks, c0, st0, cur, fin, counter, w);
            }
            (true, Ghost(cur), Ghost(fin), Ghost(counter))
        } else {
            proof {
                reveal(dfs_inv);
                lemma_nw_update(color@, w as int, 1, g@.len() as int);
            }
            color.set(w, 1);
            stack.push((w, 0));
            proof {
                lemma_step_white(g@, marks, c0, st0, cur, fin, counter, w);
                assert(stack@ == st0.push((w, 0usize)));
            }
            (false, Ghost(cur.update(w as int, 0)), Ghost(fin), Ghost(counter))
        }
    } else {
        proof {
            reveal(dfs_inv);
            assert(color@[u as int] == 1);
            lemma_nw_update(color@, u as int, 2, g@.len() as int);
        }
        stack.pop();
        color.set(u, 2);
        proof {
            lemma_step_pop(g@, marks, c0, st0, cur, fin, counter);
            assert(stack@ == st0.drop_last());
        }
        (false, Ghost(cur), Ghost(fin.update(u as int, counter)), Ghost(counter + 1))
    }
}

/// Whether some marked node lies on a cycle (`marked_cycle`), when the marks are closed under the
/// edges: a depth-first search from each marked node not yet visited. At most `6 * |g| + esum(g) + 1`
/// steps: the colors' initialization, each step of the search, which lowers the potential, each
/// start, and each push, one per node turned gray.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub fn find_cycle(g: &[Vec<usize>], marks: &[bool]) -> (res: (bool, Ghost<nat>))
    requires
        closed(g@, marks@),
    ensures
        res.0 == marked_cycle(g@, marks@),
        res.1@ <= 6 * g@.len() + esum(g@, g@.len() as int) + 1,
{
    hide(dfs_inv);
    let n = g.len();
    let mut color: Vec<u8> = Vec::new();
    let mut z: usize = 0;
    while z < n
        invariant
            z <= n,
            color@ =~= Seq::new(z as nat, |_i: int| 0u8),
        decreases n - z,
    {
        color.push(0);
        z += 1;
    }
    let ghost mut cur: Seq<int> = Seq::new(n as nat, |_i: int| 0int);
    let ghost mut fin: Seq<int> = Seq::new(n as nat, |_i: int| 0int);
    let ghost mut counter: int = 0;
    let ghost p0 = 2 * n + esum(g@, n as int);
    let mut stack: Vec<(usize, usize)> = Vec::new();
    proof {
        lemma_pot_white(g@, color@, cur, n as int);
        lemma_nw_white(color@, n as int);
        reveal(dfs_inv);
        assert(dfs_inv(g@, marks@, color@, stack@, cur, fin, counter));
    }
    // The colours: an iteration and a push per node.
    let ghost mut cost: int = 2 * n as int;
    let mut s: usize = 0;
    while s < n
        invariant
            n == g@.len(),
            closed(g@, marks@),
            s <= n,
            stack@.len() == 0,
            color@.len() == n,
            cur.len() == n,
            fin.len() == n,
            dfs_inv(g@, marks@, color@, stack@, cur, fin, counter),
            forall|v: int| 0 <= v < s && #[trigger] marks@[v] ==> color@[v] == 2,
            cost == 2 * n + p0 - pot_sum(g@, color@, cur, n as int) + s + nw(color@, n as int),
            pot_sum(g@, color@, cur, n as int) <= p0,
            p0 == 2 * n + esum(g@, n as int),
        decreases n - s,
    {
        if marks[s] && color[s] == 0 {
            let ghost c0 = color@;
            color.set(s, 1);
            stack.push((s, 0));
            proof {
                let cur2 = cur.update(s as int, 0);
                lemma_pot_update(g@, c0, cur, color@, cur2, s as int, n as int);
                lemma_nw_update(c0, s as int, 1, n as int);
                cur = cur2;
                cost = cost + 2;
                reveal(dfs_inv);
                assert forall|v: int| 0 <= v < n && #[trigger] color@[v] == 1 implies exists|i: int| 0 <= i < stack@.len() && stack@[i].0 == v by {
                    if v != s {
                        assert(c0[v] == color@[v]);
                    }
                    assert(stack@[0].0 == s);
                }
                assert(dfs_inv(g@, marks@, color@, stack@, cur, fin, counter));
            }
            while !stack.is_empty()
                invariant
                    n == g@.len(),
                    closed(g@, marks@),
                    s < n,
                    color@.len() == n,
                    cur.len() == n,
                    fin.len() == n,
                    color@[s as int] != 0,
                    stack@.len() > 0 ==> stack@[0].0 == s,
                    dfs_inv(g@, marks@, color@, stack@, cur, fin, counter),
                    forall|v: int| 0 <= v < s && #[trigger] marks@[v] ==> color@[v] == 2,
                    cost == 2 * n + p0 - pot_sum(g@, color@, cur, n as int) + s + nw(color@, n as int),
                    pot_sum(g@, color@, cur, n as int) <= p0,
                    p0 == 2 * n + esum(g@, n as int),
                decreases pot_sum(g@, color@, cur, n as int),
            {
                proof {
                    reveal(dfs_inv);
                    lemma_pot_nonneg(g@, color@, cur, n as int);
                }
                let ghost st0 = stack@;
                let ghost cpre = color@;
                proof {
                    lemma_nw_bounds(cpre, n as int);
                }
                let (found, Ghost(cur2), Ghost(fin2), Ghost(counter2)) = dfs_step(g, Ghost(marks@), &mut color, &mut stack, Ghost(cur), Ghost(fin), Ghost(counter));
                if found {
                    proof {
                        assert(cost <= 2 * n + p0 + s + n);
                        cost = cost + 1;
                        assert(cost <= 6 * n + esum(g@, n as int) + 1);
                    }
                    return (true, Ghost(cost as nat));
                }
                proof {
                    cur = cur2;
                    fin = fin2;
                    counter = counter2;
                    cost = cost + 1 + if stack@.len() > st0.len() {
                        1int
                    } else {
                        0int
                    };
                    if stack@.len() > 0 {
                        assert(stack@[0].0 == st0[0].0);
                    }
                    reveal(dfs_inv);
                    lemma_pot_nonneg(g@, color@, cur, n as int);
                }
            }
            proof {
                reveal(dfs_inv);
                if color@[s as int] == 1 {
                    let i = choose|i: int| 0 <= i < stack@.len() && stack@[i].0 == s;
                }
                assert(color@[s as int] == 2);
            }
        }
        proof {
            cost = cost + 1;
            reveal(dfs_inv);
            if marks@[s as int] && color@[s as int] == 1 {
                let i = choose|i: int| 0 <= i < stack@.len() && stack@[i].0 == s;
            }
            assert(marks@[s as int] ==> color@[s as int] == 2);
        }
        s += 1;
    }
    proof {
        reveal(dfs_inv);
        lemma_pot_nonneg(g@, color@, cur, n as int);
        lemma_nw_bounds(color@, n as int);
        assert(cost <= 6 * n + esum(g@, n as int) + 1);
        assert forall|v: int| 0 <= v < n && #[trigger] marks@[v] implies !on_cycle(g@, v) by {
            if on_cycle(g@, v) {
                let k = choose|k: int| #[trigger] ipath(g@, v, v, k);
                lemma_black_path(g@, color@, fin, v, v, k);
            }
        }
    }
    (false, Ghost(cost as nat))
}

/// The node `w` comes before position `i` in the order `ord`.
pub open spec fn earlier(ord: Seq<usize>, i: int, w: usize) -> bool {
    exists|j: int| 0 <= j < i && #[trigger] ord[j] == w
}

/// The node `v` is somewhere in the order `ord`.
pub open spec fn listed(ord: Seq<usize>, v: int) -> bool {
    exists|i: int| 0 <= i < ord.len() && #[trigger] ord[i] as int == v
}

/// The order `ord` lists marked nodes, each after every node it has an edge to, and every marked
/// node: a topological order of the marked part of an acyclic graph.
pub open spec fn topo_ok(g: Seq<Vec<usize>>, marks: Seq<bool>, ord: Seq<usize>) -> bool {
    &&& forall|i: int| 0 <= i < ord.len() ==> (#[trigger] ord[i] as int) < g.len() && marks[ord[i] as int]
    &&& forall|i: int, t: int| 0 <= i < ord.len() && 0 <= t < g[ord[i] as int]@.len() ==> #[trigger] earlier(ord, i, g[ord[i] as int]@[t])
    &&& forall|v: int| 0 <= v < g.len() && #[trigger] marks[v] ==> listed(ord, v)
    &&& ord.len() <= g.len()
    &&& forall|i: int, j: int| 0 <= i < j < ord.len() ==> #[trigger] ord[i] != #[trigger] ord[j]
}

/// **A topological order of the marked nodes, or none when some marked node lies on a cycle**: the
/// search of `find_cycle`, which lists each node as it finishes. At most `7 * |g| + esum(g) + 1`
/// steps: `find_cycle`'s, and a push per node finished.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub fn topo_order(g: &[Vec<usize>], marks: &[bool]) -> (res: (Option<Vec<usize>>, Ghost<nat>))
    requires
        closed(g@, marks@),
    ensures
        res.0 is None == marked_cycle(g@, marks@),
        res.0 matches Some(ord) ==> topo_ok(g@, marks@, ord@),
        res.1@ <= 7 * g@.len() + esum(g@, g@.len() as int) + 1,
{
    hide(dfs_inv);
    let n = g.len();
    let mut color: Vec<u8> = Vec::new();
    let mut z: usize = 0;
    while z < n
        invariant
            z <= n,
            color@ =~= Seq::new(z as nat, |_i: int| 0u8),
        decreases n - z,
    {
        color.push(0);
        z += 1;
    }
    let ghost mut cur: Seq<int> = Seq::new(n as nat, |_i: int| 0int);
    let ghost mut fin: Seq<int> = Seq::new(n as nat, |_i: int| 0int);
    let ghost mut counter: int = 0;
    let ghost p0 = 2 * n + esum(g@, n as int);
    let mut stack: Vec<(usize, usize)> = Vec::new();
    let mut ord: Vec<usize> = Vec::new();
    proof {
        lemma_pot_white(g@, color@, cur, n as int);
        lemma_nw_white(color@, n as int);
        lemma_nbk_white(color@, n as int);
        reveal(dfs_inv);
        assert(dfs_inv(g@, marks@, color@, stack@, cur, fin, counter));
    }
    let ghost mut cost: int = 2 * n as int;
    let mut s: usize = 0;
    while s < n
        invariant
            n == g@.len(),
            closed(g@, marks@),
            s <= n,
            stack@.len() == 0,
            color@.len() == n,
            cur.len() == n,
            fin.len() == n,
            dfs_inv(g@, marks@, color@, stack@, cur, fin, counter),
            forall|v: int| 0 <= v < s && #[trigger] marks@[v] ==> color@[v] == 2,
            cost == 2 * n + p0 - pot_sum(g@, color@, cur, n as int) + s + nw(color@, n as int) + ord@.len(),
            pot_sum(g@, color@, cur, n as int) <= p0,
            p0 == 2 * n + esum(g@, n as int),
            ord@.len() == counter,
            counter == nbk(color@, n as int),
            forall|i: int| 0 <= i < counter ==> (#[trigger] ord@[i] as int) < n && color@[ord@[i] as int] == 2 && fin[ord@[i] as int] == i,
            forall|v: int| 0 <= v < n && #[trigger] color@[v] == 2 ==> 0 <= fin[v] < counter && ord@[fin[v]] as int == v,
        decreases n - s,
    {
        if marks[s] && color[s] == 0 {
            let ghost c0 = color@;
            color.set(s, 1);
            stack.push((s, 0));
            proof {
                let cur2 = cur.update(s as int, 0);
                lemma_pot_update(g@, c0, cur, color@, cur2, s as int, n as int);
                lemma_nw_update(c0, s as int, 1, n as int);
                lemma_nbk_update(c0, s as int, 1, n as int);
                cur = cur2;
                cost = cost + 2;
                reveal(dfs_inv);
                assert forall|v: int| 0 <= v < n && #[trigger] color@[v] == 1 implies exists|i: int| 0 <= i < stack@.len() && stack@[i].0 == v by {
                    if v != s {
                        assert(c0[v] == color@[v]);
                    }
                    assert(stack@[0].0 == s);
                }
                assert(dfs_inv(g@, marks@, color@, stack@, cur, fin, counter));
                assert forall|v: int| 0 <= v < n && #[trigger] color@[v] == 2 implies 0 <= fin[v] < counter && ord@[fin[v]] as int == v by {
                    assert(c0[v] == 2);
                }
                assert forall|i: int| 0 <= i < counter implies (#[trigger] ord@[i] as int) < n && color@[ord@[i] as int] == 2 && fin[ord@[i] as int] == i by {
                    assert(c0[ord@[i] as int] == 2);
                }
            }
            while !stack.is_empty()
                invariant
                    n == g@.len(),
                    closed(g@, marks@),
                    s < n,
                    color@.len() == n,
                    cur.len() == n,
                    fin.len() == n,
                    color@[s as int] != 0,
                    stack@.len() > 0 ==> stack@[0].0 == s,
                    dfs_inv(g@, marks@, color@, stack@, cur, fin, counter),
                    forall|v: int| 0 <= v < s && #[trigger] marks@[v] ==> color@[v] == 2,
                    cost == 2 * n + p0 - pot_sum(g@, color@, cur, n as int) + s + nw(color@, n as int) + ord@.len(),
                    pot_sum(g@, color@, cur, n as int) <= p0,
                    p0 == 2 * n + esum(g@, n as int),
                    ord@.len() == counter,
                    counter == nbk(color@, n as int),
                    forall|i: int| 0 <= i < counter ==> (#[trigger] ord@[i] as int) < n && color@[ord@[i] as int] == 2 && fin[ord@[i] as int] == i,
                    forall|v: int| 0 <= v < n && #[trigger] color@[v] == 2 ==> 0 <= fin[v] < counter && ord@[fin[v]] as int == v,
                decreases pot_sum(g@, color@, cur, n as int),
            {
                proof {
                    reveal(dfs_inv);
                    lemma_pot_nonneg(g@, color@, cur, n as int);
                }
                let ghost st0 = stack@;
                let ghost cpre = color@;
                let ghost fpre = fin;
                let ghost kpre = counter;
                let top = stack[stack.len() - 1].0;
                let len0 = stack.len();
                proof {
                    lemma_nw_bounds(cpre, n as int);
                    lemma_nbk_bounds(cpre, n as int);
                    assert(top == st0.last().0);
                }
                let (found, Ghost(cur2), Ghost(fin2), Ghost(counter2)) = dfs_step(g, Ghost(marks@), &mut color, &mut stack, Ghost(cur), Ghost(fin), Ghost(counter));
                if found {
                    proof {
                        assert(cost <= 2 * n + p0 + s + n + n);
                        cost = cost + 1;
                    }
                    return (None, Ghost(cost as nat));
                }
                if stack.len() < len0 {
                    ord.push(top);
                    proof {
                        let u = top as int;
                        lemma_nbk_update(cpre, u, 2, n as int);
                        assert(color@ == cpre.update(u, 2));
                        assert(fin2 == fpre.update(u, kpre));
                        assert forall|i: int| 0 <= i < counter2 implies (#[trigger] ord@[i] as int) < n && color@[ord@[i] as int] == 2 && fin2[ord@[i] as int] == i by {
                            if i < kpre {
                                assert(ord@[i] == ord@.drop_last()[i]);
                                assert(ord@[i] as int != u);
                            }
                        }
                        assert forall|v: int| 0 <= v < n && #[trigger] color@[v] == 2 implies 0 <= fin2[v] < counter2 && ord@[fin2[v]] as int == v by {
                            if v != u {
                                assert(cpre[v] == 2);
                                assert(ord@[fpre[v]] == ord@.drop_last()[fpre[v]]);
                            }
                        }
                    }
                } else {
                    proof {
                        lemma_nbk_same(cpre, color@, n as int);
                        assert forall|i: int| 0 <= i < counter2 implies (#[trigger] ord@[i] as int) < n && color@[ord@[i] as int] == 2 && fin2[ord@[i] as int] == i by {
                            assert(cpre[ord@[i] as int] == 2);
                        }
                        assert forall|v: int| 0 <= v < n && #[trigger] color@[v] == 2 implies 0 <= fin2[v] < counter2 && ord@[fin2[v]] as int == v by {
                            assert(cpre[v] == 2);
                        }
                    }
                }
                proof {
                    cur = cur2;
                    fin = fin2;
                    counter = counter2;
                    cost = cost + 1 + if stack@.len() > st0.len() {
                        1int
                    } else {
                        0int
                    } + if stack@.len() < st0.len() {
                        1int
                    } else {
                        0int
                    };
                    if stack@.len() > 0 {
                        assert(stack@[0].0 == st0[0].0);
                    }
                    reveal(dfs_inv);
                    lemma_pot_nonneg(g@, color@, cur, n as int);
                }
            }
            proof {
                reveal(dfs_inv);
                if color@[s as int] == 1 {
                    let i = choose|i: int| 0 <= i < stack@.len() && stack@[i].0 == s;
                }
                assert(color@[s as int] == 2);
            }
        }
        proof {
            cost = cost + 1;
            reveal(dfs_inv);
            if marks@[s as int] && color@[s as int] == 1 {
                let i = choose|i: int| 0 <= i < stack@.len() && stack@[i].0 == s;
            }
            assert(marks@[s as int] ==> color@[s as int] == 2);
        }
        s += 1;
    }
    proof {
        reveal(dfs_inv);
        lemma_pot_nonneg(g@, color@, cur, n as int);
        lemma_nw_bounds(color@, n as int);
        lemma_nbk_bounds(color@, n as int);
        assert forall|v: int| 0 <= v < n && #[trigger] marks@[v] implies !on_cycle(g@, v) by {
            if on_cycle(g@, v) {
                let k = choose|k: int| #[trigger] ipath(g@, v, v, k);
                lemma_black_path(g@, color@, fin, v, v, k);
            }
        }
        assert forall|i: int, t: int| 0 <= i < ord@.len() && 0 <= t < g@[ord@[i] as int]@.len() implies #[trigger] earlier(
            ord@,
            i,
            g@[ord@[i] as int]@[t],
        ) by {
            let u = ord@[i] as int;
            let w = g@[u]@[t] as int;
            assert(color@[u] == 2);
            assert(color@[w] == 2 && fin[w] < fin[u]);
            assert(ord@[fin[w]] as int == w);
        }
        assert forall|v: int| 0 <= v < n && #[trigger] marks@[v] implies listed(ord@, v) by {
            assert(color@[v] == 2);
            assert(ord@[fin[v]] as int == v);
        }
        assert forall|i: int| 0 <= i < ord@.len() implies (#[trigger] ord@[i] as int) < n && marks@[ord@[i] as int] by {
            assert(color@[ord@[i] as int] == 2);
        }
        assert forall|i: int, j: int| 0 <= i < j < ord@.len() implies #[trigger] ord@[i] != #[trigger] ord@[j] by {
            assert(fin[ord@[i] as int] == i);
            assert(fin[ord@[j] as int] == j);
        }
        assert(!marked_cycle(g@, marks@));
        assert(cost <= 7 * n + esum(g@, n as int) + 1);
        assert(topo_ok(g@, marks@, ord@));
    }
    (Some(ord), Ghost(cost as nat))
}

} // verus!
