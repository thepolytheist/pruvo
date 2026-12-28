//! WFC No Recursion on the references the document element reaches (decision 0018, step 5d;
//! decision 0020; `expansion::wfc_no_recursion`, its document-element part): no reference reached
//! leads back to its own entity, in either context. A path back in the same context is a cycle of
//! the reference graph (`cycles::find_cycle`). A replacement text read in an attribute value holds
//! only references in an attribute value (`lemma_att_only`), so a path from `(content, i)` to
//! `(attribute value, i)` crosses exactly one switch, an edge from a node in content to one in an
//! attribute value; for each entity with a switch, two searches decide whether such a path runs
//! through it (decision 0020, section 2).

#[cfg(verus_only)]
use crate::bind::NONE;
#[cfg(verus_only)]
use crate::cycles::{marked_cycle, on_cycle};
#[cfg(verus_only)]
use crate::docroots::{lemma_doc_reach, root_reach};
use crate::getab::GeTab;
use crate::rgraph::RGraph;
#[cfg(verus_only)]
use crate::rgraph::esum;
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, graph_at, lemma_graph_path, node, node_ok, path_ctx, rw};
#[cfg(verus_only)]
use crate::theorems::rt_switches;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{att_text_char, name_leaf, nothing, reference_t, rt_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{ref_edge, ref_path};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::class;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{edge, graph_ok, ipath, lemma_ipath_snoc, reach_from};
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::traced::{Traced, in_t_star, t_alt, t_lang};
use vstd::prelude::*;

verus! {

/// A piece of the text of an attribute value, traced: a character, or a reference.
pub open spec fn att_piece() -> Traced<RefT> {
    t_alt(t_lang(class(att_text_char()), nothing()), reference_t(nothing(), name_leaf(true)))
}

/// The references a run of attribute-value pieces emits are all in an attribute value.
proof fn lemma_star_att(s: Seq<u32>, o: Seq<RefT>)
    requires
        in_t_star(att_piece(), s, o),
    ensures
        forall|k: int| 0 <= k < o.len() ==> (#[trigger] o[k]).0,
    decreases s.len(),
{
    if s.len() > 0 {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] att_piece()(s.subrange(0, i), o.subrange(0, j)) && in_t_star(
                att_piece(),
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        lemma_star_att(s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        let o1 = o.subrange(0, j);
        let o2 = o.subrange(j, o.len() as int);
        assert(o1.len() == 0 || (o1.len() == 1 && o1[0].0)) by {
            let w = s.subrange(0, i);
            if name_leaf(true)(w, o1) {
                assert(o1 =~= seq![(true, pruvo_xml_spec::expansion::ref_name(w))]);
            }
        }
        assert forall|k: int| 0 <= k < o.len() implies (#[trigger] o[k]).0 by {
            if k < j {
                assert(o[k] == o1[k]);
            } else {
                assert(o[k] == o2[k - j]);
            }
        }
    } else {
        assert(o.len() == 0);
    }
}

/// **A replacement text read in an attribute value holds only references in an attribute value.**
pub proof fn lemma_att_only(r: Seq<u32>, ns: Seq<RefT>)
    requires
        rt_refs(true, r, ns),
    ensures
        forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ns[k]).0,
{
    assert(pruvo_xml_spec::expansion::att_text_t(nothing(), nothing(), name_leaf(true)) =~= pruvo_xml_spec::traced::t_star(att_piece()));
    lemma_star_att(r, ns);
}

// --- Paths that change context ---------------------------------------------------------------------

/// Edges from a node in an attribute value (odd) lead to nodes in an attribute value.
pub open spec fn att_closed(g: Seq<Vec<usize>>) -> bool {
    forall|u: int, t: int| 0 <= u < g.len() && u % 2 == 1 && 0 <= t < g[u]@.len() ==> (#[trigger] g[u]@[t]) % 2 == 1
}

/// A path and a path after it are one path.
pub proof fn lemma_path_cat(g: Seq<Vec<usize>>, a: int, b: int, c: int, k1: int, k2: int)
    requires
        ipath(g, a, b, k1),
        ipath(g, b, c, k2),
    ensures
        ipath(g, a, c, k1 + k2),
    decreases k1,
{
    if k1 <= 1 {
        assert(edge(g, a, b));
        assert(k2 >= 1) by {
            if k2 < 1 {
                assert(!ipath(g, b, c, k2));
            }
        }
        assert(edge(g, a, b) && ipath(g, b, c, k1 + k2 - 1));
    } else {
        let w = choose|w: int| #[trigger] edge(g, a, w) && ipath(g, w, b, k1 - 1);
        lemma_path_cat(g, w, b, c, k1 - 1, k2);
        assert(edge(g, a, w) && ipath(g, w, c, k1 - 1 + k2));
    }
}

/// From a node in an attribute value, paths stay in attribute values.
pub proof fn lemma_odd_path(g: Seq<Vec<usize>>, x: int, y: int, k: int)
    requires
        att_closed(g),
        x % 2 == 1,
        ipath(g, x, y, k),
    ensures
        y % 2 == 1,
    decreases k,
{
    if k <= 1 {
        let t = choose|t: int| 0 <= t < g[x]@.len() && #[trigger] g[x]@[t] as int == y;
        assert(g[x]@[t] % 2 == 1);
    } else {
        let w = choose|w: int| #[trigger] edge(g, x, w) && ipath(g, w, y, k - 1);
        let t = choose|t: int| 0 <= t < g[x]@.len() && #[trigger] g[x]@[t] as int == w;
        assert(g[x]@[t] % 2 == 1);
        lemma_odd_path(g, w, y, k - 1);
    }
}

/// A path from content to an attribute value crosses a switch: an edge from a node `u` in content
/// to one `g[u][t]` in an attribute value, with `u` reached from the start and the end reached from
/// `g[u][t]`.
pub proof fn lemma_switch_split(g: Seq<Vec<usize>>, x: int, y: int, k: int) -> (r: (int, int))
    requires
        x % 2 == 0,
        y % 2 == 1,
        ipath(g, x, y, k),
    ensures
        0 <= r.0 < g.len(),
        r.0 % 2 == 0,
        0 <= r.1 < g[r.0]@.len(),
        g[r.0]@[r.1] % 2 == 1,
        r.0 == x || exists|k1: int| ipath(g, x, r.0, k1),
        g[r.0]@[r.1] as int == y || exists|k2: int| ipath(g, g[r.0]@[r.1] as int, y, k2),
    decreases k,
{
    if k <= 1 {
        let t = choose|t: int| 0 <= t < g[x]@.len() && #[trigger] g[x]@[t] as int == y;
        (x, t)
    } else {
        let w = choose|w: int| #[trigger] edge(g, x, w) && ipath(g, w, y, k - 1);
        let t = choose|t: int| 0 <= t < g[x]@.len() && #[trigger] g[x]@[t] as int == w;
        if w % 2 == 1 {
            (x, t)
        } else {
            let r = lemma_switch_split(g, w, y, k - 1);
            if r.0 == w {
                assert(ipath(g, x, w, 1));
            } else {
                let k1 = choose|k1: int| #[trigger] ipath(g, w, r.0, k1);
                assert(edge(g, x, w) && ipath(g, w, r.0, k1));
                assert(ipath(g, x, r.0, k1 + 1));
            }
            r
        }
    }
}

/// The search's marks are closed under the edges.
pub proof fn lemma_reach_closed(g: Seq<Vec<usize>>, starts: Seq<usize>, u: int, w: int)
    requires
        reach_from(g, starts, u),
        edge(g, u, w),
    ensures
        reach_from(g, starts, w),
{
    let i = choose|i: int| 0 <= i < starts.len() && (starts[i] as int == u || exists|k: int| #[trigger] ipath(g, starts[i] as int, u, k));
    if starts[i] as int == u {
        assert(ipath(g, starts[i] as int, w, 1));
    } else {
        let k = choose|k: int| #[trigger] ipath(g, starts[i] as int, u, k);
        lemma_ipath_snoc(g, starts[i] as int, u, w, k);
    }
}

/// Some marked node in content (`2 * i`) leads to its own entity's node in an attribute value
/// (`2 * i + 1`).
pub open spec fn cross_rec(g: Seq<Vec<usize>>, marks: Seq<bool>) -> bool {
    exists|i: int, k: int| 0 <= 2 * i && 2 * i + 1 < g.len() && #[trigger] marks[2 * i] && #[trigger] ipath(g, 2 * i, 2 * i + 1, k)
}

/// Node `v` has an edge to a node in an attribute value: it is a switch.
pub open spec fn has_switch(g: Seq<Vec<usize>>, v: int) -> bool {
    exists|t: int| 0 <= t < g[v]@.len() && (#[trigger] g[v]@[t]) % 2 == 1
}

/// The marked switches among the content nodes of the first `m` entries.
pub open spec fn switch_count(g: Seq<Vec<usize>>, marks: Seq<bool>, m: int) -> nat
    decreases m,
{
    if m <= 0 {
        0
    } else {
        switch_count(g, marks, m - 1) + if marks[2 * (m - 1)] && has_switch(g, 2 * (m - 1)) {
            1nat
        } else {
            0nat
        }
    }
}

/// A path of this kind through the switch at the content node `v`: from a marked node in content
/// `2 * i`, to `v`, across the switch to `w`, and on to `2 * i + 1`.
pub open spec fn cross_at(g: Seq<Vec<usize>>, marks: Seq<bool>, v: int) -> bool {
    exists|i: int, t: int|
        0 <= 2 * i && 2 * i + 1 < g.len() && #[trigger] marks[2 * i] && 0 <= t < g[v]@.len() && (#[trigger] g[v]@[t]) % 2 == 1 && (2 * i == v
            || exists|k1: int| #[trigger] ipath(g, 2 * i, v, k1)) && (g[v]@[t] as int == 2 * i + 1 || exists|k2: int| #[trigger] ipath(g, g[v]@[t] as int, 2 * i + 1, k2))
}

/// A path through a switch is one of `cross_rec`'s.
proof fn lemma_cross_at(g: Seq<Vec<usize>>, marks: Seq<bool>, v: int)
    requires
        0 <= v < g.len(),
        cross_at(g, marks, v),
    ensures
        cross_rec(g, marks),
{
    let (i, t) = choose|i: int, t: int|
        0 <= 2 * i && 2 * i + 1 < g.len() && #[trigger] marks[2 * i] && 0 <= t < g[v]@.len() && (#[trigger] g[v]@[t]) % 2 == 1 && (2 * i == v
            || exists|k1: int| #[trigger] ipath(g, 2 * i, v, k1)) && (g[v]@[t] as int == 2 * i + 1 || exists|k2: int| #[trigger] ipath(g, g[v]@[t] as int, 2 * i + 1, k2));
    let w = g[v]@[t] as int;
    assert(edge(g, v, w));
    // From `v` to `2 * i + 1`.
    let k3 = if w == 2 * i + 1 {
        assert(ipath(g, v, w, 1));
        1int
    } else {
        let k2 = choose|k2: int| #[trigger] ipath(g, w, 2 * i + 1, k2);
        assert(edge(g, v, w) && ipath(g, w, 2 * i + 1, k2));
        k2 + 1
    };
    assert(ipath(g, v, 2 * i + 1, k3));
    if 2 * i == v {
        assert(ipath(g, 2 * i, 2 * i + 1, k3));
    } else {
        let k1 = choose|k1: int| #[trigger] ipath(g, 2 * i, v, k1);
        lemma_path_cat(g, 2 * i, v, 2 * i + 1, k1, k3);
    }
}

/// Every path of `cross_rec`'s runs through a marked switch.
proof fn lemma_cross_switch(g: Seq<Vec<usize>>, marks: Seq<bool>, i: int, k: int) -> (v: int)
    requires
        graph_ok(g),
        marks.len() == g.len(),
        forall|u: int, t: int| 0 <= u < g.len() && marks[u] && 0 <= t < g[u]@.len() ==> marks[#[trigger] g[u]@[t] as int],
        0 <= 2 * i && 2 * i + 1 < g.len(),
        marks[2 * i],
        ipath(g, 2 * i, 2 * i + 1, k),
    ensures
        0 <= v < g.len(),
        v % 2 == 0,
        marks[v],
        cross_at(g, marks, v),
{
    let r = lemma_switch_split(g, 2 * i, 2 * i + 1, k);
    let v = r.0;
    if v != 2 * i {
        let k1 = choose|k1: int| #[trigger] ipath(g, 2 * i, v, k1);
        pruvo_xml_spec::interp::refgraph::lemma_closed_reach(g, marks, 2 * i, v, k1);
    }
    assert(cross_at(g, marks, v));
    v
}

/// The successors of `v` in an attribute value: the targets of its switches. One step and one
/// push per edge.
fn switch_targets(g: &[Vec<usize>], v: usize) -> (res: (Vec<usize>, Ghost<nat>))
    requires
        v < g@.len(),
    ensures
        forall|q: int| 0 <= q < res.0@.len() ==> exists|t: int| 0 <= t < g@[v as int]@.len() && g@[v as int]@[t] == #[trigger] res.0@[q] && res.0@[q] % 2 == 1,
        forall|t: int| 0 <= t < g@[v as int]@.len() && (#[trigger] g@[v as int]@[t]) % 2 == 1 ==> res.0@.contains(g@[v as int]@[t]),
        res.0@.len() <= g@[v as int]@.len(),
        res.0@.len() > 0 <==> has_switch(g@, v as int),
        res.1@ <= 2 * g@[v as int]@.len() + 1,
{
    let row = &g[v];
    let mut out: Vec<usize> = Vec::new();
    let mut t: usize = 0;
    while t < row.len()
        invariant
            row@ == g@[v as int]@,
            t <= row@.len(),
            out@.len() <= t,
            forall|q: int| 0 <= q < out@.len() ==> exists|t2: int| 0 <= t2 < row@.len() && row@[t2] == #[trigger] out@[q] && out@[q] % 2 == 1,
            forall|t2: int| 0 <= t2 < t && (#[trigger] row@[t2]) % 2 == 1 ==> out@.contains(row@[t2]),
        decreases row@.len() - t,
    {
        let w = row[t];
        if w % 2 == 1 {
            let ghost o0 = out@;
            out.push(w);
            proof {
                assert(out@[out@.len() - 1] == w);
                assert forall|t2: int| 0 <= t2 < t + 1 && (#[trigger] row@[t2]) % 2 == 1 implies out@.contains(row@[t2]) by {
                    if t2 < t {
                        let q = choose|q: int| 0 <= q < o0.len() && o0[q] == row@[t2];
                        assert(out@[q] == o0[q]);
                    }
                }
                assert forall|q: int| 0 <= q < out@.len() implies exists|t2: int| 0 <= t2 < row@.len() && row@[t2] == #[trigger] out@[q] && out@[q] % 2 == 1 by {
                    if q < o0.len() {
                        assert(out@[q] == o0[q]);
                    } else {
                        assert(row@[t as int] == out@[q]);
                    }
                }
            }
        }
        t += 1;
    }
    proof {
        if out@.len() > 0 {
            let t2 = choose|t2: int| 0 <= t2 < row@.len() && row@[t2] == #[trigger] out@[0] && out@[0] % 2 == 1;
            assert(has_switch(g@, v as int));
        }
        if has_switch(g@, v as int) {
            let t2 = choose|t2: int| 0 <= t2 < g@[v as int]@.len() && (#[trigger] g@[v as int]@[t2]) % 2 == 1;
            assert(out@.contains(row@[t2]));
        }
    }
    (out, Ghost((2 * row@.len() + 1) as nat))
}

/// The content nodes `2 * i` of marked entries whose node in an attribute value `2 * i + 1` is
/// marked in `a`. Two steps per entry.
fn cross_starts(a: &[bool], marks: &[bool], h: usize) -> (res: (Vec<usize>, Ghost<nat>))
    requires
        a@.len() == 2 * h,
        marks@.len() == 2 * h,
    ensures
        forall|q: int| 0 <= q < res.0@.len() ==> (#[trigger] res.0@[q]) % 2 == 0 && (res.0@[q] as int) < 2 * h && a@[res.0@[q] + 1]
            && marks@[res.0@[q] as int],
        forall|i: int| 0 <= i < h && #[trigger] a@[2 * i + 1] && marks@[2 * i] ==> res.0@.contains((2 * i) as usize),
        res.0@.len() <= h,
        res.1@ <= 2 * h + 1,
{
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < h
        invariant
            a@.len() == 2 * h,
            marks@.len() == 2 * h,
            i <= h,
            out@.len() <= i,
            forall|q: int| 0 <= q < out@.len() ==> (#[trigger] out@[q]) % 2 == 0 && (out@[q] as int) < 2 * h && a@[out@[q] + 1] && marks@[out@[q] as int],
            forall|i2: int| 0 <= i2 < i && #[trigger] a@[2 * i2 + 1] && marks@[2 * i2] ==> out@.contains((2 * i2) as usize),
        decreases h - i,
    {
        if a[2 * i + 1] && marks[2 * i] {
            let ghost o0 = out@;
            out.push(2 * i);
            proof {
                assert forall|i2: int| 0 <= i2 < i + 1 && #[trigger] a@[2 * i2 + 1] && marks@[2 * i2] implies out@.contains((2 * i2) as usize) by {
                    if i2 < i {
                        let q = choose|q: int| 0 <= q < o0.len() && o0[q] == (2 * i2) as usize;
                        assert(out@[q] == o0[q]);
                    } else {
                        assert(out@[out@.len() - 1] == (2 * i2) as usize);
                    }
                }
            }
        }
        i += 1;
    }
    (out, Ghost((2 * h + 1) as nat))
}

/// A node's edges are among all the edges.
proof fn lemma_row_le(g: Seq<Vec<usize>>, v: int, n: int)
    requires
        0 <= v < n <= g.len(),
    ensures
        g[v]@.len() <= esum(g, n),
        esum(g, v + 1) == esum(g, v) + g[v]@.len(),
    decreases n,
{
    lemma_esum_nonneg(g, v);
    if n > v + 1 {
        lemma_row_le(g, v, n - 1);
        lemma_esum_mono(g, n - 1, n);
    }
}

/// Edges are never fewer than none.
proof fn lemma_esum_nonneg(g: Seq<Vec<usize>>, n: int)
    ensures
        esum(g, n) >= 0,
    decreases n,
{
    if n > 0 {
        lemma_esum_nonneg(g, n - 1);
    }
}

/// Edges add up as nodes are added.
proof fn lemma_esum_mono(g: Seq<Vec<usize>>, a: int, b: int)
    requires
        0 <= a <= b <= g.len(),
    ensures
        esum(g, a) <= esum(g, b),
    decreases b - a,
{
    if a < b {
        lemma_esum_mono(g, a, b - 1);
    }
}

/// Whether some marked node in content leads to its own entity's node in an attribute value
/// (`cross_rec`), for a graph whose nodes in an attribute value lead only to such nodes and whose
/// marks are closed under the edges: for each marked content node with a switch, a search from its
/// switches' targets, then one from the content nodes of the marked entities it reaches in an
/// attribute value, which must not come back to the switch. At most `3 * h + 2 * esum(g) + 1` steps,
/// and `20 * h + 5 * esum(g) + 5` more per marked switch.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub fn cross_check(g: &[Vec<usize>], marks: &[bool], h: usize) -> (res: (bool, Ghost<nat>))
    requires
        crate::cycles::closed(g@, marks@),
        att_closed(g@),
        g@.len() == 2 * h,
    ensures
        res.0 == cross_rec(g@, marks@),
        res.1@ <= 3 * h + 2 * esum(g@, g@.len() as int) + switch_count(g@, marks@, h as int) * (20 * h + 5 * esum(g@, g@.len() as int) + 5) + 1,
{
    let ghost big_e = esum(g@, g@.len() as int);
    let ghost c = 20 * h + 5 * big_e + 5;
    let ghost mut cost: int = 0;
    proof {
        assert(esum(g@, 0) == 0);
        assert(switch_count(g@, marks@, 0) == 0);
        lemma_esum_nonneg(g@, g@.len() as int);
    }
    let mut j: usize = 0;
    while j < h
        invariant
            crate::cycles::closed(g@, marks@),
            att_closed(g@),
            g@.len() == 2 * h,
            j <= h,
            big_e == esum(g@, g@.len() as int),
            c == 20 * h + 5 * big_e + 5,
            forall|j2: int| 0 <= j2 < j && #[trigger] marks@[2 * j2] ==> !cross_at(g@, marks@, 2 * j2),
            0 <= cost <= 3 * j + 2 * esum(g@, 2 * j) + switch_count(g@, marks@, j as int) * c,
        decreases h - j,
    {
        let v = 2 * j;
        proof {
            lemma_row_le(g@, v as int, g@.len() as int);
            lemma_row_le(g@, v + 1, g@.len() as int);
            lemma_esum_mono(g@, 2 * j + 2, g@.len() as int);
            assert(esum(g@, 2 * j + 2) == esum(g@, 2 * j) + g@[v as int]@.len() + g@[v + 1]@.len());
        }
        if marks[v] {
            let (st1, Ghost(c0)) = switch_targets(g, v);
            if !st1.is_empty() {
                proof {
                    assert forall|q: int| 0 <= q < st1@.len() implies (#[trigger] st1@[q] as int) < g@.len() by {
                        let t = choose|t: int| 0 <= t < g@[v as int]@.len() && g@[v as int]@[t] == #[trigger] st1@[q] && st1@[q] % 2 == 1;
                    }
                }
                let (a, Ghost(c1)) = crate::reach::reach_marks(g, st1.as_slice());
                let (st2, Ghost(c2)) = cross_starts(a.as_slice(), marks, h);
                proof {
                    assert forall|q: int| 0 <= q < st2@.len() implies (#[trigger] st2@[q] as int) < g@.len() by {}
                }
                let (b, Ghost(c3)) = crate::reach::reach_marks(g, st2.as_slice());
                proof {
                    assert(st1@.len() <= big_e);
                    assert(st2@.len() <= h);
                    assert(c0 + c1 + c2 + c3 + 1 <= c);
                    cost = cost + c0 + c1 + c2 + c3 + 1;
                    assert(switch_count(g@, marks@, j + 1) == switch_count(g@, marks@, j as int) + 1) by {
                        assert(2 * ((j + 1) - 1) == v);
                    }
                    assert(switch_count(g@, marks@, j as int) * c + c == (switch_count(g@, marks@, j as int) + 1) * c) by (nonlinear_arith);
                }
                if b[v] {
                    proof {
                        let q = choose|q: int|
                            0 <= q < st2@.len() && (st2@[q] as int == v || exists|k: int| #[trigger] ipath(g@, st2@[q] as int, v as int, k));
                        let i = (st2@[q] / 2) as int;
                        assert(2 * i == st2@[q]);
                        assert(a@[2 * i + 1]);
                        let q1 = choose|q1: int|
                            0 <= q1 < st1@.len() && (st1@[q1] as int == 2 * i + 1 || exists|k: int| #[trigger] ipath(g@, st1@[q1] as int, 2 * i + 1, k));
                        let t = choose|t: int| 0 <= t < g@[v as int]@.len() && g@[v as int]@[t] == #[trigger] st1@[q1] && st1@[q1] % 2 == 1;
                        assert(g@[v as int]@[t] == st1@[q1]);
                        assert(cross_at(g@, marks@, v as int));
                        lemma_cross_at(g@, marks@, v as int);
                        lemma_esum_mono(g@, 2 * j + 2, g@.len() as int);
                        lemma_switch_le(g@, marks@, j + 1, h as int);
                        assert(switch_count(g@, marks@, j + 1) * c <= switch_count(g@, marks@, h as int) * c) by (nonlinear_arith)
                            requires
                                switch_count(g@, marks@, j + 1) <= switch_count(g@, marks@, h as int),
                                c >= 0,
                        ;
                    }
                    return (true, Ghost((cost + 1) as nat));
                }
                proof {
                    if cross_at(g@, marks@, v as int) {
                        let (i, t) = choose|i: int, t: int|
                            0 <= 2 * i && 2 * i + 1 < g@.len() && #[trigger] marks@[2 * i] && 0 <= t < g@[v as int]@.len() && (#[trigger] g@[v as int]@[t]) % 2
                                == 1 && (2 * i == v || exists|k1: int| #[trigger] ipath(g@, 2 * i, v as int, k1)) && (g@[v as int]@[t] as int == 2 * i + 1
                                || exists|k2: int| #[trigger] ipath(g@, g@[v as int]@[t] as int, 2 * i + 1, k2));
                        let w = g@[v as int]@[t];
                        assert(st1@.contains(w));
                        let q1 = choose|q1: int| 0 <= q1 < st1@.len() && st1@[q1] == w;
                        assert(reach_from(g@, st1@, 2 * i + 1));
                        assert(a@[2 * i + 1]);
                        assert(st2@.contains((2 * i) as usize));
                        let q2 = choose|q2: int| 0 <= q2 < st2@.len() && st2@[q2] == (2 * i) as usize;
                        assert(reach_from(g@, st2@, v as int));
                    }
                }
            } else {
                proof {
                    cost = cost + c0 + 1;
                    assert(switch_count(g@, marks@, j + 1) == switch_count(g@, marks@, j as int)) by {
                        assert(2 * ((j + 1) - 1) == v);
                    }
                    if cross_at(g@, marks@, v as int) {
                        let (i, t) = choose|i: int, t: int|
                            0 <= 2 * i && 2 * i + 1 < g@.len() && #[trigger] marks@[2 * i] && 0 <= t < g@[v as int]@.len() && (#[trigger] g@[v as int]@[t]) % 2
                                == 1 && (2 * i == v || exists|k1: int| #[trigger] ipath(g@, 2 * i, v as int, k1)) && (g@[v as int]@[t] as int == 2 * i + 1
                                || exists|k2: int| #[trigger] ipath(g@, g@[v as int]@[t] as int, 2 * i + 1, k2));
                        assert(has_switch(g@, v as int));
                    }
                }
            }
        } else {
            proof {
                cost = cost + 1;
                assert(switch_count(g@, marks@, j + 1) == switch_count(g@, marks@, j as int)) by {
                    assert(2 * ((j + 1) - 1) == v);
                }
            }
        }
        proof {
            assert forall|j2: int| 0 <= j2 < j + 1 && #[trigger] marks@[2 * j2] implies !cross_at(g@, marks@, 2 * j2) by {
                if j2 == j {
                    assert(2 * j2 == v);
                }
            }
        }
        j += 1;
    }
    proof {
        if cross_rec(g@, marks@) {
            let (i, k) = choose|i: int, k: int| 0 <= 2 * i && 2 * i + 1 < g@.len() && #[trigger] marks@[2 * i] && #[trigger] ipath(g@, 2 * i, 2 * i + 1, k);
            let v = lemma_cross_switch(g@, marks@, i, k);
            assert(marks@[2 * (v / 2)]);
            assert(2 * (v / 2) == v);
        }
        assert(g@.len() as int == 2 * h);
    }
    (false, Ghost((cost + 1) as nat))
}

/// Marked switches add up as entries are added.
proof fn lemma_switch_le(g: Seq<Vec<usize>>, marks: Seq<bool>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        switch_count(g, marks, a) <= switch_count(g, marks, b),
    decreases b - a,
{
    if a < b {
        lemma_switch_le(g, marks, a, b - 1);
    }
}

// --- The reference graph's No Recursion ---------------------------------------------------------------

/// The reference graph's nodes in an attribute value lead only to such nodes.
pub proof fn lemma_graph_att_closed(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab)
    requires
        rts.len() == g.gnm@.len(),
        graph_at(gr, rts, g, rts.len() as int),
    ensures
        att_closed(gr.adj@),
{
    assert forall|u: int, t: int| 0 <= u < gr.adj@.len() && u % 2 == 1 && 0 <= t < gr.adj@[u]@.len() implies (#[trigger] gr.adj@[u]@[t]) % 2 == 1 by {
        let i = u / 2;
        assert(u == node(i, true));
        assert(node_ok(gr, rts, g, i, true));
        let r = rts[i]->Some_0;
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(true, r@, ns) && edges_ok(gr.adj@[u]@, ns, g);
        lemma_att_only(r@, ns);
        let w = gr.adj@[u]@[t] as int;
        crate::rgraph::lemma_node_of(w);
        let j = w / 2;
        let b = w % 2 == 1;
        assert(gr.adj@[u]@.contains(node(j, b) as usize));
        let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (b, g.gnm@[j]);
        assert(ns[k].0);
    }
}

/// A node the search reaches from the element's references is a bound entry's.
pub proof fn lemma_marked_bound(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, roots: Seq<usize>, ns: Seq<RefT>, v: int)
    requires
        rts.len() == g.gnm@.len(),
        graph_at(gr, rts, g, rts.len() as int),
        edges_ok(roots, ns, g),
        reach_from(gr.adj@, roots, v),
    ensures
        0 <= v / 2 < rts.len(),
        g.gk@[v / 2] != NONE,
        0 <= v,
{
    let i = choose|i: int| 0 <= i < roots.len() && (roots[i] as int == v || exists|k: int| #[trigger] ipath(gr.adj@, roots[i] as int, v, k));
    if roots[i] as int != v {
        let k = choose|k: int| #[trigger] ipath(gr.adj@, roots[i] as int, v, k);
        lemma_path_end_bound(gr, rts, g, roots[i] as int, v, k);
    }
}

/// The end of a path of the graph is a bound entry's node.
proof fn lemma_path_end_bound(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, x: int, v: int, k: int)
    requires
        rts.len() == g.gnm@.len(),
        graph_at(gr, rts, g, rts.len() as int),
        ipath(gr.adj@, x, v, k),
    ensures
        0 <= v / 2 < rts.len(),
        g.gk@[v / 2] != NONE,
        0 <= v,
    decreases k,
{
    if k <= 1 {
        let t = choose|t: int| 0 <= t < gr.adj@[x]@.len() && #[trigger] gr.adj@[x]@[t] as int == v;
        crate::rgraph::lemma_node_of(x);
        assert(node_ok(gr, rts, g, x / 2, x % 2 == 1));
        let r = rts[x / 2]->Some_0;
        let a = x % 2 == 1;
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(a, r@, ns) && edges_ok(gr.adj@[x]@, ns, g);
        assert(gr.adj@[x]@[t] < 2 * g.gnm@.len());
    } else {
        let w = choose|w: int| #[trigger] edge(gr.adj@, x, w) && ipath(gr.adj@, w, v, k - 1);
        lemma_path_end_bound(gr, rts, g, w, v, k - 1);
    }
}

/// No reference the document element reaches leads back to its own entity, in either context
/// (`expansion::wfc_no_recursion`, its document-element part).
pub open spec fn norec_all(o: Seq<u32>, ns: Seq<RefT>) -> bool {
    forall|a: bool, n: Seq<u32>, b: bool, k: nat| #[trigger] root_reach(o, ns, a, n) ==> !#[trigger] ref_path(o, a, n, b, n, k)
}

/// The hypotheses of the No Recursion lemmas.
pub open spec fn nr_ctx(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, ns: Seq<RefT>, roots: Seq<usize>, marks: Seq<bool>) -> bool {
    &&& path_ctx(gr, rts, g, o, bs)
    &&& edges_ok(roots, ns, g)
    &&& marks.len() == 2 * rts.len()
    &&& forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> reach_from(gr.adj@, roots, v))
}

/// A cycle through a marked node is recursion the element reaches.
#[verifier::spinoff_prover]
proof fn lemma_norec_cycle(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, ns: Seq<RefT>, roots: Seq<usize>, marks: Seq<bool>)
    requires
        nr_ctx(gr, rts, g, o, bs, ns, roots, marks),
        marked_cycle(gr.adj@, marks),
    ensures
        !norec_all(o, ns),
{
    hide(ref_path);
    let adj = gr.adj@;
    let v = choose|v: int| 0 <= v < marks.len() && #[trigger] marks[v] && on_cycle(adj, v);
    let k = choose|k: int| #[trigger] ipath(adj, v, v, k);
    lemma_marked_bound(gr, rts, g, roots, ns, v);
    let j = v / 2;
    let a = v % 2 == 1;
    crate::rgraph::lemma_node_of(v);
    lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, a);
    lemma_graph_path(gr, rts, g, o, bs, j, a, j, a, k as nat);
    assert(root_reach(o, ns, a, g.gnm@[j]) && ref_path(o, a, g.gnm@[j], a, g.gnm@[j], k as nat));
}

/// A path from a marked node in content to its entity in an attribute value is recursion the
/// element reaches.
#[verifier::spinoff_prover]
proof fn lemma_norec_cross(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, ns: Seq<RefT>, roots: Seq<usize>, marks: Seq<bool>)
    requires
        nr_ctx(gr, rts, g, o, bs, ns, roots, marks),
        cross_rec(gr.adj@, marks),
    ensures
        !norec_all(o, ns),
{
    hide(ref_path);
    let adj = gr.adj@;
    let (i, k) = choose|i: int, k: int| 0 <= 2 * i && 2 * i + 1 < adj.len() && #[trigger] marks[2 * i] && #[trigger] ipath(adj, 2 * i, 2 * i + 1, k);
    assert(adj.len() == 2 * rts.len()) by {
        reveal(graph_at);
    }
    lemma_marked_bound(gr, rts, g, roots, ns, 2 * i);
    assert((2 * i) / 2 == i);
    assert(node(i, false) == 2 * i && node(i, true) == 2 * i + 1);
    lemma_doc_reach(gr, rts, g, o, bs, ns, roots, i, false);
    lemma_graph_path(gr, rts, g, o, bs, i, false, i, true, k as nat);
    assert(root_reach(o, ns, false, g.gnm@[i]) && ref_path(o, false, g.gnm@[i], true, g.gnm@[i], k as nat));
}

/// Recursion the element reaches is a cycle through a marked node, or a path from a marked node in
/// content to its entity in an attribute value.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_norec_back(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, ns: Seq<RefT>, roots: Seq<usize>, marks: Seq<bool>)
    requires
        nr_ctx(gr, rts, g, o, bs, ns, roots, marks),
        !norec_all(o, ns),
    ensures
        marked_cycle(gr.adj@, marks) || cross_rec(gr.adj@, marks),
{
    hide(ref_edge);
    let adj = gr.adj@;
    assert(adj.len() == 2 * rts.len()) by {
        reveal(graph_at);
    }
    lemma_graph_att_closed(gr, rts, g);
    let (a, n, b, k) = choose|a: bool, n: Seq<u32>, b: bool, k: nat| #[trigger] root_reach(o, ns, a, n) && #[trigger] ref_path(o, a, n, b, n, k);
    reveal_with_fuel(ref_path, 1);
    if k <= 1 {
        crate::rgraph::lemma_edge_declared(o, bs, a, n, b, n);
    } else {
        let (a3, n3) = choose|a3: bool, n3: Seq<u32>| ref_edge(o, a, n, a3, n3) && ref_path(o, a3, n3, b, n, (k - 1) as nat);
        crate::rgraph::lemma_edge_declared(o, bs, a, n, a3, n3);
    }
    let j = crate::docroots::lemma_bound_entry(g, o, n);
    lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, a);
    lemma_graph_path(gr, rts, g, o, bs, j, a, j, b, k);
    assert(marks[node(j, a)]);
    if a == b {
        assert(on_cycle(adj, node(j, a)));
    } else if !a {
        assert(node(j, false) == 2 * j && node(j, true) == 2 * j + 1);
        assert(ipath(adj, 2 * j, 2 * j + 1, k as int));
        assert(marks[2 * j]);
    } else {
        lemma_odd_path(adj, node(j, true), node(j, false), k as int);
    }
}

/// **No cycle among the marked nodes and no path from a marked node in content to its own entity
/// in an attribute value decide `norec_all`**, when the marks are the search's from the element's
/// references.
pub proof fn lemma_norec(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, ns: Seq<RefT>, roots: Seq<usize>, marks: Seq<bool>)
    requires
        nr_ctx(gr, rts, g, o, bs, ns, roots, marks),
    ensures
        (!marked_cycle(gr.adj@, marks) && !cross_rec(gr.adj@, marks)) == norec_all(o, ns),
{
    if marked_cycle(gr.adj@, marks) {
        lemma_norec_cycle(gr, rts, g, o, bs, ns, roots, marks);
    }
    if cross_rec(gr.adj@, marks) {
        lemma_norec_cross(gr, rts, g, o, bs, ns, roots, marks);
    }
    if !norec_all(o, ns) {
        lemma_norec_back(gr, rts, g, o, bs, ns, roots, marks);
    }
}

/// The entries among the first `m` with a replacement text that holds a switch
/// (`theorems::rt_switches`).
pub open spec fn rt_switch_count(rts: Seq<Option<Vec<u32>>>, m: int) -> nat
    decreases m,
{
    if m <= 0 {
        0
    } else {
        rt_switch_count(rts, m - 1) + if rts[m - 1] is Some && rt_switches(rts[m - 1]->Some_0@) {
            1nat
        } else {
            0nat
        }
    }
}

/// The marked switches are at most the entries whose replacement text holds a switch.
pub proof fn lemma_switch_count_le(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, marks: Seq<bool>, m: int)
    requires
        rts.len() == g.gnm@.len(),
        graph_at(gr, rts, g, rts.len() as int),
        0 <= m <= rts.len(),
    ensures
        switch_count(gr.adj@, marks, m) <= rt_switch_count(rts, m),
    decreases m,
{
    if m > 0 {
        lemma_switch_count_le(gr, rts, g, marks, m - 1);
        let j = m - 1;
        if has_switch(gr.adj@, 2 * j) {
            let v = 2 * j;
            assert(v == node(j, false));
            assert(node_ok(gr, rts, g, j, false));
            let t = choose|t: int| 0 <= t < gr.adj@[v]@.len() && (#[trigger] gr.adj@[v]@[t]) % 2 == 1;
            let r = rts[j]->Some_0;
            let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(false, r@, ns) && edges_ok(gr.adj@[v]@, ns, g);
            let w = gr.adj@[v]@[t] as int;
            crate::rgraph::lemma_node_of(w);
            assert(gr.adj@[v]@.contains(node(w / 2, true) as usize));
            let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (true, g.gnm@[w / 2]);
            assert(rt_switches(r@));
        }
    }
}

/// The search's marks are closed under the graph's edges.
pub proof fn lemma_marks_closed(g: Seq<Vec<usize>>, roots: Seq<usize>, marks: Seq<bool>)
    requires
        graph_ok(g),
        marks.len() == g.len(),
        forall|v: int| 0 <= v < g.len() ==> (#[trigger] marks[v] <==> reach_from(g, roots, v)),
    ensures
        crate::cycles::closed(g, marks),
{
    assert forall|u: int, t: int| 0 <= u < g.len() && marks[u] && 0 <= t < g[u]@.len() implies marks[#[trigger] g[u]@[t] as int] by {
        let w = g[u]@[t] as int;
        assert(edge(g, u, w));
        lemma_reach_closed(g, roots, u, w);
    }
}

/// **WFC No Recursion on the references the document element reaches** (`norec_all`), from the
/// search's marks: no cycle through a marked node (`cycles::find_cycle`) and no path from a marked
/// node in content to its entity in an attribute value (`cross_check`). At most
/// `15 * |rts| + 6 * rw(rts) + 3` steps, and `20 * |rts| + 10 * rw(rts) + 5` more per entry whose
/// replacement text holds a switch.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(clippy::too_many_arguments, unused_variables)]
pub fn nr_check(
    gr: &RGraph,
    rts: &[Option<Vec<u32>>],
    marks: &[bool],
    g: &GeTab,
    Ghost(o): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(ns): Ghost<Seq<RefT>>,
    Ghost(roots): Ghost<Seq<usize>>,
) -> (res: (bool, Ghost<nat>))
    requires
        nr_ctx(gr, rts@, g, o, bs, ns, roots, marks@),
        esum(gr.adj@, gr.adj@.len() as int) <= 2 * rw(rts@, rts@.len() as int),
    ensures
        res.0 == norec_all(o, ns),
        res.1@ <= 15 * rts@.len() + 6 * rw(rts@, rts@.len() as int) + 3 + rt_switch_count(rts@, rts@.len() as int) * (20 * rts@.len() + 10 * rw(
            rts@,
            rts@.len() as int,
        ) + 5),
{
    let h = rts.len();
    proof {
        assert(gr.adj@.len() == 2 * rts@.len()) by {
            reveal(graph_at);
        }
        crate::docroots::lemma_graph_ok(gr, rts@, g);
        lemma_marks_closed(gr.adj@, roots, marks@);
        lemma_graph_att_closed(gr, rts@, g);
    }
    let (cyc, Ghost(c0)) = crate::cycles::find_cycle(gr.adj.as_slice(), marks);
    let (crs, Ghost(c1)) = cross_check(gr.adj.as_slice(), marks, h);
    proof {
        lemma_norec(gr, rts@, g, o, bs, ns, roots, marks@);
        lemma_switch_count_le(gr, rts@, g, marks@, h as int);
        let big_e = esum(gr.adj@, gr.adj@.len() as int);
        let w = rw(rts@, rts@.len() as int);
        let sc = switch_count(gr.adj@, marks@, h as int);
        let k = rt_switch_count(rts@, h as int);
        lemma_esum_nonneg(gr.adj@, gr.adj@.len() as int);
        assert(sc * (20 * h + 5 * big_e + 5) <= k * (20 * h + 10 * w + 5)) by (nonlinear_arith)
            requires
                sc <= k,
                big_e <= 2 * w,
                big_e >= 0,
        ;
    }
    (!cyc && !crs, Ghost((c0 + c1 + 1) as nat))
}

} // verus!
