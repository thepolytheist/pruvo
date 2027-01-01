//! What a tree is after some children of a node were taken out of it: lemmas for `build/select.rs`, which takes
//! them out in a few cuts where the spec takes out one after the other. There is no code here.

#[cfg(verus_only)]
use crate::kin::rehung;
#[cfg(verus_only)]
use pruvo_html_spec::interp::kin::*;
#[cfg(verus_only)]
use pruvo_html_spec::interp::shape::{lemma_clear_parents, lemma_set_parents};
#[cfg(verus_only)]
use pruvo_html_spec::tree::Nodes;
use vstd::prelude::*;

verus! {

/// The children `s` of a node without those from `i` on, before `j`.
pub open spec fn without(s: Seq<nat>, i: nat, j: nat) -> Seq<nat> {
    s.subrange(0, i as int) + s.subrange(j as int, s.len() as int)
}

/// Node by node, what `remove_between` gives.
pub open spec fn is_cut(n: Nodes, r: Nodes, p: nat, i: nat, j: nat) -> bool {
    &&& r.at.len() == n.at.len()
    &&& r.size == n.size
    &&& forall|k: int|
        0 <= k < n.at.len() ==> {
            &&& (#[trigger] r.at[k]).data == n.at[k].data
            &&& r.at[k].children == if k == p {
                without(n.children(p), i, j)
            } else {
                n.at[k].children
            }
            &&& r.at[k].parent == if n.children(p).subrange(i as int, j as int).contains(k as nat) {
                None
            } else {
                n.at[k].parent
            }
        }
}

proof fn lemma_cleared_size(n: Nodes, s: Seq<nat>, k: nat)
    ensures
        n.clear_parents(s, k).size == n.size,
    decreases k,
{
    if k > 0 && k <= s.len() {
        lemma_cleared_size(n, s, (k - 1) as nat);
    }
}

pub proof fn lemma_is_cut(n: Nodes, p: nat, i: nat, j: nat)
    requires
        forest(n),
        p < n.at.len(),
        i <= j <= n.children(p).len(),
    ensures
        is_cut(n, n.remove_between(p, i, j), p, i, j),
{
    let s = n.children(p);
    let gone = s.subrange(i as int, j as int);
    lemma_family(n, p);
    assert forall|x: int| 0 <= x < gone.len() implies #[trigger] gone[x] < n.at.len() by {
        assert(gone[x] == s[x + i]);
    }
    lemma_clear_parents(n, gone, gone.len());
    lemma_cleared_size(n, gone, gone.len());
    let a = n.clear_parents(gone, gone.len());
    let r = n.remove_between(p, i, j);
    assert(a.at[p as int].children == s);
    assert forall|k: int| 0 <= k < n.at.len() implies {
        &&& (#[trigger] r.at[k]).data == n.at[k].data
        &&& r.at[k].children == if k == p {
            without(s, i, j)
        } else {
            n.at[k].children
        }
        &&& r.at[k].parent == if gone.contains(k as nat) {
            None
        } else {
            n.at[k].parent
        }
    } by {
        assert(a.at[k].data == n.at[k].data);
        if gone.contains(k as nat) {
            let x = gone.index_of(k as nat);
            assert(a.at[gone[x] as int].parent is None);
        }
    }
}

/// Two trees that are the same cut are the same.
proof fn lemma_same_cut(n: Nodes, a: Nodes, b: Nodes, p: nat, i: nat, j: nat)
    requires
        is_cut(n, a, p, i, j),
        is_cut(n, b, p, i, j),
    ensures
        a == b,
{
    assert forall|k: int| 0 <= k < n.at.len() implies a.at[k] == b.at[k] by {
        assert(a.at[k].data == n.at[k].data);
        assert(b.at[k].data == n.at[k].data);
    }
    assert(a.at =~= b.at);
}

pub proof fn lemma_cut_none(n: Nodes, p: nat, i: nat)
    requires
        forest(n),
        p < n.at.len(),
        i <= n.children(p).len(),
    ensures
        n.remove_between(p, i, i) == n,
{
    lemma_is_cut(n, p, i, i);
    let s = n.children(p);
    assert(without(s, i, i) =~= s);
    assert(s.subrange(i as int, i as int) =~= Seq::empty());
    lemma_same_cut(n, n.remove_between(p, i, i), n, p, i, i);
}

/// The first child that is still there.
pub proof fn lemma_child_after(n: Nodes, p: nat, i: nat, k: nat, m: nat)
    requires
        forest(n),
        p < n.at.len(),
        k <= m,
        i + m < n.children(p).len(),
    ensures
        ({
            let t = n.remove_between(p, i, i + k).children(p);
            &&& t.len() == n.children(p).len() - k
            &&& t[i + (m - k)] == n.children(p)[(i + m) as int]
        }),
{
    lemma_is_cut(n, p, i, i + k);
}

/// A cut after the first one.
pub proof fn lemma_cut_twice(n: Nodes, p: nat, i: nat, k: nat, m: nat)
    requires
        forest(n),
        p < n.at.len(),
        k <= m,
        i + m + 1 <= n.children(p).len(),
    ensures
        n.remove_between(p, i, i + k).remove_between(p, i, (i + (m + 1 - k)) as nat) == n.remove_between(p, i, i + m + 1),
{
    let s = n.children(p);
    let j = (i + (m + 1 - k)) as nat;
    let a = n.remove_between(p, i, i + k);
    lemma_is_cut(n, p, i, i + k);
    lemma_forest_remove_between(n, p, i, i + k);
    lemma_is_cut(a, p, i, j);
    lemma_is_cut(n, p, i, i + m + 1);
    let b = a.remove_between(p, i, j);
    let t = a.children(p);
    assert(t == without(s, i, i + k));
    assert(without(t, i, j) =~= without(s, i, i + m + 1));
    let (g, h, all) = (s.subrange(i as int, (i + k) as int), t.subrange(i as int, j as int), s.subrange(i as int, (i + m + 1) as int));
    assert(all =~= g + h);
    assert forall|x: nat| #[trigger] all.contains(x) == (g.contains(x) || h.contains(x)) by {
        if g.contains(x) {
            assert(all[g.index_of(x)] == x);
        }
        if h.contains(x) {
            assert(all[g.len() + h.index_of(x)] == x);
        }
        if all.contains(x) {
            let y = all.index_of(x);
            if y < g.len() {
                assert(g[y] == x);
            } else {
                assert(h[y - g.len()] == x);
            }
        }
    }
    assert forall|x: int| 0 <= x < n.at.len() implies b.at[x] == n.remove_between(p, i, i + m + 1).at[x] by {
        assert(a.at[x].data == n.at[x].data);
        assert(b.at[x].data == a.at[x].data);
        assert(all.contains(x as nat) == (g.contains(x as nat) || h.contains(x as nat)));
    }
    assert(b.at =~= n.remove_between(p, i, i + m + 1).at);
}

pub proof fn lemma_cut_elements(n: Nodes, p: nat, i: nat, j: nat)
    requires
        forest(n),
        p < n.at.len(),
        i <= j <= n.children(p).len(),
    ensures
        forall|x: nat| #[trigger] n.remove_between(p, i, j).element(x) == n.element(x),
{
    lemma_is_cut(n, p, i, j);
    let r = n.remove_between(p, i, j);
    assert forall|x: nat| #[trigger] r.element(x) == n.element(x) by {
        if x < n.at.len() {
            assert(r.at[x as int].data == n.at[x as int].data);
        }
    }
}

/// What the cut of one child more changes.
pub proof fn lemma_cut_parents(n: Nodes, p: nat, i: nat, m: nat)
    requires
        forest(n),
        p < n.at.len(),
        i + m < n.children(p).len(),
    ensures
        rehung(n.remove_between(p, i, i + m + 1), n.remove_between(p, i, i + m), n.children(p)[(i + m) as int], Some(p)),
{
    let s = n.children(p);
    let x = s[(i + m) as int];
    let (a, b) = (n.remove_between(p, i, i + m), n.remove_between(p, i, i + m + 1));
    lemma_family(n, p);
    lemma_is_cut(n, p, i, i + m);
    lemma_is_cut(n, p, i, i + m + 1);
    lemma_cut_elements(n, p, i, i + m);
    lemma_cut_elements(n, p, i, i + m + 1);
    let (g, h) = (s.subrange(i as int, (i + m) as int), s.subrange(i as int, (i + m + 1) as int));
    assert(h =~= g.push(x));
    assert forall|y: nat| #[trigger] a.element(y) == b.element(y) by {
        assert(a.element(y) == n.element(y));
        assert(b.element(y) == n.element(y));
    }
    assert forall|y: nat| #[trigger] a.parent(y) == if y == x {
        Some(p)
    } else {
        b.parent(y)
    } by {
        if y < n.at.len() {
            assert(a.at[y as int].data == n.at[y as int].data);
            assert(b.at[y as int].data == n.at[y as int].data);
            if g.contains(y) {
                let k = g.index_of(y);
                assert(h[k] == y);
                assert(s[i + k] == y);
            } else if h.contains(y) {
                let k = h.index_of(y);
                if k < m {
                    assert(g[k] == y);
                }
            }
            if y == x {
                assert(n.parent(s[(i + m) as int]) == Some(p));
            }
        } else {
            assert(x < n.at.len());
        }
    }
}

/// The nodes in a child are the same while others are cut, and what there is in the children after it is less.
pub proof fn lemma_child_walk(n: Nodes, p: nat, i: nat, k: nat, m: nat)
    requires
        forest(n),
        p < n.at.len(),
        i + m < n.children(p).len(),
    ensures
        ({
            let s = n.children(p);
            let x = s[(i + m) as int];
            let d = n.descendants(seq![x], n.at.len());
            &&& x < n.at.len()
            &&& n.remove_between(p, i, i + k).descendants(seq![x], n.at.len()) == d
            &&& n.remove_between(p, i, i + m + 1).descendants(seq![x], n.at.len()) == d
            &&& d.len() + all_in(n, s.subrange((i + m + 1) as int, s.len() as int)).len() <= all_in(
                n,
                s.subrange((i + m) as int, s.len() as int),
            ).len()
        }),
{
    let s = n.children(p);
    let x = s[(i + m) as int];
    let one = seq![x];
    let t = s.subrange((i + m) as int, s.len() as int);
    lemma_family(n, p);
    lemma_apart_children(n, p);
    assert(apart(n, t)) by {
        assert forall|a: int, b: int| 0 <= a < t.len() && 0 <= b < t.len() && a != b implies !inside(
            n,
            #[trigger] t[a],
            #[trigger] t[b],
        ) by {
            assert(t[a] == s[a + i + m] && t[b] == s[b + i + m]);
        }
        assert forall|a: int| 0 <= a < t.len() implies #[trigger] t[a] < n.at.len() by {
            assert(t[a] == s[a + i + m]);
        }
    }
    lemma_split(n, t);
    assert(seq![t[0]] =~= one);
    assert(t.subrange(1, t.len() as int) =~= s.subrange((i + m + 1) as int, s.len() as int));
    lemma_apart_one(n, x);
    lemma_walk_len(n, one, n.at.len());
    // `p` is not in its child
    lemma_apart_one(n, p);
    lemma_next_todo(n, seq![p]);
    assert(next_todo(n, seq![p]) =~= s);
    assert(!all_in(n, one).contains(p)) by {
        if all_in(n, one).contains(p) {
            assert(inside(n, p, one[0]));
            assert(inside(n, p, s[(i + m) as int]));
            lemma_numbers(n.at.len());
            assert(all_in(n, s).contains(p));
        }
    }
    lemma_forest_remove_between(n, p, i, i + k);
    lemma_forest_remove_between(n, p, i, i + m + 1);
    lemma_same_walk(n, n.remove_between(p, i, i + k), one, n.at.len(), p);
    lemma_same_walk(n, n.remove_between(p, i, i + m + 1), one, n.at.len(), p);
}

pub proof fn lemma_room(n: Nodes, s: Seq<nat>)
    ensures
        all_in(n, s).len() <= n.at.len(),
{
    lemma_all_in(n, s);
}

/// "Is one of" goes by what the nodes are.
pub proof fn lemma_one_is_same(n: Nodes, m: Nodes, s: Seq<nat>, k: nat, set: Seq<Seq<u32>>)
    requires
        forall|x: nat| #[trigger] m.element(x) == n.element(x),
    ensures
        m.one_is(s, k, set) == n.one_is(s, k, set),
    decreases k,
{
    if k > 0 && k <= s.len() {
        lemma_one_is_same(n, m, s, (k - 1) as nat, set);
        assert(m.element(s[k - 1]) == n.element(s[k - 1]));
    }
}

/// The list of the children of `from`, taken out and put into `to`, is what `take_children` does.
pub proof fn lemma_adopted(n: Nodes, from: nat, to: nat)
    requires
        forest(n),
        from < n.at.len(),
        to < n.at.len(),
        from != to,
    ensures
        ({
            let s = n.children(from);
            let r = n.take_children(from, to);
            &&& n.remove_between(from, 0, s.len()).set_parents(s, s.len(), to).set_children(to, s) == r
            &&& r.at.len() == n.at.len()
            &&& r.size == n.size
            &&& forall|i: int|
                0 <= i < n.at.len() ==> (#[trigger] r.at[i]).data == n.at[i].data && (r.at[i].children == n.at[i].children
                    || r.at[i].children == s || r.at[i].children.len() == 0)
        }),
{
    let s = n.children(from);
    let a = n.remove_between(from, 0, s.len());
    lemma_family(n, from);
    lemma_is_cut(n, from, 0, s.len());
    assert(s.subrange(0, s.len() as int) =~= s);
    assert(without(s, 0, s.len()) =~= Seq::empty());
    lemma_set_parents(n, s, s.len(), to);
    lemma_set_parents(a, s, s.len(), to);
    lemma_set_size(n, s, s.len(), to);
    lemma_set_size(a, s, s.len(), to);
    let (b, c) = (n.set_parents(s, s.len(), to), a.set_parents(s, s.len(), to));
    let (r, q) = (n.take_children(from, to), c.set_children(to, s));
    assert forall|i: int| 0 <= i < n.at.len() implies q.at[i] == r.at[i] && (#[trigger] r.at[i]).data == n.at[i].data && (
    r.at[i].children == n.at[i].children || r.at[i].children == s || r.at[i].children.len() == 0) by {
        assert(a.at[i].data == n.at[i].data);
        assert(b.at[i].data == n.at[i].data);
        assert(c.at[i].data == a.at[i].data);
        if s.contains(i as nat) {
            let k = s.index_of(i as nat);
            assert(b.at[s[k] as int].parent == Some(to));
            assert(c.at[s[k] as int].parent == Some(to));
        } else {
            assert(b.at[i].parent == n.at[i].parent);
            assert(c.at[i].parent == a.at[i].parent);
        }
    }
    assert(q.at =~= r.at);
}

proof fn lemma_set_size(n: Nodes, s: Seq<nat>, k: nat, p: nat)
    ensures
        n.set_parents(s, k, p).size == n.size,
    decreases k,
{
    if k > 0 && k <= s.len() {
        lemma_set_size(n, s, (k - 1) as nat, p);
    }
}

/// What took the children of `from` has `from` not inside it.
pub proof fn lemma_taken_outside(n: Nodes, from: nat, to: nat)
    requires
        forest(n),
        from < n.at.len(),
        to < n.at.len(),
        from != to,
        n.children(to).len() == 0,
        n.parent(to) is None,
    ensures
        !inside(n.take_children(from, to), from, to),
{
    reveal(forest);
    let d = choose|d: Seq<nat>| #[trigger] ranks(n, d);
    let t = n.take_children(from, to);
    lemma_adopted(n, from, to);
    lemma_outside_from(n, d, from, to, from, n.at.len());
}

proof fn lemma_outside_from(n: Nodes, d: Seq<nat>, from: nat, to: nat, y: nat, f: nat)
    requires
        forest(n),
        ranks(n, d),
        from < n.at.len(),
        to < n.at.len(),
        from != to,
        n.children(to).len() == 0,
        y < n.at.len(),
        y != to,
        d[y as int] <= d[from as int],
    ensures
        !inside_from(n.take_children(from, to), y, to, f),
    decreases f,
{
    let t = n.take_children(from, to);
    let s = n.children(from);
    lemma_family(n, from);
    lemma_family(n, y);
    lemma_set_parents(n, s, s.len(), to);
    lemma_adopted(n, from, to);
    if s.contains(y) {
        assert(n.parent(s[s.index_of(y)]) == Some(from));
        assert(false);
    }
    assert(n.set_parents(s, s.len(), to).at[y as int].parent == n.at[y as int].parent);
    assert(t.parent(y) == n.parent(y));
    if f > 0 {
        if let Some(p) = n.parent(y) {
            assert(d[p as int] < d[y as int]);
            assert(n.children(p).contains(y));
            lemma_outside_from(n, d, from, to, p, (f - 1) as nat);
        }
    }
}

} // verus!
