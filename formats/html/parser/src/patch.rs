//! Finding the markers of patching, and taking out what is between two of them: the functions of
//! `pruvo_html_spec::marker` and `pruvo_html_spec::patch` on the nodes of the tree.
//!
//! The names of the markers are read once, when their nodes are created ([`crate::marker::find_name`]), and
//! kept in a list: [`MarkerX`]. So a template that looks for its marker takes steps for the nodes and the
//! names, and not for reading every marker again.

use crate::chars::same;
#[cfg(verus_only)]
use crate::nodes::ids;
use crate::nodes::{NodesX, find};
use crate::tree_result::NodeDataX;
#[cfg(verus_only)]
use crate::tree_result::{data_view, id_view, node_view};
use crate::words::is;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::builder::Patch;
#[cfg(verus_only)]
use pruvo_html_spec::interp::sizes::*;
#[cfg(verus_only)]
use pruvo_html_spec::marker::*;
#[cfg(verus_only)]
use pruvo_html_spec::patch::{clear_range, marker_end};
use pruvo_html_spec::tree::Namespace;
#[cfg(verus_only)]
use pruvo_html_spec::tree::{Node, NodeData, Nodes, data_size, position};
use vstd::prelude::*;

verus! {

/// A marker that a template can look for, with its name.
pub struct MarkerX {
    pub id: usize,
    pub name: Vec<u32>,
}

/// What an open template adds to the spec's `Patch`.
#[derive(Clone, Copy)]
pub struct PatchX {
    pub template: usize,
    pub target: usize,
    pub start: usize,
    pub end: Option<usize>,
    pub namespace: Namespace,
}

pub open spec fn patch_view(p: PatchX) -> Patch {
    Patch {
        template: p.template as nat,
        target: p.target as nat,
        start: p.start as nat,
        end: id_view(p.end),
        namespace: p.namespace,
    }
}

pub open spec fn patches_view(s: Seq<PatchX>) -> Seq<Patch> {
    s.map_values(|p: PatchX| patch_view(p))
}

// The list of markers.

/// The name of a marker that a template can look for, by the data of its node.
pub open spec fn name_in(d: NodeData) -> Option<Seq<u32>> {
    match d {
        NodeData::ProcessingInstruction { target, data } => if target == str("marker") || target == str("start") {
            marker_name(data)
        } else {
            None
        },
        _ => None,
    }
}

pub open spec fn name_at(n: Nodes, id: nat) -> Option<Seq<u32>> {
    if id < n.at.len() {
        name_in(n.at[id as int].data)
    } else {
        None
    }
}

/// The size of the names, with one for each.
pub open spec fn names_size(m: Seq<MarkerX>) -> nat
    decreases m.len(),
{
    if m.len() == 0 {
        0
    } else {
        names_size(m.drop_last()) + m.last().name@.len() + 1
    }
}

pub open spec fn has_marker(m: Seq<MarkerX>, id: nat) -> bool {
    exists|k: int| 0 <= k < m.len() && (#[trigger] m[k]).id as nat == id
}

/// `m` has the markers of `n`, and no others.
#[verifier::opaque]
pub open spec fn marked(n: Nodes, m: Seq<MarkerX>) -> bool {
    &&& names_size(m) <= n.size
    &&& forall|k: int| 0 <= k < m.len() ==> name_at(n, (#[trigger] m[k]).id as nat) == Some(m[k].name@)
    &&& forall|i: nat| (#[trigger] name_at(n, i)) is Some ==> has_marker(m, i)
}

/// Nothing that matters for the markers changed.
pub proof fn lemma_marked_same(n: Nodes, r: Nodes, m: Seq<MarkerX>)
    requires
        marked(n, m),
        r.size >= n.size,
        forall|i: nat| #[trigger] name_at(r, i) == name_at(n, i),
    ensures
        marked(r, m),
{
    reveal(marked);
    assert forall|k: int| 0 <= k < m.len() implies name_at(r, (#[trigger] m[k]).id as nat) == Some(m[k].name@) by {
        assert(name_at(n, m[k].id as nat) == Some(m[k].name@));
    }
    assert forall|i: nat| (#[trigger] name_at(r, i)) is Some implies has_marker(m, i) by {
        assert(name_at(n, i) is Some);
    }
}

/// A tree without markers.
pub proof fn lemma_marked_none(n: Nodes, m: Seq<MarkerX>)
    requires
        m.len() == 0,
        forall|i: nat| (#[trigger] name_at(n, i)) is None,
    ensures
        marked(n, m),
{
    reveal(marked);
}

/// A new node, and its name if it has one.
pub proof fn lemma_marked_new(n: Nodes, d: NodeData, m: Seq<MarkerX>, k: Option<MarkerX>)
    requires
        marked(n, m),
        match k {
            Some(x) => name_in(d) == Some(x.name@) && x.id as nat == n.at.len() && x.name@.len() < data_size(d),
            None => name_in(d) is None,
        },
    ensures
        marked(
            n.create(d),
            match k {
                Some(x) => m.push(x),
                None => m,
            },
        ),
{
    let r = n.create(d);
    let w = match k {
        Some(x) => m.push(x),
        None => m,
    };
    assert(r.size == n.size + data_size(d));
    assert forall|i: nat| #[trigger] name_at(r, i) == if i == n.at.len() { name_in(d) } else { name_at(n, i) } by {}
    reveal(marked);
    if let Some(x) = k {
        assert(w.drop_last() =~= m);
        assert(w[m.len() as int] == x);
    }
    assert forall|j: int| 0 <= j < w.len() implies name_at(r, (#[trigger] w[j]).id as nat) == Some(w[j].name@) by {
        if j < m.len() {
            assert(w[j] == m[j]);
            assert(name_at(n, m[j].id as nat) == Some(m[j].name@));
        }
    }
    assert forall|i: nat| (#[trigger] name_at(r, i)) is Some implies has_marker(w, i) by {
        if i != n.at.len() {
            assert(name_at(n, i) is Some);
            let j = choose|j: int| 0 <= j < m.len() && (#[trigger] m[j]).id as nat == i;
            assert(w[j] == m[j]);
        }
    }
}

/// There are no more markers than the size of their names.
proof fn lemma_names_size(m: Seq<MarkerX>, k: int)
    requires
        0 <= k <= m.len(),
    ensures
        k <= names_size(m.take(k)),
        names_size(m.take(k)) <= names_size(m),
        k < m.len() ==> names_size(m.take(k + 1)) == names_size(m.take(k)) + m[k].name@.len() + 1,
    decreases m.len(), k,
{
    if k < m.len() {
        assert(m.take(k + 1).drop_last() =~= m.take(k));
        lemma_names_size(m.drop_last(), k);
        assert(m.drop_last().take(k) =~= m.take(k));
    } else {
        assert(m.take(k) =~= m);
        if k > 0 {
            lemma_names_size(m.drop_last(), k - 1);
            assert(m.drop_last().take(k - 1) =~= m.drop_last());
        }
    }
}

/// For each node, whether it is a marker with the name `name`; or `None` if there is none.
#[allow(clippy::ptr_arg)]
pub fn find_wanted(n: &NodesX, m: &Vec<MarkerX>, name: &[u32]) -> (r: (Option<Vec<bool>>, Ghost<nat>))
    requires
        marked(n.v(), m@),
    ensures
        match r.0 {
            Some(w) => w@.len() == n.at@.len() && forall|i: nat|
                i < w@.len() ==> #[trigger] w@[i as int] == n.v().is_marker(i, name@),
            None => forall|i: nat| !(#[trigger] n.v().is_marker(i, name@)),
        },
        r.1@ <= 4 * n.v().size + 2 * n.at@.len() + 3,
{
    let ghost v = n.v();
    let ghost mut cost: nat = 1;
    let mut k: usize = 0;
    let ghost s = names_size(m@) as int;
    proof {
        reveal(marked);
        lemma_names_size(m@, 0);
    }
    while k < m.len()
        invariant_except_break
            forall|j: int| 0 <= j < k ==> (#[trigger] m@[j]).name@ != name@,
            cost <= 2 * names_size(m@.take(k as int)) + 1,
            names_size(m@.take(k as int)) <= s,
        invariant
            k <= m@.len(),
            s == names_size(m@),
        ensures
            cost <= 2 * s + 1,
            k == m@.len() ==> forall|j: int| 0 <= j < k ==> (#[trigger] m@[j]).name@ != name@,
        decreases m@.len() - k,
    {
        proof {
            lemma_names_size(m@, k as int);
            lemma_names_size(m@, k + 1);
        }
        let (b, Ghost(c)) = same(&m[k].name, name);
        if b {
            proof {
                cost = cost + c + 1;
            }
            break;
        }
        proof {
            cost = cost + c + 1;
        }
        k += 1;
    }
    if k == m.len() {
        assert forall|i: nat| !(#[trigger] v.is_marker(i, name@)) by {
            if v.is_marker(i, name@) {
                assert(name_at(v, i) == Some(name@));
                let j = choose|j: int| 0 <= j < m@.len() && (#[trigger] m@[j]).id as nat == i;
                assert(name_at(v, m@[j].id as nat) == Some(m@[j].name@));
            }
        }
        return (None, Ghost(cost));
    }
    let mut w: Vec<bool> = Vec::new();
    let size = n.at.len();
    let mut i: usize = 0;
    while i < size
        invariant
            i <= size,
            w@.len() == i,
            forall|j: int| 0 <= j < i ==> !(#[trigger] w@[j]),
        decreases size - i,
    {
        w.push(false);
        i += 1;
    }
    let mut k: usize = 0;
    let ghost first: nat = cost + 2 * (size as nat);
    proof {
        cost = first;
        lemma_names_size(m@, 0);
    }
    while k < m.len()
        invariant
            k <= m@.len(),
            v == n.v(),
            s == names_size(m@),
            w@.len() == n.at@.len(),
            marked(v, m@),
            forall|i: nat|
                i < w@.len() ==> #[trigger] w@[i as int] == (v.is_marker(i, name@) && exists|j: int|
                    0 <= j < k && (#[trigger] m@[j]).id as nat == i),
            cost <= first + 2 * names_size(m@.take(k as int)),
            names_size(m@.take(k as int)) <= s,
        decreases m@.len() - k,
    {
        proof {
            reveal(marked);
            lemma_names_size(m@, k as int);
            lemma_names_size(m@, k + 1);
        }
        let (b, Ghost(c)) = same(&m[k].name, name);
        let id = m[k].id;
        let ghost old = w@;
        assert(name_at(v, m@[k as int].id as nat) == Some(m@[k as int].name@));
        assert(v.is_marker(id as nat, name@) == b);
        if b {
            w[id] = true;
        }
        proof {
            cost = cost + c + 1;
            assert forall|i: nat|
                i < w@.len() implies #[trigger] w@[i as int] == (v.is_marker(i, name@) && exists|j: int|
                    0 <= j < k + 1 && (#[trigger] m@[j]).id as nat == i) by {
                let h = exists|j: int| 0 <= j < k && (#[trigger] m@[j]).id as nat == i;
                if i == id as nat {
                    assert(m@[k as int].id as nat == i);
                } else {
                    assert(w@[i as int] == old[i as int]);
                    if exists|j: int| 0 <= j < k + 1 && (#[trigger] m@[j]).id as nat == i {
                        let j = choose|j: int| 0 <= j < k + 1 && (#[trigger] m@[j]).id as nat == i;
                        assert(j < k);
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        reveal(marked);
        assert forall|i: nat| i < w@.len() implies #[trigger] w@[i as int] == v.is_marker(i, name@) by {
            if v.is_marker(i, name@) {
                assert(name_at(v, i) == Some(name@));
                assert(has_marker(m@, i));
            }
        }
    }
    (Some(w), Ghost(cost))
}

/// Without markers of this name, none is found.
pub proof fn lemma_no_marker(v: Nodes, todo: Seq<nat>, n: nat, name: Seq<u32>)
    requires
        forall|i: nat| !(#[trigger] v.is_marker(i, name)),
    ensures
        v.first_marker(todo, n, name) is None,
    decreases n,
{
    if n > 0 && todo.len() > 0 {
        lemma_no_marker(v, v.children(todo[0]) + todo.subrange(1, todo.len() as int), (n - 1) as nat, name);
    }
}

// The walk through the tree.

/// The children of the node `of` from the place `next` on are still to be looked at.
#[derive(Clone, Copy)]
pub struct Frame {
    of: usize,
    next: usize,
}

/// All nodes that are to be looked at, and then their descendants: those of the last frame first.
closed spec fn todo(n: Nodes, f: Seq<Frame>) -> Seq<nat>
    decreases f.len(),
{
    if f.len() == 0 {
        Seq::empty()
    } else {
        n.children(f.last().of as nat).skip(f.last().next as int) + todo(n, f.drop_last())
    }
}

closed spec fn framed(n: Nodes, f: Seq<Frame>) -> bool {
    forall|k: int|
        0 <= k < f.len() ==> (#[trigger] f[k]).of < n.at.len() && f[k].next <= n.children(f[k].of as nat).len()
}

/// The last frame has nothing left.
proof fn lemma_done(n: Nodes, f: Seq<Frame>)
    requires
        framed(n, f),
        f.len() > 0,
        f.last().next == n.children(f.last().of as nat).len(),
    ensures
        todo(n, f.drop_last()) == todo(n, f),
        framed(n, f.drop_last()),
{
    let s = n.children(f.last().of as nat);
    assert(s.skip(s.len() as int) =~= Seq::empty());
    assert(todo(n, f) =~= todo(n, f.drop_last()));
    assert forall|k: int| 0 <= k < f.drop_last().len() implies (#[trigger] f.drop_last()[k]).of < n.at.len()
        && f.drop_last()[k].next <= n.children(f.drop_last()[k].of as nat).len() by {
        assert(f.drop_last()[k] == f[k]);
    }
}

/// The next node is taken, and its children are to come.
proof fn lemma_taken(n: Nodes, f: Seq<Frame>, g: Seq<Frame>, x: nat)
    requires
        framed(n, f),
        f.len() > 0,
        f.last().next < n.children(f.last().of as nat).len() <= usize::MAX,
        x == n.children(f.last().of as nat)[f.last().next as int],
        ({
            let h = f.update(f.len() - 1, Frame { next: (f.last().next + 1) as usize, ..f.last() });
            if x < n.at.len() {
                g == h.push(Frame { of: x as usize, next: 0 }) && x <= usize::MAX
            } else {
                g == h
            }
        }),
    ensures
        todo(n, f).len() > 0,
        todo(n, f)[0] == x,
        todo(n, g) == n.children(x) + todo(n, f).subrange(1, todo(n, f).len() as int),
        framed(n, g),
{
    let i = f.last().next as int;
    let s = n.children(f.last().of as nat);
    let last = Frame { next: (i + 1) as usize, ..f.last() };
    let h = f.update(f.len() - 1, last);
    let t = todo(n, f);
    assert(s.len() == s.skip(i).len() + i);
    assert(h.drop_last() =~= f.drop_last());
    assert(t =~= seq![x] + (s.skip(i + 1) + todo(n, f.drop_last())));
    assert(todo(n, h) =~= t.subrange(1, t.len() as int)) by {
        assert(h.last() == last);
    }
    assert(framed(n, h)) by {
        assert forall|k: int| 0 <= k < h.len() implies (#[trigger] h[k]).of < n.at.len() && h[k].next <= n.children(
            h[k].of as nat,
        ).len() by {
            assert(f[k].of < n.at.len());
        }
    }
    if x < n.at.len() {
        assert(g.drop_last() =~= h);
        assert(n.children(x).skip(0) =~= n.children(x));
        assert forall|k: int| 0 <= k < g.len() implies (#[trigger] g[k]).of < n.at.len() && g[k].next <= n.children(
            g[k].of as nat,
        ).len() by {
            if k < h.len() {
                assert(g[k] == h[k]);
            }
        }
    } else {
        assert(n.children(x) =~= Seq::empty());
        assert(todo(n, g) =~= n.children(x) + t.subrange(1, t.len() as int));
    }
}

/// Setting the parents of some nodes to null changes nothing else.
pub proof fn lemma_cleared(n: Nodes, s: Seq<nat>, k: nat)
    ensures
        n.clear_parents(s, k).at.len() == n.at.len(),
        n.clear_parents(s, k).size == n.size,
        forall|i: int|
            0 <= i < n.at.len() ==> {
                &&& (#[trigger] n.clear_parents(s, k).at[i]).children == n.at[i].children
                &&& n.clear_parents(s, k).at[i].data == n.at[i].data
            },
    decreases k,
{
    if k > 0 && k <= s.len() {
        let r = n.clear_parents(s, (k - 1) as nat);
        lemma_cleared(n, s, (k - 1) as nat);
        assert forall|i: int| 0 <= i < n.at.len() implies {
            &&& (#[trigger] n.clear_parents(s, k).at[i]).children == n.at[i].children
            &&& n.clear_parents(s, k).at[i].data == n.at[i].data
        } by {
            assert(r.at[i].children == n.at[i].children);
        }
    }
}

/// Taking nodes out gives no node more children, and changes no data.
pub proof fn lemma_cut(n: Nodes, p: nat, i: nat, j: nat)
    ensures
        n.remove_between(p, i, j).at.len() == n.at.len(),
        n.remove_between(p, i, j).size == n.size,
        forall|k: int|
            0 <= k < n.at.len() ==> {
                &&& (#[trigger] n.remove_between(p, i, j).at[k]).children.len() <= n.at[k].children.len()
                &&& n.remove_between(p, i, j).at[k].data == n.at[k].data
            },
{
    let s = n.children(p);
    if i <= j <= s.len() {
        let gone = s.subrange(i as int, j as int);
        lemma_cleared(n, gone, gone.len());
        let r = n.clear_parents(gone, gone.len());
        assert forall|k: int| 0 <= k < n.at.len() implies {
            &&& (#[trigger] n.remove_between(p, i, j).at[k]).children.len() <= n.at[k].children.len()
            &&& n.remove_between(p, i, j).at[k].data == n.at[k].data
        } by {
            assert(r.at[k].data == n.at[k].data);
        }
    }
}

impl NodesX {
    /// The spec's `first_marker` among the descendants of `scope`, where `wanted` says which nodes are such
    /// markers.
    #[allow(unused_variables, clippy::ptr_arg, clippy::len_zero)]
    pub fn first_marker(&self, scope: usize, wanted: &Vec<bool>, name: Ghost<Seq<u32>>) -> (r: (Option<usize>, Ghost<nat>))
        requires
            wanted@.len() == self.at@.len(),
            forall|i: nat| i < wanted@.len() ==> #[trigger] wanted@[i as int] == self.v().is_marker(i, name@),
        ensures
            id_view(r.0) == self.v().first_marker(self.v().children(scope as nat), self.v().at.len(), name@),
            r.0 matches Some(x) ==> x < self.at@.len(),
            r.1@ <= 4 * self.at@.len() + 4,
    {
        let ghost v = self.v();
        let ghost start = v.children(scope as nat);
        let ghost size = self.at@.len();
        if scope >= self.at.len() {
            assert(start =~= Seq::empty());
            return (None, Ghost(1));
        }
        let mut f: Vec<Frame> = Vec::new();
        f.push(Frame { of: scope, next: 0 });
        let mut n = self.at.len();
        let ghost mut cost: nat = 2;
        proof {
            assert(f@.drop_last() =~= Seq::empty());
            reveal_with_fuel(todo, 2);
            assert(start.skip(0) =~= start);
            assert(todo(v, f@) =~= start);
        }
        loop
            invariant
                v == self.v(),
                start == v.children(scope as nat),
                size == self.at@.len(),
                size == v.at.len(),
                wanted@.len() == size,
                forall|i: nat| i < wanted@.len() ==> #[trigger] wanted@[i as int] == v.is_marker(i, name@),
                n <= size,
                framed(v, f@),
                v.first_marker(start, size, name@) == v.first_marker(todo(v, f@), n as nat, name@),
                cost + f@.len() <= 3 * (size - n) + 3,
            decreases n, f@.len(),
        {
            if n == 0 || f.len() == 0 {
                return (None, Ghost(cost));
            }
            let k = f.len() - 1;
            let p = f[k].of;
            let i = f[k].next;
            let ghost g = f@;
            let _ = self.at[p].children.len();
            assert(g.last() == g[k as int]);
            assert(v.at[p as int] == node_view(self.at@[p as int]));
            assert(v.children(p as nat) =~= ids(self.at@[p as int].children@));
            if i >= self.at[p].children.len() {
                proof {
                    lemma_done(v, g);
                }
                let _ = f.pop();
                assert(f@ =~= g.drop_last());
                proof {
                    cost = cost + 1;
                }
                continue;
            }
            let x = self.at[p].children[i];
            assert(v.children(p as nat)[i as int] == x as nat);
            f.set(k, Frame { of: p, next: i + 1 });
            if x < self.at.len() {
                f.push(Frame { of: x, next: 0 });
            }
            proof {
                let h = g.update(g.len() - 1, Frame { next: (i + 1) as usize, ..g.last() });
                if x < size {
                    assert(f@ =~= h.push(Frame { of: x, next: 0 }));
                } else {
                    assert(f@ =~= h);
                }
                lemma_taken(v, g, f@, x as nat);
                cost = cost + 2;
            }
            if x < self.at.len() && wanted[x] {
                assert(wanted@[(x as nat) as int]);
                return (Some(x), Ghost(cost));
            }
            proof {
                if x < size {
                    assert(!wanted@[(x as nat) as int]);
                }
                assert(!v.is_marker(x as nat, name@));
            }
            n -= 1;
        }
    }

    /// The node `id` is a processing instruction with this target.
    fn is_instruction(&self, id: usize, target: &'static str) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == (self.v().instruction(id as nat) == Some(str(target))),
            r.1@ <= target@.len() + 1,
    {
        if id < self.at.len() {
            assert(self.v().at[id as int] == node_view(self.at@[id as int]));
            if let NodeDataX::ProcessingInstruction { target: t, .. } = &self.at[id].data {
                return is(t, target);
            }
        }
        (false, Ghost(1))
    }

    /// The spec's `marker_end`.
    #[allow(clippy::len_zero)]
    pub fn marker_end(&self, start: usize) -> (r: (Option<usize>, Ghost<nat>))
        ensures
            id_view(r.0) == marker_end(self.v(), start as nat),
            self.v().parent(start as nat) is None ==> r.1@ <= 20,
            self.v().parent(start as nat) matches Some(p) ==> r.1@ <= 20 * self.v().children(p).len() + 20,
    {
        proof {
            reveal_strlit("marker");
            reveal_strlit("start");
            reveal_strlit("end");
        }
        let (b, Ghost(c0)) = self.is_instruction(start, "marker");
        if b {
            return (Some(start), Ghost(c0));
        }
        let p = match self.parent(start) {
            None => {
                return (None, Ghost(c0));
            },
            Some(p) => p,
        };
        if p >= self.at.len() {
            assert(self.v().children(p as nat) =~= Seq::empty());
            return (None, Ghost(c0));
        }
        let ghost v = self.v();
        let ghost s = v.children(p as nat);
        assert(v.at[p as int] == node_view(self.at@[p as int]));
        assert(s =~= ids(self.at@[p as int].children@));
        let c = &self.at[p].children;
        if c.len() == 0 {
            return (None, Ghost(c0));
        }
        let (at, Ghost(c1)) = find(c, start);
        let ghost first = position(s, s.len(), start as nat) + 1;
        let mut i = at + 1;
        let mut level: usize = 0;
        let ghost mut cost: nat = c0 + c1;
        while i < c.len()
            invariant
                v == self.v(),
                s == ids(c@),
                s == v.children(p as nat),
                v.parent(start as nat) == Some(p as nat),
                v.instruction(start as nat) != Some(str("marker")),
                first == position(s, s.len(), start as nat) + 1,
                0 < i <= c@.len(),
                level < i,
                v.matching_end(s, first as nat, 0) == v.matching_end(s, i as nat, level as nat),
                cost <= 8 + c@.len() + 1 + 15 * i,
            decreases c@.len() - i,
        {
            let x = c[i];
            assert(s[i as int] == x as nat);
            let (a, Ghost(d)) = self.is_instruction(x, "start");
            let (b, Ghost(e)) = self.is_instruction(x, "end");
            proof {
                reveal_strlit("start");
                reveal_strlit("end");
                cost = cost + d + e + 1;
                assert(str("start").len() == 5 && str("end").len() == 3);
            }
            if a {
                level += 1;
            } else if b {
                if level == 0 {
                    return (Some(x), Ghost(cost));
                }
                level -= 1;
            }
            i += 1;
        }
        (None, Ghost(cost))
    }

    /// The spec's `remove_between`.
    pub fn remove_between(&mut self, p: usize, i: usize, j: usize) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
            i >= 1,
        ensures
            final(self).inv(),
            final(self).v() == old(self).v().remove_between(p as nat, i as nat, j as nat),
            c@ <= 3 * old(self).v().children(p as nat).len() + 2,
    {
        let ghost v = self.v();
        let ghost s = v.children(p as nat);
        if p >= self.at.len() {
            assert(s =~= Seq::empty());
            return Ghost(1);
        }
        assert(v.at[p as int] == node_view(self.at@[p as int]));
        assert(s =~= ids(self.at@[p as int].children@));
        if i > j || j > self.at[p].children.len() {
            return Ghost(1);
        }
        let ghost gone = s.subrange(i as int, j as int);
        let mut k = i;
        while k < j
            invariant
                self.inv(),
                i <= k <= j <= s.len(),
                p < self.at@.len(),
                s == ids(self.at@[p as int].children@),
                gone == s.subrange(i as int, j as int),
                self.v() == v.clear_parents(gone, (k - i) as nat),
            decreases j - k,
        {
            let c = self.at[p].children[k];
            assert(gone[k - i] == c as nat);
            self.set_parent(c, None);
            k += 1;
        }
        let ghost w = *self;
        assert(w.v().at[p as int] == node_view(w.at@[p as int]));
        let mut list: Vec<usize> = Vec::new();
        core::mem::swap(&mut self.at[p].children, &mut list);
        let mut tail = list.split_off(j);
        list.truncate(i);
        list.append(&mut tail);
        let ghost t = s.subrange(0, i as int) + s.subrange(j as int, s.len() as int);
        assert(ids(list@) =~= t);
        self.at[p].children = list;
        proof {
            assert(node_view(self.at@[p as int]).children =~= t);
            NodesX::lemma_changed(w, *self, p as int, Node { children: t, ..node_view(w.at@[p as int]) });
            lemma_set_children_sized(w.v(), p as nat, t);
        }
        Ghost(3 * s.len() + 2)
    }

    /// The spec's `clear_range`.
    #[allow(clippy::len_zero)]
    pub fn clear_range(&mut self, p: usize, start: usize, end: Option<usize>) -> (c: Ghost<nat>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == clear_range(old(self).v(), p as nat, start as nat, id_view(end)),
            c@ <= 5 * old(self).v().children(p as nat).len() + 6,
    {
        let ghost v = self.v();
        let ghost s = v.children(p as nat);
        if p >= self.at.len() {
            assert(s =~= Seq::empty());
            return Ghost(1);
        }
        assert(v.at[p as int] == node_view(self.at@[p as int]));
        assert(s =~= ids(self.at@[p as int].children@));
        if self.at[p].children.len() == 0 {
            return Ghost(1);
        }
        let (i, Ghost(c1)) = find(&self.at[p].children, start);
        let (j, Ghost(c2)) = match end {
            Some(end) => find(&self.at[p].children, end),
            None => (self.at[p].children.len(), Ghost(0)),
        };
        let Ghost(c3) = self.remove_between(p, i + 1, j);
        Ghost(c1 + c2 + c3)
    }
}

} // verus!
