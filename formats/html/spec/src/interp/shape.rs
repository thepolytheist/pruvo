//! That the nodes are a tree whatever is done to them: a node and its parent name each other, and each node
//! has a depth that is larger than that of the node above it.

#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// A node with this data can have children. What is in a `template` element is in its contents.
pub open spec fn holds(d: NodeData) -> bool {
    match d {
        NodeData::Document => true,
        NodeData::Fragment { .. } => true,
        NodeData::Element(e) => e.content is None,
        _ => false,
    }
}

/// The node `id` can have children.
pub open spec fn holder(n: Nodes, id: nat) -> bool {
    id < n.at.len() && holds(n.at[id as int].data)
}

/// The children of the node `i` name nodes, each of them once, and each of them names `i` as its parent.
pub open spec fn children_ok(n: Nodes, i: int) -> bool {
    let s = n.at[i].children;
    &&& s.no_duplicates()
    &&& forall|k: int|
        0 <= k < s.len() ==> #[trigger] s[k] < n.at.len() && n.at[s[k] as int].parent == Some(i as nat)
    &&& s.len() > 0 ==> holds(n.at[i].data)
}

/// The parent of the node `i` names a node that has `i` among its children.
pub open spec fn parent_ok(n: Nodes, i: int) -> bool {
    n.at[i].parent matches Some(p) ==> p < n.at.len() && n.at[p as int].children.contains(i as nat)
}

/// The first node, and no other, is the document. A `template` element and its contents name each other.
pub open spec fn data_ok(n: Nodes, i: int) -> bool {
    match n.at[i].data {
        NodeData::Document => i == 0 && n.at[i].parent is None,
        NodeData::Fragment { host } => n.at[i].parent is None && host < n.at.len() && (
        n.at[host as int].data matches NodeData::Element(e) && e.content == Some(i as nat)),
        NodeData::Element(e) => i != 0 && (e.content matches Some(c) ==> c < n.at.len()
            && n.at[c as int].data == NodeData::Fragment { host: i as nat } && e.namespace
            == Namespace::Html && e.name == str("template")),
        _ => i != 0,
    }
}

pub open spec fn node_ok(n: Nodes, i: int) -> bool {
    children_ok(n, i) && parent_ok(n, i) && data_ok(n, i)
}

/// The nodes name each other as they should.
pub open spec fn linked(n: Nodes) -> bool {
    &&& n.at.len() > 0
    &&& n.at[0].data is Document
    &&& forall|i: int| 0 <= i < n.at.len() ==> #[trigger] node_ok(n, i)
}

/// The node above `i`, if there is one, has a smaller depth.
pub open spec fn under(n: Nodes, d: Seq<nat>, i: int) -> bool {
    n.up(i as nat) matches Some(p) ==> p < d.len() && d[p as int] < d[i]
}

/// `d` gives each node a depth.
pub open spec fn depths(n: Nodes, d: Seq<nat>) -> bool {
    &&& d.len() == n.at.len()
    &&& forall|i: int| 0 <= i < n.at.len() ==> #[trigger] under(n, d, i)
}

/// The nodes of `m` are those of `n`, with the same data.
pub open spec fn same_data(n: Nodes, m: Nodes) -> bool {
    &&& m.at.len() == n.at.len()
    &&& forall|i: int| 0 <= i < n.at.len() ==> (#[trigger] m.at[i]).data == n.at[i].data
}

pub proof fn lemma_position(s: Seq<nat>, n: nat, id: nat)
    requires
        n <= s.len(),
    ensures
        position(s, n, id) <= s.len(),
        (exists|k: int| 0 <= k < n && s[k] == id) ==> position(s, n, id) < n && s[position(s, n, id) as int] == id,
    decreases n,
{
    if n > 0 {
        lemma_position(s, (n - 1) as nat, id);
    }
}

/// A new node, without a parent.
pub proof fn lemma_create(n: Nodes, data: NodeData)
    requires
        linked(n),
        !(data is Document),
        !(data is Fragment),
        data matches NodeData::Element(e) ==> e.content is None,
    ensures
        linked(n.create(data)),
{
    let m = n.create(data);
    assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] node_ok(m, i) by {
        if i < n.at.len() {
            assert(node_ok(n, i));
        }
    }
}

/// A new template, with its contents.
pub proof fn lemma_create_template(n: Nodes, e: Element)
    requires
        linked(n),
        e.content == Some(n.at.len() + 1),
        e.namespace == Namespace::Html,
        e.name == str("template"),
    ensures
        linked(n.create(NodeData::Element(e)).create(NodeData::Fragment { host: n.at.len() })),
{
    let m = n.create(NodeData::Element(e)).create(NodeData::Fragment { host: n.at.len() });
    assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] node_ok(m, i) by {
        if i < n.at.len() {
            assert(node_ok(n, i));
        }
    }
}

/// A node without a parent goes into another.
pub proof fn lemma_insert(n: Nodes, id: nat, l: Location)
    requires
        linked(n),
        id < n.at.len(),
        n.at[id as int].parent is None,
        !(n.at[id as int].data is Document),
        !(n.at[id as int].data is Fragment),
        holder(n, l.parent),
    ensures
        linked(n.insert(id, l)),
        same_data(n, n.insert(id, l)),
        n.insert(id, l).at[id as int].parent == Some(l.parent),
        forall|i: int| 0 <= i < n.at.len() && i != id ==> (#[trigger] n.insert(id, l).at[i]).parent == n.at[i].parent,
{
    let m = n.insert(id, l);
    let s = n.children(l.parent);
    let k = place_in(s, l.before) as int;
    lemma_position(s, s.len(), l.before->Some_0);
    let t = s.insert(k, id);
    let p = l.parent as int;
    assert(node_ok(n, p));
    assert(!s.contains(id));
    assert(m.at[p].children == t);
    assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] node_ok(m, i) by {
        assert(node_ok(n, i));
        if i == p {
            assert forall|x: int, y: int| 0 <= x < t.len() && 0 <= y < t.len() && x != y implies t[x] != t[y] by {
                let x2 = if x < k { x } else { x - 1 };
                let y2 = if y < k { y } else { y - 1 };
                assert(x != k ==> t[x] == s[x2]);
                assert(y != k ==> t[y] == s[y2]);
            }
            assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x] < m.at.len() && m.at[t[x] as int].parent == Some(i as nat) by {
                if x != k {
                    assert(t[x] == s[if x < k { x } else { x - 1 }]);
                }
            }
        } else {
            let c = n.at[i].children;
            assert(m.at[i].children == c);
            assert forall|x: int| 0 <= x < c.len() implies #[trigger] c[x] < m.at.len() && m.at[c[x] as int].parent == Some(i as nat) by {
                assert(n.at[c[x] as int].parent == Some(i as nat));
            }
        }
        if let Some(q) = m.at[i].parent {
            if i == id {
                assert(t[k] == id);
            } else {
                let c = n.at[q as int].children;
                let x = c.index_of(i as nat);
                assert(c[x] == i as nat);
                if q == p {
                    assert(t[if x < k { x } else { x + 1 }] == i as nat);
                }
            }
        }
    }
}

/// A node is taken out of its parent.
pub proof fn lemma_remove(n: Nodes, id: nat)
    requires
        linked(n),
        id < n.at.len(),
    ensures
        linked(n.remove(id)),
        same_data(n, n.remove(id)),
        n.remove(id).at[id as int].parent is None,
        forall|i: int| 0 <= i < n.at.len() && i != id ==> (#[trigger] n.remove(id).at[i]).parent == n.at[i].parent,
{
    assert(node_ok(n, id as int));
    if let Some(q) = n.parent(id) {
        let m = n.remove(id);
        let p = q as int;
        let s = n.children(q);
        let k = position(s, s.len(), id) as int;
        assert(node_ok(n, p));
        assert(s[s.index_of(id)] == id);
        lemma_position(s, s.len(), id);
        let t = s.remove(k);
        assert(m.at[p].children == t);
        assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] node_ok(m, i) by {
            assert(node_ok(n, i));
            if i == p {
                assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x] < m.at.len() && m.at[t[x] as int].parent == Some(i as nat) by {
                    assert(t[x] == s[if x < k { x } else { x + 1 }]);
                }
            } else {
                let c = n.at[i].children;
                assert(m.at[i].children == c);
                assert forall|x: int| 0 <= x < c.len() implies #[trigger] c[x] < m.at.len() && m.at[c[x] as int].parent == Some(i as nat) by {
                    assert(n.at[c[x] as int].parent == Some(i as nat));
                }
            }
            if let Some(q2) = m.at[i].parent {
                let c = n.at[q2 as int].children;
                let x = c.index_of(i as nat);
                assert(c[x] == i as nat);
                if q2 == p {
                    assert(t[if x < k { x } else { x - 1 }] == i as nat);
                }
            }
        }
    }
}

pub proof fn lemma_set_parents(n: Nodes, s: Seq<nat>, k: nat, p: nat)
    requires
        k <= s.len(),
        forall|x: int| 0 <= x < s.len() ==> #[trigger] s[x] < n.at.len(),
    ensures
        ({
            let m = n.set_parents(s, k, p);
            &&& m.at.len() == n.at.len()
            &&& forall|i: int|
                0 <= i < n.at.len() ==> (#[trigger] m.at[i]).data == n.at[i].data && m.at[i].children
                    == n.at[i].children && (m.at[i].parent == Some(p) || m.at[i].parent == n.at[i].parent)
            &&& forall|x: int| 0 <= x < k ==> m.at[#[trigger] s[x] as int].parent == Some(p)
            &&& forall|i: int|
                0 <= i < n.at.len() && !s.contains(i as nat) ==> (#[trigger] m.at[i]).parent == n.at[i].parent
        }),
    decreases k,
{
    if k > 0 {
        lemma_set_parents(n, s, (k - 1) as nat, p);
        let m = n.set_parents(s, (k - 1) as nat, p);
        let r = n.set_parents(s, k, p);
        assert(s[k - 1] < m.at.len());
        assert(r == m.set_parent(s[k - 1], Some(p)));
        assert(s.contains(s[k - 1]));
    }
}

pub proof fn lemma_clear_parents(n: Nodes, s: Seq<nat>, k: nat)
    requires
        k <= s.len(),
        forall|x: int| 0 <= x < s.len() ==> #[trigger] s[x] < n.at.len(),
    ensures
        ({
            let m = n.clear_parents(s, k);
            &&& m.at.len() == n.at.len()
            &&& forall|i: int|
                0 <= i < n.at.len() ==> (#[trigger] m.at[i]).data == n.at[i].data && m.at[i].children
                    == n.at[i].children && (m.at[i].parent is None || m.at[i].parent == n.at[i].parent)
            &&& forall|x: int| 0 <= x < k ==> m.at[#[trigger] s[x] as int].parent is None
            &&& forall|i: int|
                0 <= i < n.at.len() && !s.contains(i as nat) ==> (#[trigger] m.at[i]).parent == n.at[i].parent
        }),
    decreases k,
{
    if k > 0 {
        lemma_clear_parents(n, s, (k - 1) as nat);
        let m = n.clear_parents(s, (k - 1) as nat);
        let r = n.clear_parents(s, k);
        assert(s[k - 1] < m.at.len());
        assert(r == m.set_parent(s[k - 1], None));
        assert(s.contains(s[k - 1]));
    }
}

/// Some children of `p`, next to each other, are taken out of it.
pub proof fn lemma_remove_between(n: Nodes, p: nat, i: nat, j: nat)
    requires
        linked(n),
        p < n.at.len(),
    ensures
        ({
            let m = n.remove_between(p, i, j);
            &&& linked(m)
            &&& same_data(n, m)
            &&& forall|x: int|
                0 <= x < n.at.len() ==> (#[trigger] m.at[x]).parent is None || m.at[x].parent == n.at[x].parent
        }),
{
    let s = n.children(p);
    if i <= j <= s.len() {
        let gone = s.subrange(i as int, j as int);
        let kept = s.subrange(0, i as int) + s.subrange(j as int, s.len() as int);
        let a = n.clear_parents(gone, gone.len());
        let m = n.remove_between(p, i, j);
        assert(node_ok(n, p as int));
        assert forall|x: int| 0 <= x < gone.len() implies #[trigger] gone[x] < n.at.len() by {
            assert(gone[x] == s[x + i]);
        }
        lemma_clear_parents(n, gone, gone.len());
        assert(m.at[p as int].children == kept);
        let from = |x: int|
            if x < i {
                x
            } else {
                x - i + j
            };
        assert forall|x: int| 0 <= x < kept.len() implies #[trigger] kept[x] == s[from(x)] && !gone.contains(kept[x]) by {
            if gone.contains(kept[x]) {
                let y = gone.index_of(kept[x]);
                assert(gone[y] == s[y + i]);
            }
        }
        assert forall|x: int| 0 <= x < m.at.len() implies #[trigger] node_ok(m, x) by {
            assert(node_ok(n, x));
            assert(m.at[x].parent == a.at[x].parent);
            let c = m.at[x].children;
            assert forall|y: int| 0 <= y < c.len() implies #[trigger] c[y] < m.at.len() && m.at[c[y] as int].parent == Some(x as nat) by {
                if x == p {
                    assert(kept[y] == s[from(y)]);
                } else {
                    assert(c == n.at[x].children);
                    assert(n.at[c[y] as int].parent == Some(x as nat));
                    if gone.contains(c[y]) {
                        let z = gone.index_of(c[y]);
                        assert(gone[z] == s[z + i]);
                    }
                }
            }
            if let Some(q) = m.at[x].parent {
                assert(n.at[x].parent == Some(q));
                if q == p {
                    let y = s.index_of(x as nat);
                    assert(s[y] == x as nat);
                    if i <= y < j {
                        assert(gone[y - i] == x as nat);
                    } else {
                        assert(kept[if y < i {
                            y
                        } else {
                            y - j + i
                        }] == x as nat);
                    }
                }
            }
        }
    }
}

/// The children of one node become those of another, which has none.
pub proof fn lemma_take_children(n: Nodes, from: nat, to: nat)
    requires
        linked(n),
        from < n.at.len(),
        holder(n, to),
        from != to,
        n.at[to as int].children.len() == 0,
        n.at[to as int].parent is None,
    ensures
        ({
            let m = n.take_children(from, to);
            &&& linked(m)
            &&& same_data(n, m)
            &&& m.at[to as int].parent is None
            &&& forall|i: int|
                0 <= i < n.at.len() ==> (#[trigger] m.at[i]).parent == if n.at[i].parent == Some(from) {
                    Some(to)
                } else {
                    n.at[i].parent
                }
        }),
{
    let s = n.children(from);
    let m = n.take_children(from, to);
    assert(node_ok(n, from as int));
    assert(node_ok(n, to as int));
    lemma_set_parents(n, s, s.len(), to);
    let a = n.set_parents(s, s.len(), to);
    assert(m.at[to as int].children == s);
    assert(m.at[from as int].children =~= Seq::<nat>::empty());
    assert forall|i: int| 0 <= i < n.at.len() implies (#[trigger] m.at[i]).parent == (if n.at[i].parent == Some(from) {
        Some(to)
    } else {
        n.at[i].parent
    }) by {
        assert(node_ok(n, i));
        assert(m.at[i].parent == a.at[i].parent);
        if n.at[i].parent == Some(from) {
            let x = s.index_of(i as nat);
            assert(s[x] == i as nat);
        } else if s.contains(i as nat) {
            let x = s.index_of(i as nat);
            assert(s[x] == i as nat);
        }
    }
    assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] node_ok(m, i) by {
        assert(node_ok(n, i));
        let c = m.at[i].children;
        assert forall|x: int| 0 <= x < c.len() implies #[trigger] c[x] < m.at.len() && m.at[c[x] as int].parent == Some(i as nat) by {
            if i == to {
                assert(s[x] < n.at.len());
            } else {
                assert(c == n.at[i].children);
                assert(n.at[c[x] as int].parent == Some(i as nat));
            }
        }
        if let Some(q) = m.at[i].parent {
            if n.at[i].parent != Some(from) {
                assert(n.at[q as int].children.contains(i as nat));
                assert(q != to);
            }
        }
    }
}

/// Other text, or other attributes.
pub open spec fn alike(a: NodeData, b: NodeData) -> bool {
    a == b || (a is Text && b is Text) || (a matches NodeData::Element(e) && (b matches NodeData::Element(f)
        && f.content == e.content && f.namespace == e.namespace && f.name == e.name))
}

pub proof fn lemma_set_data(n: Nodes, id: nat, data: NodeData, size: nat)
    requires
        linked(n),
        id < n.at.len(),
        alike(n.at[id as int].data, data),
    ensures
        linked(Nodes { size, ..n.set(id, Node { data, ..n.at[id as int] }) }),
{
    let m = Nodes { size, ..n.set(id, Node { data, ..n.at[id as int] }) };
    assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] node_ok(m, i) by {
        assert(node_ok(n, i));
        assert(m.at[i].children == n.at[i].children);
        let c = n.at[i].children;
        assert forall|x: int| 0 <= x < c.len() implies #[trigger] c[x] < m.at.len() && m.at[c[x] as int].parent == Some(i as nat) by {
            assert(n.at[c[x] as int].parent == Some(i as nat));
        }
    }
}

/// The first node is the document: it can have children.
pub proof fn lemma_first(n: Nodes)
    requires
        linked(n),
    ensures
        holder(n, 0),
{
    assert(node_ok(n, 0));
}

} // verus!
