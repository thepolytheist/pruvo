//! The size that [`crate::tree::Nodes`] counts is the size of its nodes together, whatever is done to
//! them.

#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

/// The sizes of the nodes `at` together.
pub open spec fn total(at: Seq<Node>) -> nat
    decreases at.len(),
{
    if at.len() == 0 {
        0
    } else {
        total(at.drop_last()) + data_size(at.last().data)
    }
}

/// The size counted is that of the nodes.
pub open spec fn sized(n: Nodes) -> bool {
    n.size == total(n.at)
}

pub proof fn lemma_total_push(at: Seq<Node>, x: Node)
    ensures
        total(at.push(x)) == total(at) + data_size(x.data),
{
    assert(at.push(x).drop_last() =~= at);
}

pub proof fn lemma_total_update(at: Seq<Node>, i: int, x: Node)
    requires
        0 <= i < at.len(),
    ensures
        total(at.update(i, x)) == total(at) - data_size(at[i].data) + data_size(x.data),
        data_size(at[i].data) <= total(at),
    decreases at.len(),
{
    let t = at.update(i, x);
    if i == at.len() - 1 {
        assert(t.drop_last() =~= at.drop_last());
    } else {
        assert(t.drop_last() =~= at.drop_last().update(i, x));
        lemma_total_update(at.drop_last(), i, x);
    }
}

/// Every node has a size.
pub proof fn lemma_total_len(at: Seq<Node>)
    ensures
        at.len() <= total(at),
    decreases at.len(),
{
    if at.len() > 0 {
        lemma_total_len(at.drop_last());
    }
}

/// The size of the node `id`, if there is one.
pub open spec fn size_at(at: Seq<Node>, id: nat) -> nat {
    if id < at.len() {
        data_size(at[id as int].data)
    } else {
        0
    }
}

/// The sizes of the nodes `s` names together.
pub open spec fn sum(at: Seq<Node>, s: Seq<nat>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sum(at, s.drop_last()) + size_at(at, s.last())
    }
}

pub proof fn lemma_sum_push(at: Seq<Node>, s: Seq<nat>, x: nat)
    ensures
        sum(at, s.push(x)) == sum(at, s) + size_at(at, x),
{
    assert(s.push(x).drop_last() =~= s);
}

pub proof fn lemma_sum_remove(at: Seq<Node>, s: Seq<nat>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        sum(at, s.remove(i)) + size_at(at, s[i]) == sum(at, s),
    decreases s.len(),
{
    let t = s.remove(i);
    if i == s.len() - 1 {
        assert(t =~= s.drop_last());
    } else {
        assert(t.drop_last() =~= s.drop_last().remove(i));
        assert(t.last() == s.last());
        lemma_sum_remove(at, s.drop_last(), i);
    }
}

pub proof fn lemma_sum_same(a: Seq<Node>, b: Seq<Node>, s: Seq<nat>)
    requires
        forall|i: int| 0 <= i < s.len() ==> size_at(a, #[trigger] s[i]) == size_at(b, s[i]),
    ensures
        sum(a, s) == sum(b, s),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(size_at(a, s[s.len() - 1]) == size_at(b, s[s.len() - 1]));
        assert forall|i: int| 0 <= i < s.drop_last().len() implies size_at(a, #[trigger] s.drop_last()[i]) == size_at(b, s.drop_last()[i]) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_sum_same(a, b, s.drop_last());
    }
}

/// Nodes named once each are not larger than all nodes.
pub proof fn lemma_sum_total(at: Seq<Node>, s: Seq<nat>)
    requires
        s.no_duplicates(),
    ensures
        sum(at, s) <= total(at),
    decreases at.len(),
{
    if at.len() == 0 {
        lemma_sum_none(at, s);
    } else {
        let last = (at.len() - 1) as nat;
        let r = if s.contains(last) {
            let i = s.index_of(last);
            lemma_sum_remove(at, s, i);
            s.remove(i)
        } else {
            s
        };
        assert(r.no_duplicates());
        assert forall|i: int| 0 <= i < r.len() implies size_at(at, #[trigger] r[i]) == size_at(at.drop_last(), r[i]) by {
            assert(r[i] != last) by {
                if s.contains(last) {
                    let k = s.index_of(last);
                    assert(r[i] == s[if i < k { i } else { i + 1 }]);
                }
            }
        }
        lemma_sum_same(at, at.drop_last(), r);
        lemma_sum_total(at.drop_last(), r);
    }
}

proof fn lemma_sum_none(at: Seq<Node>, s: Seq<nat>)
    requires
        at.len() == 0,
    ensures
        sum(at, s) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sum_none(at, s.drop_last());
    }
}

// What each change does.

pub proof fn lemma_set_sized(n: Nodes, id: nat, x: Node)
    requires
        sized(n),
        id < n.at.len() ==> data_size(x.data) == data_size(n.at[id as int].data),
    ensures
        sized(n.set(id, x)),
        n.set(id, x).size == n.size,
{
    if id < n.at.len() {
        lemma_total_update(n.at, id as int, x);
    }
}

pub proof fn lemma_create_sized(n: Nodes, d: NodeData)
    requires
        sized(n),
    ensures
        sized(n.create(d)),
{
    lemma_total_push(n.at, Node { parent: None, children: Seq::empty(), data: d });
}

pub proof fn lemma_set_parent_sized(n: Nodes, id: nat, p: Option<nat>)
    requires
        sized(n),
    ensures
        sized(n.set_parent(id, p)),
        n.set_parent(id, p).size == n.size,
{
    if id < n.at.len() {
        lemma_set_sized(n, id, Node { parent: p, ..n.at[id as int] });
    }
}

pub proof fn lemma_set_children_sized(n: Nodes, id: nat, s: Seq<nat>)
    requires
        sized(n),
    ensures
        sized(n.set_children(id, s)),
        n.set_children(id, s).size == n.size,
{
    if id < n.at.len() {
        lemma_set_sized(n, id, Node { children: s, ..n.at[id as int] });
    }
}

pub proof fn lemma_insert_sized(n: Nodes, id: nat, l: Location)
    requires
        sized(n),
    ensures
        sized(n.insert(id, l)),
        n.insert(id, l).size == n.size,
{
    let s = n.children(l.parent);
    let t = s.insert(place_in(s, l.before) as int, id);
    lemma_set_children_sized(n, l.parent, t);
    lemma_set_parent_sized(n.set_children(l.parent, t), id, Some(l.parent));
}

pub proof fn lemma_remove_sized(n: Nodes, id: nat)
    requires
        sized(n),
    ensures
        sized(n.remove(id)),
        n.remove(id).size == n.size,
{
    if let Some(p) = n.parent(id) {
        let s = n.children(p);
        let t = s.remove(position(s, s.len(), id) as int);
        lemma_set_children_sized(n, p, t);
        lemma_set_parent_sized(n.set_children(p, t), id, None);
    }
}

pub proof fn lemma_set_parents_sized(n: Nodes, s: Seq<nat>, k: nat, p: nat)
    requires
        sized(n),
    ensures
        sized(n.set_parents(s, k, p)),
        n.set_parents(s, k, p).size == n.size,
    decreases k,
{
    if k > 0 && k <= s.len() {
        lemma_set_parents_sized(n, s, (k - 1) as nat, p);
        lemma_set_parent_sized(n.set_parents(s, (k - 1) as nat, p), s[k - 1], Some(p));
    }
}

proof fn lemma_clear_parents_sized(n: Nodes, s: Seq<nat>, k: nat)
    requires
        sized(n),
    ensures
        sized(n.clear_parents(s, k)),
        n.clear_parents(s, k).size == n.size,
    decreases k,
{
    if k > 0 && k <= s.len() {
        lemma_clear_parents_sized(n, s, (k - 1) as nat);
        lemma_set_parent_sized(n.clear_parents(s, (k - 1) as nat), s[k - 1], None);
    }
}

pub proof fn lemma_remove_between_sized(n: Nodes, p: nat, i: nat, j: nat)
    requires
        sized(n),
    ensures
        sized(n.remove_between(p, i, j)),
        n.remove_between(p, i, j).size == n.size,
{
    let s = n.children(p);
    if i <= j <= s.len() {
        let gone = s.subrange(i as int, j as int);
        lemma_clear_parents_sized(n, gone, gone.len());
        lemma_set_children_sized(
            n.clear_parents(gone, gone.len()),
            p,
            s.subrange(0, i as int) + s.subrange(j as int, s.len() as int),
        );
    }
}

pub proof fn lemma_take_children_sized(n: Nodes, from: nat, to: nat)
    requires
        sized(n),
    ensures
        sized(n.take_children(from, to)),
        n.take_children(from, to).size == n.size,
{
    let s = n.children(from);
    lemma_set_parents_sized(n, s, s.len(), to);
    let a = n.set_parents(s, s.len(), to);
    lemma_set_children_sized(a, from, Seq::empty());
    lemma_set_children_sized(a.set_children(from, Seq::empty()), to, s);
}

pub proof fn lemma_insert_character_sized(n: Nodes, l: Location, c: u32)
    requires
        sized(n),
    ensures
        sized(n.insert_character(l, c)),
        n.size < n.insert_character(l, c).size <= n.size + 2,
{
    let s = n.children(l.parent);
    let i = place_in(s, l.before);
    if 0 < i <= s.len() && s[i - 1] < n.at.len() && n.at[s[i - 1] as int].data is Text {
        let id = s[i - 1];
        let x = n.at[id as int];
        lemma_total_update(n.at, id as int, Node { data: NodeData::Text(x.data->Text_0.push(c)), ..x });
    } else {
        lemma_create_sized(n, NodeData::Text(seq![c]));
        lemma_insert_sized(n.create(NodeData::Text(seq![c])), n.at.len(), l);
    }
}

pub proof fn lemma_add_attributes_sized(n: Nodes, id: nat, a: Seq<NodeAttribute>, k: nat)
    requires
        sized(n),
        k <= a.len(),
    ensures
        sized(n.add_attributes(id, a, k)),
        n.size <= n.add_attributes(id, a, k).size <= n.size + attributes_size(a.subrange(0, k as int)),
    decreases k,
{
    if k > 0 {
        let t = n.add_attributes(id, a, (k - 1) as nat);
        lemma_add_attributes_sized(n, id, a, (k - 1) as nat);
        assert(a.subrange(0, k as int).drop_last() =~= a.subrange(0, k - 1));
        if let Some(e) = t.element(id) {
            let f = Element { attributes: e.attributes.push(a[k - 1]), ..e };
            assert(f.attributes.drop_last() =~= e.attributes);
            lemma_total_update(t.at, id as int, Node { data: NodeData::Element(f), ..t.at[id as int] });
        }
    }
}

} // verus!
