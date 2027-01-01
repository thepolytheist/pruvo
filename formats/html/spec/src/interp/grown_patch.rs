//! What patching does to the shape and the size of the tree: it takes nodes out, and puts none in until the
//! contents of its template are parsed.

#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::foreign_names::adjusted;
#[cfg(verus_only)]
use crate::head::*;
#[cfg(verus_only)]
use crate::interp::grown::*;
#[cfg(verus_only)]
use crate::interp::grown_copies::*;
#[cfg(verus_only)]
use crate::interp::shape::*;
#[cfg(verus_only)]
use crate::interp::sizes::*;
#[cfg(verus_only)]
use crate::interp::stack::lemma_last_open;
#[cfg(verus_only)]
use crate::patch::*;
#[cfg(verus_only)]
use crate::tokenizer::Tag;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// The nodes of `m` are those of `n`, with the same data, and none has a parent that it did not have.
pub open spec fn taken(n: Nodes, m: Nodes) -> bool {
    &&& linked(m)
    &&& sized(m)
    &&& m.size == n.size
    &&& same_data(n, m)
    &&& forall|i: int|
        0 <= i < n.at.len() ==> (#[trigger] m.at[i]).parent is None || m.at[i].parent == n.at[i].parent
}

/// Taking nodes out keeps a tree, with the same depths.
pub proof fn lemma_taken_with(n: Nodes, m: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>)
    requires
        tree_with(n, open, f, p, d),
        taken(n, m),
    ensures
        tree_with(m, open, f, p, d),
        listed(m, f) == listed(n, f),
{
    assert forall|x: nat| #[trigger] m.element(x) == n.element(x) by {
        if x < n.at.len() {
            assert(m.at[x as int].data == n.at[x as int].data);
        }
    }
    lemma_listed_same(n, m, f);
    assert forall|i: int| 0 <= i < m.at.len() implies #[trigger] under(m, d, i) by {
        assert(under(n, d, i));
        assert(m.at[i].data == n.at[i].data);
    }
    assert forall|i: int| 0 <= i < open.len() implies m.element(#[trigger] open[i]) is Some && top(m, d, open[i]) == top(n, d, open[i]) by {
        assert(n.element(open[i]) is Some);
    }
    assert forall|i: int| 0 <= i < p.len() implies patch_fine(m, d, #[trigger] p[i]) by {
        assert(patch_fine(n, d, p[i]));
        assert(m.at[p[i].target as int].data == n.at[p[i].target as int].data);
    }
    assert(tree_with(m, open, f, p, d));
}

pub proof fn lemma_taken(n: Nodes, m: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>)
    requires
        treed(n, open, f, p),
        taken(n, m),
    ensures
        treed(m, open, f, p),
        listed(m, f) == listed(n, f),
{
    reveal(treed);
    let d = choose|d: Seq<nat>| #[trigger] tree_with(n, open, f, p, d);
    lemma_taken_with(n, m, open, f, p, d);
}

/// Fewer patches are no harm.
pub proof fn lemma_fewer(n: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, k: nat, id: nat)
    requires
        treed(n, open, f, p),
        k <= p.len(),
    ensures
        treed(n, open, f, without_patch(p, k, id)),
    decreases k,
{
    if k > 0 {
        if p[k - 1].template == id {
            reveal(treed);
            let d = choose|d: Seq<nat>| #[trigger] tree_with(n, open, f, p, d);
            let q = p.remove(k - 1);
            assert forall|i: int| 0 <= i < q.len() implies patch_fine(n, d, #[trigger] q[i]) by {
                assert(q[i] == p[if i < k - 1 {
                    i
                } else {
                    i + 1
                }]);
            }
            assert(tree_with(n, open, f, q, d));
        } else {
            lemma_fewer(n, open, f, p, (k - 1) as nat, id);
        }
    }
}

/// What the first marker is.
pub proof fn lemma_first_marker(n: Nodes, todo: Seq<nat>, k: nat, name: Seq<u32>)
    ensures
        n.first_marker(todo, k, name) matches Some(x) ==> n.is_marker(x, name),
    decreases k,
{
    if k > 0 && todo.len() > 0 && !n.is_marker(todo[0], name) {
        lemma_first_marker(n, n.children(todo[0]) + todo.subrange(1, todo.len() as int), (k - 1) as nat, name);
    }
}

/// What a patch leaves alone.
pub proof fn lemma_prepare_shape(b: Builder, template: nat, scope: nat, name: Seq<u32>)
    ensures
        prepare_patch(b, template, scope, name) matches Some(c) ==> {
            &&& c.open == b.open
            &&& c.formatting == b.formatting
            &&& c.again == b.again
            &&& c.selects.copied == b.selects.copied
            &&& b.broken ==> c.broken
        },
{
    let n = b.nodes;
    if let Some(start) = n.first_marker(n.children(scope), n.at.len(), name) {
        if let Some(p) = n.parent(start) {
            let s = n.children(p);
            let i = position(s, s.len(), start) + 1;
            let j = match marker_end(n, start) {
                Some(end) => position(s, s.len(), end),
                None => s.len(),
            };
            if i <= j {
                crate::interp::copies::lemma_children_removed(b, p, i, (j - i) as nat);
            }
        }
    }
}

/// The element of a patching template is made, the part of the tree that it replaces is taken out, and it is
/// put into the stack `open`, which need not be that of `b`.
pub proof fn lemma_prepared(b: Builder, a: Seq<NodeAttribute>, open: Seq<nat>, scope: nat, name: Seq<u32>)
    requires
        treed(b.nodes, open, b.formatting, b.patches),
    ensures
        ({
            let id = b.nodes.at.len();
            let m = b.create_element(Namespace::Html, str("template"), a);
            prepare_patch(m, id, scope, name) matches Some(c) ==> {
                &&& treed(c.nodes, open, c.formatting, c.patches)
                &&& treed(c.nodes, open.push(id), c.formatting, c.patches)
                &&& c.nodes.size <= b.nodes.size + new_size(str("template"), a) + 1
                &&& listed(c.nodes, c.formatting) == listed(b.nodes, b.formatting)
                &&& c.formatting == b.formatting
                &&& c.open == b.open
                &&& b.broken ==> c.broken
                &&& c.selects.copied == b.selects.copied
                &&& paid(b.nodes, b.selects.copied) ==> paid(c.nodes, c.selects.copied)
                &&& c.again == b.again
            }
        }),
{
    let id = b.nodes.at.len();
    let m = b.create_element(Namespace::Html, str("template"), a);
    lemma_treed(b.nodes, open, b.formatting, b.patches);
    lemma_create_element(b, Namespace::Html, str("template"), a);
    if let Some(c) = prepare_patch(m, id, scope, name) {
        let n = m.nodes;
        let todo = n.children(scope);
        let start = n.first_marker(todo, n.at.len(), name)->Some_0;
        lemma_first_marker(n, todo, n.at.len(), name);
        let target = n.parent(start)->Some_0;
        assert(node_ok(n, start as int));
        lemma_holder(n, start as int);
        let s = n.children(target);
        assert(s.contains(start));
        assert(target < id);
        assert(c.patches.drop_last() =~= b.patches);
        lemma_longer(b.nodes, n, open, b.formatting, b.patches, c.patches, id);
        let end = marker_end(n, start);
        let i = position(s, s.len(), start) + 1;
        let j = match end {
            Some(end) => position(s, s.len(), end),
            None => s.len(),
        };
        if i <= j {
            crate::interp::copies::lemma_children_removed(m, target, i, (j - i) as nat);
        }
        crate::interp::stack::lemma_remove_between(n, target, i, j);
        lemma_paid_moves(n, n.remove_between(target, i, j));
        lemma_remove_between(n, target, i, j);
        lemma_remove_between_sized(n, target, i, j);
        if end != Some(start) {
            assert(taken(n, c.nodes));
            lemma_taken(n, c.nodes, open, b.formatting, c.patches);
            lemma_taken(n, c.nodes, open.push(id), b.formatting, c.patches);
        }
    }
}

/// A node, if there is one, is taken out.
proof fn lemma_removed(n: Nodes, id: nat, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>)
    requires
        treed(n, open, f, p),
    ensures
        treed(n.remove(id), open, f, p),
        n.remove(id).size == n.size,
        listed(n.remove(id), f) == listed(n, f),
        forall|k: nat| paid(n, k) ==> #[trigger] paid(n.remove(id), k),
{
    crate::interp::stack::lemma_remove_node(n, id);
    lemma_paid_moves(n, n.remove(id));
    lemma_treed(n, open, f, p);
    if id < n.at.len() {
        lemma_remove(n, id);
        lemma_remove_sized(n, id);
        assert(taken(n, n.remove(id)));
        lemma_taken(n, n.remove(id), open, f, p);
    }
}

pub broadcast proof fn step_end_patch(b: Builder)
    ensures
        step(b, #[trigger] end_patch(b), 0, 0),
{
    if is_treed(b) {
        if let Some(i) = b.last_open(b.open.len(), names(seq!["template"])) {
            if let Some(p) = b.patch(b.open[i as int]) {
                let n = b.nodes.remove(p.start);
                lemma_removed(b.nodes, p.start, b.open, b.formatting, b.patches);
                let m = match p.end {
                    Some(end) => {
                        lemma_removed(n, end, b.open, b.formatting, b.patches);
                        n.remove(end)
                    },
                    None => n,
                };
                lemma_fewer(m, b.open, b.formatting, b.patches, b.patches.len(), p.template);
            }
        }
    }
}

} // verus!
