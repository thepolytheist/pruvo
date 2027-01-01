//! What the copies for `<selectedcontent>` do to the tree builder's memory: they add nodes and move some about,
//! and everything that [`super::stack`] needs still holds ([`quiet`]).

#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::interp::stack::*;
#[cfg(verus_only)]
use crate::interp::tags::*;
#[cfg(verus_only)]
use crate::select::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// `m` is `n` with more nodes, or with nodes in other places, and what [`nodes_ok`] says still holds.
#[verifier::opaque]
pub open spec fn copies(n: Nodes, m: Nodes) -> bool {
    &&& grows(n, m)
    &&& forall|head: Option<nat>| nodes_ok(n, head) ==> #[trigger] nodes_ok(m, head)
}

/// `c` is `b` with other nodes, and with other options chosen.
pub open spec fn quiet(b: Builder, c: Builder) -> bool {
    &&& c == Builder { nodes: c.nodes, selects: c.selects, ..b }
    &&& copies(b.nodes, c.nodes)
}

/// Only which options are chosen, and what waits, is another.
pub open spec fn chooses(b: Builder, c: Builder) -> bool {
    &&& c == Builder { selects: c.selects, ..b }
    &&& c.selects.copied == b.selects.copied
}

pub proof fn lemma_copies(n: Nodes, m: Nodes)
    requires
        copies(n, m),
    ensures
        grows(n, m),
        forall|head: Option<nat>| nodes_ok(n, head) ==> #[trigger] nodes_ok(m, head),
{
    reveal(copies);
}

pub proof fn lemma_copies_trans(a: Nodes, b: Nodes, c: Nodes)
    requires
        copies(a, b),
        copies(b, c),
    ensures
        copies(a, c),
{
    reveal(copies);
    lemma_grows_trans(a, b, c);
    assert forall|head: Option<nat>| nodes_ok(a, head) implies #[trigger] nodes_ok(c, head) by {
        assert(nodes_ok(b, head));
    }
}

pub proof fn lemma_quiet_trans(a: Builder, b: Builder, c: Builder)
    requires
        quiet(a, b),
        quiet(b, c),
    ensures
        quiet(a, c),
{
    lemma_copies_trans(a.nodes, b.nodes, c.nodes);
}

pub proof fn lemma_moves_copies(n: Nodes, m: Nodes)
    requires
        moves(n, m),
    ensures
        copies(n, m),
{
    reveal(copies);
    assert forall|head: Option<nat>| nodes_ok(n, head) implies #[trigger] nodes_ok(m, head) by {
        assert forall|id: nat| #[trigger] class_of(m, id) is Template || class_of(m, id) is Head implies {
            &&& class_of(m, id) is Template ==> m.element(id)->Some_0.content is Some
            &&& class_of(m, id) is Head ==> head is Some
        } by {
            assert(kind(m, id) == kind(n, id));
            assert(class_of(n, id) == class_of(m, id));
        }
    }
}

/// What holds of the tree builder's memory holds after that.
pub proof fn lemma_quiet(b: Builder, c: Builder)
    requires
        good(b),
        quiet(b, c),
    ensures
        good(c),
        kinds(c) == kinds(b),
        grows(b.nodes, c.nodes),
        rest(b, c),
{
    lemma_quiet_core(b, c);
}

pub proof fn lemma_quiet_core(b: Builder, c: Builder)
    requires
        core(b),
        quiet(b, c),
    ensures
        core(c),
        kinds(c) == kinds(b),
        grows(b.nodes, c.nodes),
        rest(b, c),
{
    lemma_copies(b.nodes, c.nodes);
    lemma_kinds_grow(b.nodes, c.nodes, b.open);
    lemma_list_grow(b.nodes, c.nodes, b.formatting);
    assert(nodes_ok(c.nodes, b.head));
}

pub proof fn lemma_quiet_self(b: Builder)
    ensures
        quiet(b, b),
{
    lemma_moves_copies(b.nodes, b.nodes);
}

// Copying.

proof fn lemma_copy_single(b: Builder, id: nat, parent: nat)
    ensures
        quiet(b, b.copy_single(id, parent)),
{
    lemma_quiet_self(b);
    if id < b.nodes.at.len() {
        let n = b.nodes;
        let new = n.at.len();
        let data = n.at[id as int].data;
        let k = match data {
            NodeData::Element(e) if e.content is Some => n.create(
                NodeData::Element(Element { content: Some(new + 1), ..e }),
            ).create(NodeData::Fragment { host: new }),
            _ => n.create(data),
        };
        let m = k.insert(new, Location { parent, before: None });
        assert(b.copy_single(id, parent).nodes == m);
        lemma_insert_node(k, new, Location { parent, before: None });
        lemma_moves_copies(k, m);
        assert forall|x: nat| x < new implies #[trigger] kind(k, x) == kind(n, x) by {
            assert(k.at[x as int] == n.at[x as int]);
        }
        assert forall|head: Option<nat>| nodes_ok(n, head) implies #[trigger] nodes_ok(k, head) by {
            assert forall|x: nat| #[trigger] class_of(k, x) is Template || class_of(k, x) is Head implies {
                &&& class_of(k, x) is Template ==> k.element(x)->Some_0.content is Some
                &&& class_of(k, x) is Head ==> head is Some
            } by {
                if x < new {
                    assert(kind(k, x) == kind(n, x));
                    assert(class_of(n, x) == class_of(k, x));
                } else if x == new {
                    assert(class_of(n, id) == class_of(k, x));
                } else {
                    assert(k.element(x) is None);
                }
            }
        }
        assert(copies(n, k)) by {
            reveal(copies);
        }
        lemma_copies_trans(n, k, m);
    }
}

proof fn lemma_copy_node(b: Builder, id: nat, parent: nat, n: nat, exclude: bool)
    ensures
        quiet(b, b.copy_node(id, parent, n, exclude)),
    decreases n, 0nat,
{
    lemma_quiet_self(b);
    if n > 0 {
        let new = b.nodes.at.len();
        let c = b.copy_single(id, parent);
        lemma_copy_single(b, id, parent);
        lemma_quiet_self(c);
        let d = match b.nodes.element(id) {
            Some(Element { content: Some(x), .. }) => {
                let s = b.nodes.children(x);
                lemma_copy_nodes(c, s, s.len(), new + 1, (n - 1) as nat, false);
                c.copy_nodes(s, s.len(), new + 1, (n - 1) as nat, false)
            },
            _ => c,
        };
        lemma_quiet_trans(b, c, d);
        let s = b.nodes.children(id);
        lemma_copy_nodes(d, s, s.len(), new, (n - 1) as nat, exclude);
        lemma_quiet_trans(b, d, d.copy_nodes(s, s.len(), new, (n - 1) as nat, exclude));
    }
}

proof fn lemma_copy_nodes(b: Builder, s: Seq<nat>, k: nat, parent: nat, n: nat, exclude: bool)
    ensures
        quiet(b, b.copy_nodes(s, k, parent, n, exclude)),
    decreases n, k,
{
    lemma_quiet_self(b);
    if k > 0 && k <= s.len() {
        lemma_copy_nodes(b, s, (k - 1) as nat, parent, n, exclude);
        let c = b.copy_nodes(s, (k - 1) as nat, parent, n, exclude);
        lemma_quiet_self(c);
        if !(exclude && excluded(c.nodes, s[k - 1])) {
            if n > 0 {
                lemma_copy_node(c, s[k - 1], parent, n, exclude);
            }
            lemma_quiet_trans(b, c, c.copy_node(s[k - 1], parent, n, exclude));
        }
    }
}

proof fn lemma_copy_options(b: Builder, s: Seq<nat>, k: nat, parent: nat)
    ensures
        quiet(b, b.copy_options(s, k, parent)),
    decreases k,
{
    lemma_quiet_self(b);
    if k > 0 && k <= s.len() {
        lemma_copy_options(b, s, (k - 1) as nat, parent);
        let c = b.copy_options(s, (k - 1) as nat, parent);
        let id = s[k - 1];
        let new = c.nodes.at.len();
        let d = c.copy_single(id, parent);
        lemma_copy_single(c, id, parent);
        lemma_quiet_trans(b, c, d);
        let e = Builder {
            selects: Selects {
                selected: if d.selects.selected.contains(id) {
                    d.selects.selected.insert(new)
                } else {
                    d.selects.selected.remove(new)
                },
                ..d.selects
            },
            ..d
        };
        let t = e.nodes.children(id);
        lemma_copy_nodes(e, t, t.len(), new, e.nodes.at.len(), true);
        assert(quiet(b, e));
        lemma_quiet_trans(b, e, e.copy_children(id, new));
    }
}

pub proof fn lemma_refill(b: Builder, id: nat, select: nat)
    ensures
        quiet(b, b.refill(id, select)),
{
    lemma_quiet_self(b);
    if b.nodes.size <= b.most {
        let k = b.nodes.children(id).len();
        let c = Builder { nodes: b.nodes.remove_between(id, 0, k), ..b.turn() };
        lemma_remove_between(b.nodes, id, 0, k);
        lemma_moves_copies(b.nodes, c.nodes);
        let s = c.nodes.options(select);
        if c.nodes.multiple(select) {
            lemma_copy_options(c, s, s.len(), id);
            lemma_quiet_trans(b, c, c.copy_options(s, s.len(), id));
        } else if let Some(option) = c.nodes.first_selected(s, 0, c.selects.selected) {
            let t = c.nodes.children(option);
            lemma_copy_nodes(c, t, t.len(), id, c.nodes.at.len(), true);
            lemma_quiet_trans(b, c, c.copy_children(option, id));
        }
    }
}

proof fn lemma_refill_each(b: Builder, s: Seq<nat>, k: nat, select: nat)
    ensures
        quiet(b, b.refill_each(s, k, select)),
    decreases k,
{
    lemma_quiet_self(b);
    if k > 0 && k <= s.len() {
        lemma_refill_each(b, s, (k - 1) as nat, select);
        let c = b.refill_each(s, (k - 1) as nat, select);
        lemma_refill(c, s[k - 1], select);
        lemma_quiet_trans(b, c, c.refill(s[k - 1], select));
    }
}

// Updates.

proof fn lemma_update(b: Builder, select: nat)
    ensures
        quiet(b, b.update(select)),
{
    lemma_quiet_self(b);
    let c = b.not_pending(select).turn();
    if !(c.nodes.multiple(select) && c.is_open(select)) {
        let s = c.nodes.contents_of(select);
        lemma_refill_each(c, s, s.len(), select);
    }
}

proof fn lemma_perform_first(b: Builder, n: nat)
    ensures
        quiet(b, b.perform_first(n)),
    decreases n,
{
    lemma_quiet_self(b);
    if n > 0 && n <= b.selects.queue.len() {
        lemma_perform_first(b, (n - 1) as nat);
        let c = b.perform_first((n - 1) as nat);
        lemma_quiet_self(c);
        let select = b.selects.queue[n - 1];
        lemma_update(c, select);
        lemma_quiet_trans(b, c, c.perform(select));
    }
}

pub proof fn lemma_checkpoint(b: Builder)
    ensures
        quiet(b, b.checkpoint()),
{
    lemma_quiet_self(b);
    reveal(Builder::checkpoint);
    lemma_perform_first(b, b.selects.queue.len());
}

// Inserting, removing and closing.

pub proof fn lemma_insertion_steps(b: Builder, before: Nodes, s: Seq<nat>, n: nat)
    ensures
        chooses(b, b.insertion_steps(before, s, n)),
    decreases n,
{
    if n > 0 && n <= s.len() {
        lemma_insertion_steps(b, before, s, (n - 1) as nat);
    }
}

proof fn lemma_perform(b: Builder, select: nat)
    ensures
        quiet(b, b.perform(select)),
{
    lemma_quiet_self(b);
    lemma_update(b, select);
}

proof fn lemma_connection_steps(b: Builder, s: Seq<nat>, n: nat)
    ensures
        quiet(b, b.connection_steps(s, n)),
    decreases n,
{
    hide(Builder::perform);
    hide(Nodes::nearest_select);
    hide(Nodes::reflected);
    lemma_quiet_self(b);
    if n > 0 && n <= s.len() {
        lemma_connection_steps(b, s, (n - 1) as nat);
        let c = b.connection_steps(s, (n - 1) as nat);
        let id = s[n - 1];
        let c = if c.nodes.is_html(id, names(seq!["option", "selectedcontent"])) {
            c.turn()
        } else {
            c
        };
        if let Some(select) = c.nodes.nearest_select(id) {
            lemma_perform(c, select);
            lemma_quiet_trans(b, c, c.perform(select));
        }
        if let Some(select) = c.nodes.reflected(id).0 {
            lemma_perform(c, select);
            lemma_quiet_trans(b, c, c.perform(select));
        }
    }
}

pub proof fn lemma_insert_quiet(b: Builder, id: nat, l: Location)
    ensures
        quiet(b, b.insert_node(id, l)),
{
    lemma_quiet_self(b);
    reveal(Builder::insert_node);
    let c = Builder { nodes: b.nodes.insert(id, l), ..b };
    lemma_insert_node(b.nodes, id, l);
    lemma_moves_copies(b.nodes, c.nodes);
    let s = c.nodes.descendants(seq![id], c.nodes.at.len());
    lemma_insertion_steps(c, b.nodes, s, s.len());
    let d = c.insertion_steps(b.nodes, s, s.len());
    lemma_connection_steps(d, s, s.len());
    lemma_quiet_trans(b, d, d.connection_steps(s, s.len()));
}

proof fn lemma_removing_steps(b: Builder, before: Nodes, after: Nodes, s: Seq<nat>, n: nat)
    ensures
        chooses(b, b.removing_steps(before, after, s, n)),
    decreases n,
{
    if n > 0 && n <= s.len() {
        lemma_removing_steps(b, before, after, s, (n - 1) as nat);
    }
}

pub proof fn lemma_remove_quiet(b: Builder, id: nat)
    ensures
        quiet(b, b.remove_node(id)),
        b.remove_node(id).nodes == b.nodes.remove(id),
        b.remove_node(id).selects.copied == b.selects.copied,
{
    lemma_quiet_self(b);
    reveal(Builder::remove_node);
    let m = b.nodes.remove(id);
    let s = m.descendants(seq![id], m.at.len());
    lemma_removing_steps(b, b.nodes, m, s, s.len());
    lemma_remove_node(b.nodes, id);
    lemma_moves_copies(b.nodes, m);
}

pub proof fn lemma_children_removed(b: Builder, p: nat, i: nat, n: nat)
    ensures
        chooses(b, b.children_removed(p, i, n)),
    decreases n,
{
    reveal_with_fuel(Builder::children_removed, 2);
    if n > 0 && i + n <= b.nodes.children(p).len() {
        let m = (n - 1) as nat;
        lemma_children_removed(b, p, i, m);
        let after = b.nodes.remove_between(p, i, i + n);
        let s = after.descendants(seq![b.nodes.children(p)[(i + m) as int]], after.at.len());
        lemma_removing_steps(b.children_removed(p, i, m), b.nodes.remove_between(p, i, i + m), after, s, s.len());
    }
}

pub proof fn lemma_finish(b: Builder, id: nat)
    ensures
        quiet(b, b.finish(id)),
{
    lemma_quiet_self(b);
    reveal(Builder::finish);
    if let Some(select) = b.nodes.nearest_select(id) {
        lemma_update(b.turn(), select);
    }
    lemma_update(b, id);
}

/// Nothing happens when an element is closed that is no `option` and no `select`.
pub proof fn lemma_finish_other(b: Builder, id: nat)
    requires
        !b.nodes.is_html(id, names(seq!["option"])),
        !b.nodes.is_html(id, names(seq!["select"])),
    ensures
        b.finish(id) == b,
{
    reveal(Builder::finish);
}

} // verus!
