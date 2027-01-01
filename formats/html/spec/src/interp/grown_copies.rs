//! What the copies for `<selectedcontent>` do to the tree and its size: it stays a tree, and it grows by what was
//! copied ([`spread`]).

#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::interp::grown::*;
#[cfg(verus_only)]
use crate::interp::grown_patch::*;
#[cfg(verus_only)]
use crate::interp::shape::*;
#[cfg(verus_only)]
use crate::interp::sizes::*;
#[cfg(verus_only)]
use crate::interp::stack::{grows, kind, moves};
#[cfg(verus_only)]
use crate::select::*;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// There is a `selectedcontent` element.
pub open spec fn has_target(n: Nodes) -> bool {
    exists|x: nat| #[trigger] n.is_html(x, names(seq!["selectedcontent"]))
}

/// Nothing is copied without a `selectedcontent` element.
#[verifier::opaque]
pub open spec fn paid(n: Nodes, copied: nat) -> bool {
    copied > 0 ==> has_target(n)
}

pub proof fn lemma_paid(n: Nodes, m: Nodes, copied: nat)
    requires
        grows(n, m),
        paid(n, copied),
    ensures
        paid(m, copied),
{
    reveal(paid);
    let set = names(seq!["selectedcontent"]);
    if copied > 0 {
        let x = choose|x: nat| #[trigger] n.is_html(x, set);
        assert(kind(m, x) == kind(n, x));
        assert(m.is_html(x, set));
    }
}

pub proof fn lemma_paid_moves(n: Nodes, m: Nodes)
    requires
        moves(n, m),
    ensures
        forall|k: nat| paid(n, k) ==> #[trigger] paid(m, k),
{
    assert forall|k: nat| paid(n, k) implies #[trigger] paid(m, k) by {
        lemma_paid(n, m, k);
    }
}

/// `m` is `n` with more nodes, each under an earlier one or under none, and the old ones as they were but for
/// their children.
pub open spec fn extends(n: Nodes, m: Nodes) -> bool {
    &&& linked(m)
    &&& sized(m)
    &&& n.at.len() <= m.at.len()
    &&& forall|i: int|
        0 <= i < n.at.len() ==> (#[trigger] m.at[i]).data == n.at[i].data && m.at[i].parent == n.at[i].parent
    &&& forall|i: int| n.at.len() <= i < m.at.len() ==> (#[trigger] m.up(i as nat) matches Some(p) ==> p < i)
}

proof fn lemma_extends_trans(a: Nodes, b: Nodes, c: Nodes)
    requires
        extends(a, b),
        extends(b, c),
    ensures
        extends(a, c),
{
    assert forall|i: int| 0 <= i < a.at.len() implies (#[trigger] c.at[i]).data == a.at[i].data && c.at[i].parent
        == a.at[i].parent by {
        assert(c.at[i].data == b.at[i].data);
        assert(b.at[i].data == a.at[i].data);
    }
    assert forall|i: int| a.at.len() <= i < c.at.len() implies (#[trigger] c.up(i as nat) matches Some(p) ==> p < i) by {
        if i < b.at.len() {
            assert(c.at[i].data == b.at[i].data);
            assert(c.up(i as nat) == b.up(i as nat));
        }
    }
}

/// `m` is a tree in which the nodes of `n` have the depths `d`, with the same elements and the same list.
pub open spec fn still_tree(n: Nodes, m: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>) -> bool {
    &&& exists|e: Seq<nat>| #[trigger] tree_with(m, open, f, p, e) && more_depths(d, e)
    &&& listed(m, f) == listed(n, f)
    &&& has_all(n, m)
}

/// Whatever is open: `m` is a tree if `n` is.
#[verifier::opaque]
pub open spec fn spreads(n: Nodes, m: Nodes) -> bool {
    forall|open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>| #[trigger]
        tree_with(n, open, f, p, d) ==> still_tree(n, m, open, f, p, d)
}

pub proof fn lemma_spreads_with(n: Nodes, m: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>) -> (e: Seq<nat>)
    requires
        spreads(n, m),
        tree_with(n, open, f, p, d),
    ensures
        tree_with(m, open, f, p, e),
        more_depths(d, e),
        listed(m, f) == listed(n, f),
        has_all(n, m),
{
    reveal(spreads);
    assert(still_tree(n, m, open, f, p, d));
    choose|e: Seq<nat>| #[trigger] tree_with(m, open, f, p, e) && more_depths(d, e)
}

pub proof fn lemma_spreads(n: Nodes, m: Nodes, open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>)
    requires
        spreads(n, m),
        treed(n, open, f, p),
    ensures
        treed(m, open, f, p),
        listed(m, f) == listed(n, f),
        has_all(n, m),
{
    reveal(treed);
    let d = choose|d: Seq<nat>| #[trigger] tree_with(n, open, f, p, d);
    let _ = lemma_spreads_with(n, m, open, f, p, d);
}

proof fn lemma_spreads_trans(a: Nodes, b: Nodes, c: Nodes)
    requires
        spreads(a, b),
        spreads(b, c),
    ensures
        spreads(a, c),
{
    assert(forall|open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>| #[trigger]
        tree_with(a, open, f, p, d) ==> still_tree(a, b, open, f, p, d)) by {
        reveal(spreads);
    }
    assert forall|open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>| #[trigger] tree_with(a, open, f, p, d) implies still_tree(a, c, open, f, p, d) by {
        let e = lemma_spreads_with(a, b, open, f, p, d);
        let g = lemma_spreads_with(b, c, open, f, p, e);
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] g[i] == d[i] by {
            assert(g[i] == e[i] && e[i] == d[i]);
        }
        assert forall|x: nat| #[trigger] a.element(x) is Some implies c.element(x) == a.element(x) by {
            assert(b.element(x) == a.element(x));
        }
    }
    reveal(spreads);
}

proof fn lemma_extends_spreads(n: Nodes, m: Nodes)
    requires
        linked(n) && sized(n) ==> extends(n, m),
    ensures
        spreads(n, m),
{
    reveal(spreads);
    assert forall|open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>| #[trigger] tree_with(n, open, f, p, d) implies still_tree(n, m, open, f, p, d) by {
        assert forall|x: nat| #[trigger] n.element(x) is Some implies m.element(x) == n.element(x) by {
            assert(m.at[x as int].data == n.at[x as int].data);
        }
        assert forall|i: int| 0 <= i < n.at.len() implies #[trigger] m.up(i as nat) == n.up(i as nat) by {
            assert(m.at[i].data == n.at[i].data);
        }
        assert forall|x: nat| holder(n, x) implies #[trigger] holder(m, x) by {
            assert(m.at[x as int].data == n.at[x as int].data);
        }
        let _ = lemma_longer_with(n, m, open, f, p, d);
    }
}

proof fn lemma_taken_spreads(n: Nodes, m: Nodes)
    requires
        linked(n) && sized(n) ==> taken(n, m),
    ensures
        spreads(n, m),
{
    reveal(spreads);
    assert forall|open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>| #[trigger] tree_with(n, open, f, p, d) implies still_tree(n, m, open, f, p, d) by {
        lemma_taken_with(n, m, open, f, p, d);
        assert(more_depths(d, d));
        assert forall|x: nat| #[trigger] n.element(x) is Some implies m.element(x) == n.element(x) by {
            assert(m.at[x as int].data == n.at[x as int].data);
        }
    }
}

/// `c` is `b` after some copying: the tree is larger by what was copied.
pub open spec fn spread(b: Builder, c: Builder) -> bool {
    &&& spreads(b.nodes, c.nodes)
    &&& c.nodes.size + b.selects.copied == b.nodes.size + c.selects.copied
    &&& b.selects.copied <= c.selects.copied
    &&& paid(b.nodes, b.selects.copied) ==> paid(c.nodes, c.selects.copied)
}

proof fn lemma_spread_trans(a: Builder, b: Builder, c: Builder)
    requires
        spread(a, b),
        spread(b, c),
    ensures
        spread(a, c),
{
    lemma_spreads_trans(a.nodes, b.nodes, c.nodes);
}

pub proof fn lemma_spread_same(b: Builder, c: Builder)
    requires
        c.nodes == b.nodes,
        c.selects.copied == b.selects.copied,
    ensures
        spread(b, c),
{
    lemma_spreads_self(b.nodes);
}

pub proof fn lemma_spreads_self(n: Nodes)
    ensures
        spreads(n, n),
{
    reveal(spreads);
    assert forall|open: Seq<nat>, f: Seq<Entry>, p: Seq<Patch>, d: Seq<nat>| #[trigger] tree_with(n, open, f, p, d) implies still_tree(n, n, open, f, p, d) by {
        assert(more_depths(d, d));
    }
}

// Copying.

/// The node `id`, if there is one, is neither the document nor the contents of a template.
spec fn copied_data(n: Nodes, id: nat) -> bool {
    id < n.at.len() ==> !(n.at[id as int].data is Document) && !(n.at[id as int].data is Fragment)
}

spec fn all_copied(n: Nodes, s: Seq<nat>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> copied_data(n, #[trigger] s[i])
}

proof fn lemma_all_copied(n: Nodes, m: Nodes, s: Seq<nat>)
    requires
        extends(n, m),
        all_copied(n, s),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < n.at.len(),
    ensures
        all_copied(m, s),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < m.at.len(),
{
    assert forall|i: int| 0 <= i < s.len() implies copied_data(m, #[trigger] s[i]) by {
        assert(copied_data(n, s[i]));
        assert(m.at[s[i] as int].data == n.at[s[i] as int].data);
    }
}

/// So are the children of a node.
proof fn lemma_children_copied(n: Nodes, id: nat)
    requires
        linked(n),
    ensures
        all_copied(n, n.children(id)),
        forall|i: int| 0 <= i < n.children(id).len() ==> #[trigger] n.children(id)[i] < n.at.len(),
        n.children(id).len() > 0 ==> holder(n, id),
{
    if id < n.at.len() {
        assert(node_ok(n, id as int));
        let s = n.children(id);
        assert forall|i: int| 0 <= i < s.len() implies copied_data(n, #[trigger] s[i]) && s[i] < n.at.len() by {
            assert(node_ok(n, s[i] as int));
        }
    }
}

/// What copying ends with: an extension, larger by what it says.
spec fn grown_by_copies(b: Builder, c: Builder) -> bool {
    &&& extends(b.nodes, c.nodes)
    &&& c.nodes.size + b.selects.copied == b.nodes.size + c.selects.copied
    &&& b.selects.copied <= c.selects.copied
}

proof fn lemma_copies_grown(a: Builder, b: Builder, c: Builder)
    requires
        grown_by_copies(a, b),
        grown_by_copies(b, c),
    ensures
        grown_by_copies(a, c),
{
    lemma_extends_trans(a.nodes, b.nodes, c.nodes);
}

proof fn lemma_grown_self(b: Builder)
    requires
        linked(b.nodes),
        sized(b.nodes),
    ensures
        grown_by_copies(b, b),
{
}

proof fn lemma_single(b: Builder, id: nat, parent: nat)
    requires
        linked(b.nodes),
        sized(b.nodes),
        id < b.nodes.at.len(),
        copied_data(b.nodes, id),
        holder(b.nodes, parent),
    ensures
        ({
            let c = b.copy_single(id, parent);
            let new = b.nodes.at.len();
            &&& grown_by_copies(b, c)
            &&& new < c.nodes.at.len()
            &&& holder(b.nodes, id) ==> holder(c.nodes, new)
            &&& b.nodes.element(id) matches Some(Element { content: Some(_), .. }) ==> holder(c.nodes, new + 1)
        }),
{
    let n = b.nodes;
    let new = n.at.len();
    let data = n.at[id as int].data;
    assert(node_ok(n, id as int));
    let k = match data {
        NodeData::Element(e) if e.content is Some => n.create(
            NodeData::Element(Element { content: Some(new + 1), ..e }),
        ).create(NodeData::Fragment { host: new }),
        _ => n.create(data),
    };
    let l = Location { parent, before: None };
    match data {
        NodeData::Element(e) if e.content is Some => {
            let d = NodeData::Element(Element { content: Some(new + 1), ..e });
            lemma_create_template(n, Element { content: Some(new + 1), ..e });
            lemma_create_sized(n, d);
            lemma_create_sized(n.create(d), NodeData::Fragment { host: new });
        },
        _ => {
            lemma_create(n, data);
            lemma_create_sized(n, data);
        },
    }
    assert(linked(k) && sized(k));
    assert(k.at[new as int].parent is None);
    assert(holder(k, parent)) by {
        assert(k.at[parent as int] == n.at[parent as int]);
    }
    lemma_insert(k, new, l);
    lemma_insert_sized(k, new, l);
    let m = k.insert(new, l);
    assert(b.copy_single(id, parent).nodes == m);
    assert forall|i: int| 0 <= i < n.at.len() implies (#[trigger] m.at[i]).data == n.at[i].data && m.at[i].parent
        == n.at[i].parent by {
        assert(k.at[i] == n.at[i]);
        assert(m.at[i].data == k.at[i].data);
    }
    assert forall|i: int| n.at.len() <= i < m.at.len() implies (#[trigger] m.up(i as nat) matches Some(p) ==> p < i) by {
        assert(m.at[i].data == k.at[i].data);
        if i == new {
            assert(m.at[i].parent == Some(parent));
        } else {
            assert(k.at[i].data == NodeData::Fragment { host: new });
        }
    }
    assert(m.at[new as int].data == k.at[new as int].data);
}

proof fn lemma_node(b: Builder, id: nat, parent: nat, n: nat, exclude: bool)
    requires
        linked(b.nodes),
        sized(b.nodes),
        id < b.nodes.at.len(),
        copied_data(b.nodes, id),
        holder(b.nodes, parent),
    ensures
        grown_by_copies(b, b.copy_node(id, parent, n, exclude)),
    decreases n, 0nat,
{
    lemma_grown_self(b);
    if n > 0 {
        let new = b.nodes.at.len();
        let c = b.copy_single(id, parent);
        lemma_single(b, id, parent);
        let d = match b.nodes.element(id) {
            Some(Element { content: Some(x), .. }) => {
                let s = b.nodes.children(x);
                lemma_children_copied(b.nodes, x);
                lemma_all_copied(b.nodes, c.nodes, s);
                lemma_nodes(c, s, s.len(), new + 1, (n - 1) as nat, false);
                let d = c.copy_nodes(s, s.len(), new + 1, (n - 1) as nat, false);
                lemma_copies_grown(b, c, d);
                d
            },
            _ => c,
        };
        let s = b.nodes.children(id);
        let e = d.copy_nodes(s, s.len(), new, (n - 1) as nat, exclude);
        lemma_children_copied(b.nodes, id);
        lemma_all_copied(b.nodes, d.nodes, s);
        if s.len() > 0 {
            assert(d.nodes.at[new as int].data == c.nodes.at[new as int].data) by {
                if d != c {
                    lemma_kept_data(b, c, d, new);
                }
            }
            lemma_nodes(d, s, s.len(), new, (n - 1) as nat, exclude);
            lemma_copies_grown(b, d, e);
        }
    }
}

proof fn lemma_kept_data(b: Builder, c: Builder, d: Builder, x: nat)
    requires
        d == c || grown_by_copies(c, d),
        x < c.nodes.at.len(),
    ensures
        d.nodes.at[x as int].data == c.nodes.at[x as int].data,
{
}

proof fn lemma_nodes(b: Builder, s: Seq<nat>, k: nat, parent: nat, n: nat, exclude: bool)
    requires
        linked(b.nodes),
        sized(b.nodes),
        all_copied(b.nodes, s),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < b.nodes.at.len(),
        holder(b.nodes, parent),
    ensures
        grown_by_copies(b, b.copy_nodes(s, k, parent, n, exclude)),
    decreases n, k,
{
    lemma_grown_self(b);
    if k > 0 && k <= s.len() {
        lemma_nodes(b, s, (k - 1) as nat, parent, n, exclude);
        let c = b.copy_nodes(s, (k - 1) as nat, parent, n, exclude);
        if !(exclude && excluded(c.nodes, s[k - 1])) && n > 0 {
            lemma_all_copied(b.nodes, c.nodes, s);
            assert(copied_data(c.nodes, s[k - 1]));
            assert(c.nodes.at[parent as int].data == b.nodes.at[parent as int].data);
            lemma_node(c, s[k - 1], parent, n, exclude);
            lemma_copies_grown(b, c, c.copy_node(s[k - 1], parent, n, exclude));
        }
    }
}

/// Every option found is an `option` element.
proof fn lemma_options(n: Nodes, select: nat, todo: Seq<nat>, k: nat)
    ensures
        forall|i: int|
            0 <= i < n.options_from(select, todo, k).len() ==> n.is_html(
                #[trigger] n.options_from(select, todo, k)[i],
                names(seq!["option"]),
            ),
    decreases k,
{
    if k > 0 && todo.len() > 0 {
        let rest = todo.subrange(1, todo.len() as int);
        let next = if n.closed_to_options(todo[0], select) {
            rest
        } else {
            n.children(todo[0]) + rest
        };
        lemma_options(n, select, next, (k - 1) as nat);
        let t = n.options_from(select, next, (k - 1) as nat);
        let s = n.options_from(select, todo, k);
        assert forall|i: int| 0 <= i < s.len() implies n.is_html(#[trigger] s[i], names(seq!["option"])) by {
            if n.is_html(todo[0], names(seq!["option"])) {
                assert(s =~= seq![todo[0]] + t);
                if i > 0 {
                    assert(s[i] == t[i - 1]);
                }
            } else {
                assert(s =~= t);
            }
        }
    }
}

proof fn lemma_first_selected(n: Nodes, s: Seq<nat>, i: nat, selected: Set<nat>)
    ensures
        n.first_selected(s, i, selected) matches Some(x) ==> s.contains(x),
    decreases s.len() - i,
{
    if i < s.len() {
        if !selected.contains(s[i as int]) {
            lemma_first_selected(n, s, i + 1, selected);
        }
    }
}

/// An `option` or a `selectedcontent` can have children.
proof fn lemma_html_holder(n: Nodes, x: nat, name: &'static str)
    requires
        linked(n),
        n.is_html(x, names(seq![name])),
        name == "option" || name == "selectedcontent",
    ensures
        holder(n, x),
        copied_data(n, x),
        x < n.at.len(),
{
    lemma_holder(n, x as int);
    let e = n.element(x)->Some_0;
    reveal_strlit("option");
    reveal_strlit("selectedcontent");
    reveal_strlit("template");
    assert(names(seq![name]) =~= seq![str(name)]);
    assert(names(seq!["template"]) =~= seq![str("template")]);
    assert(e.name.len() == 6 || e.name.len() == 15);
    assert(str("template").len() == 8);
}

proof fn lemma_opts(b: Builder, s: Seq<nat>, k: nat, parent: nat)
    requires
        linked(b.nodes),
        sized(b.nodes),
        holder(b.nodes, parent),
        forall|i: int| 0 <= i < s.len() ==> b.nodes.is_html(#[trigger] s[i], names(seq!["option"])),
    ensures
        grown_by_copies(b, b.copy_options(s, k, parent)),
    decreases k,
{
    lemma_grown_self(b);
    if k > 0 && k <= s.len() {
        lemma_opts(b, s, (k - 1) as nat, parent);
        let c = b.copy_options(s, (k - 1) as nat, parent);
        let id = s[k - 1];
        let new = c.nodes.at.len();
        assert(b.nodes.is_html(s[k - 1], names(seq!["option"])));
        assert(c.nodes.at[id as int].data == b.nodes.at[id as int].data);
        assert(c.nodes.at[parent as int].data == b.nodes.at[parent as int].data);
        lemma_html_holder(c.nodes, id, "option");
        let d = c.copy_single(id, parent);
        lemma_single(c, id, parent);
        lemma_copies_grown(b, c, d);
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
        lemma_children_copied(e.nodes, id);
        lemma_nodes(e, t, t.len(), new, e.nodes.at.len(), true);
        assert(grown_by_copies(d, e.copy_children(id, new)));
        lemma_copies_grown(b, d, e.copy_children(id, new));
    }
}

/// Filling a `selectedcontent` element.
proof fn lemma_refill_spread(b: Builder, id: nat, select: nat)
    requires
        b.nodes.is_html(id, names(seq!["selectedcontent"])),
    ensures
        spread(b, b.refill(id, select)),
{
    lemma_spread_same(b, b);
    if b.nodes.size <= b.most {
        let k = b.nodes.children(id).len();
        let c = Builder { nodes: b.nodes.remove_between(id, 0, k), ..b.turn() };
        let r = b.refill(id, select);
        if linked(b.nodes) && sized(b.nodes) {
            lemma_remove_between(b.nodes, id, 0, k);
            lemma_remove_between_sized(b.nodes, id, 0, k);
            assert(c.nodes.at[id as int].data == b.nodes.at[id as int].data);
            lemma_html_holder(c.nodes, id, "selectedcontent");
            let s = c.nodes.options(select);
            lemma_options(c.nodes, select, c.nodes.children(select), c.nodes.at.len());
            lemma_grown_self(c);
            if c.nodes.multiple(select) {
                lemma_opts(c, s, s.len(), id);
            } else if let Some(option) = c.nodes.first_selected(s, 0, c.selects.selected) {
                lemma_first_selected(c.nodes, s, 0, c.selects.selected);
                let t = c.nodes.children(option);
                lemma_children_copied(c.nodes, option);
                lemma_nodes(c, t, t.len(), id, c.nodes.at.len(), true);
            }
            assert(grown_by_copies(c, r));
            lemma_taken_spreads(b.nodes, c.nodes);
            lemma_extends_spreads(c.nodes, r.nodes);
            lemma_spreads_trans(b.nodes, c.nodes, r.nodes);
        } else {
            lemma_taken_spreads(b.nodes, r.nodes);
        }
        lemma_refill_size(b, id, select);
        assert(paid(r.nodes, r.selects.copied)) by {
            reveal(paid);
            crate::interp::copies::lemma_refill(b, id, select);
            crate::interp::copies::lemma_copies(b.nodes, r.nodes);
            assert(kind(r.nodes, id) == kind(b.nodes, id));
            assert(r.nodes.is_html(id, names(seq!["selectedcontent"])));
        }
    }
}

// The sizes, which need no tree.

spec fn level(b: Builder, c: Builder) -> bool {
    &&& c.nodes.size + b.selects.copied == b.nodes.size + c.selects.copied
    &&& b.selects.copied <= c.selects.copied
}

proof fn lemma_node_size(b: Builder, id: nat, parent: nat, n: nat, exclude: bool)
    ensures
        level(b, b.copy_node(id, parent, n, exclude)),
    decreases n, 0nat,
{
    if n > 0 {
        let new = b.nodes.at.len();
        let c = b.copy_single(id, parent);
        let d = match b.nodes.element(id) {
            Some(Element { content: Some(x), .. }) => {
                let s = b.nodes.children(x);
                lemma_nodes_size(c, s, s.len(), new + 1, (n - 1) as nat, false);
                c.copy_nodes(s, s.len(), new + 1, (n - 1) as nat, false)
            },
            _ => c,
        };
        let s = b.nodes.children(id);
        lemma_nodes_size(d, s, s.len(), new, (n - 1) as nat, exclude);
    }
}

proof fn lemma_nodes_size(b: Builder, s: Seq<nat>, k: nat, parent: nat, n: nat, exclude: bool)
    ensures
        level(b, b.copy_nodes(s, k, parent, n, exclude)),
    decreases n, k,
{
    if k > 0 && k <= s.len() {
        lemma_nodes_size(b, s, (k - 1) as nat, parent, n, exclude);
        if n > 0 {
            lemma_node_size(b.copy_nodes(s, (k - 1) as nat, parent, n, exclude), s[k - 1], parent, n, exclude);
        }
    }
}

proof fn lemma_single_size(b: Builder, id: nat, parent: nat)
    ensures
        level(b, b.copy_single(id, parent)),
{
}

proof fn lemma_opts_size(b: Builder, s: Seq<nat>, k: nat, parent: nat)
    ensures
        level(b, b.copy_options(s, k, parent)),
    decreases k,
{
    hide(Builder::copy_single);
    if k > 0 && k <= s.len() {
        lemma_opts_size(b, s, (k - 1) as nat, parent);
        let c = b.copy_options(s, (k - 1) as nat, parent);
        let id = s[k - 1];
        let new = c.nodes.at.len();
        let d = c.copy_single(id, parent);
        assert(level(c, d)) by {
            lemma_single_size(c, id, parent);
        }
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
        lemma_nodes_size(e, t, t.len(), new, e.nodes.at.len(), true);
    }
}

proof fn lemma_clear_size(n: Nodes, s: Seq<nat>, k: nat)
    ensures
        n.clear_parents(s, k).size == n.size,
    decreases k,
{
    if k > 0 && k <= s.len() {
        lemma_clear_size(n, s, (k - 1) as nat);
    }
}

proof fn lemma_refill_size(b: Builder, id: nat, select: nat)
    ensures
        level(b, b.refill(id, select)),
{
    if b.nodes.size <= b.most {
        let k = b.nodes.children(id).len();
        let c = Builder { nodes: b.nodes.remove_between(id, 0, k), ..b.turn() };
        let gone = b.nodes.children(id).subrange(0, k as int);
        lemma_clear_size(b.nodes, gone, gone.len());
        let s = c.nodes.options(select);
        lemma_opts_size(c, s, s.len(), id);
        if let Some(option) = c.nodes.first_selected(s, 0, c.selects.selected) {
            let t = c.nodes.children(option);
            lemma_nodes_size(c, t, t.len(), id, c.nodes.at.len(), true);
        }
    }
}

// Updates.

proof fn lemma_enabled(n: Nodes, s: Seq<nat>, k: nat)
    ensures
        forall|i: int|
            0 <= i < n.enabled(s, k).len() ==> n.is_html(#[trigger] n.enabled(s, k)[i], names(seq!["selectedcontent"])),
    decreases k,
{
    if k > 0 && k <= s.len() {
        lemma_enabled(n, s, (k - 1) as nat);
        let t = n.enabled(s, (k - 1) as nat);
        let r = n.enabled(s, k);
        assert forall|i: int| 0 <= i < r.len() implies n.is_html(#[trigger] r[i], names(seq!["selectedcontent"])) by {
            if i < t.len() {
                assert(r[i] == t[i]);
            }
        }
    }
}

proof fn lemma_refill_each_spread(b: Builder, s: Seq<nat>, k: nat, select: nat)
    requires
        forall|i: int| 0 <= i < s.len() ==> b.nodes.is_html(#[trigger] s[i], names(seq!["selectedcontent"])),
    ensures
        spread(b, b.refill_each(s, k, select)),
        grows(b.nodes, b.refill_each(s, k, select).nodes),
    decreases k,
{
    lemma_spread_same(b, b);
    if k > 0 && k <= s.len() {
        lemma_refill_each_spread(b, s, (k - 1) as nat, select);
        let c = b.refill_each(s, (k - 1) as nat, select);
        assert(b.nodes.is_html(s[k - 1], names(seq!["selectedcontent"])));
        assert(kind(c.nodes, s[k - 1]) == kind(b.nodes, s[k - 1]));
        lemma_refill_spread(c, s[k - 1], select);
        let d = c.refill(s[k - 1], select);
        lemma_spread_trans(b, c, d);
        crate::interp::copies::lemma_refill(c, s[k - 1], select);
        crate::interp::copies::lemma_copies(c.nodes, d.nodes);
        crate::interp::stack::lemma_grows_trans(b.nodes, c.nodes, d.nodes);
    }
}

proof fn lemma_update_spread(b: Builder, select: nat)
    ensures
        spread(b, b.update(select)),
{
    let c = b.not_pending(select).turn();
    lemma_spread_same(b, c);
    if !(c.nodes.multiple(select) && c.is_open(select)) {
        let t = c.nodes.descendants(c.nodes.children(select), c.nodes.at.len());
        lemma_enabled(c.nodes, t, t.len());
        let s = c.nodes.contents_of(select);
        lemma_refill_each_spread(c, s, s.len(), select);
        lemma_spread_trans(b, c, c.refill_each(s, s.len(), select));
    }
}

proof fn lemma_perform_first_spread(b: Builder, n: nat)
    ensures
        spread(b, b.perform_first(n)),
    decreases n,
{
    lemma_spread_same(b, b);
    if n > 0 && n <= b.selects.queue.len() {
        lemma_perform_first_spread(b, (n - 1) as nat);
        let c = b.perform_first((n - 1) as nat);
        let select = b.selects.queue[n - 1];
        if c.selects.pending.contains(select) {
            lemma_update_spread(c, select);
            lemma_spread_trans(b, c, c.update(select));
        }
    }
}

pub proof fn lemma_checkpoint_spread(b: Builder)
    ensures
        spread(b, b.checkpoint()),
{
    reveal(Builder::checkpoint);
    lemma_spread_same(b, b);
    lemma_perform_first_spread(b, b.selects.queue.len());
}

pub proof fn lemma_finish_spread(b: Builder, id: nat)
    ensures
        spread(b, b.finish(id)),
{
    reveal(Builder::finish);
    lemma_spread_same(b, b);
    lemma_spread_same(b, b.turn());
    if let Some(select) = b.nodes.nearest_select(id) {
        lemma_update_spread(b.turn(), select);
        lemma_spread_trans(b, b.turn(), b.turn().update(select));
    }
    lemma_update_spread(b, id);
}

proof fn lemma_connection_spread(b: Builder, s: Seq<nat>, n: nat)
    ensures
        spread(b, b.connection_steps(s, n)),
    decreases n,
{
    lemma_spread_same(b, b);
    if n > 0 && n <= s.len() {
        lemma_connection_spread(b, s, (n - 1) as nat);
        let c = b.connection_steps(s, (n - 1) as nat);
        lemma_spread_same(c, c.turn());
        lemma_spread_trans(b, c, c.turn());
        let id = s[n - 1];
        let c = if c.nodes.is_html(id, names(seq!["option", "selectedcontent"])) {
            c.turn()
        } else {
            c
        };
        if let Some(select) = c.nodes.nearest_select(id) {
            lemma_update_spread(c, select);
            lemma_spread_trans(b, c, c.update(select));
        }
        if let Some(select) = c.nodes.reflected(id).0 {
            lemma_update_spread(c, select);
            lemma_spread_trans(b, c, c.update(select));
        }
    }
}

/// What inserting a node does beyond putting it there.
pub proof fn lemma_insert_spread(b: Builder, id: nat, l: Location)
    ensures
        spread(Builder { nodes: b.nodes.insert(id, l), ..b }, b.insert_node(id, l)),
{
    reveal(Builder::insert_node);
    let c = Builder { nodes: b.nodes.insert(id, l), ..b };
    let s = c.nodes.descendants(seq![id], c.nodes.at.len());
    crate::interp::copies::lemma_insertion_steps(c, b.nodes, s, s.len());
    let d = c.insertion_steps(b.nodes, s, s.len());
    lemma_spread_same(c, d);
    lemma_connection_spread(d, s, s.len());
    lemma_spread_trans(c, d, d.connection_steps(s, s.len()));
}

} // verus!
