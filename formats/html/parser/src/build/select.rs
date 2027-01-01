//! Copying into `<selectedcontent>`, and what happens to options when nodes move or are closed: the methods of
//! `pruvo_html_spec::select` that change the tree builder.
//!
//! **The cost.** Each of the spec's turns pays for a few looks at the whole tree ([`Bld::turn`]), and each copied
//! node for itself, because the tree gets larger by it. What is left comes back to the caller, who pays for it
//! as for any other step.

use super::insert::starts_selected;
#[cfg(verus_only)]
use super::insert::{element_size, lemma_leaf, roomy};
use super::ops::marker_of;
use super::*;
#[cfg(verus_only)]
use crate::cuts::*;
#[cfg(verus_only)]
use crate::kin::rehung;
#[cfg(verus_only)]
use crate::select::{capped, lemma_set, lemma_set_update, moved, queued, set_of};
use pruvo_html_spec::builder::Builder;
#[cfg(verus_only)]
use pruvo_html_spec::document::{pop_all, the_end};
#[cfg(verus_only)]
use pruvo_html_spec::interp::copies;
#[cfg(verus_only)]
use pruvo_html_spec::interp::frame_select::*;
#[cfg(verus_only)]
use pruvo_html_spec::interp::kin::*;
#[cfg(verus_only)]
use pruvo_html_spec::select::{Selects, excluded};
use pruvo_html_spec::tree::Nodes;
#[cfg(verus_only)]
use pruvo_html_spec::tree::value;

verus! {

/// `b` came from `a` by copying, or by choosing options.
pub(super) open spec fn copying(a: Bld, b: Bld) -> bool {
    &&& moving(a, b)
    &&& b.selects.v().queue == a.selects.v().queue
}

/// The same when updates may be queued too.
pub(super) open spec fn moving(a: Bld, b: Bld) -> bool {
    &&& treed(a, b)
    &&& b.selects.turns@ >= a.selects.turns@
    &&& forall|x: nat| x < a.nodes.at@.len() ==> #[trigger] loose(b.nodes.v(), x) == loose(a.nodes.v(), x)
}

/// The node `x` is not the contents of a template, so that it can be in another.
pub(super) open spec fn loose(n: Nodes, x: nat) -> bool {
    x < n.at.len() && !(n.at[x as int].data is Fragment)
}

/// Nodes that can be copied.
pub(super) open spec fn all_loose(n: Nodes, s: Seq<usize>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> loose(n, #[trigger] s[i] as nat)
}

proof fn lemma_loose_children(n: Nodes, id: nat, s: Seq<usize>)
    requires
        forest(n),
        ids(s) == n.children(id),
    ensures
        all_loose(n, s),
{
    lemma_family(n, id);
    assert forall|i: int| 0 <= i < s.len() implies loose(n, #[trigger] s[i] as nat) by {
        assert(ids(s)[i] == s[i] as nat);
        lemma_family(n, s[i] as nat);
    }
}

proof fn lemma_loose_kept(a: Bld, b: Bld, s: Seq<usize>)
    requires
        copying(a, b),
        all_loose(a.nodes.v(), s),
    ensures
        all_loose(b.nodes.v(), s),
{
    assert forall|i: int| 0 <= i < s.len() implies loose(b.nodes.v(), #[trigger] s[i] as nat) by {
        assert(loose(a.nodes.v(), s[i] as nat));
    }
}

/// Nodes were added.
proof fn lemma_copying_made(a: Bld, b: Bld)
    requires
        treed(a, b),
        b.v().selects.queue == a.v().selects.queue,
        b.v().selects.turns == a.v().selects.turns,
        forall|x: int| 0 <= x < a.v().nodes.at.len() ==> #[trigger] b.v().nodes.at[x] == a.v().nodes.at[x],
    ensures
        copying(a, b),
{
    a.lemma_same_nodes();
    b.lemma_same_nodes();
    assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] loose(b.nodes.v(), x) == loose(a.nodes.v(), x) by {
        assert(b.v().nodes.at[x as int] == a.v().nodes.at[x as int]);
    }
}

/// The spec's `copy_single` before the copy is in the tree.
pub(super) open spec fn alone(v: Builder, id: nat) -> Builder {
    let new = v.nodes.at.len();
    let data = v.nodes.at[id as int].data;
    Builder {
        nodes: match data {
            NodeData::Element(e) if e.content is Some => v.nodes.create(
                NodeData::Element(Element { content: Some(new + 1), ..e }),
            ).create(NodeData::Fragment { host: new }),
            _ => v.nodes.create(data),
        },
        selects: Selects {
            selected: match data {
                NodeData::Element(e) => v.selects.created(e, new).selected,
                _ => v.selects.selected,
            },
            ..v.selects
        },
        ..v
    }
}

/// What it gives, for the rest of the copy.
proof fn lemma_alone_there(a: Bld, b: Bld, id: nat)
    requires
        a.apart(),
        b.v() == alone(a.v(), id),
        loose(a.nodes.v(), id),
    ensures
        ({
            let new = a.nodes.at@.len();
            let n = b.nodes.v();
            &&& new < b.nodes.at@.len()
            &&& n.parent(new as nat) is None
            &&& n.children(new as nat).len() == 0
            &&& loose(n, new as nat)
            &&& n == b.v().nodes
            &&& n.size > a.v().nodes.size
            &&& a.nodes.v().element(id) matches Some(e) ==> (e.content is Some ==> b.nodes.at@.len() == new + 2)
            &&& forall|s: Seq<Seq<u32>>| n.is_html(new as nat, s) == a.nodes.v().is_html(id, s)
        }),
{
    a.lemma_same_nodes();
    b.lemma_same_nodes();
}

proof fn lemma_linked_size(b: Bld, c: Bld, id: nat, parent: nat)
    requires
        c.v() == (Builder { nodes: b.v().nodes.insert(id, Location { parent, before: None }), ..b.v() }),
    ensures
        c.nodes.full@ == b.v().nodes.size,
{
    b.lemma_same_nodes();
    c.lemma_same_nodes();
}

/// The copy is in the tree, and is counted.
proof fn lemma_copy_linked(a: Bld, b: Bld, c: Bld, d: Bld, id: nat, parent: nat)
    requires
        a.apart(),
        loose(a.nodes.v(), id),
        b.v() == alone(a.v(), id),
        copying(a, b),
        c.v() == (Builder { nodes: b.v().nodes.insert(a.nodes.at@.len(), Location { parent, before: None }), ..b.v() }),
        treed(b, c),
        c.selects == b.selects,
        d.apart(),
        d.unit() == c.unit(),
        d == (Bld { selects: SelectsX { copied: d.selects.copied, ..c.selects }, ..c }),
        d.selects.copied@ == c.selects.copied@ + (c.nodes.full@ - a.nodes.full@),
    ensures
        copying(a, d),
        d.v().option_joins(a.nodes.at@.len()) == a.v().copy_single(id, parent),
        a.nodes.at@.len() < d.nodes.at@.len(),
        forall|s: Seq<Seq<u32>>| d.nodes.v().is_html(a.nodes.at@.len(), s) == a.nodes.v().is_html(id, s),
{
    hide(Builder::option_joins);
    a.lemma_same_nodes();
    b.lemma_same_nodes();
    c.lemma_same_nodes();
    let (n, m) = (b.nodes.v(), c.nodes.v());
    assert forall|x: int| 0 <= x < n.at.len() implies #[trigger] m.at[x].data == n.at[x].data by {}
    assert(m.size == n.size);
    assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] d.nodes.v().element(x) == a.nodes.v().element(x) by {
        assert(n.element(x) == a.nodes.v().element(x));
        assert(m.at[x as int].data == n.at[x as int].data);
    }
    assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] loose(d.nodes.v(), x) == loose(a.nodes.v(), x) by {
        assert(loose(n, x) == loose(a.nodes.v(), x));
        assert(m.at[x as int].data == n.at[x as int].data);
    }
    assert(m.at[a.nodes.at@.len() as int].data == n.at[a.nodes.at@.len() as int].data);
}

/// Only which options are chosen, and what waits, changed.
proof fn lemma_chosen(a: Bld, b: Bld)
    requires
        a.apart(),
        b == (Bld { selects: b.selects, ..a }),
        b.selects.inv(a.nodes.at@.len()),
        b.selects.turns == a.selects.turns,
    ensures
        b.apart(),
        b.unit() == a.unit(),
        b.credit() == a.credit(),
        b.v() == (Builder { selects: b.selects.v(), ..a.v() }),
        treed(a, b),
{
}

// The rest of a loop that copies.

/// The spec's `copy_nodes`, for the nodes of `s` from the place `i` on.
pub(super) open spec fn copy_rest(b: Builder, s: Seq<nat>, i: nat, parent: nat, n: nat, exclude: bool) -> Builder
    decreases s.len() - i,
{
    if i >= s.len() {
        b
    } else {
        let c = if exclude && excluded(b.nodes, s[i as int]) {
            b.turn()
        } else {
            b.copy_node(s[i as int], parent, n, exclude)
        };
        copy_rest(c, s, i + 1, parent, n, exclude)
    }
}

proof fn lemma_rest_from(b: Builder, s: Seq<nat>, i: nat, parent: nat, n: nat, exclude: bool)
    requires
        i <= s.len(),
    ensures
        copy_rest(b.copy_nodes(s, i, parent, n, exclude), s, i, parent, n, exclude) == b.copy_nodes(
            s,
            s.len(),
            parent,
            n,
            exclude,
        ),
    decreases s.len() - i,
{
    hide(excluded);
    if i < s.len() {
        lemma_rest_from(b, s, i + 1, parent, n, exclude);
        let c = b.copy_nodes(s, i, parent, n, exclude);
        assert(b.copy_nodes(s, i + 1, parent, n, exclude) == if exclude && excluded(c.nodes, s[i as int]) {
            c.turn()
        } else {
            c.copy_node(s[i as int], parent, n, exclude)
        });
    }
}

proof fn lemma_rest(b: Builder, s: Seq<nat>, parent: nat, n: nat, exclude: bool)
    ensures
        copy_rest(b, s, 0, parent, n, exclude) == b.copy_nodes(s, s.len(), parent, n, exclude),
{
    lemma_rest_from(b, s, 0, parent, n, exclude);
}

/// The tree does not get smaller.
proof fn lemma_rest_size(b: Builder, s: Seq<nat>, i: nat, parent: nat, n: nat, exclude: bool)
    ensures
        copy_rest(b, s, i, parent, n, exclude).nodes.size >= b.nodes.size,
    decreases s.len() - i,
{
    hide(Builder::copy_node);
    hide(excluded);
    if i < s.len() {
        let c = if exclude && excluded(b.nodes, s[i as int]) {
            b.turn()
        } else {
            b.copy_node(s[i as int], parent, n, exclude)
        };
        st_copy_node(b, s[i as int], parent, n, exclude);
        lemma_rest_size(c, s, i + 1, parent, n, exclude);
    }
}

/// Nodes that wait to be copied: those of `list` from the place `next` on.
pub(super) struct FrameX {
    pub list: Vec<usize>,
    pub next: usize,
    pub parent: usize,
    pub depth: usize,
    pub exclude: bool,
}

pub(super) open spec fn frame_rest(b: Builder, f: FrameX) -> Builder {
    copy_rest(b, ids(f.list@), f.next as nat, f.parent as nat, f.depth as nat, f.exclude)
}

pub(super) open spec fn frames_rest(b: Builder, s: Seq<FrameX>) -> Builder
    decreases s.len(),
{
    if s.len() == 0 {
        b
    } else {
        frames_rest(frame_rest(b, s.last()), s.drop_last())
    }
}

proof fn lemma_frames_size(b: Builder, s: Seq<FrameX>)
    ensures
        frames_rest(b, s).nodes.size >= b.nodes.size,
    decreases s.len(),
{
    if s.len() > 0 {
        let f = s.last();
        lemma_rest_size(b, ids(f.list@), f.next as nat, f.parent as nat, f.depth as nat, f.exclude);
        lemma_frames_size(frame_rest(b, f), s.drop_last());
    }
}

proof fn lemma_frames_push(b: Builder, s: Seq<FrameX>, f: FrameX)
    ensures
        frames_rest(b, s.push(f)) == frames_rest(frame_rest(b, f), s),
{
    assert(s.push(f).drop_last() =~= s);
}

spec fn frame_ok(b: Bld, f: FrameX) -> bool {
    &&& f.next <= f.list@.len()
    &&& f.parent < b.nodes.at@.len()
    &&& all_loose(b.nodes.v(), f.list@)
}

spec fn frames_ok(b: Bld, s: Seq<FrameX>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> frame_ok(b, #[trigger] s[i])
}

proof fn lemma_frames_kept(a: Bld, b: Bld, s: Seq<FrameX>)
    requires
        copying(a, b),
        frames_ok(a, s),
    ensures
        frames_ok(b, s),
{
    assert forall|i: int| 0 <= i < s.len() implies frame_ok(b, #[trigger] s[i]) by {
        assert(frame_ok(a, s[i]));
        lemma_loose_kept(a, b, s[i].list@);
    }
}

proof fn lemma_frame_done(b: Builder, f: FrameX)
    requires
        f.next >= f.list@.len(),
    ensures
        frame_rest(b, f) == b,
{
}

/// The node before the place of a frame is its next one, or is left out.
proof fn lemma_frame_step(b: Builder, f: FrameX)
    requires
        1 <= f.next <= f.list@.len(),
    ensures
        ({
            let id = f.list@[f.next - 1] as nat;
            frame_rest(b, FrameX { next: (f.next - 1) as usize, ..f }) == frame_rest(
                if f.exclude && excluded(b.nodes, id) || f.depth == 0 {
                    b.turn()
                } else {
                    b.copy_node(id, f.parent as nat, f.depth as nat, f.exclude)
                },
                f,
            )
        }),
{
    hide(excluded);
    hide(Builder::copy_single);
    assert(ids(f.list@)[f.next - 1] == f.list@[f.next - 1] as nat);
}

/// One node with what is in it, as two frames.
proof fn lemma_copy_node(b: Builder, id: nat, parent: nat, n: nat, exclude: bool)
    requires
        n > 0,
    ensures
        ({
            let new = b.nodes.at.len();
            let c = b.copy_single(id, parent);
            let c = match b.nodes.element(id) {
                Some(Element { content: Some(x), .. }) => copy_rest(c, b.nodes.children(x), 0, new + 1, (n - 1) as nat, false),
                _ => c,
            };
            b.copy_node(id, parent, n, exclude) == copy_rest(c, b.nodes.children(id), 0, new, (n - 1) as nat, exclude)
        }),
{
    hide(Builder::copy_single);
    let new = b.nodes.at.len();
    let c = b.copy_single(id, parent);
    let m = (n - 1) as nat;
    let d = match b.nodes.element(id) {
        Some(Element { content: Some(x), .. }) => {
            lemma_rest(c, b.nodes.children(x), new + 1, m, false);
            copy_rest(c, b.nodes.children(x), 0, new + 1, m, false)
        },
        _ => c,
    };
    lemma_rest(d, b.nodes.children(id), new, m, exclude);
}

// The steps for nodes that come or go, one by one.

/// One of the spec's `insertion_steps`.
spec fn insertion_step(b: Builder, before: Nodes, id: nat) -> Builder {
    let b = if b.nodes.is_html(id, names(seq!["option", "selectedcontent"])) {
        b.turn()
    } else {
        b
    };
    if b.nodes.is_html(id, names(seq!["option"])) {
        match b.nodes.nearest_select(id) {
            Some(select) if before.nearest_select(id) is None => b.option_moved(b.nodes, id, select, b.connected(id)),
            _ => b,
        }
    } else if b.nodes.is_html(id, names(seq!["selectedcontent"])) && b.connected(id) {
        match b.nodes.reflected(id) {
            (Some(select), false) => b.queue_update(b.nodes, select),
            _ => b,
        }
    } else {
        b
    }
}

proof fn lemma_insertion_next(b: Builder, before: Nodes, s: Seq<nat>, i: nat)
    requires
        i < s.len(),
    ensures
        b.insertion_steps(before, s, i + 1) == insertion_step(b.insertion_steps(before, s, i), before, s[i as int]),
{
    hide(Builder::option_moved);
    hide(Builder::queue_update);
    hide(Nodes::nearest_select);
    hide(Nodes::reflected);
}

proof fn lemma_connection_none(b: Builder, s: Seq<nat>)
    ensures
        b.connection_steps(s, 0) == b,
{
}

proof fn lemma_connection_next(b: Builder, s: Seq<nat>, i: nat)
    requires
        i < s.len(),
    ensures
        b.connection_steps(s, i + 1) == connection_step(b.connection_steps(s, i), s[i as int]),
{
    hide(Builder::perform);
    hide(Nodes::nearest_select);
    hide(Nodes::reflected);
}

proof fn lemma_perform_next(b: Builder, i: nat)
    requires
        i < b.selects.queue.len(),
    ensures
        b.perform_first(i + 1) == b.perform_first(i).perform(b.selects.queue[i as int]),
{
    hide(Builder::perform);
}

/// One of the spec's `connection_steps`.
spec fn connection_step(b: Builder, id: nat) -> Builder {
    let b = if b.nodes.is_html(id, names(seq!["option", "selectedcontent"])) {
        b.turn()
    } else {
        b
    };
    if b.nodes.is_html(id, names(seq!["option"])) && b.connected(id) {
        match b.nodes.nearest_select(id) {
            Some(select) if !b.nodes.multiple(select) => b.perform(select),
            _ => b,
        }
    } else if b.nodes.is_html(id, names(seq!["selectedcontent"])) && b.connected(id) {
        match b.nodes.reflected(id).0 {
            Some(select) => b.perform(select),
            None => b,
        }
    } else {
        b
    }
}

/// One of the spec's `removing_steps`.
spec fn removing_step(b: Builder, before: Nodes, after: Nodes, id: nat) -> Builder {
    if b.nodes.is_html(id, names(seq!["option"])) {
        match before.nearest_select(id) {
            Some(select) if after.nearest_select(id) is None => b.turn().option_moved(after, id, select, true),
            _ => b.turn(),
        }
    } else {
        b
    }
}

/// What `left` and `move_turn` do is a removing step.
proof fn lemma_removing_step(t: Nodes, v: Builder, before: Nodes, id: nat, left: Option<nat>, w: Builder)
    requires
        forall|y: nat| #[trigger] t.element(y) == v.nodes.element(y),
        v.nodes.is_html(id, names(seq!["option"])),
        left == if v.nodes.nearest_select(id) is None {
            before.nearest_select(id)
        } else {
            None
        },
        w == match left {
            Some(s) => v.turn().option_moved(v.turn().nodes, id, s, true),
            None => v.turn(),
        },
    ensures
        removing_step(Builder { nodes: t, ..v }, before, v.nodes, id) == (Builder { nodes: t, ..w }),
{
    hide(Nodes::nearest_select);
    hide(Builder::option_moved);
    assert(t.element(id) == v.nodes.element(id));
    if let Some(s) = left {
        lemma_moved_elsewhere(Builder { nodes: t, ..v.turn() }, v.turn(), id, s);
    }
}

proof fn lemma_removing_not(t: Nodes, v: Builder, before: Nodes, id: nat)
    requires
        forall|y: nat| #[trigger] t.element(y) == v.nodes.element(y),
        !v.nodes.is_html(id, names(seq!["option"])),
    ensures
        removing_step(Builder { nodes: t, ..v }, before, v.nodes, id) == (Builder { nodes: t, ..v }),
{
    assert(t.element(id) == v.nodes.element(id));
}

/// What `came` and `move_turn` do is an insertion step.
proof fn lemma_insertion_step(v: Builder, before: Nodes, id: nat, came: Option<nat>, w: Builder)
    requires
        v.nodes.is_html(id, names(seq!["option"])),
        came == if before.nearest_select(id) is None {
            v.nodes.nearest_select(id)
        } else {
            None
        },
        w == match came {
            Some(s) => v.turn().option_moved(v.turn().nodes, id, s, v.connected(id)),
            None => v.turn(),
        },
    ensures
        insertion_step(v, before, id) == w,
{
    hide(Nodes::nearest_select);
    hide(Nodes::topmost);
    hide(Builder::option_moved);
    lemma_two(v.nodes, id, "option", "selectedcontent");
}

/// What an option does in a tree does not depend on the tree that the builder has.
proof fn lemma_moved_elsewhere(b: Builder, c: Builder, id: nat, select: nat)
    requires
        b == (Builder { nodes: b.nodes, ..c }),
    ensures
        b.option_moved(c.nodes, id, select, true) == (Builder {
            nodes: b.nodes,
            ..c.option_moved(c.nodes, id, select, true)
        }),
{
}

proof fn lemma_two(n: Nodes, id: nat, s: &'static str, t: &'static str)
    ensures
        n.is_html(id, names(seq![s, t])) == (n.is_html(id, names(seq![s])) || n.is_html(id, names(seq![t]))),
{
    let (a, b, c) = (names(seq![s, t]), names(seq![s]), names(seq![t]));
    assert(a[0] == str(s) && a[1] == str(t) && b[0] == str(s) && c[0] == str(t));
    assert forall|x: Seq<u32>| #[trigger] a.contains(x) == (b.contains(x) || c.contains(x)) by {}
}

proof fn lemma_html_there(n: Nodes, id: nat, set: Seq<Seq<u32>>)
    ensures
        n.is_html(id, set) ==> id < n.at.len(),
{
}

/// The `select` of an option is a node.
proof fn lemma_nearest_there(n: Nodes, id: nat)
    ensures
        n.nearest_select(id) matches Some(s) ==> s < n.at.len(),
{
    lemma_nearest_there_from(n, id, n.at.len(), false);
}

proof fn lemma_nearest_was(n: Nodes, m: Nodes, id: nat, top: nat, up: Option<nat>)
    requires
        rehung(n, m, top, up),
    ensures
        m.nearest_select(id) matches Some(s) ==> s < n.at.len(),
{
    lemma_nearest_there(m, id);
}

proof fn lemma_nearest_there_from(n: Nodes, id: nat, f: nat, grouped: bool)
    ensures
        n.nearest_from(id, f, grouped) matches Some(s) ==> s < n.at.len(),
    decreases f,
{
    if f > 0 {
        if let Some(p) = n.parent(id) {
            lemma_html_there(n, p, names(seq!["select"]));
            lemma_nearest_there_from(n, p, (f - 1) as nat, true);
            lemma_nearest_there_from(n, p, (f - 1) as nat, grouped);
        }
    }
}

proof fn lemma_reflected_there(n: Nodes, id: nat)
    ensures
        n.reflected(id).0 matches Some(s) ==> s < n.at.len(),
{
    lemma_reflected_there_from(n, id, n.at.len(), None);
}

proof fn lemma_reflected_there_from(n: Nodes, id: nat, f: nat, near: Option<nat>)
    requires
        near matches Some(s) ==> s < n.at.len(),
    ensures
        n.reflected_from(id, f, near).0 matches Some(s) ==> s < n.at.len(),
    decreases f,
{
    if f > 0 {
        if let Some(p) = n.parent(id) {
            lemma_html_there(n, p, names(seq!["select"]));
            if n.is_html(p, names(seq!["select"])) {
                lemma_reflected_there_from(n, p, (f - 1) as nat, Some(p));
            }
            lemma_reflected_there_from(n, p, (f - 1) as nat, near);
        }
    }
}

proof fn lemma_size_there(n: NodesX, id: nat)
    requires
        n.inv(),
    ensures
        size_at(n.v().at, id) <= n.full@,
{
    let at = n.v().at;
    if id < at.len() {
        lemma_sum_total(at, seq![id]);
        lemma_sum_one(at, id);
    }
}

/// The options that are found can be copied.
proof fn lemma_options_loose(n: Nodes, select: nat)
    ensures
        forall|i: int| 0 <= i < n.options(select).len() ==> loose(n, #[trigger] n.options(select)[i]),
{
    lemma_options_loose_from(n, select, n.children(select), n.at.len());
}

proof fn lemma_options_loose_from(n: Nodes, select: nat, todo: Seq<nat>, f: nat)
    ensures
        forall|i: int| 0 <= i < n.options_from(select, todo, f).len() ==> loose(n, #[trigger] n.options_from(select, todo, f)[i]),
    decreases f,
{
    if f > 0 && todo.len() > 0 {
        let node = todo[0];
        let rest = todo.subrange(1, todo.len() as int);
        lemma_options_loose_from(n, select, rest, (f - 1) as nat);
        lemma_options_loose_from(n, select, n.children(node) + rest, (f - 1) as nat);
        lemma_html_there(n, node, names(seq!["option"]));
        let set = names(seq!["option"]);
        let found = if n.is_html(node, set) {
            seq![node]
        } else {
            Seq::empty()
        };
        let next = n.options_from(
            select,
            if n.closed_to_options(node, select) {
                rest
            } else {
                n.children(node) + rest
            },
            (f - 1) as nat,
        );
        let all = n.options_from(select, todo, f);
        assert(all == found + next);
        assert forall|i: int| 0 <= i < all.len() implies loose(n, #[trigger] all[i]) by {
            if i < found.len() {
                assert(all[i] == node);
                assert(n.element(node) is Some);
            } else {
                assert(all[i] == next[i - found.len()]);
            }
        }
    }
}

pub(super) proof fn lemma_moving_trans(a: Bld, b: Bld, c: Bld)
    requires
        moving(a, b),
        moving(b, c),
    ensures
        moving(a, c),
{
    assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] c.nodes.v().element(x) == a.nodes.v().element(x) by {
        assert(b.nodes.v().element(x) == a.nodes.v().element(x));
    }
    assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] loose(c.nodes.v(), x) == loose(a.nodes.v(), x) by {
        assert(loose(b.nodes.v(), x) == loose(a.nodes.v(), x));
    }
}

/// Nodes moved.
proof fn lemma_moving_made(a: Bld, b: Bld)
    requires
        treed(a, b),
        b.selects.turns@ >= a.selects.turns@,
        forall|x: int| 0 <= x < a.nodes.v().at.len() ==> (#[trigger] b.nodes.v().at[x]).data == a.nodes.v().at[x].data,
    ensures
        moving(a, b),
{
    a.lemma_same_nodes();
    b.lemma_same_nodes();
}

proof fn lemma_data_kept(n: Nodes, id: nat, l: Location)
    ensures
        forall|x: int| 0 <= x < n.at.len() ==> (#[trigger] n.insert(id, l).at[x]).data == n.at[x].data,
        forall|x: int| 0 <= x < n.at.len() ==> (#[trigger] n.remove(id).at[x]).data == n.at[x].data,
{
}

/// What `moving` says, for callers that don't look into it.
pub(super) proof fn lemma_moving_gives(a: Bld, b: Bld)
    requires
        moving(a, b),
    ensures
        b.apart(),
        b.unit() >= a.unit(),
        b.used() == a.used(),
        b.ops == a.ops,
        b.again == a.again,
        b.tokenizer == a.tokenizer,
        b.open == a.open,
        b.aside == a.aside,
        b.formatting == a.formatting,
        grew(a, b),
        b.nodes.at@.len() >= a.nodes.at@.len(),
{
}

/// What `copying` says, for callers that don't look into it.
proof fn lemma_copying_gives(a: Bld, b: Bld)
    requires
        copying(a, b),
    ensures
        b.apart(),
        b.unit() >= a.unit(),
        b.nodes.at@.len() >= a.nodes.at@.len(),
        b.selects.turns@ >= a.selects.turns@,
{
}

proof fn lemma_copying_same(a: Bld)
    requires
        a.apart(),
    ensures
        copying(a, a),
{
}

proof fn lemma_copying_trans(a: Bld, b: Bld, c: Bld)
    requires
        copying(a, b),
        copying(b, c),
    ensures
        copying(a, c),
{
    assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] c.nodes.v().element(x) == a.nodes.v().element(x) by {
        assert(b.nodes.v().element(x) == a.nodes.v().element(x));
    }
    assert forall|x: nat| x < a.nodes.at@.len() implies #[trigger] loose(c.nodes.v(), x) == loose(a.nodes.v(), x) by {
        assert(loose(b.nodes.v(), x) == loose(a.nodes.v(), x));
    }
}

/// The tree after `insert`.
proof fn lemma_linked(n: Nodes, id: nat, l: Location)
    requires
        n.parent(id) is None,
        id < n.at.len(),
        l.parent < n.at.len(),
        l.parent != id,
    ensures
        rehung(n.insert(id, l), n, id, None),
        n.insert(id, l).children(id) == n.children(id),
{
}

/// And after `remove`.
proof fn lemma_unlinked(n: Nodes, id: nat)
    requires
        id < n.at.len(),
    ensures
        rehung(n.remove(id), n, id, n.parent(id)),
{
}

/// A node without children is all that a walk finds.
proof fn lemma_alone(n: Nodes, id: nat)
    requires
        id < n.at.len(),
        n.children(id).len() == 0,
    ensures
        n.descendants(seq![id], n.at.len()) == seq![id],
{
    let t = n.children(id) + seq![id].subrange(1, 1);
    assert(t =~= Seq::empty());
    assert(n.descendants(t, (n.at.len() - 1) as nat) =~= Seq::empty());
    assert(seq![id] + Seq::<nat>::empty() =~= seq![id]);
}

/// Such a node has no steps, unless it is one of two elements.
proof fn lemma_steps_none(b: Builder, before: Nodes, id: nat)
    requires
        !b.nodes.is_html(id, names(seq!["option", "selectedcontent"])),
    ensures
        b.insertion_steps(before, seq![id], 1).connection_steps(seq![id], 1) == b,
{
    lemma_two(b.nodes, id, "option", "selectedcontent");
    let s = seq![id];
    assert(b.insertion_steps(before, s, 0) == b);
    assert(b.insertion_steps(before, s, 1) == b);
    assert(b.connection_steps(s, 0) == b);
    assert(b.connection_steps(s, 1) == b);
}

/// Nodes that are not options have no removing steps.
proof fn lemma_removed_none(b: Builder, before: Nodes, after: Nodes, s: Seq<nat>, k: nat)
    requires
        !b.nodes.one_is(s, k, names(seq!["option"])),
    ensures
        b.removing_steps(before, after, s, k) == b,
    decreases k,
{
    if k > 0 && k <= s.len() {
        lemma_removed_none(b, before, after, s, (k - 1) as nat);
    }
}

/// One child more.
proof fn lemma_step_removed(b: Builder, p: nat, i: nat, m: nat)
    requires
        i + m < b.nodes.children(p).len(),
    ensures
        b.children_removed(p, i, m + 1) == b.children_removed(p, i, m).removed(
            b.nodes.remove_between(p, i, i + m),
            b.nodes.remove_between(p, i, i + m + 1),
            b.nodes.children(p)[(i + m) as int],
        ),
        b.children_removed(p, i, m).nodes == b.nodes,
{
    reveal(Builder::children_removed);
    copies::lemma_children_removed(b, p, i, m);
}

/// `b` came from `a` by the steps for the first `m` children of `q` from the place `i` on, of which the first `k` are
/// taken out.
spec fn cutting(a: Bld, b: Bld, q: nat, i: nat, k: nat, m: nat) -> bool {
    &&& k <= m
    &&& b.apart()
    &&& b == (Bld { nodes: b.nodes, selects: b.selects, cost: b.cost, ..a })
    &&& b.unit() == a.unit()
    &&& b.selects.turns@ >= a.selects.turns@
    &&& b.nodes.at@.len() == a.nodes.at@.len()
    &&& b.nodes.v() == a.nodes.v().remove_between(q, i, i + k)
    &&& (Builder { nodes: a.nodes.v(), ..b.v() }) == a.v().children_removed(q, i, m)
}

proof fn lemma_sum_one(at: Seq<Node>, id: nat)
    ensures
        sum(at, seq![id]) == size_at(at, id),
{
    assert(seq![id].drop_last() =~= Seq::empty());
    assert(sum(at, Seq::empty()) == 0);
}

/// Only the count of what was copied changed.
proof fn lemma_recounted(a: Bld, b: Bld)
    requires
        a.apart(),
        b == (Bld { selects: SelectsX { copied: b.selects.copied, ..a.selects }, ..a }),
    ensures
        b.apart(),
        b.credit() == a.credit(),
        b.unit() == a.unit(),
        b.v() == (Builder { selects: Selects { copied: b.selects.copied@, ..a.v().selects }, ..a.v() }),
{
}

/// A copy of some names of nodes. The two steps for each, a turn of this loop and its place in the copy, are
/// counted when its turn comes (`copy_next`), or by the caller (`move_children`).
#[allow(clippy::ptr_arg)]
fn copy_list(s: &Vec<usize>) -> (r: Vec<usize>)
    ensures
        r@ == s@,
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            r@ == s@.take(i as int),
        decreases s@.len() - i,
    {
        r.push(s[i]);
        i += 1;
        assert(s@.take(i as int) =~= s@.take(i - 1).push(s@[i - 1]));
    }
    assert(s@.take(s@.len() as int) =~= s@);
    r
}

/// A copy of the data of a node that is not an element.
fn copy_other(d: &NodeDataX) -> (r: (NodeDataX, Ghost<nat>))
    requires
        !(d is Element),
    ensures
        data_view(r.0) == data_view(*d),
        !(r.0 is Element),
        r.1@ <= 2 * data_size(data_view(*d)) + 6,
{
    match d {
        NodeDataX::Document => (NodeDataX::Document, Ghost(1)),
        NodeDataX::Fragment { host } => (NodeDataX::Fragment { host: *host }, Ghost(1)),
        NodeDataX::Doctype { name, public, system } => {
            let (name, Ghost(a)) = copy(name);
            let (public, Ghost(b)) = copy(public);
            let (system, Ghost(c)) = copy(system);
            (NodeDataX::Doctype { name, public, system }, Ghost(a + b + c))
        },
        NodeDataX::Text(s) => {
            let (s, c) = copy(s);
            (NodeDataX::Text(s), c)
        },
        NodeDataX::Comment(s) => {
            let (s, c) = copy(s);
            (NodeDataX::Comment(s), c)
        },
        NodeDataX::ProcessingInstruction { target, data } => {
            let (target, Ghost(a)) = copy(target);
            let (data, Ghost(b)) = copy(data);
            (NodeDataX::ProcessingInstruction { target, data }, Ghost(a + b))
        },
        NodeDataX::Element(_) => (NodeDataX::Document, Ghost(1)),
    }
}

impl NodesX {
    /// The `select` that the option `id` came to, when `top` went into the tree, which was `before`.
    fn came(&self, id: usize, top: usize, before: Ghost<Nodes>) -> (r: (Option<usize>, Ghost<nat>))
        requires
            rehung(self.v(), before@, top as nat, None),
        ensures
            id_view(r.0) == if before@.nearest_select(id as nat) is None {
                self.v().nearest_select(id as nat)
            } else {
                None
            },
            r.0 matches Some(s) ==> s < self.at@.len(),
            r.1@ <= 13_000 * self.at@.len() + 10,
    {
        proof {
            lemma_nearest_there(self.v(), id as nat);
        }
        let (near, Ghost(c)) = self.nearest_select(id);
        let (was, Ghost(d)) = self.nearest_via(id, top, None, before);
        (if was.is_none() {
            near
        } else {
            None
        }, Ghost(c + d))
    }

    /// The `select` that the option `id` left, when `top` was taken out of the tree, which was `before`, and had it
    /// in `up`.
    fn left(&self, id: usize, top: usize, up: Option<usize>, before: Ghost<Nodes>) -> (r: (Option<usize>, Ghost<nat>))
        requires
            rehung(self.v(), before@, top as nat, id_view(up)),
        ensures
            id_view(r.0) == if self.v().nearest_select(id as nat) is None {
                before@.nearest_select(id as nat)
            } else {
                None
            },
            r.0 matches Some(s) ==> s < self.at@.len(),
            r.1@ <= 13_000 * self.at@.len() + 10,
    {
        proof {
            lemma_nearest_was(self.v(), before@, id as nat, top as nat, id_view(up));
        }
        let (near, Ghost(c)) = self.nearest_select(id);
        let (was, Ghost(d)) = self.nearest_via(id, top, up, before);
        (if near.is_none() {
            was
        } else {
            None
        }, Ghost(c + d))
    }
}

impl Bld {
    // Reading.

    /// The element `id` is open.
    fn is_open(&self, id: usize) -> (r: bool)
        requires
            self.apart(),
        ensures
            r == self.v().is_open(id as nat),
    {
        proof {
            let s = self.v().open;
            lemma_open_at(s, s.len(), id as nat);
            lemma_ids_contains(self.stack(), id);
            if s.contains(id as nat) {
                let i = self.stack().index_of(id);
                assert(self.stack()[i] < self.opened@.len());
                assert(s[i] == id as nat);
            }
            if let Some(i) = open_at(s, s.len(), id as nat) {
                assert(s.contains(s[i as int]));
            }
        }
        id < self.opened.len() && self.opened[id]
    }

    fn connected(&self, id: usize) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == self.v().connected(id as nat),
            r.1@ <= self.nodes.at@.len() + 2,
    {
        if self.context.is_some() {
            return (false, Ghost(1));
        }
        let (t, Ghost(c)) = self.nodes.topmost(id);
        (t == 0, Ghost(c + 1))
    }

    /// The spec's `excluded`.
    fn is_excluded(&self, id: usize) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == excluded(self.v().nodes, id as nat),
            r.1@ <= 2100,
    {
        let (a, Ghost(c)) = self.nodes.named(id, words!["script", "frame", "iframe", "embed", "object"]);
        if a {
            return (true, Ghost(c));
        }
        match self.nodes.element(id) {
            Some(e) => match e.namespace {
                Namespace::Svg => {
                    let (b, Ghost(d)) = is(&e.name, "script");
                    proof {
                        reveal_strlit("script");
                    }
                    (b, Ghost(c + d))
                },
                _ => (false, Ghost(c)),
            },
            None => (false, Ghost(c)),
        }
    }

    // Copying.

    /// The spec's `option_joins`, where `option` says whether `id` is one.
    fn option_joins(&mut self, id: usize, option: bool)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
            option == old(self).nodes.v().is_html(id as nat, names(seq!["option"])),
        ensures
            copying(*old(self), *final(self)),
            final(self).nodes == old(self).nodes,
            final(self).v() == old(self).v().option_joins(id as nat),
            final(self).credit() >= old(self).credit(),
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Nodes::settled);
        proof {
            self.lemma_forest();
            self.lemma_same_nodes();
        }
        if option {
            self.turn();
            proof {
                self.lemma_forest();
                self.lemma_same_nodes();
            }
            let (select, Ghost(c)) = self.nodes.nearest_select(id);
            let ghost mut cost: nat = c;
            if let Some(select) = select {
                let ghost a = *self;
                proof {
                    lemma_nearest_there(self.nodes.v(), id as nat);
                }
                let (_, Ghost(d)) = self.selects.settle(&self.nodes, select);
                proof {
                    cost = cost + d;
                    lemma_chosen(a, *self);
                }
            }
            self.spend(Ghost(cost));
        }
    }

    /// The spec's `copy_single`. What it leaves may be spent on looking at the node.
    fn copy_single(&mut self, id: usize, parent: usize)
        requires
            old(self).apart(),
            old(self).selects.turns@ >= 1,
            loose(old(self).nodes.v(), id as nat),
            parent < old(self).nodes.at@.len(),
        ensures
            copying(*old(self), *final(self)),
            final(self).v() == old(self).v().copy_single(id as nat, parent as nat),
            final(self).nodes.at@.len() > old(self).nodes.at@.len(),
            old(self).nodes.v().element(id as nat) matches Some(e) ==> (e.content is Some ==> final(self).nodes.at@.len()
                == old(self).nodes.at@.len() + 2),
            final(self).v().nodes.size > old(self).v().nodes.size,
            final(self).credit() >= old(self).credit() + 50_000,
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Nodes::insert);
        hide(alone);
        hide(Builder::option_joins);
        hide(Builder::copy_single);
        hide(Bld::unit);
        let ghost a = *self;
        let new = self.nodes.at.len();
        let (option, Ghost(c0)) = self.nodes.named(id, words!["option"]);
        proof {
            self.lemma_copied(id as nat);
        }
        self.copy_alone(id, option);
        let ghost b = *self;
        proof {
            lemma_alone_there(a, b, id as nat);
            self.lemma_copied_leaf(new as nat, parent as nat);
            self.lemma_same_nodes();
        }
        let Ghost(c5) = self.link(new, LocationX { parent, before: None });
        proof {
            let c = *self;
            lemma_linked_size(b, c, new as nat, parent as nat);
            assert(c.nodes.full@ > a.v().nodes.size);
            a.lemma_same_nodes();
            let s = self.nodes.full@ - a.nodes.full@;
            self.selects.copied@ = self.selects.copied@ + s as nat;
            lemma_recounted(c, *self);
            lemma_copy_linked(a, b, c, *self, id as nat, parent as nat);
        }
        self.spend(Ghost(c0 + c5));
        let ghost d = *self;
        self.option_joins(new, option);
        proof {
            a.lemma_same_nodes();
            d.lemma_same_nodes();
            self.lemma_same_nodes();
            lemma_copying_trans(a, d, *self);
        }
    }

    /// A node with what `id` is, and not what is in it. It is not in the tree yet.
    fn copy_alone(&mut self, id: usize, option: bool)
        requires
            old(self).apart(),
            old(self).selects.turns@ >= 1,
            loose(old(self).nodes.v(), id as nat),
            option == old(self).nodes.v().is_html(id as nat, names(seq!["option"])),
        ensures
            copying(*old(self), *final(self)),
            roomy(*final(self)),
            final(self).v() == alone(old(self).v(), id as nat),
            final(self).credit() >= old(self).credit() + 80_000,
    {
        proof {
            self.lemma_copied(id as nat);
        }
        if self.nodes.element(id).is_some() {
            self.copy_element(id, option);
        } else {
            self.copy_plain(id);
        }
    }

    /// The same for an element.
    fn copy_element(&mut self, id: usize, option: bool)
        requires
            old(self).apart(),
            old(self).selects.turns@ >= 1,
            loose(old(self).nodes.v(), id as nat),
            option == old(self).nodes.v().is_html(id as nat, names(seq!["option"])),
            old(self).nodes.v().element(id as nat) is Some,
        ensures
            copying(*old(self), *final(self)),
            roomy(*final(self)),
            final(self).v() == alone(old(self).v(), id as nat),
            final(self).credit() >= old(self).credit() + 80_000,
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Bld::unit);
        proof {
            self.lemma_copied(id as nat);
        }
        if let Some(e) = self.nodes.element(id) {
            let ghost z = element_size(e.name@, attributes_view(e.attributes@));
            let (name, Ghost(c1)) = copy(&e.name);
            let (attributes, Ghost(c2)) = copy_attributes(&e.attributes);
            let (selected, Ghost(c3)) = if option {
                starts_selected(&e.attributes)
            } else {
                (false, Ghost(0))
            };
            let template = e.content.is_some();
            let x = ElementX { namespace: e.namespace, name, attributes, content: None };
            let Ghost(c4) = self.new_element_node(x, template, selected);
            assert(z >= 1 && c1 + c2 + c3 + c4 <= 10 * z + 60);
            self.spend(Ghost(c1 + c2 + c3 + c4));
            proof {
                lemma_copying_made(*old(self), *self);
            }
        }
    }

    /// The same for any other node.
    fn copy_plain(&mut self, id: usize)
        requires
            old(self).apart(),
            old(self).selects.turns@ >= 1,
            loose(old(self).nodes.v(), id as nat),
            old(self).nodes.v().element(id as nat) is None,
        ensures
            copying(*old(self), *final(self)),
            roomy(*final(self)),
            final(self).v() == alone(old(self).v(), id as nat),
            final(self).credit() >= old(self).credit() + 80_000,
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Bld::unit);
        let new = self.nodes.at.len();
        proof {
            self.lemma_copied(id as nat);
        }
        let (d, Ghost(c1)) = copy_other(&self.nodes.at[id].data);
        let (marker, Ghost(c2)) = marker_of(new, &d);
        let ghost z = data_size(data_view(d));
        let Ghost(c3) = self.new_node(d, marker);
        proof {
            old(self).lemma_copy_paid(data_view(d), c2, z);
        }
        self.spend(Ghost(c1 + c2 + c3));
        proof {
            lemma_copying_made(*old(self), *self);
        }
    }

    /// What makes a copy possible.
    proof fn lemma_copied(self, id: nat)
        requires
            self.shaped(),
            id < self.nodes.at@.len(),
        ensures
            instruction_at(self.nodes.v(), id) <= self.ops@,
            self.nodes.v().at[id as int] == node_view(self.nodes.at@[id as int]),
            self.nodes.v().at.len() == self.nodes.at@.len(),
            self.v().nodes == self.nodes.v(),
            self.v().selects == self.selects.v(),
    {
    }

    /// What was read of a processing instruction to copy its name is paid by the copy.
    proof fn lemma_copy_paid(self, d: NodeData, c: nat, z: nat)
        requires
            z == data_size(d),
            self.selects.turns@ >= 1,
            d matches NodeData::ProcessingInstruction { data, .. } ==> data.len() <= self.ops@,
            c <= match d {
                NodeData::ProcessingInstruction { data, .. } => 200 * ((data.len() + 1) * (data.len() + 1)) + 15,
                _ => 0,
            },
        ensures
            c + 99_000 * z <= WORK_C * ((self.ops@ + self.selects.turns@) * z) + 15,
            z >= 1,
    {
        let (o, t) = (self.ops@ as int, self.selects.turns@ as int);
        assert((o + t) * z >= z) by (nonlinear_arith)
            requires
                o + t >= 1,
                z >= 1,
        ;
        if let NodeData::ProcessingInstruction { data, .. } = d {
            let k = data.len() + 1;
            assert((o + t) * z >= k * k) by (nonlinear_arith)
                requires
                    o + t >= k,
                    z >= k,
                    k >= 1,
            ;
        }
    }

    /// Nothing is in a new node.
    proof fn lemma_copied_leaf(self, id: nat, p: nat)
        requires
            self.shaped(),
            id < self.nodes.at@.len(),
            self.nodes.v().children(id).len() == 0,
            p < id,
        ensures
            !inside(self.nodes.v(), p, id),
    {
        lemma_leaf(self.nodes.v(), p, id, self.nodes.v().at.len());
    }

    /// Copies all nodes that wait, with what is in them.
    #[allow(clippy::len_zero)]
    fn copy_frames(&mut self, waiting: Vec<FrameX>)
        requires
            old(self).apart(),
            old(self).selects.turns@ >= 1,
            frames_ok(*old(self), waiting@),
        ensures
            copying(*old(self), *final(self)),
            final(self).v() == frames_rest(old(self).v(), waiting@),
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(frame_rest);
        let mut frames = waiting;
        let ghost all = frames_rest(self.v(), frames@);
        while frames.len() > 0
            invariant
                copying(*old(self), *self),
                self.apart(),
                self.selects.turns@ >= 1,
                frames_ok(*self, frames@),
                all == frames_rest(self.v(), frames@),
            decreases
                all.nodes.size - self.v().nodes.size,
                frames@.len(),
                frames@.last().list@.len() - frames@.last().next,
        {
            let ghost a = *self;
            let ghost rest = frames@.drop_last();
            proof {
                lemma_frames_size(self.v(), frames@);
            }
            let mut f = match frames.pop() {
                Some(f) => f,
                None => {
                    return;
                },
            };
            assert(frames@ =~= rest);
            assert(frame_ok(a, f));
            assert forall|i: int| 0 <= i < rest.len() implies frame_ok(a, #[trigger] rest[i]) by {}
            if f.next >= f.list.len() {
                proof {
                    lemma_frame_done(a.v(), f);
                }
                continue;
            }
            let id = f.list[f.next];
            let ghost g = f;
            f.next += 1;
            assert(FrameX { next: (f.next - 1) as usize, ..f } == g);
            let more = self.copy_next(&f, id);
            proof {
                assert(frame_ok(*self, f)) by {
                    lemma_loose_kept(a, *self, f.list@);
                }
                lemma_frames_kept(a, *self, rest);
                lemma_frames_push(self.v(), rest, f);
            }
            frames.push(f);
            match more {
                None => {},
                Some((outer, contents)) => {
                    let ghost v = match &contents {
                        Some(c) => frame_rest(self.v(), *c),
                        None => self.v(),
                    };
                    proof {
                        lemma_frames_push(frame_rest(v, outer), rest, f);
                        lemma_frames_push(v, frames@, outer);
                    }
                    frames.push(outer);
                    if let Some(c) = contents {
                        proof {
                            lemma_frames_push(self.v(), frames@, c);
                        }
                        frames.push(c);
                    }
                    proof {
                        lemma_frames_size(self.v(), frames@);
                    }
                },
            }
        }
    }

    /// Copies of the names of what is in the node `id`: its children, and its contents.
    fn family(&self, id: usize) -> (r: (Vec<usize>, Option<Vec<usize>>))
        requires
            self.apart(),
            id < self.nodes.at@.len(),
        ensures
            ids(r.0@) == self.nodes.v().children(id as nat),
            all_loose(self.nodes.v(), r.0@),
            r.1 is Some == (self.nodes.v().element(id as nat) matches Some(e) && e.content is Some),
            r.1 matches Some(s) ==> all_loose(self.nodes.v(), s@) && ids(s@) == self.nodes.v().children(
                self.nodes.v().element(id as nat)->Some_0.content->Some_0,
            ),
    {
        let ghost n = self.nodes.v();
        proof {
            self.lemma_forest();
            self.nodes.lemma_children(id as int);
            lemma_family(n, id as nat);
        }
        let list = copy_list(&self.nodes.at[id].children);
        proof {
            lemma_loose_children(n, id as nat, list@);
        }
        let contents = match self.nodes.element(id) {
            Some(ElementX { content: Some(x), .. }) => {
                let inner = copy_list(&self.nodes.at[*x].children);
                proof {
                    self.nodes.lemma_children(*x as int);
                    lemma_loose_children(n, *x as nat, inner@);
                }
                Some(inner)
            },
            _ => None,
        };
        (list, contents)
    }

    /// Copies the node `id` of the frame `f`, which is at the next already, or leaves it out. The result is what
    /// is in it: its children, and its contents, which come first.
    #[allow(clippy::manual_map)]
    fn copy_next(&mut self, f: &FrameX, id: usize) -> (r: Option<(FrameX, Option<FrameX>)>)
        requires
            old(self).apart(),
            old(self).selects.turns@ >= 1,
            1 <= f.next <= f.list@.len(),
            f.list@[f.next - 1] == id,
            f.parent < old(self).nodes.at@.len(),
            loose(old(self).nodes.v(), id as nat),
        ensures
            copying(*old(self), *final(self)),
            final(self).selects.turns@ >= 1,
            r is None ==> final(self).v().nodes.size == old(self).v().nodes.size,
            r is Some ==> final(self).v().nodes.size > old(self).v().nodes.size,
            r matches Some(g) ==> frame_ok(*final(self), g.0) && (g.1 matches Some(h) ==> frame_ok(*final(self), h)),
            frame_rest(old(self).v(), FrameX { next: (f.next - 1) as usize, ..*f }) == frame_rest(
                match r {
                    None => final(self).v(),
                    Some((o, None)) => frame_rest(final(self).v(), o),
                    Some((o, Some(c))) => frame_rest(frame_rest(final(self).v(), c), o),
                },
                *f,
            ),
    {
        hide(Bld::v);
        hide(Bld::credit);
        hide(excluded);
        hide(copy_rest);
        hide(Bld::shaped);
        hide(Builder::copy_single);
        hide(Builder::copy_node);
        let ghost v = self.v();
        let ghost n = self.nodes.v();
        proof {
            assert(ids(f.list@)[f.next - 1] == id as nat);
            self.lemma_same_nodes();
        }
        // With the two steps for the place of `id` in the list, which was copied, one for the turn of `copy_frames`
        // and one for putting the frame back; and if it is copied, those for the frames of what is in it.
        let (out, Ghost(c)) = if f.exclude {
            self.is_excluded(id)
        } else {
            (false, Ghost(0))
        };
        proof {
            lemma_frame_step(v, *f);
        }
        if out || f.depth == 0 {
            self.turn();
            self.spend(Ghost(c + 5));
            return None;
        }
        let new = self.nodes.at.len();
        let ghost a = *self;
        let (list, contents) = self.family(id);
        proof {
            lemma_copy_node(v, id as nat, f.parent as nat, f.depth as nat, f.exclude);
        }
        self.copy_single(id, f.parent);
        self.spend(Ghost(c + 20));
        proof {
            lemma_loose_kept(a, *self, list@);
            if let Some(inner) = &contents {
                lemma_loose_kept(a, *self, inner@);
            }
        }
        let outer = FrameX { list, next: 0, parent: new, depth: f.depth - 1, exclude: f.exclude };
        let _ = self.nodes.at.len();
        Some((outer, match contents {
            Some(inner) => Some(FrameX { list: inner, next: 0, parent: new + 1, depth: f.depth - 1, exclude: false }),
            None => None,
        }))
    }

    pub(super) proof fn lemma_same_nodes(self)
        ensures
            self.v().nodes == self.nodes.v(),
            self.v().selects == self.selects.v(),
            self.v().most == self.most,
            self.nodes.v().at.len() == self.nodes.at@.len(),
    {
    }

    proof fn lemma_len(self)
        requires
            self.shaped(),
        ensures
            self.nodes.at@.len() + 1 <= self.unit(),
    {
        self.lemma_forest();
    }

    pub(super) proof fn lemma_forest(self)
        requires
            self.shaped(),
        ensures
            forest(self.nodes.v()),
            self.nodes.inv(),
            self.selects.inv(self.nodes.at@.len()),
            self.nodes.at@.len() > 0,
            self.nodes.at@.len() + 1 <= self.unit(),
            self.nodes.full@ + 1 <= self.unit(),
            forall|id: nat| #[trigger] self.nodes.v().children(id).len() + 1 <= self.unit(),
    {
        self.lemma_unit();
    }

    /// The spec's `copy_children`.
    fn copy_children(&mut self, option: usize, parent: usize)
        requires
            old(self).apart(),
            old(self).selects.turns@ >= 1,
            option < old(self).nodes.at@.len(),
            parent < old(self).nodes.at@.len(),
        ensures
            copying(*old(self), *final(self)),
            final(self).v() == old(self).v().copy_children(option as nat, parent as nat),
    {
        hide(Bld::shaped);
        let list = copy_list(&self.nodes.at[option].children);
        let f = FrameX { list, next: 0, parent, depth: self.nodes.at.len(), exclude: true };
        let mut frames: Vec<FrameX> = Vec::new();
        proof {
            self.lemma_copied(option as nat);
            self.lemma_forest();
            self.nodes.lemma_children(option as int);
            lemma_loose_children(self.nodes.v(), option as nat, list@);
            lemma_rest(self.v(), ids(list@), parent as nat, f.depth as nat, true);
            lemma_frames_push(self.v(), frames@, f);
            let none = frames@;
            assert(none.len() == 0);
            assert(frames_rest(frame_rest(self.v(), f), none) == frame_rest(self.v(), f));
        }
        frames.push(f);
        self.copy_frames(frames);
    }

    /// The flag of the copy `new` of the option `option`.
    fn copy_choice(&mut self, option: usize, new: usize)
        requires
            old(self).apart(),
            option < old(self).nodes.at@.len(),
            new < old(self).nodes.at@.len(),
        ensures
            copying(*old(self), *final(self)),
            final(self).nodes == old(self).nodes,
            final(self).credit() == old(self).credit(),
            final(self).selects.turns == old(self).selects.turns,
            final(self).v() == ({
                let c = old(self).v();
                Builder {
                    selects: Selects {
                        selected: if c.selects.selected.contains(option as nat) {
                            c.selects.selected.insert(new as nat)
                        } else {
                            c.selects.selected.remove(new as nat)
                        },
                        ..c.selects
                    },
                    ..c
                }
            }),
    {
        let b = self.selects.selected[option];
        proof {
            lemma_set(self.selects.selected@);
            lemma_set_update(self.selects.selected@, new as int, b);
        }
        self.selects.selected.set(new, b);
        proof {
            lemma_chosen(*old(self), *self);
        }
    }

    /// The spec's `copy_options`, for all of `s`.
    #[allow(clippy::ptr_arg)]
    fn copy_options(&mut self, s: &Vec<usize>, parent: usize)
        requires
            old(self).apart(),
            old(self).selects.turns@ >= 1,
            all_loose(old(self).nodes.v(), s@),
            parent < old(self).nodes.at@.len(),
        ensures
            copying(*old(self), *final(self)),
            final(self).v() == old(self).v().copy_options(ids(s@), s@.len(), parent as nat),
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Builder::copy_single);
        hide(Builder::copy_children);
        let ghost v = self.v();
        let mut i: usize = 0;
        while i < s.len()
            invariant
                i <= s@.len(),
                copying(*old(self), *self),
                self.apart(),
                self.selects.turns@ >= 1,
                all_loose(old(self).nodes.v(), s@),
                parent < self.nodes.at@.len(),
                self.v() == v.copy_options(ids(s@), i as nat, parent as nat),
            decreases s@.len() - i,
        {
            let option = s[i];
            let new = self.nodes.at.len();
            proof {
                lemma_loose_kept(*old(self), *self, s@);
                assert(ids(s@)[i as int] == option as nat);
                self.lemma_copied(option as nat);
            }
            self.copy_single(option, parent);
            self.spend(Ghost(10));
            self.copy_choice(option, new);
            self.copy_children(option, new);
            i += 1;
        }
    }

    /// Takes all children from the node `id`.
    fn clear_out(&mut self, id: usize) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
        ensures
            copying(*old(self), *final(self)),
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
            final(self).unit() == old(self).unit(),
            final(self).credit() == old(self).credit(),
            final(self).selects == old(self).selects,
            final(self).v() == (Builder {
                nodes: old(self).v().nodes.remove_between(id as nat, 0, old(self).v().nodes.children(id as nat).len()),
                ..old(self).v()
            }),
            c@ <= 3 * old(self).unit() + 2,
    {
        proof {
            self.nodes.lemma_children(id as int);
        }
        let k = self.nodes.at[id].children.len();
        self.cut(id, 0, k)
    }

    /// Takes the children from the place `i` on, before the place `j`, from the node `p`, without the steps for them.
    pub(super) fn cut(&mut self, p: usize, i: usize, j: usize) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
        ensures
            copying(*old(self), *final(self)),
            *final(self) == (Bld { nodes: final(self).nodes, ..*old(self) }),
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
            final(self).unit() == old(self).unit(),
            final(self).credit() == old(self).credit(),
            final(self).v() == (Builder {
                nodes: old(self).v().nodes.remove_between(p as nat, i as nat, j as nat),
                ..old(self).v()
            }),
            c@ <= 3 * old(self).unit() + 2,
    {
        let ghost v = self.nodes.v();
        let ghost r = v.remove_between(p as nat, i as nat, j as nat);
        proof {
            self.lemma_unit();
            assert(v.children(p as nat).len() + 1 <= self.unit());
            crate::patch::lemma_cut(v, p as nat, i as nat, j as nat);
            lemma_forest_remove_between(v, p as nat, i as nat, j as nat);
            assert forall|k: int| 0 <= k < v.at.len() implies {
                &&& (#[trigger] r.at[k]).children.len() <= self.nodes.full@ + self.ops@
                &&& r.at[k].data == v.at[k].data
            } by {
                assert(v.children(k as nat).len() + 1 <= self.unit());
            }
        }
        let c = self.nodes.remove_between(p, i, j);
        proof {
            Bld::lemma_moved(*old(self), *self);
            assert forall|x: nat| x < v.at.len() implies #[trigger] loose(r, x) == loose(v, x) by {
                assert(r.at[x as int].data == v.at[x as int].data);
            }
        }
        c
    }

    /// The tree is larger than `most`.
    pub fn is_over(&self, most: usize) -> (r: bool)
        requires
            self.apart(),
        ensures
            r == (self.v().nodes.size > most),
    {
        self.nodes.over || self.nodes.size > most
    }

    /// The first of the options `s` that is selected.
    #[allow(clippy::ptr_arg)]
    fn find_selected(&self, s: &Vec<usize>) -> (r: (Option<usize>, Ghost<nat>))
        requires
            self.apart(),
            all_loose(self.nodes.v(), s@),
        ensures
            id_view(r.0) == self.v().nodes.first_selected(ids(s@), 0, self.v().selects.selected),
            r.0 matches Some(x) ==> x < self.nodes.at@.len(),
            r.1@ <= s@.len() + 1,
    {
        let ghost v = self.v();
        let mut i: usize = 0;
        proof {
            lemma_set(self.selects.selected@);
        }
        while i < s.len()
            invariant
                i <= s@.len(),
                v == self.v(),
                self.apart(),
                all_loose(self.nodes.v(), s@),
                forall|k: nat| #[trigger]
                    set_of(self.selects.selected@).contains(k) == (k < self.selects.selected@.len() && self.selects.selected@[k as int]),
                v.nodes.first_selected(ids(s@), 0, v.selects.selected) == v.nodes.first_selected(
                    ids(s@),
                    i as nat,
                    v.selects.selected,
                ),
            decreases s@.len() - i,
        {
            let x = s[i];
            assert(ids(s@)[i as int] == x as nat);
            assert(loose(self.nodes.v(), x as nat));
            if self.selects.selected[x] {
                return (Some(x), Ghost((i + 1) as nat));
            }
            i += 1;
        }
        (None, Ghost((i + 1) as nat))
    }

    /// The spec's `refill`.
    fn refill(&mut self, id: usize, select: usize)
        requires
            old(self).apart(),
            old(self).selects.turns@ >= 1,
            id < old(self).nodes.at@.len(),
            select < old(self).nodes.at@.len(),
        ensures
            copying(*old(self), *final(self)),
            final(self).v() == old(self).v().refill(id as nat, select as nat),
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Builder::copy_children);
        hide(Builder::copy_options);
        hide(Nodes::options);
        proof {
            self.lemma_same_nodes();
        }
        if self.is_over(self.most) {
            return;
        }
        self.turn();
        let Ghost(c0) = self.clear_out(id);
        proof {
            self.lemma_forest();
            self.lemma_same_nodes();
            lemma_size_there(self.nodes, select as nat);
            lemma_options_loose(self.nodes.v(), select as nat);
        }
        let (found, Ghost(c1)) = self.nodes.options(select);
        let s = found.all;
        proof {
            assert forall|i: int| 0 <= i < s@.len() implies loose(self.nodes.v(), #[trigger] s@[i] as nat) by {
                assert(ids(s@)[i] == s@[i] as nat);
            }
        }
        let (many, Ghost(c2)) = self.nodes.multiple(select);
        if many {
            self.spend(Ghost(c0 + c1 + c2));
            self.copy_options(&s, id);
        } else {
            let (x, Ghost(c3)) = self.find_selected(&s);
            // With the few steps of `copy_children` besides those for each node.
            self.spend(Ghost(c0 + c1 + c2 + c3 + 10));
            if let Some(option) = x {
                self.copy_children(option, id);
            }
        }
    }

    /// The spec's `update`. Before it, `before` steps were taken that are not paid yet.
    #[allow(unused_variables)]
    fn update(&mut self, select: usize, before: Ghost<nat>)
        requires
            old(self).apart(),
            select < old(self).nodes.at@.len(),
            before@ <= 50_000 * old(self).unit(),
        ensures
            copying(*old(self), *final(self)),
            final(self).v() == old(self).v().update(select as nat),
    {
        hide(Bld::shaped);
        hide(Builder::refill);
        hide(Nodes::contents_of);
        self.not_pending(select);
        self.turn();
        proof {
            self.lemma_forest();
            lemma_size_there(self.nodes, select as nat);
        }
        let (many, Ghost(c0)) = self.nodes.multiple(select);
        if many && self.is_open(select) {
            self.spend(Ghost(before@ + c0 + 3));
            return;
        }
        let (s, Ghost(c1)) = self.nodes.contents_of(select);
        // A step for each of `s` too, whose loop follows.
        self.spend(Ghost(before@ + c0 + c1 + s@.len() + 3));
        let ghost a = *self;
        let ghost v = self.v();
        let mut i: usize = 0;
        while i < s.len()
            invariant
                i <= s@.len(),
                copying(*old(self), *self),
                copying(a, *self),
                self.apart(),
                self.selects.turns@ >= 1,
                select < self.nodes.at@.len(),
                forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] < a.nodes.at@.len(),
                self.v() == v.refill_each(ids(s@), i as nat, select as nat),
            decreases s@.len() - i,
        {
            assert(ids(s@)[i as int] == s@[i as int] as nat);
            self.refill(s[i], select);
            i += 1;
        }
    }

    /// The spec's `not_pending`.
    fn not_pending(&mut self, select: usize)
        requires
            old(self).apart(),
            select < old(self).nodes.at@.len(),
        ensures
            copying(*old(self), *final(self)),
            final(self).nodes == old(self).nodes,
            final(self).v() == old(self).v().not_pending(select as nat),
            final(self).unit() == old(self).unit(),
    {
        proof {
            lemma_set_update(self.selects.pending@, select as int, false);
        }
        self.selects.pending.set(select, false);
        proof {
            lemma_chosen(*old(self), *self);
        }
    }

    /// The spec's `perform`, with the steps before it as for `update`. They come back if it does nothing.
    fn perform(&mut self, select: usize, before: Ghost<nat>) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            select < old(self).nodes.at@.len(),
            before@ <= 50_000 * old(self).unit(),
        ensures
            copying(*old(self), *final(self)),
            final(self).v() == old(self).v().perform(select as nat),
            c@ <= before@ + 1,
            final(self).credit() >= old(self).credit() || c@ == 0,
    {
        proof {
            lemma_set(self.selects.pending@);
        }
        if self.selects.pending[select] {
            self.update(select, before);
            Ghost(0)
        } else {
            Ghost(before@ + 1)
        }
    }

    /// The spec's `checkpoint`.
    pub fn checkpoint(&mut self)
        requires
            old(self).inv(),
        ensures
            did(*old(self), *final(self), old(self).v().checkpoint(), 1),
            quiet(Bld { ops: final(self).ops, ..*old(self) }, *final(self)),
            final(self).open == old(self).open,
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Builder::perform);
        hide(Builder::perform_first);
        proof {
            self.lemma_checkpoint();
        }
        if self.context.is_some() {
            self.pay_one();
            return;
        }
        let ghost a = *self;
        let ghost v = self.v();
        let ghost q = self.selects.queue@;
        let ghost mut cost: nat = 0;
        let n = self.selects.queue.len();
        proof {
            self.lemma_queue();
        }
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n == q.len(),
                n < a.unit(),
                copying(a, *self),
                self.aside@.len() == 0,
                self.selects.v().queue == ids(q),
                v.selects.queue == ids(q),
                forall|k: int| 0 <= k < q.len() ==> #[trigger] q[k] < a.nodes.at@.len(),
                self.v() == v.perform_first(i as nat),
                cost <= 2 * i,
            decreases n - i,
        {
            assert(self.selects.v().queue.len() == self.selects.queue@.len());
            let select = self.selects.queue[i];
            assert(self.selects.v().queue[i as int] == select as nat);
            assert(ids(q)[i as int] == q[i as int] as nat);
            proof {
                lemma_perform_next(v, i as nat);
            }
            let Ghost(c) = self.perform(select, Ghost(0));
            proof {
                cost = cost + c + 1;
            }
            i += 1;
        }
        let ghost b = *self;
        proof {
            self.lemma_queue();
            self.lemma_same_nodes();
            assert(self.selects.v().queue.len() == self.selects.queue@.len());
            assert(v.selects.queue.len() == n);
        }
        let Ghost(d) = self.selects.clear();
        proof {
            lemma_chosen(b, *self);
        }
        self.pay_flat(Ghost(cost + d + 1), Ghost(n as nat));
    }

    proof fn lemma_checkpoint(self)
        ensures
            self.v().perform_first(0) == self.v(),
            self.v().checkpoint() == if self.context is Some {
                self.v()
            } else {
                let b = self.v().perform_first(self.v().selects.queue.len());
                Builder { selects: Selects { queue: Seq::empty(), ..b.selects }, ..b }
            },
    {
        reveal(Builder::checkpoint);
    }

    /// The updates that wait are no more than there are nodes.
    proof fn lemma_queue(self)
        requires
            self.apart(),
        ensures
            self.selects.queue@.len() < self.unit(),
            forall|k: int| 0 <= k < self.selects.queue@.len() ==> #[trigger] self.selects.queue@[k] < self.nodes.at@.len(),
            self.v().selects.queue == ids(self.selects.queue@),
            self.selects.inv(self.nodes.at@.len()),
    {
        self.lemma_unit();
        lemma_flag_len(self.nodes.v().at, self.selects.queue@);
        lemma_total_len(self.nodes.v().at);
    }

    /// The spec's `the_end`, where the tokenizer is `t`.
    #[allow(clippy::len_zero)]
    #[allow(unused_variables)]
    pub fn the_end(&mut self, t: Ghost<Tokenizer>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).v() == the_end(Builder { tokenizer: t@, ..old(self).v() }),
            final(self).used() <= old(self).used() + 2,
    {
        self.tokenizer = t;
        self.state = None;
        let ghost all = pop_all(self.v());
        let ghost a = *self;
        let n = self.open.len();
        let ghost mut cost: nat = 1;
        proof {
            self.lemma_unit();
        }
        while self.open.len() > 0
            invariant
                self.inv(),
                did(a, *self, self.v(), 0),
                self.unit() >= a.unit(),
                n < a.unit(),
                all == pop_all(self.v()),
                self.open@.len() <= n,
                cost <= 2101 * (n - self.open@.len()) + 1,
            decreases self.open@.len(),
        {
            let Ghost(c) = self.drop_current();
            proof {
                cost = cost + c + 1;
            }
        }
        assert(self.v().open.len() == 0);
        self.pay_flat(Ghost(cost), Ghost(n as nat));
        self.checkpoint();
    }

    // When elements are closed, inserted and removed.

    /// The spec's `finish`. What it takes for any element comes back.
    pub(super) fn finish_one(&mut self, id: usize) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
        ensures
            final(self).v() == old(self).v().finish(id as nat),
            copying(*old(self), *final(self)),
            c@ <= 2100,
    {
        hide(Builder::turn);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Builder::update);
        hide(Nodes::nearest_select);
        hide(Nodes::multiple);
        proof {
            reveal(Builder::finish);
            lemma_two(self.nodes.v(), id as nat, "option", "select");
            self.lemma_same_nodes();
        }
        let (b, Ghost(c0)) = self.nodes.named(id, words!["option", "select"]);
        if !b {
            return Ghost(c0 + 1);
        }
        let ghost a = *self;
        let (option, Ghost(c1)) = self.nodes.named(id, words!["option"]);
        proof {
            self.lemma_forest();
            lemma_size_there(self.nodes, id as nat);
        }
        if option {
            self.finish_option(id, Ghost(c0 + c1));
        } else {
            let (many, Ghost(c2)) = self.nodes.multiple(id);
            if many {
                self.update(id, Ghost(c0 + c1 + c2 + 5));
            } else {
                self.turn();
                self.spend(Ghost(c0 + c1 + c2 + 5));
            }
        }
        Ghost(0)
    }

    /// The same for an option.
    #[allow(unused_variables)]
    fn finish_option(&mut self, id: usize, before: Ghost<nat>)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
            old(self).nodes.v().is_html(id as nat, names(seq!["option"])),
            before@ <= 4000,
        ensures
            final(self).v() == old(self).v().finish(id as nat),
            copying(*old(self), *final(self)),
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Builder::update);
        hide(Nodes::nearest_select);
        hide(Nodes::multiple);
        proof {
            reveal(Builder::finish);
            self.lemma_same_nodes();
            self.lemma_forest();
        }
        let ghost a = *self;
        let (near, Ghost(c2)) = self.nodes.nearest_select(id);
        self.turn();
        proof {
            self.lemma_forest();
            self.lemma_same_nodes();
            lemma_nearest_there(self.nodes.v(), id as nat);
            lemma_set(self.selects.selected@);
        }
        if let Some(select) = near {
            proof {
                lemma_size_there(self.nodes, select as nat);
            }
            let (many, Ghost(c3)) = self.nodes.multiple(select);
            self.spend(Ghost(before@ + c2 + c3 + 5));
            if !many && self.selects.selected[id] {
                let ghost b = *self;
                self.update(select, Ghost(0));
                proof {
                    lemma_copying_trans(a, b, *self);
                }
            }
        } else {
            self.spend(Ghost(before@ + c2 + 5));
        }
    }

    /// An option came to `select`, or left it: the spec's `option_moved`.
    fn move_option(&mut self, id: usize, select: usize, queue: bool) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
            select < old(self).nodes.at@.len(),
        ensures
            final(self).apart(),
            *final(self) == (Bld { selects: final(self).selects, ..*old(self) }),
            final(self).v() == old(self).v().option_moved(old(self).v().nodes, id as nat, select as nat, queue),
            final(self).selects.turns == old(self).selects.turns,
            final(self).credit() == old(self).credit(),
            final(self).unit() == old(self).unit(),
            c@ <= 21_001 * old(self).unit(),
    {
        proof {
            self.lemma_forest();
        }
        let open = self.is_open(select);
        let Ghost(c) = self.selects.option_moved(&self.nodes, id, select, queue, open);
        Ghost(c + 1)
    }

    /// The same as a turn, with the steps before it, which looked for the `select`.
    #[allow(unused_variables)]
    fn move_turn(&mut self, id: usize, which: Option<usize>, queue: bool, before: Ghost<nat>)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
            which matches Some(s) ==> s < old(self).nodes.at@.len(),
            before@ <= 28_000 * old(self).unit(),
        ensures
            final(self).apart(),
            *final(self) == (Bld { selects: final(self).selects, cost: final(self).cost, ..*old(self) }),
            final(self).v() == ({
                let b = old(self).v().turn();
                match which {
                    Some(s) => b.option_moved(b.nodes, id as nat, s as nat, queue),
                    None => b,
                }
            }),
            final(self).selects.turns@ >= old(self).selects.turns@,
            final(self).credit() >= old(self).credit() + 50_000 * old(self).unit(),
            final(self).unit() == old(self).unit(),
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Bld::unit);
        hide(Builder::option_moved);
        hide(Builder::turn);
        self.turn();
        if let Some(select) = which {
            let Ghost(c) = self.move_option(id, select, queue);
            self.spend(Ghost(before@ + c));
        } else {
            self.spend(before);
        }
    }

    /// The spec's `insertion_steps`, for all of `s`, which are in the node `top`. The tree before is `before`.
    #[allow(clippy::ptr_arg)]
    fn insertion_steps(&mut self, s: &Vec<usize>, top: usize, before: Ghost<Nodes>) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] < old(self).nodes.at@.len(),
            top < old(self).nodes.at@.len(),
            rehung(old(self).nodes.v(), before@, top as nat, None),
        ensures
            final(self).apart(),
            *final(self) == (Bld { selects: final(self).selects, cost: final(self).cost, ..*old(self) }),
            final(self).unit() == old(self).unit(),
            final(self).selects.turns@ >= old(self).selects.turns@,
            final(self).v() == old(self).v().insertion_steps(before@, ids(s@), s@.len()),
            c@ <= 4001 * s@.len(),
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(insertion_step);
        let ghost v = self.v();
        let ghost mut cost: nat = 0;
        let mut i: usize = 0;
        while i < s.len()
            invariant
                i <= s@.len(),
                self.apart(),
                *self == (Bld { selects: self.selects, cost: self.cost, ..*old(self) }),
                self.unit() == old(self).unit(),
                self.selects.turns@ >= old(self).selects.turns@,
                forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] < old(self).nodes.at@.len(),
                top < old(self).nodes.at@.len(),
                rehung(old(self).nodes.v(), before@, top as nat, None),
                self.v() == v.insertion_steps(before@, ids(s@), i as nat),
                cost <= 4001 * i,
            decreases s@.len() - i,
        {
            let id = s[i];
            assert(ids(s@)[i as int] == id as nat);
            proof {
                lemma_insertion_next(v, before@, ids(s@), i as nat);
            }
            let Ghost(c) = self.insertion_step(id, top, before);
            proof {
                cost = cost + c + 1;
            }
            i += 1;
        }
        Ghost(cost)
    }

    /// One of them.
    #[allow(clippy::collapsible_if)]
    #[verifier::rlimit(40)]
    fn insertion_step(&mut self, id: usize, top: usize, before: Ghost<Nodes>) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
            top < old(self).nodes.at@.len(),
            rehung(old(self).nodes.v(), before@, top as nat, None),
        ensures
            final(self).apart(),
            *final(self) == (Bld { selects: final(self).selects, cost: final(self).cost, ..*old(self) }),
            final(self).unit() == old(self).unit(),
            final(self).selects.turns@ >= old(self).selects.turns@,
            final(self).v() == insertion_step(old(self).v(), before@, id as nat),
            c@ <= 4000,
    {
        hide(rehung);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Nodes::nearest_select);
        hide(Nodes::reflected);
        hide(Builder::option_moved);
        hide(Builder::queue_update);
        hide(Nodes::topmost);
        proof {
            lemma_two(self.nodes.v(), id as nat, "option", "selectedcontent");
            self.lemma_len();
            self.lemma_same_nodes();
        }
        let (option, Ghost(c0)) = self.nodes.named(id, words!["option"]);
        let (content, Ghost(c1)) = self.nodes.named(id, words!["selectedcontent"]);
        if !option && !content {
            return Ghost(c0 + c1);
        }
        let (connected, Ghost(c2)) = self.connected(id);
        if option {
            let (came, Ghost(c3)) = self.nodes.came(id, top, before);
            self.move_turn(id, came, connected, Ghost(c0 + c1 + c2 + c3));
            proof {
                lemma_insertion_step(old(self).v(), before@, id as nat, id_view(came), self.v());
            }
            return Ghost(0);
        }
        let (r, Ghost(c3)) = self.nodes.reflected(id);
        self.turn();
        proof {
            lemma_reflected_there(self.nodes.v(), id as nat);
        }
        if connected {
            if let (Some(select), false) = r {
                let Ghost(c4) = self.queue(select);
                self.spend(Ghost(c4));
            }
        }
        self.spend(Ghost(c0 + c1 + c2 + c3));
        Ghost(0)
    }

    /// The spec's `queue_update` for the tree as it is.
    fn queue(&mut self, select: usize) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            select < old(self).nodes.at@.len(),
        ensures
            final(self).apart(),
            *final(self) == (Bld { selects: final(self).selects, ..*old(self) }),
            final(self).v() == old(self).v().queue_update(old(self).v().nodes, select as nat),
            final(self).selects.turns == old(self).selects.turns,
            final(self).credit() == old(self).credit(),
            final(self).unit() == old(self).unit(),
            c@ <= 3001 * old(self).unit(),
    {
        proof {
            self.lemma_forest();
        }
        let open = self.is_open(select);
        let Ghost(c) = self.selects.queue_update(&self.nodes, select, open);
        Ghost(c + 1)
    }

    /// The spec's `connection_steps`, for all of `s`.
    #[allow(clippy::ptr_arg)]
    fn connection_steps(&mut self, s: &Vec<usize>) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] < old(self).nodes.at@.len(),
        ensures
            copying(*old(self), *final(self)),
            final(self).v() == old(self).v().connection_steps(ids(s@), s@.len()),
            c@ <= 4001 * s@.len(),
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(connection_step);
        hide(copying);
        hide(Builder::connection_steps);
        proof {
            lemma_copying_same(*self);
            lemma_connection_none(self.v(), ids(s@));
        }
        let ghost v = self.v();
        let ghost mut cost: nat = 0;
        let mut i: usize = 0;
        while i < s.len()
            invariant
                i <= s@.len(),
                copying(*old(self), *self),
                forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] < old(self).nodes.at@.len(),
                self.v() == v.connection_steps(ids(s@), i as nat),
                cost <= 4001 * i,
            decreases s@.len() - i,
        {
            let ghost a = *self;
            proof {
                lemma_copying_gives(*old(self), a);
            }
            let id = s[i];
            assert(ids(s@)[i as int] == id as nat);
            proof {
                lemma_connection_next(v, ids(s@), i as nat);
            }
            let Ghost(c) = self.connection_step(id);
            proof {
                cost = cost + c + 1;
                lemma_copying_trans(*old(self), a, *self);
            }
            i += 1;
        }
        Ghost(cost)
    }

    /// One of them.
    fn connection_step(&mut self, id: usize) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
        ensures
            copying(*old(self), *final(self)),
            final(self).v() == connection_step(old(self).v(), id as nat),
            c@ <= 4000,
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Nodes::nearest_select);
        hide(Nodes::reflected);
        hide(Nodes::multiple);
        hide(Builder::perform);
        hide(Builder::connected);
        proof {
            lemma_two(self.nodes.v(), id as nat, "option", "selectedcontent");
            self.lemma_forest();
            self.lemma_same_nodes();
        }
        let (option, Ghost(c0)) = self.nodes.named(id, words!["option"]);
        let (content, Ghost(c1)) = self.nodes.named(id, words!["selectedcontent"]);
        if !option && !content {
            return Ghost(c0 + c1);
        }
        self.turn();
        let (connected, Ghost(c2)) = self.connected(id);
        let ghost mut cost: nat = c0 + c1 + c2 + 2;
        let mut which: Option<usize> = None;
        if connected {
            if option {
                let (near, Ghost(c3)) = self.nodes.nearest_select(id);
                proof {
                    cost = cost + c3;
                    lemma_nearest_there(self.nodes.v(), id as nat);
                }
                if let Some(select) = near {
                    proof {
                        lemma_size_there(self.nodes, select as nat);
                    }
                    let (many, Ghost(c4)) = self.nodes.multiple(select);
                    proof {
                        cost = cost + c4;
                    }
                    if !many {
                        which = Some(select);
                    }
                }
            } else {
                let (r, Ghost(c3)) = self.nodes.reflected(id);
                proof {
                    cost = cost + c3;
                    lemma_reflected_there(self.nodes.v(), id as nat);
                }
                which = r.0;
            }
        }
        self.spend(Ghost(cost));
        let ghost a = *self;
        if let Some(select) = which {
            let Ghost(c) = self.perform(select, Ghost(0));
            proof {
                lemma_copying_trans(*old(self), a, *self);
            }
            self.spend(Ghost(c));
        }
        Ghost(0)
    }

    /// The spec's `insert_node`. For an element with nothing in it that is not an `option` or a `selectedcontent`,
    /// this only puts it there.
    #[allow(clippy::len_zero)]
    pub(super) fn insert_node(&mut self, id: usize, l: LocationX) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            roomy(*old(self)),
            id < old(self).nodes.at@.len(),
            l.parent < old(self).nodes.at@.len(),
            old(self).nodes.v().parent(id as nat) is None,
            !(old(self).nodes.v().at[id as int].data is Fragment),
            !inside(old(self).nodes.v(), l.parent as nat, id as nat),
        ensures
            final(self).v() == old(self).v().insert_node(id as nat, location_view(l)),
            moving(*old(self), *final(self)),
            c@ <= 29_000 * old(self).unit() + 2100,
            old(self).nodes.v().children(id as nat).len() == 0 && !old(self).nodes.v().is_html(
                id as nat,
                names(seq!["option", "selectedcontent"]),
            ) && l.before is None ==> c@ <= 2003,
    {
        proof {
            reveal(Builder::insert_node);
            self.nodes.lemma_children(id as int);
            self.lemma_forest();
        }
        let ghost a = *self;
        let ghost n = self.nodes.v();
        let ghost m = n.insert(id as nat, location_view(l));
        let leaf = self.nodes.at[id].children.len() == 0;
        let (some, Ghost(c0)) = if leaf {
            self.nodes.named(id, words!["option", "selectedcontent"])
        } else {
            (true, Ghost(0))
        };
        let Ghost(c1) = self.link(id, l);
        let ghost b = *self;
        proof {
            lemma_linked(n, id as nat, location_view(l));
            a.lemma_same_nodes();
            b.lemma_same_nodes();
            lemma_data_kept(n, id as nat, location_view(l));
            lemma_moving_made(a, b);
        }
        if !some {
            proof {
                lemma_alone(m, id as nat);
                lemma_steps_none(b.v(), n, id as nat);
            }
            return Ghost(c0 + c1 + 1);
        }
        let (s, Ghost(c2)) = self.nodes.descendants(id, true);
        proof {
            b.lemma_forest();
            lemma_all_in(m, seq![id as nat]);
        }
        let Ghost(c3) = self.insertion_steps(&s, id, Ghost(n));
        let ghost d = *self;
        let Ghost(c4) = self.connection_steps(&s);
        proof {
            lemma_moving_trans(b, d, *self);
            lemma_moving_trans(a, b, *self);
        }
        Ghost(c0 + c1 + c2 + c3 + c4)
    }

    /// The removing steps for the node `id`, which was in `up`, and all that is in it: the spec's `removed`, for
    /// a tree builder `b` that has another tree.
    fn gone(&mut self, id: usize, up: Option<usize>, before: Ghost<Nodes>, b: Ghost<Builder>) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
            b@ == (Builder { nodes: b@.nodes, ..old(self).v() }),
            forall|x: nat| #[trigger] b@.nodes.element(x) == old(self).nodes.v().element(x),
            rehung(old(self).nodes.v(), before@, id as nat, id_view(up)),
        ensures
            final(self).apart(),
            *final(self) == (Bld { selects: final(self).selects, cost: final(self).cost, ..*old(self) }),
            final(self).unit() == old(self).unit(),
            final(self).selects.turns@ >= old(self).selects.turns@,
            b@.removed(before@, old(self).nodes.v(), id as nat) == (Builder { nodes: b@.nodes, ..final(self).v() }),
            old(self).nodes.v().one_is(
                old(self).nodes.v().descendants(seq![id as nat], old(self).nodes.v().at.len()),
                old(self).nodes.v().descendants(seq![id as nat], old(self).nodes.v().at.len()).len(),
                names(seq!["option"]),
            ) ==> final(self).credit() >= old(self).credit() + 50_000 * old(self).unit(),
            final(self).credit() >= old(self).credit(),
            c@ <= 2020 * old(self).nodes.v().descendants(seq![id as nat], old(self).nodes.v().at.len()).len() + 10,
    {
        let ghost after = self.nodes.v();
        proof {
            self.lemma_forest();
        }
        let (s, Ghost(c0)) = self.nodes.descendants(id, true);
        let ghost mut cost: nat = c0;
        let ghost w = ids(s@);
        let mut i: usize = 0;
        while i < s.len()
            invariant
                i <= s@.len(),
                w == ids(s@),
                after == self.nodes.v(),
                self.apart(),
                *self == (Bld { selects: self.selects, cost: self.cost, ..*old(self) }),
                self.unit() == old(self).unit(),
                self.selects.turns@ >= old(self).selects.turns@,
                forall|k: int| 0 <= k < s@.len() ==> #[trigger] s@[k] < self.nodes.at@.len(),
                id < self.nodes.at@.len(),
                forall|x: nat| #[trigger] b@.nodes.element(x) == after.element(x),
                rehung(after, before@, id as nat, id_view(up)),
                b@.removing_steps(before@, after, w, i as nat) == (Builder { nodes: b@.nodes, ..self.v() }),
                after.one_is(w, i as nat, names(seq!["option"])) ==> self.credit() >= old(self).credit() + 50_000 * old(self).unit(),
                self.credit() >= old(self).credit(),
                cost <= c0 + 2001 * i,
            decreases s@.len() - i,
        {
            let x = s[i];
            assert(w[i as int] == x as nat);
            let Ghost(c) = self.gone_step(x, id, up, before, b);
            proof {
                cost = cost + c + 1;
            }
            i += 1;
        }
        Ghost(cost)
    }

    /// The same for one of them.
    #[verifier::rlimit(40)]
    #[allow(unused_variables)]
    fn gone_step(&mut self, x: usize, id: usize, up: Option<usize>, before: Ghost<Nodes>, b: Ghost<Builder>) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            x < old(self).nodes.at@.len(),
            id < old(self).nodes.at@.len(),
            forall|y: nat| #[trigger] b@.nodes.element(y) == old(self).nodes.v().element(y),
            rehung(old(self).nodes.v(), before@, id as nat, id_view(up)),
        ensures
            final(self).apart(),
            *final(self) == (Bld { selects: final(self).selects, cost: final(self).cost, ..*old(self) }),
            final(self).unit() == old(self).unit(),
            final(self).selects.turns@ >= old(self).selects.turns@,
            removing_step(Builder { nodes: b@.nodes, ..old(self).v() }, before@, old(self).nodes.v(), x as nat) == (Builder {
                nodes: b@.nodes,
                ..final(self).v()
            }),
            old(self).nodes.v().is_html(x as nat, names(seq!["option"])) ==> final(self).credit() >= old(self).credit() + 50_000
                * old(self).unit(),
            final(self).credit() >= old(self).credit(),
            c@ <= 2000,
    {
        hide(rehung);
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Bld::unit);
        hide(Nodes::nearest_select);
        hide(Builder::option_moved);
        hide(removing_step);
        proof {
            self.lemma_len();
            self.lemma_same_nodes();
        }
        let (option, Ghost(c0)) = self.nodes.named(x, words!["option"]);
        if !option {
            proof {
                lemma_removing_not(b@.nodes, self.v(), before@, x as nat);
            }
            return Ghost(c0);
        }
        let (left, Ghost(c1)) = self.nodes.left(x, id, up, before);
        self.move_turn(x, left, true, Ghost(c0 + c1));
        proof {
            lemma_removing_step(b@.nodes, old(self).v(), before@, x as nat, id_view(left), self.v());
        }
        Ghost(0)
    }

    /// The spec's `remove_node`.
    pub(super) fn remove_node(&mut self, id: usize) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            id < old(self).nodes.at@.len(),
        ensures
            final(self).v() == old(self).v().remove_node(id as nat),
            moving(*old(self), *final(self)),
            final(self).nodes.v() == old(self).nodes.v().remove(id as nat),
            final(self).unit() == old(self).unit(),
            final(self).aside == old(self).aside,
            final(self).nodes.v().parent(id as nat) is None,
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
            roomy(*old(self)) ==> roomy(*final(self)),
            c@ <= 2100 * old(self).unit() + 20,
    {
        let ghost v = self.v();
        let ghost n = self.nodes.v();
        let up = self.nodes.parent(id);
        proof {
            reveal(Builder::remove_node);
            lemma_unlinked(n, id as nat);
        }
        let Ghost(c0) = self.unlink(id);
        proof {
            let m = self.nodes.v();
            self.lemma_forest();
            old(self).lemma_same_nodes();
            self.lemma_same_nodes();
            lemma_data_kept(n, id as nat, Location { parent: 0, before: None });
            lemma_moving_made(*old(self), *self);
            lemma_apart_one(m, id as nat);
            lemma_walk_len(m, seq![id as nat], m.at.len());
            lemma_all_in(m, seq![id as nat]);
        }
        let Ghost(c1) = self.gone(id, up, Ghost(n), Ghost(v));
        Ghost(c0 + c1)
    }

    /// The same, as an operation.
    pub fn detach(&mut self, id: usize)
        requires
            old(self).inv(),
            id < old(self).v().nodes.at.len(),
        ensures
            did(*old(self), *final(self), old(self).v().remove_node(id as nat), 1),
    {
        let Ghost(c) = self.remove_node(id);
        self.pay(Ghost(c), Ghost(1));
    }

    /// One of `s` is an option.
    #[allow(clippy::ptr_arg)]
    fn has_option(&self, s: &Vec<usize>) -> (r: (bool, Ghost<nat>))
        ensures
            r.0 == self.nodes.v().one_is(ids(s@), s@.len(), names(seq!["option"])),
            r.1@ <= 2001 * s@.len() + 1,
    {
        let ghost v = self.nodes.v();
        let ghost w = ids(s@);
        let ghost mut cost: nat = 1;
        let mut i = s.len();
        while i > 0
            invariant
                i <= s@.len(),
                w == ids(s@),
                v == self.nodes.v(),
                v.one_is(w, s@.len(), names(seq!["option"])) == v.one_is(w, i as nat, names(seq!["option"])),
                cost <= 2001 * (s@.len() - i) + 1,
            decreases i,
        {
            let x = s[i - 1];
            assert(w[i - 1] == x as nat);
            let (b, Ghost(c)) = self.nodes.named(x, words!["option"]);
            proof {
                cost = cost + c + 1;
            }
            if b {
                return (true, Ghost(cost));
            }
            i -= 1;
        }
        (false, Ghost(cost))
    }

    /// The child of `p` at the place `i + m` is next. The children from the place `i` on, before the place `i + k`, are
    /// taken out already. The result is the new `k`.
    #[allow(unused_variables)]
    fn remove_next(&mut self, p: usize, i: usize, k: usize, m: usize, a: Ghost<Bld>) -> (r: (usize, Ghost<nat>))
        requires
            a@.apart(),
            p < a@.nodes.at@.len(),
            i + m < a@.nodes.v().children(p as nat).len(),
            cutting(a@, *old(self), p as nat, i as nat, k as nat, m as nat),
        ensures
            cutting(a@, *final(self), p as nat, i as nat, r.0 as nat, m as nat + 1),
            ({
                let n = a@.nodes.v();
                let s = n.children(p as nat);
                r.1@ + 4100 * all_in(n, s.subrange(i + m + 1, s.len() as int)).len() <= 4100 * all_in(
                    n,
                    s.subrange(i + m, s.len() as int),
                ).len() + 40
            }),
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Bld::unit);
        hide(Nodes::remove_between);
        hide(Nodes::descendants);
        hide(all_in);
        hide(Nodes::one_is);
        hide(removing_step);
        hide(Builder::removing_steps);
        let ghost g = *self;
        let ghost n = a@.nodes.v();
        let ghost q = p as nat;
        let ghost s = n.children(q);
        proof {
            a@.lemma_forest();
            a@.lemma_same_nodes();
            self.lemma_same_nodes();
            self.lemma_forest();
            lemma_child_after(n, q, i as nat, k as nat, m as nat);
            self.nodes.lemma_children(p as int);
            assert(ids(self.nodes.at@[p as int].children@).len() == s.len() - k);
            a@.nodes.lemma_children(p as int);
            assert(ids(a@.nodes.at@[p as int].children@).len() == s.len());
            assert(a@.nodes.at@[p as int].children.len() <= usize::MAX);
            lemma_child_walk(n, q, i as nat, k as nat, m as nat);
        }
        let x = self.nodes.at[p].children[i + (m - k)];
        proof {
            assert(ids(self.nodes.at@[p as int].children@)[i + (m - k)] == x as nat);
            assert(x as nat == s[i + m]);
        }
        let (d, Ghost(c0)) = self.nodes.descendants(x, true);
        let (some, Ghost(c1)) = self.has_option(&d);
        let ghost after = n.remove_between(q, i as nat, (i + m + 1) as nat);
        let ghost before = n.remove_between(q, i as nat, (i + m) as nat);
        let ghost b = a@.v().children_removed(q, i as nat, m as nat);
        proof {
            lemma_step_removed(a@.v(), q, i as nat, m as nat);
            lemma_is_cut(n, q, i as nat, (i + m + 1) as nat);
            lemma_cut_elements(n, q, i as nat, (i + k) as nat);
            lemma_cut_elements(n, q, i as nat, (i + m + 1) as nat);
        }
        if some {
            let Ghost(c2) = self.cut(p, i, i + (m + 1 - k));
            proof {
                lemma_cut_twice(n, q, i as nat, k as nat, m as nat);
                self.lemma_same_nodes();
                lemma_cut_parents(n, q, i as nat, m as nat);
                lemma_one_is_same(g.nodes.v(), after, ids(d@), d@.len(), names(seq!["option"]));
                assert(self.nodes.v() == after);
            }
            let Ghost(c3) = self.gone(x, Some(p), Ghost(before), Ghost(b));
            self.spend(Ghost(c2));
            (m + 1, Ghost(c0 + c1 + c3))
        } else {
            proof {
                lemma_one_is_same(n, self.nodes.v(), ids(d@), d@.len(), names(seq!["option"]));
                lemma_removed_none(b, before, after, ids(d@), d@.len());
            }
            (k, Ghost(c0 + c1))
        }
    }

    /// The spec's `children_removed` for the children of `p` from the place `i` on, before the place `j`, with
    /// taking them out. They are taken out together where the steps for it do nothing in between.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(super) fn remove_children(&mut self, p: usize, i: usize, j: usize) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            p < old(self).nodes.at@.len(),
            i <= j <= old(self).nodes.v().children(p as nat).len(),
        ensures
            final(self).v() == (Builder {
                nodes: old(self).v().nodes.remove_between(p as nat, i as nat, j as nat),
                ..old(self).v().children_removed(p as nat, i as nat, (j - i) as nat)
            }),
            moving(*old(self), *final(self)),
            final(self).unit() == old(self).unit(),
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
            c@ <= 4200 * old(self).unit() + 10,
    {
        hide(Bld::shaped);
        hide(Bld::v);
        hide(Bld::credit);
        hide(Bld::unit);
        hide(Nodes::remove_between);
        hide(all_in);
        let ghost a = *self;
        let ghost n = self.nodes.v();
        let ghost q = p as nat;
        let ghost s = n.children(q);
        let t = j - i;
        proof {
            reveal(Builder::children_removed);
            self.lemma_same_nodes();
            self.lemma_forest();
            self.lemma_unit();
            lemma_cut_none(n, q, i as nat);
            lemma_room(n, s.subrange(i as int, s.len() as int));
            assert(a.v().children_removed(q, i as nat, 0) == a.v());
        }
        // How many steps are done for, and how many of these nodes are taken out.
        let mut m: usize = 0;
        let mut k: usize = 0;
        let ghost mut cost: nat = 0;
        while m < t
            invariant
                k <= m <= t,
                t == j - i,
                i <= j <= s.len(),
                q == p as nat,
                q < a.nodes.at@.len(),
                n == a.nodes.v(),
                s == n.children(q),
                a.apart(),
                cutting(a, *self, q, i as nat, k as nat, m as nat),
                cost + 4100 * all_in(n, s.subrange(i + m, s.len() as int)).len() <= 4100 * n.at.len() + 41 * m,
            decreases t - m,
        {
            let (next, Ghost(c)) = self.remove_next(p, i, k, m, Ghost(a));
            proof {
                cost = cost + c + 1;
            }
            k = next;
            m += 1;
        }
        proof {
            self.lemma_same_nodes();
            assert(i + t == j);
        }
        if k < t {
            let Ghost(c) = self.cut(p, i, i + (t - k));
            proof {
                self.lemma_same_nodes();
                cost = cost + c;
                lemma_cut_twice(n, q, i as nat, k as nat, (t - 1) as nat);
            }
        }
        proof {
            self.lemma_same_nodes();
            lemma_is_cut(n, q, i as nat, j as nat);
            lemma_cut_elements(n, q, i as nat, j as nat);
            assert(self.nodes.v() == n.remove_between(q, i as nat, j as nat));
            lemma_moving_made(a, *self);
        }
        Ghost(cost + 1)
    }

    /// All children of `from` go into `to`, which has none: the steps for taking them out, and the spec's
    /// `take_children`.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(super) fn move_children(&mut self, from: usize, to: usize) -> (c: Ghost<nat>)
        requires
            old(self).apart(),
            from < old(self).nodes.at@.len(),
            to < old(self).nodes.at@.len(),
            from != to,
            old(self).nodes.v().children(to as nat).len() == 0,
            old(self).nodes.v().parent(to as nat) is None,
        ensures
            final(self).v() == (Builder {
                nodes: old(self).v().nodes.take_children(from as nat, to as nat),
                ..old(self).v().children_removed(from as nat, 0, old(self).v().nodes.children(from as nat).len())
            }),
            moving(*old(self), *final(self)),
            final(self).unit() == old(self).unit(),
            final(self).nodes.at@.len() == old(self).nodes.at@.len(),
            roomy(*old(self)) ==> roomy(*final(self)),
            c@ <= 4300 * old(self).unit() + 20,
    {
        let ghost a = *self;
        let ghost n = self.nodes.v();
        proof {
            self.nodes.lemma_children(from as int);
            self.lemma_forest();
            self.lemma_unit();
            lemma_forest_take_children(n, from as nat, to as nat);
        }
        let list = copy_list(&self.nodes.at[from].children);
        let Ghost(c) = self.remove_children(from, 0, list.len());
        let ghost b = *self;
        proof {
            lemma_adopted(n, from as nat, to as nat);
            assert(ids(list@) == n.children(from as nat));
        }
        let Ghost(d) = self.nodes.adopt(list, to);
        proof {
            assert(self.nodes.v() == n.take_children(from as nat, to as nat));
            lemma_is_cut(n, from as nat, 0, n.children(from as nat).len());
            b.lemma_same_nodes();
            a.lemma_same_nodes();
            assert forall|i: int| 0 <= i < b.nodes.at@.len() implies {
                &&& (#[trigger] self.nodes.v().at[i]).children.len() <= self.nodes.full@ + self.ops@
                &&& self.nodes.v().at[i].data == b.nodes.v().at[i].data
            } by {
                assert(n.children(i as nat).len() + 1 <= a.unit());
                assert(n.children(from as nat).len() + 1 <= a.unit());
                assert(b.nodes.v().at[i].data == n.at[i].data);
            }
            Bld::lemma_moved(b, *self);
            self.lemma_unit();
            a.lemma_same_nodes();
            lemma_moving_made(a, *self);
            if roomy(a) {
                assert forall|i: int| 0 <= i < self.nodes.at@.len() implies (#[trigger] self.nodes.at@[i]).children@.len()
                    < self.nodes.full@ + self.ops@ by {
                    assert(self.nodes.v().at[i] == node_view(self.nodes.at@[i]));
                    assert(n.at[i] == node_view(a.nodes.at@[i]));
                    assert(n.at[from as int] == node_view(a.nodes.at@[from as int]));
                    assert(a.nodes.at@[i].children@.len() < a.nodes.full@ + a.ops@);
                    assert(a.nodes.at@[from as int].children@.len() < a.nodes.full@ + a.ops@);
                }
            }
        }
        Ghost(c + d + 2 * list@.len() + 1)
    }
}

} // verus!
