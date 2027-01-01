//! [`super::frame`] for copying, and for the steps when nodes come and go (`select.rs`).

use super::frame::op;
#[cfg(verus_only)]
use super::frame::*;
#[cfg(verus_only)]
use crate::adoption::*;
#[cfg(verus_only)]
use crate::builder::*;
#[cfg(verus_only)]
use crate::foreign::*;
#[cfg(verus_only)]
use crate::patch::*;
#[cfg(verus_only)]
use crate::select::*;
#[cfg(verus_only)]
use crate::tokenizer::{State, Token};
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

// Choosing, copying and the steps when nodes come and go (`select.rs`).

op!(st_option_joins, li_option_joins, b.option_joins(id: nat));

verus! {

pub broadcast proof fn st_copy_single(b: Builder, id: nat, parent: nat)
    ensures
        steady(b, #[trigger] b.copy_single(id, parent)),
{
    broadcast use st_option_joins;
}

pub broadcast proof fn li_copy_single(b: Builder, c: Builder, id: nat, parent: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.copy_single(id, parent), #[trigger] c.copy_single(id, parent)),
{
    hide(Builder::copy_single);
    st_copy_single(b, id, parent);
    st_copy_single(c, id, parent);
    if same(b, c) {
        sm_copy_single(b, c, id, parent);
    }
}

} // verus!

verus! {

pub broadcast proof fn st_copy_node(b: Builder, id: nat, parent: nat, n: nat, exclude: bool)
    ensures
        steady(b, #[trigger] b.copy_node(id, parent, n, exclude)),
    decreases n, 0nat,
{
    if n > 0 {
        let new = b.nodes.at.len();
        let m = (n - 1) as nat;
        let d = b.copy_single(id, parent);
        st_copy_single(b, id, parent);
        let s = b.nodes.children(id);
        match b.nodes.element(id) {
            Some(Element { content: Some(c), .. }) => {
                let t = b.nodes.children(c);
                st_copy_nodes(d, t, t.len(), new + 1, m, false);
                st_copy_nodes(d.copy_nodes(t, t.len(), new + 1, m, false), s, s.len(), new, m, exclude);
            },
            _ => {
                st_copy_nodes(d, s, s.len(), new, m, exclude);
            },
        }
    }
}

pub broadcast proof fn st_copy_nodes(b: Builder, s: Seq<nat>, k: nat, parent: nat, n: nat, exclude: bool)
    ensures
        steady(b, #[trigger] b.copy_nodes(s, k, parent, n, exclude)),
    decreases n, k,
{
    if 0 < k <= s.len() {
        st_copy_nodes(b, s, (k - 1) as nat, parent, n, exclude);
        st_copy_node(b.copy_nodes(s, (k - 1) as nat, parent, n, exclude), s[k - 1], parent, n, exclude);
    }
}

/// Copying does not look at the limit.
proof fn sm_copy_single(b: Builder, c: Builder, id: nat, parent: nat)
    requires
        same(b, c),
    ensures
        same(b.copy_single(id, parent), c.copy_single(id, parent)),
{
}

pub proof fn sm_copy_node(b: Builder, c: Builder, id: nat, parent: nat, n: nat, exclude: bool)
    requires
        same(b, c),
    ensures
        same(b.copy_node(id, parent, n, exclude), c.copy_node(id, parent, n, exclude)),
    decreases n, 0nat,
{
    hide(Builder::copy_single);
    if n > 0 {
        let new = b.nodes.at.len();
        let m = (n - 1) as nat;
        let d = b.copy_single(id, parent);
        let e = c.copy_single(id, parent);
        sm_copy_single(b, c, id, parent);
        let s = b.nodes.children(id);
        match b.nodes.element(id) {
            Some(Element { content: Some(x), .. }) => {
                let t = b.nodes.children(x);
                sm_copy_nodes(d, e, t, t.len(), new + 1, m, false);
                sm_copy_nodes(
                    d.copy_nodes(t, t.len(), new + 1, m, false),
                    e.copy_nodes(t, t.len(), new + 1, m, false),
                    s,
                    s.len(),
                    new,
                    m,
                    exclude,
                );
            },
            _ => {
                sm_copy_nodes(d, e, s, s.len(), new, m, exclude);
            },
        }
    }
}

pub proof fn sm_copy_nodes(b: Builder, c: Builder, s: Seq<nat>, k: nat, parent: nat, n: nat, exclude: bool)
    requires
        same(b, c),
    ensures
        same(b.copy_nodes(s, k, parent, n, exclude), c.copy_nodes(s, k, parent, n, exclude)),
    decreases n, k,
{
    if 0 < k <= s.len() {
        let j = (k - 1) as nat;
        sm_copy_nodes(b, c, s, j, parent, n, exclude);
        sm_copy_node(
            b.copy_nodes(s, j, parent, n, exclude),
            c.copy_nodes(s, j, parent, n, exclude),
            s[k - 1],
            parent,
            n,
            exclude,
        );
    }
}

pub proof fn st_copy_options(b: Builder, s: Seq<nat>, k: nat, parent: nat)
    ensures
        steady(b, b.copy_options(s, k, parent)),
    decreases k,
{
    hide(Builder::copy_single);
    hide(Builder::copy_nodes);
    broadcast use {st_copy_single, st_copy_nodes};
    if 0 < k <= s.len() {
        st_copy_options(b, s, (k - 1) as nat, parent);
    }
}

pub proof fn sm_copy_options(b: Builder, c: Builder, s: Seq<nat>, k: nat, parent: nat)
    requires
        same(b, c),
    ensures
        same(b.copy_options(s, k, parent), c.copy_options(s, k, parent)),
    decreases k,
{
    hide(Builder::copy_nodes);
    hide(Builder::copy_single);
    if 0 < k <= s.len() {
        let j = (k - 1) as nat;
        sm_copy_options(b, c, s, j, parent);
        let (d, e) = (b.copy_options(s, j, parent), c.copy_options(s, j, parent));
        let o = s[k - 1];
        let new = d.nodes.at.len();
        let (x, y) = (d.copy_single(o, parent), e.copy_single(o, parent));
        sm_copy_single(d, e, o, parent);
        let t = if x.selects.selected.contains(o) {
            x.selects.selected.insert(new)
        } else {
            x.selects.selected.remove(new)
        };
        let z = x.nodes.children(o);
        sm_copy_nodes(
            Builder { selects: Selects { selected: t, ..x.selects }, ..x },
            Builder { selects: Selects { selected: t, ..y.selects }, ..y },
            z,
            z.len(),
            new,
            x.nodes.at.len(),
            true,
        );
    }
}

pub proof fn li_turn(b: Builder, c: Builder)
    requires
        like(b, c),
    ensures
        like(b.turn(), c.turn()),
{
}

pub broadcast proof fn st_refill(b: Builder, id: nat, select: nat)
    ensures
        steady(b, #[trigger] b.refill(id, select)),
{
    hide(Builder::copy_nodes);
    broadcast use {st_copy_nodes, sz_remove_between};
    let d = Builder { nodes: b.nodes.remove_between(id, 0, b.nodes.children(id).len()), ..b.turn() };
    let s = d.nodes.options(select);
    st_copy_options(d, s, s.len(), id);
}

/// The one place that looks at the limit. Where only one of the two stops, both are past the smaller limit.
pub broadcast proof fn li_refill(b: Builder, c: Builder, id: nat, select: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.refill(id, select), #[trigger] c.refill(id, select)),
{
    st_refill(b, id, select);
    st_refill(c, id, select);
    if same(b, c) && b.nodes.size <= b.most {
        let d = Builder { nodes: b.nodes.remove_between(id, 0, b.nodes.children(id).len()), ..b.turn() };
        let e = Builder { nodes: d.nodes, ..c.turn() };
        let s = d.nodes.options(select);
        sm_copy_options(d, e, s, s.len(), id);
        if let Some(o) = d.nodes.first_selected(s, 0, d.selects.selected) {
            let t = d.nodes.children(o);
            sm_copy_nodes(d, e, t, t.len(), id, d.nodes.at.len(), true);
        }
    }
}

} // verus!

verus! {

pub broadcast proof fn st_refill_each(b: Builder, s: Seq<nat>, k: nat, select: nat)
    ensures
        steady(b, #[trigger] b.refill_each(s, k, select)),
    decreases k,
{
    hide(Builder::refill);
    broadcast use {st_refill, li_refill};
    if 0 < k <= s.len() {
        st_refill_each(b, s, (k - 1) as nat, select);
    }
}

pub broadcast proof fn li_refill_each(b: Builder, c: Builder, s: Seq<nat>, k: nat, select: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.refill_each(s, k, select), #[trigger] c.refill_each(s, k, select)),
    decreases k,
{
    hide(Builder::refill);
    broadcast use {st_refill, li_refill};
    st_refill_each(b, s, k, select);
    st_refill_each(c, s, k, select);
    if 0 < k <= s.len() {
        li_refill_each(b, c, s, (k - 1) as nat, select);
    }
}

} // verus!

op!(st_not_pending, li_not_pending, b.not_pending(select: nat));

verus! {

pub broadcast proof fn st_update(b: Builder, select: nat)
    ensures
        steady(b, #[trigger] b.update(select)),
{
    hide(Builder::refill_each);
    broadcast use st_refill_each;
}

pub broadcast proof fn li_update(b: Builder, c: Builder, select: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.update(select), #[trigger] c.update(select)),
{
    hide(Builder::refill_each);
    hide(Builder::is_open);
    broadcast use {li_refill_each, re_is_open};
    assert(like(b, c) ==> like(b.not_pending(select).turn(), c.not_pending(select).turn()));
    st_update(b, select);
    st_update(c, select);
}

} // verus!

op!(st_queue_update, li_queue_update, b.queue_update(nodes: Nodes, select: nat), re_is_open);
op!(st_perform, li_perform, b.perform(select: nat), st_update, li_update);

verus! {

/// The microtasks that wait are the same for both.
pub broadcast proof fn st_perform_first(b: Builder, n: nat)
    ensures
        steady(b, #[trigger] b.perform_first(n)),
    decreases n,
{
    hide(Builder::perform);
    broadcast use st_perform;
    if 0 < n <= b.selects.queue.len() {
        st_perform_first(b, (n - 1) as nat);
    }
}

pub broadcast proof fn li_perform_first(b: Builder, c: Builder, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.perform_first(n), #[trigger] c.perform_first(n)),
    decreases n,
{
    hide(Builder::perform);
    broadcast use li_perform;
    st_perform_first(b, n);
    st_perform_first(c, n);
    if 0 < n <= b.selects.queue.len() && same(b, c) {
        li_perform_first(b, c, (n - 1) as nat);
    }
}

pub broadcast proof fn st_checkpoint(b: Builder)
    ensures
        steady(b, #[trigger] b.checkpoint()),
{
    reveal(Builder::checkpoint);
    st_perform_first(b, b.selects.queue.len());
}

pub broadcast proof fn li_checkpoint(b: Builder, c: Builder)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.checkpoint(), #[trigger] c.checkpoint()),
{
    hide(Builder::perform_first);
    reveal(Builder::checkpoint);
    st_checkpoint(b);
    st_checkpoint(c);
    li_perform_first(b, c, b.selects.queue.len());
}

} // verus!

op!(st_option_moved, li_option_moved, b.option_moved(nodes: Nodes, id: nat, select: nat, queue: bool), st_queue_update, li_queue_update);

verus! {

pub broadcast proof fn st_insertion_steps(b: Builder, before: Nodes, s: Seq<nat>, n: nat)
    ensures
        steady(b, #[trigger] b.insertion_steps(before, s, n)),
    decreases n,
{
    hide(Builder::option_moved);
    hide(Builder::queue_update);
    hide(Builder::connected);
    broadcast use {st_option_moved, li_option_moved, st_queue_update, li_queue_update, re_connected};
    if 0 < n <= s.len() {
        st_insertion_steps(b, before, s, (n - 1) as nat);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_insertion_steps(b: Builder, c: Builder, before: Nodes, s: Seq<nat>, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.insertion_steps(before, s, n), #[trigger] c.insertion_steps(before, s, n)),
    decreases n,
{
    hide(Builder::option_moved);
    hide(Builder::queue_update);
    hide(Builder::connected);
    broadcast use {st_option_moved, li_option_moved, st_queue_update, li_queue_update, re_connected};
    st_insertion_steps(b, before, s, n);
    st_insertion_steps(c, before, s, n);
    if 0 < n <= s.len() && like(b, c) {
        li_insertion_steps(b, c, before, s, (n - 1) as nat);
        li_turn(b.insertion_steps(before, s, (n - 1) as nat), c.insertion_steps(before, s, (n - 1) as nat));
    }
}

} // verus!

verus! {

pub broadcast proof fn st_connection_steps(b: Builder, s: Seq<nat>, n: nat)
    ensures
        steady(b, #[trigger] b.connection_steps(s, n)),
    decreases n,
{
    hide(Builder::perform);
    hide(Builder::connected);
    broadcast use {st_perform, li_perform, re_connected};
    if 0 < n <= s.len() {
        st_connection_steps(b, s, (n - 1) as nat);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_connection_steps(b: Builder, c: Builder, s: Seq<nat>, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.connection_steps(s, n), #[trigger] c.connection_steps(s, n)),
    decreases n,
{
    hide(Builder::perform);
    hide(Builder::connected);
    broadcast use {st_perform, li_perform, re_connected};
    st_connection_steps(b, s, n);
    st_connection_steps(c, s, n);
    if 0 < n <= s.len() && like(b, c) {
        li_connection_steps(b, c, s, (n - 1) as nat);
        li_turn(b.connection_steps(s, (n - 1) as nat), c.connection_steps(s, (n - 1) as nat));
    }
}

} // verus!

verus! {

pub broadcast proof fn st_removing_steps(b: Builder, before: Nodes, after: Nodes, s: Seq<nat>, n: nat)
    ensures
        steady(b, #[trigger] b.removing_steps(before, after, s, n)),
    decreases n,
{
    hide(Builder::option_moved);
    broadcast use {st_option_moved, li_option_moved};
    if 0 < n <= s.len() {
        st_removing_steps(b, before, after, s, (n - 1) as nat);
    }
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_removing_steps(b: Builder, c: Builder, before: Nodes, after: Nodes, s: Seq<nat>, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.removing_steps(before, after, s, n), #[trigger] c.removing_steps(before, after, s, n)),
    decreases n,
{
    hide(Builder::option_moved);
    broadcast use {st_option_moved, li_option_moved};
    st_removing_steps(b, before, after, s, n);
    st_removing_steps(c, before, after, s, n);
    if 0 < n <= s.len() && like(b, c) {
        li_removing_steps(b, c, before, after, s, (n - 1) as nat);
        li_turn(b.removing_steps(before, after, s, (n - 1) as nat), c.removing_steps(before, after, s, (n - 1) as nat));
    }
}

} // verus!

op!(st_removed, li_removed, b.removed(before: Nodes, after: Nodes, id: nat), st_removing_steps, li_removing_steps);

verus! {

pub broadcast proof fn st_insert_node(b: Builder, id: nat, l: Location)
    ensures
        steady(b, #[trigger] b.insert_node(id, l)),
{
    hide(Builder::insertion_steps);
    hide(Builder::connection_steps);
    reveal(Builder::insert_node);
    broadcast use {st_insertion_steps, st_connection_steps};
}

pub broadcast proof fn li_insert_node(b: Builder, c: Builder, id: nat, l: Location)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.insert_node(id, l), #[trigger] c.insert_node(id, l)),
{
    hide(Builder::insertion_steps);
    hide(Builder::connection_steps);
    reveal(Builder::insert_node);
    broadcast use {li_insertion_steps, li_connection_steps};
    let n = b.nodes.insert(id, l);
    assert(same(b, c) ==> like(Builder { nodes: n, ..b }, Builder { nodes: n, ..c }));
    st_insert_node(b, id, l);
    st_insert_node(c, id, l);
}

pub broadcast proof fn st_remove_node(b: Builder, id: nat)
    ensures
        steady(b, #[trigger] b.remove_node(id)),
{
    reveal(Builder::remove_node);
    st_removed(b, b.nodes, b.nodes.remove(id), id);
}

/// Removing copies nothing.
pub broadcast proof fn li_remove_node(b: Builder, c: Builder, id: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.remove_node(id), #[trigger] c.remove_node(id)),
{
    st_remove_node(b, id);
    st_remove_node(c, id);
    if same(b, c) {
        reveal(Builder::remove_node);
        sm_removed(b, c, b.nodes, b.nodes.remove(id), id);
    }
}

proof fn sm_option_moved(b: Builder, c: Builder, nodes: Nodes, id: nat, select: nat, queue: bool)
    requires
        same(b, c),
    ensures
        same(b.option_moved(nodes, id, select, queue), c.option_moved(nodes, id, select, queue)),
{
}

proof fn sm_removing_steps(b: Builder, c: Builder, before: Nodes, after: Nodes, s: Seq<nat>, n: nat)
    requires
        same(b, c),
    ensures
        same(b.removing_steps(before, after, s, n), c.removing_steps(before, after, s, n)),
    decreases n,
{
    hide(Builder::option_moved);
    if 0 < n <= s.len() {
        let m = (n - 1) as nat;
        sm_removing_steps(b, c, before, after, s, m);
        if let Some(select) = before.nearest_select(s[n - 1]) {
            sm_option_moved(b.removing_steps(before, after, s, m).turn(), c.removing_steps(before, after, s, m).turn(), after, s[n - 1], select, true);
        }
    }
}

proof fn sm_removed(b: Builder, c: Builder, before: Nodes, after: Nodes, id: nat)
    requires
        same(b, c),
    ensures
        same(b.removed(before, after, id), c.removed(before, after, id)),
{
    let s = after.descendants(seq![id], after.at.len());
    sm_removing_steps(b, c, before, after, s, s.len());
}

pub broadcast proof fn st_children_removed(b: Builder, p: nat, i: nat, n: nat)
    ensures
        steady(b, #[trigger] b.children_removed(p, i, n)),
    decreases n,
{
    hide(Builder::removed);
    reveal_with_fuel(Builder::children_removed, 2);
    broadcast use st_removed;
    if n > 0 {
        st_children_removed(b, p, i, (n - 1) as nat);
    }
}

/// The same for several children.
pub broadcast proof fn sm_children_removed(b: Builder, c: Builder, p: nat, i: nat, n: nat)
    ensures
        #[trigger] same(b, c) ==> same(#[trigger] b.children_removed(p, i, n), #[trigger] c.children_removed(p, i, n)),
    decreases n,
{
    hide(Builder::removed);
    reveal_with_fuel(Builder::children_removed, 2);
    if same(b, c) && 0 < n && i + n <= b.nodes.children(p).len() {
        let m = (n - 1) as nat;
        sm_children_removed(b, c, p, i, m);
        sm_removed(
            b.children_removed(p, i, m),
            c.children_removed(p, i, m),
            b.nodes.remove_between(p, i, i + m),
            b.nodes.remove_between(p, i, i + n),
            b.nodes.children(p)[(i + m) as int],
        );
    }
}

pub broadcast proof fn li_children_removed(b: Builder, c: Builder, p: nat, i: nat, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.children_removed(p, i, n), #[trigger] c.children_removed(p, i, n)),
{
    st_children_removed(b, p, i, n);
    st_children_removed(c, p, i, n);
    sm_children_removed(b, c, p, i, n);
}

pub broadcast proof fn st_finish(b: Builder, id: nat)
    ensures
        steady(b, #[trigger] b.finish(id)),
{
    hide(Builder::update);
    reveal(Builder::finish);
    broadcast use st_update;
}

#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub broadcast proof fn li_finish(b: Builder, c: Builder, id: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.finish(id), #[trigger] c.finish(id)),
{
    hide(Builder::update);
    reveal(Builder::finish);
    broadcast use li_update;
    if like(b, c) {
        li_turn(b, c);
    }
    st_finish(b, id);
    st_finish(c, id);
}

} // verus!
