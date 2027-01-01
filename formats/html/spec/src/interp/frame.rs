//! The caller's limit decides only when copying stops (`formats/html/docs/0004-tree-theorems.md`, section 7):
//! two builders that are the same but for the limit stay so, until both are larger than the smaller limit. This
//! module has the operations of the tree builder, and [`super::frame_modes`] the modes.
//!
//! Each operation has three lemmas at most: `st_` says that it makes the tree no smaller and leaves the limit
//! alone, `li_` that it keeps two builders alike, and `re_` that what it reads is the same in both.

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
use crate::tokenizer::{State, Tag, Token};
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use crate::tree_errors::Kind;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use vstd::prelude::*;

verus! {

/// `c` is `b` with a limit that is no smaller.
pub open spec fn same(b: Builder, c: Builder) -> bool {
    b.most <= c.most && c == Builder { most: c.most, ..b }
}

/// The same, or both are past the limit of `b`.
pub open spec fn like(b: Builder, c: Builder) -> bool {
    same(b, c) || (b.most <= c.most && b.nodes.size > b.most && c.nodes.size > b.most)
}

/// The tree gets no smaller, the limit stays, and what is broken stays so.
pub open spec fn steady(b: Builder, c: Builder) -> bool {
    &&& c.most == b.most
    &&& b.nodes.size <= c.nodes.size
    &&& b.broken ==> c.broken
}

} // verus!

/// An operation: a method of the builder, or a function of it.
macro_rules! op {
    ($st:ident, $li:ident, b.$f:ident($($a:ident: $t:ty),*) $(, $g:path)*) => {
        verus! {
        pub broadcast proof fn $st(b: Builder, $($a: $t),*)
            ensures
                steady(b, #[trigger] b.$f($($a),*)),
        {
            $(broadcast use $g;)*
        }

        pub broadcast proof fn $li(b: Builder, c: Builder, $($a: $t),*)
            ensures
                #[trigger] like(b, c) ==> like(#[trigger] b.$f($($a),*), #[trigger] c.$f($($a),*)),
        {
            $(broadcast use $g;)*
            $st(b, $($a),*);
            $st(c, $($a),*);
        }
        }
    };
    ($st:ident, $li:ident, $f:ident(b $(, $a:ident: $t:ty)*) $(, $g:path)*) => {
        verus! {
        pub broadcast proof fn $st(b: Builder, $($a: $t),*)
            ensures
                steady(b, #[trigger] $f(b, $($a),*)),
        {
            $(broadcast use $g;)*
        }

        pub broadcast proof fn $li(b: Builder, c: Builder, $($a: $t),*)
            ensures
                #[trigger] like(b, c) ==> like(#[trigger] $f(b, $($a),*), #[trigger] $f(c, $($a),*)),
        {
            $(broadcast use $g;)*
            $st(b, $($a),*);
            $st(c, $($a),*);
        }
        }
    };
}

/// Something that is read from the builder.
macro_rules! rd {
    ($re:ident, b.$f:ident($($a:ident: $t:ty),*) $(, $g:path)*) => {
        verus! {
        pub broadcast proof fn $re(b: Builder, c: Builder, $($a: $t),*)
            ensures
                #[trigger] same(b, c) ==> #[trigger] b.$f($($a),*) == #[trigger] c.$f($($a),*),
        {
            $(broadcast use $g;)*
        }
        }
    };
    ($re:ident, $f:ident(b $(, $a:ident: $t:ty)*) $(, $g:path)*) => {
        verus! {
        pub broadcast proof fn $re(b: Builder, c: Builder, $($a: $t),*)
            ensures
                #[trigger] same(b, c) ==> #[trigger] $f(b, $($a),*) == #[trigger] $f(c, $($a),*),
        {
            $(broadcast use $g;)*
        }
        }
    };
}

pub(crate) use op;
pub(crate) use rd;

// What is read.

rd!(re_is_open, b.is_open(id: nat));
rd!(re_current_is, b.current_is(set: Seq<Seq<u32>>));
rd!(re_adjusted_current, b.adjusted_current());
rd!(re_patch, b.patch(id: nat));
rd!(re_current_namespace, b.current_namespace());
rd!(re_context_is, b.context_is(set: Seq<Seq<u32>>));

verus! {

pub broadcast proof fn re_has_from(b: Builder, c: Builder, n: nat, set: Seq<Seq<u32>>, s: Scope)
    ensures
        #[trigger] same(b, c) ==> #[trigger] b.has_from(n, set, s) == #[trigger] c.has_from(n, set, s),
    decreases n,
{
    if n > 0 {
        re_has_from(b, c, (n - 1) as nat, set, s);
    }
}

} // verus!

verus! {

pub broadcast proof fn re_has_node_from(b: Builder, c: Builder, n: nat, id: nat)
    ensures
        #[trigger] same(b, c) ==> #[trigger] b.has_node_from(n, id) == #[trigger] c.has_node_from(n, id),
    decreases n,
{
    if n > 0 {
        re_has_node_from(b, c, (n - 1) as nat, id);
    }
}

} // verus!

verus! {

pub broadcast proof fn re_last_open(b: Builder, c: Builder, n: nat, set: Seq<Seq<u32>>)
    ensures
        #[trigger] same(b, c) ==> #[trigger] b.last_open(n, set) == #[trigger] c.last_open(n, set),
    decreases n,
{
    if n > 0 {
        re_last_open(b, c, (n - 1) as nat, set);
    }
}

} // verus!

verus! {

pub broadcast proof fn re_other_open(b: Builder, c: Builder, n: nat, set: Seq<Seq<u32>>)
    ensures
        #[trigger] same(b, c) ==> #[trigger] b.other_open(n, set) == #[trigger] c.other_open(n, set),
    decreases n,
{
    if n > 0 {
        re_other_open(b, c, (n - 1) as nat, set);
    }
}

} // verus!

verus! {

pub broadcast proof fn re_same_entries(b: Builder, c: Builder, n: nat, e: Element)
    ensures
        #[trigger] same(b, c) ==> #[trigger] b.same_entries(n, e) == #[trigger] c.same_entries(n, e),
    decreases n,
{
    if n > 0 {
        re_same_entries(b, c, (n - 1) as nat, e);
    }
}

} // verus!

verus! {

pub broadcast proof fn re_settled(b: Builder, c: Builder, n: nat)
    ensures
        #[trigger] same(b, c) ==> #[trigger] b.settled(n) == #[trigger] c.settled(n),
    decreases n,
{
    if n > 0 {
        re_settled(b, c, (n - 1) as nat);
    }
}

} // verus!

verus! {

pub broadcast proof fn re_formatting_named(b: Builder, c: Builder, n: nat, name: Seq<u32>)
    ensures
        #[trigger] same(b, c) ==> #[trigger] b.formatting_named(n, name) == #[trigger] c.formatting_named(n, name),
    decreases n,
{
    if n > 0 {
        re_formatting_named(b, c, (n - 1) as nat, name);
    }
}

} // verus!

verus! {

pub broadcast proof fn re_furthest_block(b: Builder, c: Builder, i: nat)
    ensures
        #[trigger] same(b, c) ==> #[trigger] furthest_block(b, i) == #[trigger] furthest_block(c, i),
    decreases b.open.len() - i,
{
    if i < b.open.len() {
        re_furthest_block(b, c, i + 1);
    }
}

} // verus!

rd!(re_has, b.has(set: Seq<Seq<u32>>, s: Scope), re_has_from);
rd!(re_has_node, b.has_node(id: nat), re_has_node_from);
rd!(re_has_template, b.has_template(), re_last_open);
rd!(
    re_in_template_contents,
    b.in_template_contents(),
    re_has_template,
    re_context_is
);
rd!(re_inside_of, b.inside_of(target: nat, before: Option<nat>), re_patch);
rd!(re_place_for, b.place_for(target: nat), re_last_open, re_inside_of);
rd!(re_place, b.place(), re_place_for);
rd!(re_connected, b.connected(id: nat));
rd!(re_body_element, body_element(b));
rd!(
    re_patch_scope,
    patch_scope(b, parent: nat),
    re_body_element,
    re_is_open
);
rd!(re_patch_target, patch_target(b, target: nat));

verus! {

pub broadcast group reads {
    re_is_open,
    re_current_is,
    re_adjusted_current,
    re_patch,
    re_current_namespace,
    re_context_is,
    re_has_from,
    re_has_node_from,
    re_last_open,
    re_other_open,
    re_same_entries,
    re_settled,
    re_formatting_named,
    re_furthest_block,
    re_has,
    re_has_node,
    re_has_template,
    re_in_template_contents,
    re_inside_of,
    re_place_for,
    re_place,
    re_connected,
    re_body_element,
    re_patch_scope,
    re_patch_target,
}

} // verus!

// The flags and the lists.

op!(st_fail, li_fail, b.fail());
op!(st_switch, li_switch, b.switch(m: Mode));
op!(st_switch_for_now, li_switch_for_now, b.switch_for_now(m: Mode));
op!(st_switch_tokenizer, li_switch_tokenizer, b.switch_tokenizer(s: State));
op!(st_reprocess, li_reprocess, b.reprocess(t: Token));
op!(st_stop, li_stop, b.stop());
op!(st_frameset_not_ok, li_frameset_not_ok, b.frameset_not_ok());
op!(st_acknowledge, li_acknowledge, b.acknowledge());
op!(st_error, li_error, b.error(kind: Kind));
op!(st_error_if, li_error_if, b.error_if(e: bool, kind: Kind));
op!(st_unexpected_in_foreign, li_unexpected_in_foreign, b.unexpected_in_foreign(t: Token));
op!(st_unexpected, li_unexpected, b.unexpected(t: Token), re_adjusted_current);
op!(st_push, li_push, b.push(id: nat));
op!(st_expect_current, li_expect_current, b.expect_current(set: Seq<Seq<u32>>), re_current_is);
op!(st_push_template_mode, li_push_template_mode, b.push_template_mode(m: Mode));
op!(
    st_pop_template_mode,
    li_pop_template_mode,
    b.pop_template_mode()
);
op!(st_insert_marker, li_insert_marker, b.insert_marker());
op!(
    st_push_formatting,
    li_push_formatting,
    b.push_formatting(),
    re_same_entries
);
op!(st_forget, li_forget, b.forget(id: nat));

verus! {

/// Only the mode changes, or there is none.
proof fn lemma_reset_from(b: Builder, n: nat)
    ensures
        steady(b, b.reset_from(n)),
        b.reset_from(n) == (Builder { mode: b.reset_from(n).mode, broken: b.reset_from(n).broken, ..b }),
    decreases n,
{
    hide(html_in);
    hide(names);
    if 0 < n <= b.open.len() {
        lemma_reset_from(b, (n - 1) as nat);
    }
}

proof fn sm_reset_from(b: Builder, c: Builder, n: nat)
    requires
        same(b, c),
    ensures
        b.reset_from(n).mode == c.reset_from(n).mode,
        b.reset_from(n).broken == c.reset_from(n).broken,
    decreases n,
{
    hide(html_in);
    hide(names);
    if 0 < n <= b.open.len() {
        sm_reset_from(b, c, (n - 1) as nat);
    }
}

pub broadcast proof fn st_reset_mode(b: Builder)
    ensures
        steady(b, #[trigger] b.reset_mode()),
{
    lemma_reset_from(b, b.open.len());
}

pub broadcast proof fn li_reset_mode(b: Builder, c: Builder)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.reset_mode(), #[trigger] c.reset_mode()),
{
    hide(Builder::reset_from);
    lemma_reset_from(b, b.open.len());
    lemma_reset_from(c, c.open.len());
    if same(b, c) {
        sm_reset_from(b, c, b.open.len());
    }
}

// The sizes of changed nodes.

proof fn sz_clear_parents(n: Nodes, s: Seq<nat>, k: nat)
    ensures
        n.clear_parents(s, k).size == n.size,
    decreases k,
{
    if 0 < k <= s.len() {
        sz_clear_parents(n, s, (k - 1) as nat);
    }
}

proof fn sz_set_parents(n: Nodes, s: Seq<nat>, k: nat, p: nat)
    ensures
        n.set_parents(s, k, p).size == n.size,
    decreases k,
{
    if 0 < k <= s.len() {
        sz_set_parents(n, s, (k - 1) as nat, p);
    }
}

pub broadcast proof fn sz_remove_between(n: Nodes, p: nat, i: nat, j: nat)
    ensures
        (#[trigger] n.remove_between(p, i, j)).size == n.size,
{
    let s = n.children(p);
    if i <= j <= s.len() {
        let gone = s.subrange(i as int, j as int);
        sz_clear_parents(n, gone, gone.len());
    }
}

pub broadcast proof fn sz_take_children(n: Nodes, from: nat, to: nat)
    ensures
        (#[trigger] n.take_children(from, to)).size == n.size,
{
    let s = n.children(from);
    sz_set_parents(n, s, s.len(), to);
}

pub broadcast proof fn sz_add_attributes(n: Nodes, id: nat, a: Seq<NodeAttribute>, k: nat)
    ensures
        n.size <= (#[trigger] n.add_attributes(id, a, k)).size,
    decreases k,
{
    if 0 < k <= a.len() {
        sz_add_attributes(n, id, a, (k - 1) as nat);
    }
}

} // verus!

verus! {

pub broadcast proof fn st_clear_formatting(b: Builder)
    ensures
        steady(b, #[trigger] b.clear_formatting()),
    decreases b.formatting.len(),
{
    if b.formatting.len() > 0 {
        st_clear_formatting(Builder { formatting: b.formatting.drop_last(), ..b });
    }
}

pub broadcast proof fn li_clear_formatting(b: Builder, c: Builder)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.clear_formatting(), #[trigger] c.clear_formatting()),
    decreases b.formatting.len(),
{
    st_clear_formatting(b);
    st_clear_formatting(c);
    if b.formatting.len() > 0 {
        li_clear_formatting(Builder { formatting: b.formatting.drop_last(), ..b }, Builder { formatting: c.formatting.drop_last(), ..c });
    }
}

} // verus!
