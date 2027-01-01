//! [`super::frame`] for the operations that the modes are made of, and the adoption agency algorithm.

use super::frame::op;
#[cfg(verus_only)]
use super::frame::*;
#[cfg(verus_only)]
use super::frame_select::*;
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

// The stack.

verus! {

pub broadcast proof fn st_pop(b: Builder)
    ensures
        steady(b, #[trigger] b.pop()),
{
    broadcast use st_finish;
}

pub broadcast proof fn li_pop(b: Builder, c: Builder)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.pop(), #[trigger] c.pop()),
{
    st_pop(b);
    st_pop(c);
    if same(b, c) && b.open.len() > 0 {
        li_finish(Builder { open: b.open.drop_last(), ..b }, Builder { open: b.open.drop_last(), ..c }, b.open.last());
    }
}

pub broadcast proof fn st_close(b: Builder, id: nat)
    ensures
        steady(b, #[trigger] b.close(id)),
{
    broadcast use st_finish;
}

pub broadcast proof fn li_close(b: Builder, c: Builder, id: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.close(id), #[trigger] c.close(id)),
{
    st_close(b, id);
    st_close(c, id);
    if let (true, Some(i)) = (same(b, c), open_at(b.open, b.open.len(), id)) {
        let s = b.open.remove(i as int);
        li_finish(Builder { open: s, ..b }, Builder { open: s, ..c }, id);
    }
}

} // verus!

op!(st_pop_the, li_pop_the, b.pop_the(name: &'static str), reads, st_pop, li_pop, st_fail, li_fail);
verus! {

pub proof fn lemma_pop_len(b: Builder)
    requires
        b.open.len() > 0,
    ensures
        b.pop().open == b.open.drop_last(),
{
    crate::interp::copies::lemma_finish(Builder { open: b.open.drop_last(), ..b }, b.open.last());
}

} // verus!

verus! {

pub broadcast proof fn st_pop_until(b: Builder, set: Seq<Seq<u32>>)
    ensures
        steady(b, #[trigger] b.pop_until(set)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    hide(Builder::current_is);
    hide(Builder::fail);
    broadcast use {st_pop, st_fail};
    if b.open.len() > 0 {
        lemma_pop_len(b);
        st_pop_until(b.pop(), set);
    }
}

pub broadcast proof fn li_pop_until(b: Builder, c: Builder, set: Seq<Seq<u32>>)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.pop_until(set), #[trigger] c.pop_until(set)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    hide(Builder::current_is);
    hide(Builder::fail);
    broadcast use {reads, st_pop, li_pop, st_fail, li_fail};
    st_pop_until(b, set);
    st_pop_until(c, set);
    if same(b, c) && b.open.len() > 0 {
        lemma_pop_len(b);
        lemma_pop_len(c);
        st_pop_until(b.pop(), set);
        st_pop_until(c.pop(), set);
        li_pop_until(b.pop(), c.pop(), set);
    }
}

} // verus!

verus! {

pub broadcast proof fn st_pop_to(b: Builder, n: nat)
    ensures
        steady(b, #[trigger] b.pop_to(n)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    hide(Builder::current_is);
    hide(Builder::fail);
    broadcast use {st_pop, st_fail};
    if b.open.len() > 0 {
        lemma_pop_len(b);
        st_pop_to(b.pop(), n);
    }
}

pub broadcast proof fn li_pop_to(b: Builder, c: Builder, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.pop_to(n), #[trigger] c.pop_to(n)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    hide(Builder::current_is);
    hide(Builder::fail);
    broadcast use {reads, st_pop, li_pop, st_fail, li_fail};
    st_pop_to(b, n);
    st_pop_to(c, n);
    if same(b, c) && b.open.len() > 0 {
        lemma_pop_len(b);
        lemma_pop_len(c);
        st_pop_to(b.pop(), n);
        st_pop_to(c.pop(), n);
        li_pop_to(b.pop(), c.pop(), n);
    }
}

} // verus!

verus! {

pub broadcast proof fn st_clear_back_to(b: Builder, set: Seq<Seq<u32>>)
    ensures
        steady(b, #[trigger] b.clear_back_to(set)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    hide(Builder::current_is);
    hide(Builder::fail);
    broadcast use {st_pop, st_fail};
    if b.open.len() > 0 {
        lemma_pop_len(b);
        st_clear_back_to(b.pop(), set);
    }
}

pub broadcast proof fn li_clear_back_to(b: Builder, c: Builder, set: Seq<Seq<u32>>)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.clear_back_to(set), #[trigger] c.clear_back_to(set)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    hide(Builder::current_is);
    hide(Builder::fail);
    broadcast use {reads, st_pop, li_pop, st_fail, li_fail};
    st_clear_back_to(b, set);
    st_clear_back_to(c, set);
    if same(b, c) && b.open.len() > 0 {
        lemma_pop_len(b);
        lemma_pop_len(c);
        st_clear_back_to(b.pop(), set);
        st_clear_back_to(c.pop(), set);
        li_clear_back_to(b.pop(), c.pop(), set);
    }
}

} // verus!

verus! {

pub broadcast proof fn st_pop_while(b: Builder, set: Seq<Seq<u32>>, except: Seq<Seq<u32>>)
    ensures
        steady(b, #[trigger] b.pop_while(set, except)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    hide(Builder::current_is);
    hide(Builder::fail);
    broadcast use {st_pop, st_fail};
    if b.open.len() > 0 {
        lemma_pop_len(b);
        st_pop_while(b.pop(), set, except);
    }
}

pub broadcast proof fn li_pop_while(b: Builder, c: Builder, set: Seq<Seq<u32>>, except: Seq<Seq<u32>>)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.pop_while(set, except), #[trigger] c.pop_while(set, except)),
    decreases b.open.len(),
{
    hide(Builder::pop);
    hide(Builder::current_is);
    hide(Builder::fail);
    broadcast use {reads, st_pop, li_pop, st_fail, li_fail};
    st_pop_while(b, set, except);
    st_pop_while(c, set, except);
    if same(b, c) && b.open.len() > 0 {
        lemma_pop_len(b);
        lemma_pop_len(c);
        st_pop_while(b.pop(), set, except);
        st_pop_while(c.pop(), set, except);
        li_pop_while(b.pop(), c.pop(), set, except);
    }
}

} // verus!

op!(st_implied_end_tags, li_implied_end_tags, b.implied_end_tags(except: Seq<Seq<u32>>), reads, st_pop_while, li_pop_while);
op!(st_close_element, li_close_element, b.close_element(set: Seq<Seq<u32>>, except: Seq<Seq<u32>>), reads, st_implied_end_tags, li_implied_end_tags, st_expect_current, li_expect_current, st_pop_until, li_pop_until);
op!(
    st_close_p,
    li_close_p,
    b.close_p(),
    reads,
    st_close_element,
    li_close_element
);
op!(
    st_close_p_in_scope,
    li_close_p_in_scope,
    b.close_p_in_scope(),
    reads,
    st_close_p,
    li_close_p
);
op!(
    st_close_template,
    li_close_template,
    b.close_template(),
    reads,
    st_pop_until,
    li_pop_until,
    st_clear_formatting,
    li_clear_formatting,
    st_pop_template_mode,
    li_pop_template_mode,
    st_reset_mode,
    li_reset_mode
);

// New nodes.

op!(st_create_element, li_create_element, b.create_element(ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>), reads, st_error_if, li_error_if);
op!(st_insert_element, li_insert_element, b.insert_element(id: nat, l: Option<Location>), reads, st_insert_node, li_insert_node, st_fail, li_fail);
op!(st_insert, li_insert, b.insert(ns: Namespace, name: Seq<u32>, a: Seq<NodeAttribute>), reads, st_create_element, li_create_element, st_insert_element, li_insert_element, st_push, li_push);
op!(st_create_html, li_create_html, b.create_html(tag: Tag), reads, st_create_element, li_create_element);
op!(st_insert_html, li_insert_html, b.insert_html(tag: Tag), reads, st_insert, li_insert);
op!(st_insert_bare, li_insert_bare, b.insert_bare(name: &'static str), reads, st_insert_html, li_insert_html);
op!(st_insert_void, li_insert_void, b.insert_void(tag: Tag), reads, st_insert_html, li_insert_html, st_pop, li_pop, st_acknowledge, li_acknowledge);
op!(st_insert_foreign, li_insert_foreign, b.insert_foreign(ns: Namespace, name: Seq<u32>, tag: Tag), reads, st_insert, li_insert, st_pop, li_pop, st_acknowledge, li_acknowledge);
op!(st_insert_character, li_insert_character, b.insert_character(x: u32), reads, st_fail, li_fail);
op!(st_insert_misc, li_insert_misc, b.insert_misc(t: Token, l: Option<Location>), reads, st_fail, li_fail);
op!(st_insert_misc_here, li_insert_misc_here, b.insert_misc_here(t: Token), reads, st_insert_misc, li_insert_misc);
op!(st_insert_misc_in_document, li_insert_misc_in_document, b.insert_misc_in_document(t: Token), reads, st_insert_misc, li_insert_misc);
op!(st_insert_text_element, li_insert_text_element, b.insert_text_element(tag: Tag, s: State), reads, st_insert_html, li_insert_html, st_switch_tokenizer, li_switch_tokenizer, st_switch_for_now, li_switch_for_now);

verus! {

/// The builder after the first element of the list is opened again.
spec fn reopened(b: Builder, n: nat) -> Builder {
    let i = b.formatting.len() - n;
    let e = b.nodes.element(b.formatting[i]->Element_0)->Some_0;
    Builder {
        formatting: b.formatting.update(i, Entry::Element(b.nodes.at.len())),
        ..b.insert(Namespace::Html, e.name, e.attributes)
    }
}

pub broadcast proof fn st_reopen(b: Builder, n: nat)
    ensures
        steady(b, #[trigger] b.reopen(n)),
    decreases n,
{
    hide(Builder::insert);
    broadcast use {st_insert, st_fail};
    if 0 < n <= b.formatting.len() {
        st_reopen(reopened(b, n), (n - 1) as nat);
    }
}

pub broadcast proof fn li_reopen(b: Builder, c: Builder, n: nat)
    ensures
        #[trigger] like(b, c) ==> like(#[trigger] b.reopen(n), #[trigger] c.reopen(n)),
    decreases n,
{
    hide(Builder::insert);
    broadcast use {st_insert, li_insert, st_fail, li_fail};
    st_reopen(b, n);
    st_reopen(c, n);
    if same(b, c) && 0 < n <= b.formatting.len() {
        let m = (n - 1) as nat;
        st_reopen(reopened(b, n), m);
        st_reopen(reopened(c, n), m);
        li_reopen(reopened(b, n), reopened(c, n), m);
    }
}

} // verus!

op!(
    st_reconstruct,
    li_reconstruct,
    b.reconstruct(),
    reads,
    st_reopen,
    li_reopen
);
