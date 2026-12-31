//! For the proofs that only put operations of the tree builder together: what each of them does is left out,
//! which keeps the proofs small.

// Only proofs use these, and Verus takes the proofs out before the crate is compiled.
#![allow(unused_macros, unused_imports)]

#[cfg(verus_only)]
use crate::builder::*;
use vstd::prelude::*;

/// What `hide` in `verus!` stands for, which a macro cannot write in the same way. Without Verus it is
/// nothing.
macro_rules! hides {
    ($($name:path),* $(,)?) => {
        $(
            #[cfg(verus_only)]
            ::vstd::prelude::reveal_hide_(
                {
                    #[verus::internal(reveal_fn)]
                    #[allow(non_snake_case)] fn __VERUS_REVEAL_INTERNAL__() {
                        ::vstd::prelude::reveal_hide_internal_path_($name)
                    }
                    __VERUS_REVEAL_INTERNAL__
                },
                0,
            );
        )*
    };
}

/// It goes first in the body of a proof.
macro_rules! only_compose {
    () => {
        $crate::interp::compose::hides! {
            $crate::interp::compose::every,
            $crate::builder::among,
            $crate::tree::names,
            $crate::builder::special,
            $crate::interp::grown::listed,
            $crate::interp::lengths::tag_attributes_size,
            $crate::interp::grown::last_is,
            $crate::interp::stack::kinds,
            $crate::interp::stack::calm,
            $crate::interp::stack::good,
            $crate::builder::ends_scope,
            $crate::builder::Builder::fail,
            $crate::builder::Builder::switch,
            $crate::builder::Builder::switch_for_now,
            $crate::builder::Builder::switch_tokenizer,
            $crate::builder::Builder::reprocess,
            $crate::builder::Builder::stop,
            $crate::builder::Builder::frameset_not_ok,
            $crate::builder::Builder::acknowledge,
            $crate::builder::Builder::error,
            $crate::builder::Builder::error_if,
            $crate::builder::Builder::unexpected,
            $crate::builder::Builder::unexpected_in_foreign,
            $crate::builder::Builder::push_template_mode,
            $crate::builder::Builder::pop_template_mode,
            $crate::builder::Builder::expect_current,
            $crate::builder::Builder::is_open,
            $crate::builder::Builder::current_is,
            $crate::builder::Builder::adjusted_current,
            $crate::builder::Builder::context_is,
            $crate::builder::Builder::push,
            $crate::builder::Builder::pop,
            $crate::builder::Builder::pop_the,
            $crate::builder::Builder::close,
            $crate::builder::Builder::pop_until,
            $crate::builder::Builder::pop_to,
            $crate::builder::Builder::clear_back_to,
            $crate::builder::Builder::pop_while,
            $crate::builder::Builder::implied_end_tags,
            $crate::builder::Builder::has_from,
            $crate::builder::Builder::has,
            $crate::builder::Builder::has_node_from,
            $crate::builder::Builder::has_node,
            $crate::builder::Builder::last_open,
            $crate::builder::Builder::has_template,
            $crate::builder::Builder::in_template_contents,
            $crate::builder::Builder::other_open,
            $crate::builder::Builder::close_p_in_scope,
            $crate::builder::Builder::close_p,
            $crate::builder::Builder::close_element,
            $crate::builder::Builder::reset_from,
            $crate::builder::Builder::reset_mode,
            $crate::builder::Builder::close_template,
            $crate::builder::Builder::place_for,
            $crate::builder::Builder::inside_of,
            $crate::builder::Builder::place,
            $crate::builder::Builder::create_element,
            $crate::builder::Builder::insert_element,
            $crate::builder::Builder::insert,
            $crate::builder::Builder::create_html,
            $crate::builder::Builder::insert_html,
            $crate::builder::Builder::insert_void,
            $crate::builder::Builder::insert_foreign,
            $crate::builder::Builder::insert_character,
            $crate::builder::Builder::insert_misc,
            $crate::builder::Builder::insert_misc_here,
            $crate::builder::Builder::insert_text_element,
            $crate::builder::Builder::insert_marker,
            $crate::builder::Builder::same_entries,
            $crate::builder::Builder::push_formatting,
            $crate::builder::Builder::settled,
            $crate::builder::Builder::reopen,
            $crate::builder::Builder::reconstruct,
            $crate::builder::Builder::clear_formatting,
            $crate::builder::Builder::forget,
            $crate::builder::Builder::formatting_named,
            $crate::builder::Builder::insert_bare,
            $crate::builder::Builder::insert_misc_in_document,
        }
        verus_proof_expr! {{ $crate::interp::compose::lemma_every(arbitrary()); }}
    };
}

verus! {

/// Every operation that [`only_compose`] hides. Verus can hide only what a proof could otherwise see, and
/// so each proof is given this.
pub open spec fn every(b: Builder) -> bool {
    &&& among(arbitrary(), arbitrary()) == among(arbitrary(), arbitrary())
    &&& crate::tree::names(arbitrary()) == crate::tree::names(arbitrary())
    &&& crate::interp::grown::listed(arbitrary(), arbitrary()) == crate::interp::grown::listed(arbitrary(), arbitrary())
    &&& crate::interp::lengths::tag_attributes_size(arbitrary()) == crate::interp::lengths::tag_attributes_size(arbitrary())
    &&& crate::interp::grown::last_is(b, arbitrary(), arbitrary()) == crate::interp::grown::last_is(b, arbitrary(), arbitrary())
    &&& crate::interp::stack::kinds(b) == crate::interp::stack::kinds(b)
    &&& crate::interp::stack::calm(arbitrary()) == crate::interp::stack::calm(arbitrary())
    &&& crate::interp::stack::good(b) == crate::interp::stack::good(b)
    &&& special(arbitrary()) == special(arbitrary())
    &&& ends_scope(arbitrary(), arbitrary()) == ends_scope(arbitrary(), arbitrary())
    &&& b.fail() == b.fail()
    &&& b.switch(arbitrary()) == b.switch(arbitrary())
    &&& b.switch_for_now(arbitrary()) == b.switch_for_now(arbitrary())
    &&& b.switch_tokenizer(arbitrary()) == b.switch_tokenizer(arbitrary())
    &&& b.reprocess(arbitrary()) == b.reprocess(arbitrary())
    &&& b.stop() == b.stop()
    &&& b.frameset_not_ok() == b.frameset_not_ok()
    &&& b.acknowledge() == b.acknowledge()
    &&& b.error(arbitrary()) == b.error(arbitrary())
    &&& b.error_if(arbitrary(), arbitrary()) == b.error_if(arbitrary(), arbitrary())
    &&& b.unexpected(arbitrary()) == b.unexpected(arbitrary())
    &&& b.unexpected_in_foreign(arbitrary()) == b.unexpected_in_foreign(arbitrary())
    &&& b.push_template_mode(arbitrary()) == b.push_template_mode(arbitrary())
    &&& b.pop_template_mode() == b.pop_template_mode()
    &&& b.expect_current(arbitrary()) == b.expect_current(arbitrary())
    &&& b.is_open(arbitrary()) == b.is_open(arbitrary())
    &&& b.current_is(arbitrary()) == b.current_is(arbitrary())
    &&& b.adjusted_current() == b.adjusted_current()
    &&& b.context_is(arbitrary()) == b.context_is(arbitrary())
    &&& b.push(arbitrary()) == b.push(arbitrary())
    &&& b.pop() == b.pop()
    &&& b.pop_the(arbitrary()) == b.pop_the(arbitrary())
    &&& b.close(arbitrary()) == b.close(arbitrary())
    &&& b.pop_until(arbitrary()) == b.pop_until(arbitrary())
    &&& b.pop_to(arbitrary()) == b.pop_to(arbitrary())
    &&& b.clear_back_to(arbitrary()) == b.clear_back_to(arbitrary())
    &&& b.pop_while(arbitrary(), arbitrary()) == b.pop_while(arbitrary(), arbitrary())
    &&& b.implied_end_tags(arbitrary()) == b.implied_end_tags(arbitrary())
    &&& b.has_from(arbitrary(), arbitrary(), arbitrary()) == b.has_from(arbitrary(), arbitrary(), arbitrary())
    &&& b.has(arbitrary(), arbitrary()) == b.has(arbitrary(), arbitrary())
    &&& b.has_node_from(arbitrary(), arbitrary()) == b.has_node_from(arbitrary(), arbitrary())
    &&& b.has_node(arbitrary()) == b.has_node(arbitrary())
    &&& b.last_open(arbitrary(), arbitrary()) == b.last_open(arbitrary(), arbitrary())
    &&& b.has_template() == b.has_template()
    &&& b.in_template_contents() == b.in_template_contents()
    &&& b.other_open(arbitrary(), arbitrary()) == b.other_open(arbitrary(), arbitrary())
    &&& b.close_p_in_scope() == b.close_p_in_scope()
    &&& b.close_p() == b.close_p()
    &&& b.close_element(arbitrary(), arbitrary()) == b.close_element(arbitrary(), arbitrary())
    &&& b.reset_from(arbitrary()) == b.reset_from(arbitrary())
    &&& b.reset_mode() == b.reset_mode()
    &&& b.close_template() == b.close_template()
    &&& b.place_for(arbitrary()) == b.place_for(arbitrary())
    &&& b.inside_of(arbitrary(), arbitrary()) == b.inside_of(arbitrary(), arbitrary())
    &&& b.place() == b.place()
    &&& b.create_element(arbitrary(), arbitrary(), arbitrary()) == b.create_element(arbitrary(), arbitrary(), arbitrary())
    &&& b.insert_element(arbitrary(), arbitrary()) == b.insert_element(arbitrary(), arbitrary())
    &&& b.insert(arbitrary(), arbitrary(), arbitrary()) == b.insert(arbitrary(), arbitrary(), arbitrary())
    &&& b.create_html(arbitrary()) == b.create_html(arbitrary())
    &&& b.insert_html(arbitrary()) == b.insert_html(arbitrary())
    &&& b.insert_void(arbitrary()) == b.insert_void(arbitrary())
    &&& b.insert_foreign(arbitrary(), arbitrary(), arbitrary()) == b.insert_foreign(arbitrary(), arbitrary(), arbitrary())
    &&& b.insert_character(arbitrary()) == b.insert_character(arbitrary())
    &&& b.insert_misc(arbitrary(), arbitrary()) == b.insert_misc(arbitrary(), arbitrary())
    &&& b.insert_misc_here(arbitrary()) == b.insert_misc_here(arbitrary())
    &&& b.insert_text_element(arbitrary(), arbitrary()) == b.insert_text_element(arbitrary(), arbitrary())
    &&& b.insert_marker() == b.insert_marker()
    &&& b.same_entries(arbitrary(), arbitrary()) == b.same_entries(arbitrary(), arbitrary())
    &&& b.push_formatting() == b.push_formatting()
    &&& b.settled(arbitrary()) == b.settled(arbitrary())
    &&& b.reopen(arbitrary()) == b.reopen(arbitrary())
    &&& b.reconstruct() == b.reconstruct()
    &&& b.clear_formatting() == b.clear_formatting()
    &&& b.forget(arbitrary()) == b.forget(arbitrary())
    &&& b.formatting_named(arbitrary(), arbitrary()) == b.formatting_named(arbitrary(), arbitrary())
    &&& b.insert_bare(arbitrary()) == b.insert_bare(arbitrary())
    &&& b.insert_misc_in_document(arbitrary()) == b.insert_misc_in_document(arbitrary())
}

pub proof fn lemma_every(b: Builder)
    ensures
        every(b),
{
}

} // verus!

pub(crate) use hides;
pub(crate) use only_compose;
