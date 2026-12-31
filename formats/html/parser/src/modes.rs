//! The insertion modes (§13.2.6.4), foreign content (§13.2.6.5) and the tree construction dispatcher.
//!
//! Each function is the spec function of the same name, step for step, on the memory of [`crate::build`]. Its
//! contract says that the tree builder afterwards is the spec's.

#[cfg(verus_only)]
use pruvo_html_spec::builder::{Builder, among};
use vstd::prelude::*;

/// What `hide` in `verus!` stands for, which a macro cannot write in the same way. Without Verus it is nothing.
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

/// For a proof that only puts operations of the tree builder together: what each of them does is left out,
/// which keeps the proof small. It goes first in the body of a function.
macro_rules! only_compose {
    () => {
        $crate::modes::hides! {
            $crate::modes::every,
            ::pruvo_html_spec::builder::among,
            ::pruvo_html_spec::tree::names,
            ::pruvo_html_spec::builder::Builder::fail,
            ::pruvo_html_spec::builder::Builder::switch,
            ::pruvo_html_spec::builder::Builder::switch_for_now,
            ::pruvo_html_spec::builder::Builder::switch_tokenizer,
            ::pruvo_html_spec::builder::Builder::reprocess,
            ::pruvo_html_spec::builder::Builder::stop,
            ::pruvo_html_spec::builder::Builder::frameset_not_ok,
            ::pruvo_html_spec::builder::Builder::acknowledge,
            ::pruvo_html_spec::builder::Builder::error,
            ::pruvo_html_spec::builder::Builder::error_if,
            ::pruvo_html_spec::builder::Builder::is_open,
            ::pruvo_html_spec::builder::Builder::current_is,
            ::pruvo_html_spec::builder::Builder::adjusted_current,
            ::pruvo_html_spec::builder::Builder::context_is,
            ::pruvo_html_spec::builder::Builder::push,
            ::pruvo_html_spec::builder::Builder::pop,
            ::pruvo_html_spec::builder::Builder::pop_the,
            ::pruvo_html_spec::builder::Builder::close,
            ::pruvo_html_spec::builder::Builder::pop_until,
            ::pruvo_html_spec::builder::Builder::pop_to,
            ::pruvo_html_spec::builder::Builder::clear_back_to,
            ::pruvo_html_spec::builder::Builder::pop_while,
            ::pruvo_html_spec::builder::Builder::implied_end_tags,
            ::pruvo_html_spec::builder::Builder::expect_current,
            ::pruvo_html_spec::builder::Builder::has_from,
            ::pruvo_html_spec::builder::Builder::has,
            ::pruvo_html_spec::builder::Builder::has_node_from,
            ::pruvo_html_spec::builder::Builder::has_node,
            ::pruvo_html_spec::builder::Builder::last_open,
            ::pruvo_html_spec::builder::Builder::has_template,
            ::pruvo_html_spec::builder::Builder::in_template_contents,
            ::pruvo_html_spec::builder::Builder::other_open,
            ::pruvo_html_spec::builder::Builder::close_p_in_scope,
            ::pruvo_html_spec::builder::Builder::close_p,
            ::pruvo_html_spec::builder::Builder::close_element,
            ::pruvo_html_spec::builder::Builder::reset_from,
            ::pruvo_html_spec::builder::Builder::reset_mode,
            ::pruvo_html_spec::builder::Builder::push_template_mode,
            ::pruvo_html_spec::builder::Builder::pop_template_mode,
            ::pruvo_html_spec::builder::Builder::close_template,
            ::pruvo_html_spec::builder::Builder::place_for,
            ::pruvo_html_spec::builder::Builder::inside_of,
            ::pruvo_html_spec::builder::Builder::place,
            ::pruvo_html_spec::builder::Builder::create_element,
            ::pruvo_html_spec::builder::Builder::insert_element,
            ::pruvo_html_spec::builder::Builder::insert,
            ::pruvo_html_spec::builder::Builder::create_html,
            ::pruvo_html_spec::builder::Builder::insert_html,
            ::pruvo_html_spec::builder::Builder::insert_void,
            ::pruvo_html_spec::builder::Builder::insert_foreign,
            ::pruvo_html_spec::builder::Builder::insert_character,
            ::pruvo_html_spec::builder::Builder::insert_misc,
            ::pruvo_html_spec::builder::Builder::insert_misc_here,
            ::pruvo_html_spec::builder::Builder::insert_text_element,
            ::pruvo_html_spec::builder::Builder::insert_marker,
            ::pruvo_html_spec::builder::Builder::same_entries,
            ::pruvo_html_spec::builder::Builder::push_formatting,
            ::pruvo_html_spec::builder::Builder::settled,
            ::pruvo_html_spec::builder::Builder::reopen,
            ::pruvo_html_spec::builder::Builder::reconstruct,
            ::pruvo_html_spec::builder::Builder::clear_formatting,
            ::pruvo_html_spec::builder::Builder::forget,
            ::pruvo_html_spec::builder::Builder::formatting_named,
        }
        verus_exec_expr! {{ proof { $crate::modes::lemma_every(arbitrary()); } }}
    };
}

verus! {

/// Every operation that [`only_compose`] hides. Verus can hide only what a proof could otherwise see, and
/// so each proof is given this.
pub open spec fn every(b: Builder) -> bool {
        &&& among(arbitrary(), arbitrary()) == among(arbitrary(), arbitrary())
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
        &&& b.expect_current(arbitrary()) == b.expect_current(arbitrary())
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
        &&& b.push_template_mode(arbitrary()) == b.push_template_mode(arbitrary())
        &&& b.pop_template_mode() == b.pop_template_mode()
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
}

pub proof fn lemma_every(b: Builder)
    ensures
        every(b),
{
}

} // verus!

pub(crate) use hides;
#[cfg(verus_only)]
pub(crate) use only_compose;

pub mod after;
pub mod body;
pub mod dispatch;
pub mod foreign;
pub mod head;
pub mod table;
pub mod template;
