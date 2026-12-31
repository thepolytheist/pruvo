//! The two entry points of the parser: a document or a fragment, from bytes or from characters.

use crate::build::{Bld, Halt};
#[cfg(verus_only)]
use crate::build::{halt_view, halts, lemma_start_tokenizer, limits_view};
use crate::input::{decode, is_utf16, preprocess};
use crate::result::StartX;
#[cfg(verus_only)]
use crate::run::{lemma_ready_inv, whole};
use crate::run::run;
use crate::tok::Tok;
use crate::tokenize::initial;
#[cfg(verus_only)]
use crate::tree_result::{options_view, parsed_view};
use crate::tree_result::{OptionsX, ParsedX, TreeX};
#[cfg(verus_only)]
use pruvo_core::machine::outcome;
#[cfg(verus_only)]
use pruvo_html_spec::builder::Builder;
#[cfg(verus_only)]
use pruvo_html_spec::document::{self, Options, machine, spec_bytes, spec_characters};
#[cfg(verus_only)]
use pruvo_html_spec::interp::whole::{holds, lemma_document_start, lemma_fragment_start};
use pruvo_html_spec::outcome::Unsupported;
use vstd::prelude::*;

verus! {

/// The tokenizer and the tree builder before the first step.
fn start(options: &OptionsX, x: Ghost<Seq<u32>>) -> (r: (Tok, Bld))
    ensures
        whole(r.0, r.1, seq![]) == document::start(options_view(*options)),
        holds(x@, whole(r.0, r.1, seq![])),
        r.0.ready(),
        r.0.v().emitted == Seq::<pruvo_html_spec::tokenizer::Token>::empty(),
        r.1.inv(),
        !r.1.v().stopped,
{
    hide(holds);
    hide(Tok::ready);
    hide(document::fragment_start);
    hide(document::document_start);
    hide(document::fragment_content);
    let mut b = match &options.fragment {
        Some(c) => Bld::new_fragment(c, options.scripting),
        None => Bld::new(options.scripting),
    };
    proof {
        match options_view(*options).fragment {
            Some(c) => lemma_fragment_start(x@, c, options.scripting),
            None => lemma_document_start(x@, options.scripting),
        }
    }
    let content = b.content();
    let mut k = initial(&StartX { content, last_start_tag: None, foreign: false });
    proof {
        lemma_ready_inv(k);
    }
    k.tell(None, b.is_foreign());
    proof {
        let s = document::start(options_view(*options));
        lemma_start_tokenizer(options_view(*options));
        assert(b.v() == Builder { tokenizer: b.v().tokenizer, ..s });
        assert(k.v() == s.tokenizer);
        assert(k.v().emitted =~= Seq::empty());
    }
    (k, b)
}

/// The parser on the characters `x`, whose newlines are normalized.
fn parse_normalized(x: &[u32], options: &OptionsX) -> (r: ParsedX)
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        outcome(machine(x@, options_view(*options).limits), document::start(options_view(*options))) == Some(
            parsed_view(r),
        ),
{
    hide(holds);
    hide(document::start);
    hide(outcome);
    hide(Tok::ready);
    let (mut k, mut b) = start(options, Ghost(x@));
    let h = run(x, &options.limits, &mut k, &mut b);
    match h {
        Halt::Limit(l) => ParsedX::Limit(l),
        Halt::Unsupported(u) => ParsedX::Unsupported(u),
        Halt::Tree => ParsedX::Tree(b.finish(k)),
    }
}

/// The tree of the characters `x`.
pub fn parse_characters(x: &[u32], options: &OptionsX) -> (r: ParsedX)
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        spec_characters(x@, options_view(*options)) == Some(parsed_view(r)),
{
    let (y, Ghost(c)) = preprocess(x);
    parse_normalized(&y, options)
}

/// The tree of the bytes `x`, which are read as UTF-8.
pub fn parse(x: &[u8], options: &OptionsX) -> (r: ParsedX)
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        spec_bytes(x@, options_view(*options)) == Some(parsed_view(r)),
{
    if is_utf16(x) {
        return ParsedX::Unsupported(Unsupported::Encoding);
    }
    let (y, Ghost(c)) = decode(x);
    parse_characters(&y, options)
}

} // verus!
