//! The two entry points of the parser: a document or a fragment, from bytes or from characters.

#[cfg(verus_only)]
use crate::build::lemma_start_tokenizer;
use crate::build::{Bld, Halt};
use crate::input::{decode, is_utf16, preprocess};
use crate::result::StartX;
use crate::run::run;
#[cfg(verus_only)]
use crate::run::{lemma_ready_inv, whole};
use crate::tok::Tok;
use crate::tokenize::initial;
use crate::tree_result::{OptionsX, ParsedX};
#[cfg(verus_only)]
use crate::tree_result::{options_view, parsed_view};
#[cfg(verus_only)]
use crate::tree_theorems::{parse_complete, parse_exact, parse_sound, parse_total};
#[cfg(verus_only)]
use pruvo_core::machine::outcome;
#[cfg(verus_only)]
use pruvo_html_spec::builder::Builder;
#[cfg(verus_only)]
use pruvo_html_spec::document::{self, Options, machine, spec_bytes, spec_characters};
#[cfg(verus_only)]
use pruvo_html_spec::interp::whole::{
    bytes_total, characters_total, holds, lemma_document_start, lemma_fragment_start,
};
use pruvo_html_spec::outcome::Unsupported;
use vstd::prelude::*;

verus! {

/// The tokenizer and the tree builder before the first step.
#[allow(unused_variables)]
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
fn parse_normalized(x: &[u32], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        outcome(machine(x@, options_view(*options).limits), document::start(options_view(*options))) == Some(
            parsed_view(r.0),
        ),
{
    hide(holds);
    hide(document::start);
    hide(outcome);
    hide(Tok::ready);
    let (mut k, mut b) = start(options, Ghost(x@));
    let h = run(x, &options.limits, &mut k, &mut b);
    let ghost steps = k.cost@ + b.cost@;
    let r = match h {
        Halt::Limit(l) => ParsedX::Limit(l),
        Halt::Unsupported(u) => ParsedX::Unsupported(u),
        Halt::Tree => ParsedX::Tree(b.finish(k)),
    };
    (r, Ghost(steps))
}

/// What the parser promises so far, where `spec` is the spec's outcome: [`parse_sound`], [`parse_complete`]
/// and [`parse_exact`]. The bound on the work is not proven yet, so it is not here.
pub open spec fn exact(spec: Option<document::Outcome>, r: ParsedX) -> bool {
    &&& parse_sound(spec, r)
    &&& parse_complete(spec, r)
    &&& parse_exact(spec, r)
}

/// The tree of the characters `x`, and the steps that finding it took.
pub fn parse_characters(x: &[u32], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        exact(spec_characters(x@, options_view(*options)), r.0),
{
    let (y, Ghost(c)) = preprocess(x);
    let (r, Ghost(d)) = parse_normalized(&y, options);
    (r, Ghost(c + d))
}

/// The tree of the bytes `x`, which are read as UTF-8, and the steps that finding it took.
pub fn parse(x: &[u8], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        exact(spec_bytes(x@, options_view(*options)), r.0),
{
    if is_utf16(x) {
        return (ParsedX::Unsupported(Unsupported::Encoding), Ghost(1));
    }
    let (y, Ghost(c)) = decode(x);
    let (r, Ghost(d)) = parse_characters(&y, options);
    (r, Ghost(c + d))
}

/// **The spec is total**, as `tree_theorems::parse_total` states it.
pub proof fn lemma_parse_total()
    ensures
        parse_total(),
{
    assert forall|x: Seq<u32>, o: Options| #[trigger] spec_characters(x, o) is Some by {
        characters_total(x, o);
    }
    assert forall|x: Seq<u8>, o: Options| #[trigger] spec_bytes(x, o) is Some by {
        bytes_total(x, o);
    }
}

} // verus!
