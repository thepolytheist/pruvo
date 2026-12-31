//! The two entry points of the parser: a document or a fragment, from bytes or from characters.

#[cfg(verus_only)]
use crate::build::lemma_start_tokenizer;
use crate::build::{Bld, Halt};
use crate::input::{decode, is_utf16, preprocess};
use crate::result::StartX;
use crate::run::run;
#[cfg(verus_only)]
use crate::run::{lemma_ready_inv, whole};
#[cfg(verus_only)]
use crate::tally::*;
use crate::tok::Tok;
use crate::tokenize::initial;
#[cfg(verus_only)]
use crate::tokenize::left;
use crate::tree_result::{OptionsX, ParsedX};
#[cfg(verus_only)]
use crate::tree_result::{options_view, parsed_view};
#[cfg(verus_only)]
use crate::tree_theorems::{PARSE_WORK_C, parse_contract, parse_total, reached, read_size};
#[cfg(verus_only)]
use pruvo_core::machine::outcome;
#[cfg(verus_only)]
use pruvo_html_spec::builder::Builder;
#[cfg(verus_only)]
use pruvo_html_spec::document::{self, Options, machine, spec_bytes, spec_characters};
#[cfg(verus_only)]
use pruvo_html_spec::interp::bounded::{calls_of, lemma_start, tokens_of};
#[cfg(verus_only)]
use pruvo_html_spec::interp::bounds::{calls, purse};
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
        r.0.psi() == 0,
        r.1.used() <= 206 + read_size(0, options_view(*options)),
{
    hide(Tok::psi);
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

/// What the run needs of the start, and what it costs at most from there.
proof fn lemma_begin(x: Seq<u32>, o: Options, k: Tok, b: Bld)
    requires
        whole(k, b, seq![]) == document::start(o),
        k.psi() == 0,
        b.used() <= 206 + read_size(0, o),
    ensures
        bounded(x, document::start(o)),
        reached_by(x, o.limits, b.v()),
        b.used() <= bill(x, b, document::start(o)),
        bill(x, b, document::start(o)) <= 206 + read_size(0, o) + 600 * calls_of(x.len()) + 100 * tokens_of(x.len()),
        left(x, k.v()) + 1 <= 5 * x.len() + 5,
        b.v().nodes.size <= 7,
{
    hide(holds);
    hide(document::start);
    hide(calls);
    hide(purse);
    lemma_start(x, o);
    lemma_calls_least(x, document::start(o));
}

/// The parser on the characters `x`, whose newlines are normalized.
fn parse_normalized(x: &[u32], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        outcome(machine(x@, options_view(*options).limits), document::start(options_view(*options))) == Some(
            parsed_view(r.0),
        ),
        within(
            PARSE_WORK_C - 10,
            Some(parsed_view(r.0)),
            read_size(x@.len(), options_view(*options)),
            options_view(*options).limits,
            r.1@,
        ),
{
    hide(within);
    hide(Tok::psi);
    hide(holds);
    hide(document::start);
    hide(outcome);
    hide(Tok::ready);
    let (mut k, mut b) = start(options, Ghost(x@));
    let ghost o = options_view(*options);
    let ghost e = read_size(0, o);
    let ghost first = document::start(o);
    proof {
        lemma_begin(x@, o, k, b);
    }
    let h = run(x, &options.limits, &mut k, &mut b);
    let ghost steps = k.cost@ + b.cost@;
    let ghost (tok, tree, u, f) = (k.cost@, b.cost@, b.used(), b.v().nodes.size);
    proof {
        b.lemma_cost();
    }
    let r = match h {
        Halt::Limit(l) => ParsedX::Limit(l),
        Halt::Unsupported(u) => ParsedX::Unsupported(u),
        Halt::Tree => ParsedX::Tree(b.finish(k)),
    };
    proof {
        lemma_all(Some(parsed_view(r)), x@.len(), e, o.limits, tok, tree, u, f);
    }
    (r, Ghost(steps))
}

/// [`parse_characters`], with a little to spare for reading bytes.
fn characters(x: &[u32], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        Some(parsed_view(r.0)) == spec_characters(x@, options_view(*options)),
        within(
            PARSE_WORK_C - 5,
            Some(parsed_view(r.0)),
            read_size(x@.len(), options_view(*options)),
            options_view(*options).limits,
            r.1@,
        ),
{
    hide(within);
    hide(outcome);
    let (y, Ghost(c)) = preprocess(x);
    let (r, Ghost(d)) = parse_normalized(&y, options);
    proof {
        let o = options_view(*options);
        lemma_within(PARSE_WORK_C - 10, Some(parsed_view(r)), read_size(y@.len(), o), read_size(x@.len(), o), o.limits, d, c);
    }
    (r, Ghost(d + c))
}

/// The tree of the characters `x`, and the steps that finding it took.
pub fn parse_characters(x: &[u32], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        parse_contract(spec_characters(x@, options_view(*options)), x@.len(), options_view(*options), r.0, r.1@),
{
    hide(within);
    hide(spec_characters);
    let (r, Ghost(c)) = characters(x, options);
    proof {
        let o = options_view(*options);
        let n = read_size(x@.len(), o);
        lemma_within(PARSE_WORK_C - 5, Some(parsed_view(r)), n, n, o.limits, c, 0);
        lemma_contract(spec_characters(x@, o), x@.len(), o, r, c);
    }
    (r, Ghost(c))
}

/// The tree of the bytes `x`, which are read as UTF-8, and the steps that finding it took.
pub fn parse(x: &[u8], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        parse_contract(spec_bytes(x@, options_view(*options)), x@.len(), options_view(*options), r.0, r.1@),
{
    hide(within);
    hide(spec_characters);
    if is_utf16(x) {
        proof {
            let o = options_view(*options);
            let r = ParsedX::Unsupported(Unsupported::Encoding);
            lemma_one_step(Some(parsed_view(r)), read_size(x@.len(), o), o.limits);
            lemma_contract(spec_bytes(x@, o), x@.len(), o, r, 1);
        }
        return (ParsedX::Unsupported(Unsupported::Encoding), Ghost(1));
    }
    let (y, Ghost(c)) = decode(x);
    let (r, Ghost(d)) = characters(&y, options);
    proof {
        let o = options_view(*options);
        lemma_within(PARSE_WORK_C - 5, Some(parsed_view(r)), read_size(y@.len(), o), read_size(x@.len(), o), o.limits, d, c);
        lemma_contract(spec_bytes(x@, o), x@.len(), o, r, d + c);
    }
    (r, Ghost(d + c))
}

/// The outcome and the work make the contract.
proof fn lemma_contract(spec: Option<document::Outcome>, n: nat, o: Options, r: ParsedX, steps: nat)
    requires
        Some(parsed_view(r)) == spec,
        within(PARSE_WORK_C as int, spec, read_size(n, o), o.limits, steps),
    ensures
        parse_contract(spec, n, o, r, steps),
{
}

/// One step is always within the bound.
proof fn lemma_one_step(spec: Option<document::Outcome>, n: nat, limits: document::Limits)
    ensures
        within(PARSE_WORK_C as int, spec, n, limits, 1),
{
    assert(within(0, spec, n, limits, 0));
    lemma_within(0, spec, n, n, limits, 0, 1);
    let c = 5int;
    let q = (n + 1) * (n + reached(spec, n, limits) + 1);
    assert(c * q <= PARSE_WORK_C * q) by (nonlinear_arith)
        requires
            0 <= q,
            0 <= c <= PARSE_WORK_C,
    ;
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
