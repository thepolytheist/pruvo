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
use crate::tree_theorems::{
    PARSE_WORK_C, ends_with, last_selects, parse_contract, parse_total, read_size,
};
#[cfg(verus_only)]
use pruvo_core::machine::outcome;
#[cfg(verus_only)]
use pruvo_html_spec::builder::Builder;
use pruvo_html_spec::document::Limit;
#[cfg(verus_only)]
use pruvo_html_spec::document::{self, Options, machine, spec_bytes, spec_characters};
#[cfg(verus_only)]
use pruvo_html_spec::input;
#[cfg(verus_only)]
use pruvo_html_spec::interp::bounded::{calls_of, lemma_start, tokens_of};
#[cfg(verus_only)]
use pruvo_html_spec::interp::bounds::{calls, purse};
#[cfg(verus_only)]
use pruvo_html_spec::interp::ending::lemma_the_end_apart;
#[cfg(verus_only)]
use pruvo_html_spec::interp::whole::{
    bytes_total, characters_total, holds, lemma_document_start, lemma_fragment_start,
};
use pruvo_html_spec::outcome::Unsupported;
#[cfg(verus_only)]
use pruvo_html_spec::select::Selects;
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
        Some(c) => Bld::new_fragment(c, options.scripting, options.limits.max_size),
        None => Bld::new(options.scripting, options.limits.max_size),
    };
    proof {
        lemma_start(x@, options_view(*options));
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

/// The spec's tree builder starts well.
proof fn lemma_starts_well(x: Seq<u32>, o: Options)
    ensures
        !document::start(o).broken,
{
    hide(document::start);
    lemma_start(x, o);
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
    lemma_starts_well(x, o);
    lemma_calls_least(x, document::start(o));
}

/// What `parse_characters` has of the work, where `x` is the characters with their newlines normalized: with the
/// constant `c`, for an input of size `n`.
spec fn worked(c: int, x: Seq<u32>, o: Options, spec: Option<document::Outcome>, n: nat, steps: nat) -> bool {
    exists|s: Selects| #[trigger] ends_with(x, o.limits, document::start(o), s) && within(c, spec, n, o.limits, s, steps)
}

/// A few more steps for each of `n` characters, of which `m` were left.
proof fn lemma_worked(c: int, x: Seq<u32>, o: Options, spec: Option<document::Outcome>, m: nat, n: nat, steps: nat, more: nat)
    requires
        0 <= c,
        worked(c, x, o, spec, m, steps),
        m <= n,
        more <= 5 * (n + 1),
    ensures
        worked(c + 5, x, o, spec, n, steps + more),
{
    hide(ends_with);
    hide(within);
    let s = choose|s: Selects| #[trigger]
        ends_with(x, o.limits, document::start(o), s) && within(c, spec, m, o.limits, s, steps);
    lemma_within(c, spec, m, n, o.limits, s, steps, more);
}

/// The parser on the characters `x`, whose newlines are normalized.
fn parse_normalized(x: &[u32], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        outcome(machine(x@, options_view(*options).limits), document::start(options_view(*options))) == Some(
            parsed_view(r.0),
        ),
        worked(
            PARSE_WORK_C - 10,
            x@,
            options_view(*options),
            Some(parsed_view(r.0)),
            read_size(x@.len(), options_view(*options)),
            r.1@,
        ),
{
    hide(within);
    hide(ends_with);
    hide(Tok::psi);
    hide(holds);
    hide(document::start);
    hide(document::the_end);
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
    let ghost c = whole(k, b, seq![]);
    let ghost steps = k.cost@ + b.cost@;
    let ghost (u, f, s) = (b.used(), b.v().nodes.size, b.v().selects);
    proof {
        b.lemma_cost();
    }
    let r = match h {
        Halt::Limit(l) => ParsedX::Limit(l),
        Halt::Tree => {
            b.the_end(Ghost(c.tokenizer));
            proof {
                steps = k.cost@ + b.cost@;
                u = b.used();
                f = b.v().nodes.size;
                s = b.v().selects;
                b.lemma_cost();
                lemma_reached_end(x@, o.limits, c);
                assert(c == Builder { tokenizer: c.tokenizer, ..c });
                lemma_the_end_apart(c, c);
            }
            if b.is_over(options.limits.max_size) {
                ParsedX::Limit(Limit::TreeSize)
            } else {
                ParsedX::Tree(b.finish(k))
            }
        },
    };
    proof {
        assert(s == last_selects(o.limits, c));
        lemma_all(Some(parsed_view(r)), x@.len(), e, o.limits, s, k.cost@, (steps - k.cost@) as nat, u, f);
    }
    (r, Ghost(steps))
}

/// [`parse_characters`], with a little to spare for reading bytes.
fn characters(x: &[u32], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        Some(parsed_view(r.0)) == spec_characters(x@, options_view(*options)),
        worked(
            PARSE_WORK_C - 5,
            input::preprocess(x@),
            options_view(*options),
            Some(parsed_view(r.0)),
            read_size(x@.len(), options_view(*options)),
            r.1@,
        ),
{
    hide(worked);
    hide(outcome);
    let (y, Ghost(c)) = preprocess(x);
    let (r, Ghost(d)) = parse_normalized(&y, options);
    proof {
        let o = options_view(*options);
        lemma_worked(PARSE_WORK_C - 10, y@, o, Some(parsed_view(r)), read_size(y@.len(), o), read_size(x@.len(), o), d, c);
    }
    (r, Ghost(d + c))
}

/// The tree of the characters `x`, and the steps that finding it took.
pub fn parse_characters(x: &[u32], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        parse_contract(spec_characters(x@, options_view(*options)), x@, x@.len(), options_view(*options), r.0, r.1@),
{
    hide(worked);
    hide(spec_characters);
    let (r, Ghost(c)) = characters(x, options);
    proof {
        let o = options_view(*options);
        let n = read_size(x@.len(), o);
        lemma_worked(PARSE_WORK_C - 5, input::preprocess(x@), o, Some(parsed_view(r)), n, n, c, 0);
        lemma_parsed(x@, o);
        lemma_contract(spec_characters(x@, o), x@, x@.len(), o, r, c);
    }
    (r, Ghost(c))
}

/// The tree of the bytes `x`, which are read as UTF-8, and the steps that finding it took.
pub fn parse(x: &[u8], options: &OptionsX) -> (r: (ParsedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        parse_contract(spec_bytes(x@, options_view(*options)), input::decode(x@), x@.len(), options_view(*options), r.0, r.1@),
{
    hide(worked);
    hide(spec_characters);
    if is_utf16(x) {
        proof {
            let n = read_size(x@.len(), options_view(*options));
            assert(1 <= PARSE_WORK_C * ((n + 0 + 1) * (n + 0 + 1))) by (nonlinear_arith)
                requires
                    n >= 0,
                    PARSE_WORK_C >= 1,
            ;
        }
        return (ParsedX::Unsupported(Unsupported::Encoding), Ghost(1));
    }
    let (y, Ghost(c)) = decode(x);
    let (r, Ghost(d)) = characters(&y, options);
    proof {
        let o = options_view(*options);
        lemma_worked(
            PARSE_WORK_C - 5,
            input::preprocess(y@),
            o,
            Some(parsed_view(r)),
            read_size(y@.len(), o),
            read_size(x@.len(), o),
            d,
            c,
        );
        lemma_parsed(y@, o);
        lemma_contract(spec_bytes(x@, o), y@, x@.len(), o, r, d + c);
    }
    (r, Ghost(d + c))
}

/// Whatever is parsed is supported.
proof fn lemma_parsed(x: Seq<u32>, o: Options)
    ensures
        !(spec_characters(x, o) matches Some(document::Outcome::Unsupported(_))),
{
    hide(document::start);
    hide(document::take_token);
    hide(document::the_end);
    hide(pruvo_html_spec::outcome::turn);
    hide(machine);
    let m = machine(input::preprocess(x), o.limits);
    if let Some(r) = spec_characters(x, o) {
        assert(pruvo_core::machine::gives(m, document::start(o), r));
        let n = choose|n: nat| #[trigger]
            pruvo_core::machine::after(m, document::start(o), n) == pruvo_core::machine::Next::<Builder, document::Outcome>::Done(r);
        lemma_gives_supported(input::preprocess(x), o.limits, document::start(o), n);
    }
}

proof fn lemma_gives_supported(x: Seq<u32>, l: document::Limits, b: Builder, n: nat)
    ensures
        !(pruvo_core::machine::after(machine(x, l), b, n) matches pruvo_core::machine::Next::Done(
            document::Outcome::Unsupported(_),
        )),
    decreases n,
{
    hide(document::take_token);
    hide(document::the_end);
    hide(pruvo_html_spec::outcome::turn);
    if n > 0 {
        if let pruvo_core::machine::Next::Go(c) = machine(x, l)(b) {
            lemma_gives_supported(x, l, c, (n - 1) as nat);
        }
    }
}

/// The outcome and the work make the contract.
proof fn lemma_contract(spec: Option<document::Outcome>, x: Seq<u32>, n: nat, o: Options, r: ParsedX, steps: nat)
    requires
        Some(parsed_view(r)) == spec,
        !(spec matches Some(document::Outcome::Unsupported(_))),
        worked(PARSE_WORK_C as int, input::preprocess(x), o, spec, read_size(n, o), steps),
    ensures
        parse_contract(spec, x, n, o, r, steps),
{
    hide(ends_with);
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
