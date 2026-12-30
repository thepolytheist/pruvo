//! The theorem statements of the HTML tokenizer (`formats/html/docs/0002-theorems.md`), written before
//! any proof.
//!
//! The entry points are
//!
//! ```text
//! pub fn tokenize(x: &[u8], start: &StartX) -> (r: (OutcomeX, Ghost<nat>))
//!     requires x@.len() <= usize::MAX / 2,
//!     ensures contract(spec_bytes(x@, start_view(*start)), size(x@.len(), *start), r.0, r.1@)
//!
//! pub fn tokenize_characters(x: &[u32], start: &StartX) -> (r: (OutcomeX, Ghost<nat>))
//!     requires x@.len() <= usize::MAX / 2,
//!     ensures contract(spec_characters(x@, start_view(*start)), size(x@.len(), *start), r.0, r.1@)
//! ```
//!
//! The requirement holds for every slice Rust can make (`isize::MAX` bytes at most), but Verus does not
//! know that. So the theorems cover every input. The ghost `nat` is the step count, erased from the
//! compiled tokenizer.
//!
//! T1 (memory safety), T2 (no panics) and T3 (termination) are properties of the crate, checked by
//! `scripts/check-parser.sh` and Verus.

#[cfg(verus_only)]
use crate::result::{OutcomeX, StartX, outcome_view};
#[cfg(verus_only)]
use pruvo_html_spec::outcome::{Outcome, Start, spec_bytes, spec_characters};
use vstd::prelude::*;

verus! {

/// **The spec is total.** Every input has an outcome: the standard's algorithm ends, and never asks for
/// something that is not there. `pruvo_html_spec::interp::total` proves it.
pub open spec fn spec_total() -> bool {
    &&& forall|x: Seq<u32>, s: Start| #[trigger] spec_characters(x, s) is Some
    &&& forall|x: Seq<u8>, s: Start| #[trigger] spec_bytes(x, s) is Some
}

/// **T5, soundness.** If the tokenizer gives tokens, they and the errors are the spec's.
pub open spec fn t5_sound(spec: Option<Outcome>, r: OutcomeX) -> bool {
    r is Tokens ==> spec == Some(outcome_view(r))
}

/// **T6, completeness.** If the spec gives tokens, the tokenizer gives them, with the same errors.
pub open spec fn t6_complete(spec: Option<Outcome>, r: OutcomeX) -> bool {
    spec matches Some(Outcome::Tokens(_, _)) ==> Some(outcome_view(r)) == spec
}

/// **T7, exact.** The tokenizer's outcome is the spec's: the same tokens and errors, or the same reason
/// for giving none. It implies T5 and T6, which are stated on their own so that they map to the plan's
/// table.
pub open spec fn t7_exact(spec: Option<Outcome>, r: OutcomeX) -> bool {
    Some(outcome_view(r)) == spec
}

/// `floor(log2(n))`, and 0 for `n <= 1`.
pub open spec fn lg(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + lg(n / 2)
    }
}

/// The size of an input of `n` bytes or characters: with the name of the last start tag, which the
/// tokenizer reads too.
pub open spec fn size(n: nat, start: StartX) -> nat {
    n + match start.last_start_tag {
        Some(s) => s@.len(),
        None => 0,
    }
}

/// The constant of `t4b_work`. It counts, for each character, up to five steps of the machine, each as if
/// it were the costliest one: finding the longest of the 2,231 names at an `&`.
pub const TOKENIZE_WORK_C: u64 = 6010;

/// **T4b, bounded work.** The tokenizer takes a number of steps within a constant times
/// `(n + 1) * (lg n + 1)` for an input of size `n`, whatever the outcome. The logarithm leaves room for
/// finding an earlier attribute of the same name in order, which needs no hashing. A step is one loop
/// iteration or one recursive call, and allocating or growing a buffer by `k` elements costs `k`, so
/// this bounds the memory and the size of the tokens too.
pub open spec fn t4b_work(n: nat, steps: nat) -> bool {
    steps <= TOKENIZE_WORK_C as nat * (n + 1) * (lg(n) + 1)
}

/// What the tokenizer promises, where `spec` is the spec's outcome and `n` the size of the input.
pub open spec fn contract(spec: Option<Outcome>, n: nat, r: OutcomeX, steps: nat) -> bool {
    &&& t5_sound(spec, r)
    &&& t6_complete(spec, r)
    &&& t7_exact(spec, r)
    &&& t4b_work(n, steps)
}

} // verus!
