//! The theorem statements of Phase 3 (plan §6.2; decision 0017), written before any proof.
//!
//! Each statement is a `spec fn` over the parser's result, so that the parser's entry point can
//! promise all of them in one `ensures` (`parse_contract`). Nothing here is proven: these are the
//! statements under review. Once decision 0017 is accepted they are frozen, and changing one
//! needs a decision record (AGENTS.md, rules for proofs and code).
//!
//! T1 (memory safety), T2 (no panics) and T3 (termination) are properties of the crate rather than
//! of a result, and are stated in decision 0017 with how they are checked. T8 (the spec says the
//! right thing) is not provable: the ledger of Phase 2 establishes it.
//!
//! Every import is behind `#[cfg(verus_only)]`: only spec functions use them, and Verus erases
//! spec functions from normal builds.

#[cfg(verus_only)]
use pruvo_spec::encoding::bytes_chars;
#[cfg(verus_only)]
use pruvo_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_spec::interp::outcome::OutcomeX;
#[cfg(verus_only)]
use pruvo_spec::interp::outcome::outcome_ok;
#[cfg(verus_only)]
use pruvo_spec::outcome::spec_bytes_result;
use vstd::prelude::*;

verus! {

/// The characters the input's bytes decode to, as `interp::outcome::bytes_result` relates its
/// result to them: empty when they do not decode (then the outcome names the encoding rule, and
/// no tree is compared).
pub open spec fn chars_of(x: Seq<u8>) -> Seq<u32> {
    match bytes_chars(x) {
        Ok(s) => s,
        Err(_) => Seq::empty(),
    }
}

/// **T5, soundness.** If the parser accepts `x` under the budget `b`, the spec accepts it, with
/// the same document: `outcome_ok` compares the parser's tree with the spec's
/// (`interp::docmodel::doc_ok`).
pub open spec fn t5_sound(x: Seq<u8>, b: Budget, r: OutcomeX) -> bool {
    r is Accepted ==> outcome_ok(chars_of(x), r, spec_bytes_result(x, b))
}

/// **T6, completeness.** If the spec accepts `x` under `b`, the parser accepts it, with the same
/// document. The budget is part of both sides, so "within budget" is the spec's own judgment.
pub open spec fn t6_complete(x: Seq<u8>, b: Budget, r: OutcomeX) -> bool {
    spec_bytes_result(x, b) is Accepted ==> outcome_ok(chars_of(x), r, spec_bytes_result(x, b))
}

/// **T7, error agreement (classes).** The parser rejects exactly when the spec does, and stops at
/// a resource limit exactly when the spec does. A limit is not a rejection: it says nothing about
/// whether the input is well-formed.
pub open spec fn t7_classes(x: Seq<u8>, b: Budget, r: OutcomeX) -> bool {
    &&& (spec_bytes_result(x, b) is NotWellFormed <==> r is NotWellFormed)
    &&& (spec_bytes_result(x, b) is ResourceLimit <==> r is ResourceLimit)
}

/// **T7, exact.** The parser's outcome is the spec's: the same document, the same rule, the same
/// limit. With T5 and T6 this is the whole outcome; decision 0017 proposes it as the v1 target,
/// with `t7_classes` as the fallback that a decision record would have to choose.
pub open spec fn t7_exact(x: Seq<u8>, b: Budget, r: OutcomeX) -> bool {
    outcome_ok(chars_of(x), r, spec_bytes_result(x, b))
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

/// The constant of the work bound: fixed with the first proof of T4b, then part of the frozen
/// statement.
pub const WORK_C: u64 = 64;

/// The work the parser may spend on `n` input bytes under the budget `b`:
/// `WORK_C · N · (lg N + 1)` with `N = n + b.max_size + 1`. The budget's size counts because
/// expansion and copied attribute defaults may produce up to `b.max_size` characters
/// (T4a, decisions 0006, 0008, 0009 and 0012).
pub open spec fn work_bound(n: nat, b: Budget) -> nat {
    let big_n = n + b.max_size as nat + 1;
    WORK_C as nat * big_n * (lg(big_n) + 1)
}

/// **T4b, bounded work.** The parser's ghost step count is within `work_bound`. Decision 0017
/// fixes what a step is: every loop iteration and every recursive call counts one, and an
/// allocation of `k` elements counts `k`, so the same bound also bounds the memory the parser
/// allocates.
pub open spec fn t4b_work(x: Seq<u8>, b: Budget, steps: nat) -> bool {
    steps <= work_bound(x.len(), b)
}

/// Everything the parser's entry point promises: T5, T6, T7 (exact) and T4b. Its frozen form
/// (decision 0017):
///
/// ```text
/// pub fn parse(x: &[u8], b: Budget) -> (res: (OutcomeX, Ghost<nat>))
///     ensures parse_contract(x@, b, res.0, res.1@)
/// ```
pub open spec fn parse_contract(x: Seq<u8>, b: Budget, r: OutcomeX, steps: nat) -> bool {
    &&& t5_sound(x, b, r)
    &&& t6_complete(x, b, r)
    &&& t7_exact(x, b, r)
    &&& t4b_work(x, b, steps)
}

} // verus!
