//! The theorem statements of the YAML parser (`formats/yaml/docs/0002-theorems.md`), written before
//! any proof. `parse::parse` meets [`parse_contract`], and `one_stream::lemma_stream_unique` proves
//! [`stream_unique`].
//!
//! The entry point is
//!
//! ```text
//! pub fn parse(x: &[u8], max_depth: usize) -> (r: (OutcomeX, Ghost<nat>))
//!     requires x@.len() <= usize::MAX / 2,
//!     ensures parse_contract(x@, max_depth as nat, r.0, r.1@)
//! ```
//!
//! The requirement holds for every byte slice Rust can make (`isize::MAX` bytes at most), but Verus
//! does not know that. So the theorems cover every input. The ghost `nat` is the step count, erased
//! from the compiled parser.
//!
//! T1 (memory safety), T2 (no panics) and T3 (termination) are properties of the crate, checked by
//! `scripts/check-parser.sh` and Verus.

#[cfg(verus_only)]
use crate::result::{OutcomeX, outcome_view};
#[cfg(verus_only)]
use pruvo_yaml_spec::outcome::{Outcome, spec_result};
#[cfg(verus_only)]
use pruvo_yaml_spec::stream::writes;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Document;
use vstd::prelude::*;

verus! {

/// **T5, soundness.** If the parser accepts `x`, the spec accepts it, with the same documents.
pub open spec fn t5_sound(x: Seq<u8>, max_depth: nat, r: OutcomeX) -> bool {
    r is Accepted ==> spec_result(x, max_depth) == outcome_view(r)
}

/// **T6, completeness.** If the spec accepts `x`, the parser accepts it, with the same documents.
pub open spec fn t6_complete(x: Seq<u8>, max_depth: nat, r: OutcomeX) -> bool {
    spec_result(x, max_depth) is Accepted ==> outcome_view(r) == spec_result(x, max_depth)
}

/// **T7, exact.** The parser's outcome is the spec's: the same documents, the same rule, the same limit.
/// It implies T5 and T6, which are stated on their own so that they map to the plan's table.
pub open spec fn t7_exact(x: Seq<u8>, max_depth: nat, r: OutcomeX) -> bool {
    outcome_view(r) == spec_result(x, max_depth)
}

/// **One stream per text.** The spec chooses documents that a text writes; this says there is only one list
/// of them to choose, so the spec's outcome does not depend on the choice.
pub open spec fn stream_unique() -> bool {
    forall|t: Seq<u32>, a: Seq<Document>, b: Seq<Document>| #[trigger]
        writes(t, a) && #[trigger] writes(t, b) ==> a == b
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

/// The constant of `t4b_work`, set with its proof (record 0002, section 6) and frozen since.
pub const PARSE_WORK_C: u64 = 140_000;

/// **T4b, bounded work.** The parser takes a number of steps within a constant times
/// `(n + 1) * (lg n + 1)` for an input of `n` bytes, whatever the outcome. The logarithm leaves room
/// for looking anchors and tag handles up in order, which needs no hashing. A step is one loop iteration
/// or one recursive call, and allocating or growing a buffer by `k` elements costs `k`, so this bounds
/// the memory too.
pub open spec fn t4b_work(x: Seq<u8>, steps: nat) -> bool {
    steps <= PARSE_WORK_C as nat * (x.len() + 1) * (lg(x.len()) + 1)
}

/// What `parse` promises.
pub open spec fn parse_contract(x: Seq<u8>, max_depth: nat, r: OutcomeX, steps: nat) -> bool {
    &&& t5_sound(x, max_depth, r)
    &&& t6_complete(x, max_depth, r)
    &&& t7_exact(x, max_depth, r)
    &&& t4b_work(x, steps)
}

} // verus!
