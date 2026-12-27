//! The theorem statements of the JSON parser (`formats/json/docs/0002-theorems.md`), written before
//! any proof. `parse::parse` is proven to meet `parse_contract`, and `unique::lemma_value_unique`
//! proves `value_unique`. The strict profile's `strict_contract` is not proven yet.
//!
//! The entry points, of which `strict` is still to be written, are
//!
//! ```text
//! pub fn parse(x: &[u8], max_depth: usize) -> (r: (OutcomeX, Ghost<nat>))
//!     requires x@.len() <= usize::MAX / 2,
//!     ensures parse_contract(x@, max_depth as nat, r.0, r.1@)
//!
//! pub fn strict(v: &ValueX) -> (r: (Option<StrictRule>, Ghost<nat>))
//!     ensures strict_contract(view(*v), r.0, r.1@)
//! ```
//!
//! `parse`'s requirement holds for every byte slice Rust can make (`isize::MAX` bytes at most), but
//! Verus does not know that. So the theorems cover every input. The ghost `nat` is the step count,
//! erased from the compiled parser.
//!
//! T1 (memory safety), T2 (no panics) and T3 (termination) are properties of the crate, checked by
//! `scripts/check-parser.sh` and Verus.

#[cfg(verus_only)]
use crate::result::{OutcomeX, outcome_view};
#[cfg(verus_only)]
use pruvo_json_spec::outcome::{Outcome, spec_result};
#[cfg(verus_only)]
use pruvo_json_spec::rules::StrictRule;
#[cfg(verus_only)]
use pruvo_json_spec::strict::strict_violation;
#[cfg(verus_only)]
use pruvo_json_spec::value::{Member, Value};
use vstd::prelude::*;

verus! {

/// **T5, soundness.** If the parser accepts `x`, the spec accepts it, with the same value.
pub open spec fn t5_sound(x: Seq<u8>, max_depth: nat, r: OutcomeX) -> bool {
    r is Accepted ==> spec_result(x, max_depth) == outcome_view(r)
}

/// **T6, completeness.** If the spec accepts `x`, the parser accepts it, with the same value.
pub open spec fn t6_complete(x: Seq<u8>, max_depth: nat, r: OutcomeX) -> bool {
    spec_result(x, max_depth) is Accepted ==> outcome_view(r) == spec_result(x, max_depth)
}

/// **T7, exact.** The parser's outcome is the spec's: the same value, the same rule, the same limit.
/// It implies T5 and T6, which are stated on their own so that they map to the plan's table.
pub open spec fn t7_exact(x: Seq<u8>, max_depth: nat, r: OutcomeX) -> bool {
    outcome_view(r) == spec_result(x, max_depth)
}

/// **One value per text.** The spec chooses a value of an accepted text; this says there is only one
/// to choose, so the spec's outcome does not depend on the choice.
pub open spec fn value_unique() -> bool {
    forall|s: Seq<u32>, v: Value, w: Value| #[trigger]
        pruvo_json_spec::value::json_text_of(v)(s) && #[trigger] pruvo_json_spec::value::json_text_of(w)(s) ==> v == w
}

/// The constant of `t4b_work`. Set once, by the PR with its proof (record 0002, section 4), and
/// frozen from then on.
pub const PARSE_WORK_C: u64 = 16;

/// **T4b, bounded work.** The parser takes a number of steps linear in the input's length, whatever
/// the outcome. A step is one loop iteration or one recursive call, and allocating or growing a
/// buffer by `k` elements costs `k`, so this bounds the memory too.
pub open spec fn t4b_work(x: Seq<u8>, steps: nat) -> bool {
    steps <= PARSE_WORK_C as nat * (x.len() + 1)
}

/// What `parse` promises.
pub open spec fn parse_contract(x: Seq<u8>, max_depth: nat, r: OutcomeX, steps: nat) -> bool {
    &&& t5_sound(x, max_depth, r)
    &&& t6_complete(x, max_depth, r)
    &&& t7_exact(x, max_depth, r)
    &&& t4b_work(x, steps)
}

// --- The strict profile ---------------------------------------------------------------------------

/// The size of a value: one for each value and member, and every character of its names, strings and
/// numbers.
pub open spec fn size(v: Value) -> nat
    decreases v,
{
    match v {
        Value::Number(t) => 1 + t.len(),
        Value::String(c) => 1 + c.len(),
        Value::Array(vs) => 1 + values_size(vs),
        Value::Object(ms) => 1 + members_size(ms),
        _ => 1,
    }
}

/// The size of a sequence of values.
pub open spec fn values_size(vs: Seq<Value>) -> nat
    decreases vs,
{
    if vs.len() == 0 {
        0
    } else {
        size(vs[0]) + values_size(vs.drop_first())
    }
}

/// The size of a sequence of members.
pub open spec fn members_size(ms: Seq<Member>) -> nat
    decreases ms,
{
    if ms.len() == 0 {
        0
    } else {
        1 + ms[0].name.len() + size(ms[0].value) + members_size(ms.drop_first())
    }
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

/// The constant of `strict_work`, set once as `PARSE_WORK_C` is.
pub const STRICT_WORK_C: u64 = 64;

/// **The strict profile's work.** Within a constant times `N * (lg N + 1)` for a value of size `N`:
/// finding equal names sorts them, which needs no hashing.
pub open spec fn strict_work(v: Value, steps: nat) -> bool {
    steps <= STRICT_WORK_C as nat * size(v) * (lg(size(v)) + 1)
}

/// What `strict` promises: the first rule of the profile that the value breaks, or none.
pub open spec fn strict_contract(v: Value, r: Option<StrictRule>, steps: nat) -> bool {
    &&& r == strict_violation(v)
    &&& strict_work(v, steps)
}

} // verus!
