//! The theorem statements of the YAML loader (`formats/yaml/docs/0005-values-theorems.md`), written before the
//! loader and any proof. [`crate::load::load`] meets [`load_contract`], and [`crate::bounds`] proves
//! [`t4a_bounded`], [`t4a_monotone`] and [`keys_unique`].
//!
//! The entry point is
//!
//! ```text
//! pub fn load(x: &[u8], limits: LimitsX) -> (r: (LoadedX, Ghost<nat>))
//!     requires x@.len() <= usize::MAX / 2, limits.max_copied <= usize::MAX / 2,
//!     ensures load_contract(x@, limits, r.0, r.1@)
//! ```
//!
//! No machine has memory for a value beyond either requirement. The ghost `nat` is the step count, erased
//! from the compiled loader.
//!
//! T1 (memory safety), T2 (no panics) and T3 (termination) are properties of the crate, checked by
//! `scripts/check-parser.sh` and Verus.

#[cfg(verus_only)]
use crate::loaded::{LimitsX, LoadedX, limits_view, loaded_view};
#[cfg(verus_only)]
use crate::theorems::lg;
#[cfg(verus_only)]
use pruvo_yaml_spec::load::{Limits, Loaded, copied_in, load_document, load_result};
#[cfg(verus_only)]
use pruvo_yaml_spec::outcome::{Outcome, spec_result};
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Document;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::{items_size, nesting, unique_keys};
use vstd::prelude::*;

verus! {

/// **T5, soundness.** If the loader accepts `x`, the spec accepts it, with the same values.
pub open spec fn load_sound(x: Seq<u8>, l: LimitsX, r: LoadedX) -> bool {
    r is Accepted ==> load_result(x, limits_view(l)) == loaded_view(r)
}

/// **T6, completeness.** If the spec accepts `x`, the loader accepts it, with the same values.
pub open spec fn load_complete(x: Seq<u8>, l: LimitsX, r: LoadedX) -> bool {
    load_result(x, limits_view(l)) is Accepted ==> loaded_view(r) == load_result(x, limits_view(l))
}

/// **T7, exact.** The loader's outcome is the spec's: the same values, the same rule, the same limit. It
/// implies T5 and T6, which are stated on their own so that they map to the plan's table.
pub open spec fn load_exact(x: Seq<u8>, l: LimitsX, r: LoadedX) -> bool {
    loaded_view(r) == load_result(x, limits_view(l))
}

/// The constant of `t4a_bounded`, set once by the proof (record 0005, section 6): each byte writes at most one node and
/// one character of a text.
pub const VALUE_SIZE_C: u64 = 2;

/// **T4a, bounded values.** The values of an accepted input of `n` bytes have together a size of at most a constant
/// times `n + 1`, and the limit on copying more. None nests deeper than the limit on nesting. So no text stands
/// for more than its own length and what the caller allows.
pub open spec fn t4a_bounded() -> bool {
    forall|x: Seq<u8>, l: Limits|
        match #[trigger] load_result(x, l) {
            Loaded::Accepted(vs) => items_size(vs) <= VALUE_SIZE_C as nat * (x.len() + 1) + l.max_copied
                && forall|i: int| 0 <= i < vs.len() ==> nesting(#[trigger] vs[i]) <= l.max_depth,
            _ => true,
        }
}

/// **T4a, limits only stop.** An input that is accepted within some limits is accepted within any larger ones, with
/// the same values.
pub open spec fn t4a_monotone() -> bool {
    forall|x: Seq<u8>, l: Limits, m: Limits|
        l.max_depth <= m.max_depth && l.max_copied <= m.max_copied && l.max_key_digits
            <= m.max_key_digits && #[trigger] load_result(x, l) is Accepted ==> #[trigger] load_result(
            x,
            m,
        ) == load_result(x, l)
}

/// **Unique keys.** No mapping in an accepted value has two equal keys.
pub open spec fn keys_unique() -> bool {
    forall|x: Seq<u8>, l: Limits|
        match #[trigger] load_result(x, l) {
            Loaded::Accepted(vs) => forall|i: int| 0 <= i < vs.len() ==> unique_keys(#[trigger] vs[i]),
            _ => true,
        }
}

/// What the aliases of `x` copy, as far as the limit allows: 0 if `x` is not accepted by the parser or has an
/// alias inside the node that it names.
pub open spec fn copied_within(x: Seq<u8>, l: Limits) -> nat {
    match spec_result(x, l.max_depth) {
        Outcome::Accepted(ds) => if (forall|i: int|
            0 <= i < ds.len() ==> load_document(#[trigger] ds[i]) is Some) && copied_in(ds)
            <= l.max_copied {
            copied_in(ds)
        } else {
            0
        },
        _ => 0,
    }
}

/// The constant of `load_work`, set once by the proof (record 0005, section 6). It adds up loose bounds, so it says how
/// the work grows and not how long it takes.
pub const LOAD_WORK_C: u64 = 6_000_000;

/// **T4b, bounded work.** With `m` for the length of `x` and what its aliases copy within the limit, the
/// loader takes a number of steps within a constant times `m * ((lg m + 1)^2 + max_key_digits)`, whatever the
/// outcome. A text whose aliases copy more than the limit costs no more than one without aliases. A step is one
/// loop iteration or one recursive call, and allocating or growing a buffer by `k` elements costs `k`, so
/// this bounds the memory too.
///
/// One logarithm is for sorting keys and the other for keys inside keys. The digits are for finding which
/// integers in keys are equal when their bases differ.
pub open spec fn load_work(x: Seq<u8>, l: Limits, steps: nat) -> bool {
    let m = x.len() + 1 + copied_within(x, l);
    steps <= LOAD_WORK_C as nat * m * ((lg(m) + 1) * (lg(m) + 1) + l.max_key_digits)
}

/// What `load` promises.
pub open spec fn load_contract(x: Seq<u8>, l: LimitsX, r: LoadedX, steps: nat) -> bool {
    &&& load_sound(x, l, r)
    &&& load_complete(x, l, r)
    &&& load_exact(x, l, r)
    &&& load_work(x, limits_view(l), steps)
}

} // verus!
