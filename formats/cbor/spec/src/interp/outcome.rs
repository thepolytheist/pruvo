//! The checker: what `crate::outcome` says, for any bytes, at each level.
//!
//! It is here to run the specification, on the RFC's examples and against other decoders. It is not
//! offered as a parser: it has no bound on its work, and compares every two keys of a map.

use crate::interp::build::build_item;
use crate::interp::deterministic::not_deterministic_x;
#[cfg(verus_only)]
use crate::interp::read::*;
use crate::interp::result::*;
use crate::interp::scan::scan;
use crate::interp::valid::invalid_x;
#[cfg(verus_only)]
use crate::outcome::*;
use crate::rules::{Limit, Rule};
use vstd::prelude::*;

verus! {

/// Level 1, `well_formed_result`.
pub fn check_well_formed(x: &[u8], max_depth: usize) -> (r: OutcomeX)
    ensures
        outcome_view(r) == well_formed_result(x@, max_depth as nat),
        r matches OutcomeX::Accepted(t) ==> crate::item::item_ok(view(t)),
{
    proof {
        lemma_well_formed_result(x@, max_depth as nat);
    }
    match scan(x) {
        Err(e) => OutcomeX::Rejected(e),
        Ok((d, j)) => {
            proof {
                lemma_read_item_sound(x@, 0);
            }
            if j < x.len() {
                OutcomeX::Rejected(Rule::TrailingData)
            } else if d > max_depth {
                OutcomeX::ResourceLimit(Limit::NestingDepth)
            } else {
                let (t, _) = build_item(x, 0, max_depth);
                OutcomeX::Accepted(t)
            }
        },
    }
}

/// Level 2, `valid_result`.
pub fn check_valid(x: &[u8], max_depth: usize) -> (r: OutcomeX)
    ensures
        outcome_view(r) == valid_result(x@, max_depth as nat),
        r matches OutcomeX::Accepted(t) ==> crate::item::item_ok(view(t)),
{
    match check_well_formed(x, max_depth) {
        OutcomeX::Accepted(t) => match invalid_x(&t) {
            Some(rule) => OutcomeX::Rejected(rule),
            None => OutcomeX::Accepted(t),
        },
        other => other,
    }
}

/// Level 3, `deterministic_result`.
pub fn check_deterministic(x: &[u8], max_depth: usize) -> (r: OutcomeX)
    ensures
        outcome_view(r) == deterministic_result(x@, max_depth as nat),
{
    match check_valid(x, max_depth) {
        OutcomeX::Accepted(t) => match not_deterministic_x(&t) {
            Some(rule) => OutcomeX::Rejected(rule),
            None => OutcomeX::Accepted(t),
        },
        other => other,
    }
}

} // verus!
