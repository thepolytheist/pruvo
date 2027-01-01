//! What a CBOR decoder must return, for any bytes and depth limit, at each of the three levels of
//! `formats/cbor/docs/0001-scope.md`, section 2.

#[cfg(verus_only)]
use crate::deterministic::not_deterministic;
use crate::item::*;
#[cfg(verus_only)]
use crate::read::read;
use crate::rules::{Limit, Rule};
#[cfg(verus_only)]
use crate::valid::invalid;
use vstd::prelude::*;

verus! {

/// The outcome of an input. A limit is not a rejection: it says nothing about whether the input is
/// CBOR.
pub enum Outcome {
    Accepted(Item),
    Rejected(Rule),
    ResourceLimit(Limit),
}

/// `x` is what the item `t` is written as.
pub open spec fn encodes(x: Seq<u8>, t: Item) -> bool {
    item_ok(t) && write(t) == x
}

/// `x` is exactly one encoded data item, RFC 8949 §3, §1.2.
pub open spec fn well_formed(x: Seq<u8>) -> bool {
    exists|t: Item| encodes(x, t)
}

/// The rule that malformed bytes break first. For well-formed ones it means nothing.
pub open spec fn first_rule(x: Seq<u8>) -> Rule {
    read(x)->Err_0
}

/// Level 1: `x` is well-formed, with nesting allowed up to `max_depth`. The limit is checked last, so
/// bytes that are both malformed and nested too deep are malformed.
pub open spec fn well_formed_result(x: Seq<u8>, max_depth: nat) -> Outcome {
    if !well_formed(x) {
        Outcome::Rejected(first_rule(x))
    } else {
        let t = choose|t: Item| encodes(x, t);
        if depth(t) > max_depth {
            Outcome::ResourceLimit(Limit::NestingDepth)
        } else {
            Outcome::Accepted(t)
        }
    }
}

/// Level 2: `x` is well-formed and valid, §5.3.1.
pub open spec fn valid_result(x: Seq<u8>, max_depth: nat) -> Outcome {
    match well_formed_result(x, max_depth) {
        Outcome::Accepted(t) => match invalid(t) {
            Some(rule) => Outcome::Rejected(rule),
            None => Outcome::Accepted(t),
        },
        other => other,
    }
}

/// Level 3: `x` is valid and in the deterministic form, §4.2.1.
pub open spec fn deterministic_result(x: Seq<u8>, max_depth: nat) -> Outcome {
    match valid_result(x, max_depth) {
        Outcome::Accepted(t) => match not_deterministic(t) {
            Some(rule) => Outcome::Rejected(rule),
            None => Outcome::Accepted(t),
        },
        other => other,
    }
}

} // verus!
