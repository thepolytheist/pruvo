//! The strict profile: the MUST rules of I-JSON (RFC 7493) on a value's contents, for callers who
//! need every parser to agree (`formats/json/docs/0001-scope.md`, section 3).

#[cfg(verus_only)]
use crate::rules::StrictRule;
#[cfg(verus_only)]
use crate::value::{Member, Value};
use vstd::prelude::*;

verus! {

/// No two of the members have the same name.
pub open spec fn distinct_names(ms: Seq<Member>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ms.len() ==> (#[trigger] ms[i]).name != (#[trigger] ms[j]).name
}

/// `IJSON-UNIQUE-NAMES`, RFC 7493 §2.3: in every object in `v`, the names are distinct. Names are
/// compared with their escapes decoded, code point by code point.
pub open spec fn unique_names(v: Value) -> bool
    decreases v,
{
    match v {
        Value::Array(vs) => values_unique_names(vs),
        Value::Object(ms) => distinct_names(ms) && members_unique_names(ms),
        _ => true,
    }
}

/// `unique_names` of each value.
pub open spec fn values_unique_names(vs: Seq<Value>) -> bool
    decreases vs,
{
    vs.len() == 0 || (unique_names(vs[0]) && values_unique_names(vs.drop_first()))
}

/// `unique_names` of each member's value.
pub open spec fn members_unique_names(ms: Seq<Member>) -> bool
    decreases ms,
{
    ms.len() == 0 || (unique_names(ms[0].value) && members_unique_names(ms.drop_first()))
}

/// No code point of `s` is in `bad`.
pub open spec fn free_of_class(s: Seq<u32>, bad: spec_fn(u32) -> bool) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !bad(#[trigger] s[i])
}

/// No name and no string in `v` has a code point in `bad`. A string that is the whole text counts
/// too: RFC 7493 §2.1 speaks of names and of strings in arrays and objects, and says nothing of one
/// on its own.
pub open spec fn strings_free_of(v: Value, bad: spec_fn(u32) -> bool) -> bool
    decreases v,
{
    match v {
        Value::String(c) => free_of_class(c, bad),
        Value::Array(vs) => values_free_of(vs, bad),
        Value::Object(ms) => members_free_of(ms, bad),
        _ => true,
    }
}

/// `strings_free_of` of each value.
pub open spec fn values_free_of(vs: Seq<Value>, bad: spec_fn(u32) -> bool) -> bool
    decreases vs,
{
    vs.len() == 0 || (strings_free_of(vs[0], bad) && values_free_of(vs.drop_first(), bad))
}

/// `strings_free_of` of each member's name and value.
pub open spec fn members_free_of(ms: Seq<Member>, bad: spec_fn(u32) -> bool) -> bool
    decreases ms,
{
    ms.len() == 0 || (free_of_class(ms[0].name, bad) && strings_free_of(ms[0].value, bad) && members_free_of(
        ms.drop_first(),
        bad,
    ))
}

/// A surrogate code point: U+D800 to U+DFFF.
pub open spec fn surrogate() -> spec_fn(u32) -> bool {
    |c: u32| 0xD800 <= c <= 0xDFFF
}

/// A noncharacter (The Unicode Standard, §23.7): U+FDD0 to U+FDEF, and the last two code points of
/// each of the 17 planes, such as U+FFFE and U+FFFF.
pub open spec fn noncharacter() -> spec_fn(u32) -> bool {
    |c: u32| 0xFDD0 <= c <= 0xFDEF || c % 0x10000 == 0xFFFE || c % 0x10000 == 0xFFFF
}

/// The first rule of the strict profile that `v` breaks, in the order of the scope record, or `None`
/// if it keeps them all.
pub open spec fn strict_violation(v: Value) -> Option<StrictRule> {
    if !unique_names(v) {
        Some(StrictRule::UniqueNames)
    } else if !strings_free_of(v, surrogate()) {
        Some(StrictRule::NoSurrogates)
    } else if !strings_free_of(v, noncharacter()) {
        Some(StrictRule::NoNoncharacters)
    } else {
        None
    }
}

} // verus!
