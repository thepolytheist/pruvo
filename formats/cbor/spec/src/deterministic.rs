//! The core deterministic encoding requirements, RFC 8949 §4.2.1.
//!
//! They are the three bullets of that section, and none of §4.2.2's further options.
//!
//! Tags are not interpreted here either (§3.4), so nothing is asked of the content of a bignum (§3.4.3,
//! ledger 0002).

#[cfg(verus_only)]
use crate::float::*;
#[cfg(verus_only)]
use crate::item::*;
#[cfg(verus_only)]
use crate::rules::Rule;
use vstd::prelude::*;

verus! {

/// No shorter width fits `n`: "arguments [...] MUST be as short as possible".
pub open spec fn shortest(w: Width, n: nat) -> bool {
    match w {
        Width::Direct => true,
        Width::One => n >= 24,
        Width::Two => n >= 0x100,
        Width::Four => n >= 0x1_0000,
        Width::Eight => n >= 0x1_0000_0000,
    }
}

/// The argument of a definite-length string is as short as possible, and so is that of each chunk.
pub open spec fn str_shortest(s: Str) -> bool {
    match s {
        Str::Definite(c) => shortest(c.width, c.data.len()),
        Str::Indefinite(cs) => forall|i: int|
            0 <= i < cs.len() ==> shortest((#[trigger] cs[i]).width, cs[i].data.len()),
    }
}

/// Every argument in `t` is as short as possible: integers, lengths and tag numbers.
pub open spec fn arguments_shortest(t: Item) -> bool
    decreases t,
{
    match t {
        Item::Unsigned(w, n) => shortest(w, n as nat),
        Item::Negative(w, n) => shortest(w, n as nat),
        Item::Bytes(s) => str_shortest(s),
        Item::Text(s) => str_shortest(s),
        Item::Array(l, ts) => all_arguments_shortest(ts) && match l {
            Length::Definite(w) => shortest(w, ts.len()),
            Length::Indefinite => true,
        },
        Item::Map(l, ts) => all_arguments_shortest(ts) && match l {
            Length::Definite(w) => shortest(w, ts.len() / 2),
            Length::Indefinite => true,
        },
        Item::Tag(w, n, content) => shortest(w, n as nat) && arguments_shortest(*content),
        _ => true,
    }
}

/// `arguments_shortest` of every item.
pub open spec fn all_arguments_shortest(ts: Seq<Item>) -> bool
    decreases ts,
{
    ts.len() == 0 || (arguments_shortest(ts[0]) && all_arguments_shortest(ts.drop_first()))
}

/// Some binary16 number widens to these binary64 bits.
pub open spec fn has_half(bits: u64) -> bool {
    exists|f: u16| #[trigger] widen_half(f) == bits
}

/// Some binary32 number widens to these binary64 bits.
pub open spec fn has_single(bits: u64) -> bool {
    exists|f: u32| #[trigger] widen_single(f) == bits
}

/// Every floating-point number in `t` has "the shortest form that preserves the value". For a NaN,
/// that is one which gives the same bits when zeros are added to the right of its significand, §4.1.
pub open spec fn floats_shortest(t: Item) -> bool
    decreases t,
{
    match t {
        Item::Single(f) => !has_half(widen_single(f)),
        Item::Double(f) => !has_half(f) && !has_single(f),
        Item::Array(_, ts) => all_floats_shortest(ts),
        Item::Map(_, ts) => all_floats_shortest(ts),
        Item::Tag(_, _, content) => floats_shortest(*content),
        _ => true,
    }
}

/// `floats_shortest` of every item.
pub open spec fn all_floats_shortest(ts: Seq<Item>) -> bool
    decreases ts,
{
    ts.len() == 0 || (floats_shortest(ts[0]) && all_floats_shortest(ts.drop_first()))
}

/// "Indefinite-length items MUST NOT appear."
pub open spec fn lengths_definite(t: Item) -> bool
    decreases t,
{
    match t {
        Item::Bytes(s) => s is Definite,
        Item::Text(s) => s is Definite,
        Item::Array(l, ts) => l is Definite && all_lengths_definite(ts),
        Item::Map(l, ts) => l is Definite && all_lengths_definite(ts),
        Item::Tag(_, _, content) => lengths_definite(*content),
        _ => true,
    }
}

/// `lengths_definite` of every item.
pub open spec fn all_lengths_definite(ts: Seq<Item>) -> bool
    decreases ts,
{
    ts.len() == 0 || (lengths_definite(ts[0]) && all_lengths_definite(ts.drop_first()))
}

/// `a` comes before `b` in bytewise lexicographic order.
pub open spec fn bytes_before(a: Seq<u8>, b: Seq<u8>) -> bool
    decreases b.len(),
{
    b.len() > 0 && (a.len() == 0 || a[0] < b[0] || (a[0] == b[0] && bytes_before(a.drop_first(), b.drop_first())))
}

/// The keys in this list of pairs are "sorted in the bytewise lexicographic order of their
/// deterministic encodings". A key is compared as it is written here, which is its deterministic
/// encoding when the other rules hold.
pub open spec fn keys_sorted(ts: Seq<Item>) -> bool {
    forall|i: int| 0 <= i && 2 * i + 2 < ts.len() ==> bytes_before(write(#[trigger] ts[2 * i]), write(ts[2 * i + 2]))
}

/// The keys of every map in `t` are sorted.
pub open spec fn maps_sorted(t: Item) -> bool
    decreases t,
{
    match t {
        Item::Array(_, ts) => all_maps_sorted(ts),
        Item::Map(_, ts) => keys_sorted(ts) && all_maps_sorted(ts),
        Item::Tag(_, _, content) => maps_sorted(*content),
        _ => true,
    }
}

/// `maps_sorted` of every item.
pub open spec fn all_maps_sorted(ts: Seq<Item>) -> bool
    decreases ts,
{
    ts.len() == 0 || (maps_sorted(ts[0]) && all_maps_sorted(ts.drop_first()))
}

/// The first of these requirements that `t` breaks, in the order of the scope record, or `None` if it
/// is in the deterministic form.
pub open spec fn not_deterministic(t: Item) -> Option<Rule> {
    if !arguments_shortest(t) {
        Some(Rule::DetArgument)
    } else if !floats_shortest(t) {
        Some(Rule::DetFloat)
    } else if !lengths_definite(t) {
        Some(Rule::DetLength)
    } else if !maps_sorted(t) {
        Some(Rule::DetKeyOrder)
    } else {
        None
    }
}

} // verus!
