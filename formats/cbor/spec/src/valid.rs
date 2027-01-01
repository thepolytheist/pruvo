//! Basic validity, RFC 8949 §5.3.1: text strings are UTF-8, and no map has two equal keys.
//!
//! Tags are not interpreted (§3.4 makes that optional), so this says nothing of tag validity, §5.3.2.

#[cfg(verus_only)]
use crate::float::*;
#[cfg(verus_only)]
use crate::item::*;
#[cfg(verus_only)]
use crate::rules::Rule;
#[cfg(verus_only)]
use pruvo_core::utf8::utf8_decode;
use vstd::prelude::*;

verus! {

// --- Text (§3.1, §3.2.3) --------------------------------------------------------------------------

/// A text string is UTF-8, and so is each chunk of one: "a new chunk of a text string can only be
/// started at a code point boundary", §3.2.3.
pub open spec fn text_valid(s: Str) -> bool {
    match s {
        Str::Definite(c) => utf8_decode(c.data).1,
        Str::Indefinite(cs) => forall|i: int| 0 <= i < cs.len() ==> utf8_decode((#[trigger] cs[i]).data).1,
    }
}

/// Every text string in `t` is valid.
pub open spec fn texts_valid(t: Item) -> bool
    decreases t,
{
    match t {
        Item::Text(s) => text_valid(s),
        Item::Array(_, ts) => all_texts_valid(ts),
        Item::Map(_, ts) => all_texts_valid(ts),
        Item::Tag(_, _, content) => texts_valid(*content),
        _ => true,
    }
}

/// `texts_valid` of every item.
pub open spec fn all_texts_valid(ts: Seq<Item>) -> bool
    decreases ts,
{
    ts.len() == 0 || (texts_valid(ts[0]) && all_texts_valid(ts.drop_first()))
}

// --- Equal items (§5.6.1) -------------------------------------------------------------------------

/// The chunks joined, §3.2.3.
pub open spec fn joined(cs: Seq<Chunk>) -> Seq<u8>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        cs[0].data + joined(cs.drop_first())
    }
}

/// The bytes of a string, however it is divided.
pub open spec fn content(s: Str) -> Seq<u8> {
    match s {
        Str::Definite(c) => c.data,
        Str::Indefinite(cs) => joined(cs),
    }
}

/// The binary64 bits of a floating-point item, or `None` for another item.
pub open spec fn float_bits(t: Item) -> Option<u64> {
    match t {
        Item::Half(f) => Some(widen_half(f)),
        Item::Single(f) => Some(widen_single(f)),
        Item::Double(f) => Some(f),
        _ => None,
    }
}

/// How two floating-point numbers are compared, given as binary64 bits.
pub type SameFloat = spec_fn(u64, u64) -> bool;

/// `a` and `b` are equal, §5.6.1, whatever the widths, chunks and lengths they are encoded with, and
/// with `floats` for floating-point numbers:
///
/// - an integer equals the same integer, and nothing of another type;
/// - strings of one type are compared byte by byte;
/// - arrays are equal if they have "the same values at the same positions";
/// - maps are equal "if they have the same set of pairs regardless of their order";
/// - tags are equal "if both the tag number and the tag content are equal";
/// - simple values are equal "if they simply have the same value".
pub open spec fn same(a: Item, b: Item, floats: SameFloat) -> bool
    decreases a, 0nat,
{
    match (a, b) {
        (Item::Unsigned(_, m), Item::Unsigned(_, n)) => m == n,
        (Item::Negative(_, m), Item::Negative(_, n)) => m == n,
        (Item::Bytes(s), Item::Bytes(t)) => content(s) == content(t),
        (Item::Text(s), Item::Text(t)) => content(s) == content(t),
        (Item::Array(_, xs), Item::Array(_, ys)) => same_all(xs, ys, floats),
        (Item::Map(_, xs), Item::Map(_, ys)) => pairs_within(xs, ys, floats) && pairs_covered(xs, ys, floats),
        (Item::Tag(_, m, x), Item::Tag(_, n, y)) => m == n && same(*x, *y, floats),
        (Item::Simple(m), Item::Simple(n)) => m == n,
        _ => float_bits(a) is Some && float_bits(b) is Some && floats(float_bits(a)->0, float_bits(b)->0),
    }
}

/// The items are as many, and equal one by one.
pub open spec fn same_all(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat) -> bool
    decreases xs, 0nat,
{
    if xs.len() == 0 || ys.len() == 0 {
        xs.len() == ys.len()
    } else {
        same(xs[0], ys[0], floats) && same_all(xs.drop_first(), ys.drop_first(), floats)
    }
}

/// A list of pairs without its first pair.
pub open spec fn next_pairs(ts: Seq<Item>) -> Seq<Item> {
    ts.subrange(2, ts.len() as int)
}

/// The first pair of `xs` equals the first pair of `ys`: "pairs are equal if both the key and value are
/// equal".
pub open spec fn same_first_pair(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat) -> bool
    decreases xs, 0nat,
{
    xs.len() >= 2 && ys.len() >= 2 && same(xs[0], ys[0], floats) && same(xs[1], ys[1], floats)
}

/// The first pair of `xs` equals some pair of `ys`.
pub open spec fn first_within(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat) -> bool
    decreases xs, 1nat, ys.len(),
{
    ys.len() >= 2 && (same_first_pair(xs, ys, floats) || first_within(xs, next_pairs(ys), floats))
}

/// Every pair of `xs` equals some pair of `ys`.
pub open spec fn pairs_within(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat) -> bool
    decreases xs, 2nat,
{
    xs.len() < 2 || (first_within(xs, ys, floats) && pairs_within(next_pairs(xs), ys, floats))
}

/// Some pair of `xs` equals the first pair of `ys`.
pub open spec fn first_covered(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat) -> bool
    decreases xs, 1nat,
{
    xs.len() >= 2 && (same_first_pair(xs, ys, floats) || first_covered(next_pairs(xs), ys, floats))
}

/// Every pair of `ys` equals some pair of `xs`.
pub open spec fn pairs_covered(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat) -> bool
    decreases xs, 2nat, ys.len(),
{
    ys.len() < 2 || (first_covered(xs, ys, floats) && pairs_covered(xs, next_pairs(ys), floats))
}

// --- Duplicate keys (§5.3.1) ----------------------------------------------------------------------

/// The two items are the same map key, §5.6.1, in the generic data model. So 1 and 1.0 are two keys,
/// and so are 5 and the bignum 5.
pub open spec fn same_key(a: Item, b: Item) -> bool {
    same(a, b, |m: u64, n: u64| same_number(m, n))
}

/// No two keys in this list of pairs are equal.
pub open spec fn keys_distinct(ts: Seq<Item>) -> bool {
    forall|i: int, j: int|
        0 <= i < j && 2 * j < ts.len() ==> !same_key(#[trigger] ts[2 * i], #[trigger] ts[2 * j])
}

/// No map in `t` has two equal keys.
pub open spec fn maps_valid(t: Item) -> bool
    decreases t,
{
    match t {
        Item::Array(_, ts) => all_maps_valid(ts),
        Item::Map(_, ts) => keys_distinct(ts) && all_maps_valid(ts),
        Item::Tag(_, _, content) => maps_valid(*content),
        _ => true,
    }
}

/// `maps_valid` of every item.
pub open spec fn all_maps_valid(ts: Seq<Item>) -> bool
    decreases ts,
{
    ts.len() == 0 || (maps_valid(ts[0]) && all_maps_valid(ts.drop_first()))
}

/// The first rule of basic validity that `t` breaks, in the order of the scope record, or `None` if it
/// is valid.
pub open spec fn invalid(t: Item) -> Option<Rule> {
    if !texts_valid(t) {
        Some(Rule::Utf8)
    } else if !maps_valid(t) {
        Some(Rule::DuplicateKey)
    } else {
        None
    }
}

} // verus!
