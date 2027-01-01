//! Reading bytes from the left, RFC 8949 §3, and the rule that malformed ones break first.
//!
//! This is where each rejection gets its rule (Appendix F). `interp::read` proves that reading gives an
//! item exactly for the bytes that `item::write` writes it as, and that `Rule::Truncated` is given
//! exactly when some bytes added at the end give a well-formed item.
//!
//! Each function reads from the position `i` of `x` and gives what it read and the position after it.
//! Every item has at least one byte, so a reader goes on from a position after the one it was at. The
//! tests `i < j <= x.len()` below say so again only to show that reading ends; `interp::read` proves
//! that they always hold.

use crate::item::*;
#[cfg(verus_only)]
use crate::rules::Rule;
use vstd::prelude::*;

verus! {

/// What may come at a position.
pub enum Place {
    /// A data item only.
    Item,
    /// A data item, or the "break" that ends an indefinite-length array or map, §3.2.2.
    ItemOrBreak,
    /// A definite-length string of this major type, or the "break" that ends an indefinite-length
    /// string, §3.2.3.
    ChunkOrBreak(int),
}

/// The major type in an initial byte, §3.
pub open spec fn major(b: u8) -> int {
    b as int / 32
}

/// The additional information in an initial byte, §3.
pub open spec fn info(b: u8) -> int {
    b as int % 32
}

/// The rule that the initial byte `b` breaks at a place, or `None`. They are tested in this order:
///
/// 1. additional information 28 to 30 is reserved, §3;
/// 2. a "break" needs an indefinite-length item to end, §3.2.1;
/// 3. major types 0, 1 and 6 have no indefinite length, §3;
/// 4. a chunk is a definite-length string of the right type, §3.2.3.
pub open spec fn initial_rule(b: u8, place: Place) -> Option<Rule> {
    if 28 <= info(b) <= 30 {
        Some(Rule::ReservedInfo)
    } else if b == 0xFF {
        if place is Item {
            Some(Rule::Break)
        } else {
            None
        }
    } else if info(b) == 31 && (major(b) == 0 || major(b) == 1 || major(b) == 6) {
        Some(Rule::IndefiniteLength)
    } else {
        match place {
            Place::ChunkOrBreak(m) => if major(b) != m || info(b) == 31 {
                Some(Rule::StringChunk)
            } else {
                None
            },
            _ => None,
        }
    }
}

/// The width that additional information below 28 gives an argument, §3.
pub open spec fn info_width(ai: int) -> Width {
    if ai < 24 {
        Width::Direct
    } else if ai == 24 {
        Width::One
    } else if ai == 25 {
        Width::Two
    } else if ai == 26 {
        Width::Four
    } else {
        Width::Eight
    }
}

/// The number that bytes in network byte order stand for, §1.2.
pub open spec fn number(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        number(s.drop_last()) * 256 + s.last() as nat
    }
}

/// An argument: its width, its value and the position after it.
pub struct Argument {
    pub width: Width,
    pub value: nat,
    pub end: int,
}

/// The argument of the head at `i`, §3, for additional information below 28.
pub open spec fn read_argument(x: Seq<u8>, i: int) -> Result<Argument, Rule> {
    let w = info_width(info(x[i]));
    let end = i + 1 + width_bytes(w);
    if end > x.len() {
        Err(Rule::Truncated)
    } else if w is Direct {
        Ok(Argument { width: w, value: info(x[i]) as nat, end })
    } else {
        Ok(Argument { width: w, value: number(x.subrange(i + 1, end)), end })
    }
}

/// A definite-length string whose head is at `i`, §3.1.
pub open spec fn read_chunk(x: Seq<u8>, i: int) -> Result<(Chunk, int), Rule> {
    match read_argument(x, i) {
        Err(r) => Err(r),
        Ok(a) => if a.end + a.value > x.len() {
            Err(Rule::Truncated)
        } else {
            Ok((Chunk { width: a.width, data: x.subrange(a.end, a.end + a.value) }, a.end + a.value))
        },
    }
}

/// The chunks of an indefinite-length string of major type `m` and the "break" after them, §3.2.3.
pub open spec fn read_chunks(x: Seq<u8>, i: int, m: int) -> Result<(Seq<Chunk>, int), Rule>
    decreases x.len() - i,
{
    if i >= x.len() {
        Err(Rule::Truncated)
    } else if initial_rule(x[i], Place::ChunkOrBreak(m)) is Some {
        Err(initial_rule(x[i], Place::ChunkOrBreak(m))->0)
    } else if x[i] == 0xFF {
        Ok((Seq::empty(), i + 1))
    } else {
        match read_chunk(x, i) {
            Err(r) => Err(r),
            Ok((c, j)) => if i < j <= x.len() {
                match read_chunks(x, j, m) {
                    Err(r) => Err(r),
                    Ok((cs, k)) => Ok((seq![c] + cs, k)),
                }
            } else {
                Err(Rule::Truncated)
            },
        }
    }
}

/// A string of major type `m` whose head is at `i`, §3.1, §3.2.3.
pub open spec fn read_str(x: Seq<u8>, i: int, m: int) -> Result<(Str, int), Rule> {
    if info(x[i]) == 31 {
        match read_chunks(x, i + 1, m) {
            Err(r) => Err(r),
            Ok((cs, j)) => Ok((Str::Indefinite(cs), j)),
        }
    } else {
        match read_chunk(x, i) {
            Err(r) => Err(r),
            Ok((c, j)) => Ok((Str::Definite(c), j)),
        }
    }
}

/// The item of major type 7 that an argument stands for, §3.3, Table 3.
pub open spec fn read_simple(a: Argument) -> Result<(Item, int), Rule> {
    match a.width {
        Width::Direct => Ok((Item::Simple(a.value as u8), a.end)),
        Width::One => if a.value < 32 {
            Err(Rule::SimpleValue)
        } else {
            Ok((Item::Simple(a.value as u8), a.end))
        },
        Width::Two => Ok((Item::Half(a.value as u16), a.end)),
        Width::Four => Ok((Item::Single(a.value as u32), a.end)),
        Width::Eight => Ok((Item::Double(a.value as u64), a.end)),
    }
}

/// The data item at `i`, §3.
pub open spec fn read_item(x: Seq<u8>, i: int) -> Result<(Item, int), Rule>
    decreases x.len() - i, 0nat,
{
    if i >= x.len() {
        Err(Rule::Truncated)
    } else if initial_rule(x[i], Place::Item) is Some {
        Err(initial_rule(x[i], Place::Item)->0)
    } else if major(x[i]) == 2 {
        match read_str(x, i, 2) {
            Err(r) => Err(r),
            Ok((s, j)) => Ok((Item::Bytes(s), j)),
        }
    } else if major(x[i]) == 3 {
        match read_str(x, i, 3) {
            Err(r) => Err(r),
            Ok((s, j)) => Ok((Item::Text(s), j)),
        }
    } else if info(x[i]) == 31 {
        // An array or a map: every other major type with this information broke a rule above.
        match read_until_break(x, i + 1, major(x[i]) == 5, false) {
            Err(r) => Err(r),
            Ok((ts, j)) => if major(x[i]) == 4 {
                Ok((Item::Array(Length::Indefinite, ts), j))
            } else {
                Ok((Item::Map(Length::Indefinite, ts), j))
            },
        }
    } else {
        match read_argument(x, i) {
            Err(r) => Err(r),
            Ok(a) => if major(x[i]) == 0 {
                Ok((Item::Unsigned(a.width, a.value as u64), a.end))
            } else if major(x[i]) == 1 {
                Ok((Item::Negative(a.width, a.value as u64), a.end))
            } else if major(x[i]) == 4 {
                match read_items(x, a.end, a.value) {
                    Err(r) => Err(r),
                    Ok((ts, j)) => Ok((Item::Array(Length::Definite(a.width), ts), j)),
                }
            } else if major(x[i]) == 5 {
                match read_items(x, a.end, 2 * a.value) {
                    Err(r) => Err(r),
                    Ok((ts, j)) => Ok((Item::Map(Length::Definite(a.width), ts), j)),
                }
            } else if major(x[i]) == 6 {
                match read_item(x, a.end) {
                    Err(r) => Err(r),
                    Ok((t, j)) => Ok((Item::Tag(a.width, a.value as u64, Box::new(t)), j)),
                }
            } else {
                read_simple(a)
            },
        }
    }
}

/// `n` data items, one after the other, from `i` on, §3.1, major types 4 and 5.
pub open spec fn read_items(x: Seq<u8>, i: int, n: nat) -> Result<(Seq<Item>, int), Rule>
    decreases x.len() - i, 1nat,
{
    if n == 0 {
        Ok((Seq::empty(), i))
    } else {
        match read_item(x, i) {
            Err(r) => Err(r),
            Ok((t, j)) => if i < j <= x.len() {
                match read_items(x, j, (n - 1) as nat) {
                    Err(r) => Err(r),
                    Ok((ts, k)) => Ok((seq![t] + ts, k)),
                }
            } else {
                Err(Rule::Truncated)
            },
        }
    }
}

/// The items of an indefinite-length array or map from `i` on, and the "break" after them, §3.2.2. In
/// a `map`, no "break" may come after a key, when its value is `due`.
pub open spec fn read_until_break(x: Seq<u8>, i: int, map: bool, due: bool) -> Result<(Seq<Item>, int), Rule>
    decreases x.len() - i, 1nat,
{
    if i < x.len() && x[i] == 0xFF && !due {
        Ok((Seq::empty(), i + 1))
    } else {
        match read_item(x, i) {
            Err(r) => Err(r),
            Ok((t, j)) => if i < j <= x.len() {
                match read_until_break(x, j, map, map && !due) {
                    Err(r) => Err(r),
                    Ok((ts, k)) => Ok((seq![t] + ts, k)),
                }
            } else {
                Err(Rule::Truncated)
            },
        }
    }
}

/// The one data item that is all of `x`, or the rule broken first.
pub open spec fn read(x: Seq<u8>) -> Result<Item, Rule> {
    match read_item(x, 0) {
        Err(r) => Err(r),
        Ok((t, j)) => if j < x.len() {
            Err(Rule::TrailingData)
        } else {
            Ok(t)
        },
    }
}

} // verus!
