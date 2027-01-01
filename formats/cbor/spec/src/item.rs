//! Data items as they are encoded, and the bytes each one is written as, RFC 8949 §3.
//!
//! An [`Item`] keeps what the RFC calls serialization variants (§2): how wide an argument is, and
//! whether a length is definite. So there is one way to write each item, `write`, and an input is
//! well-formed exactly when it is what some item is written as (`outcome::well_formed`).

use vstd::prelude::*;

verus! {

/// Where an argument is held, §3: in the additional information itself, or in the 1, 2, 4 or 8 bytes
/// that follow the initial byte.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Width {
    Direct,
    One,
    Two,
    Four,
    Eight,
}

/// The length of an array or a map, §3, §3.2: definite, with the width of its argument, or indefinite.
/// A definite length is the number of items there are, so it is not repeated here.
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum Length {
    Definite(Width),
    Indefinite,
}

/// A definite-length string, §3.1, major types 2 and 3: the width of its length, and its bytes.
#[verifier::ext_equal]
pub struct Chunk {
    pub width: Width,
    pub data: Seq<u8>,
}

/// A byte string or a text string, §3.1, §3.2.3.
#[verifier::ext_equal]
pub enum Str {
    Definite(Chunk),
    /// The chunks in order. The string is all of them joined.
    Indefinite(Seq<Chunk>),
}

/// An encoded data item, §3.1.
#[verifier::ext_equal]
pub enum Item {
    /// Major type 0: the integer `n`.
    Unsigned(Width, u64),
    /// Major type 1: the integer `-1 - n`.
    Negative(Width, u64),
    /// Major type 2.
    Bytes(Str),
    /// Major type 3. Its bytes need not be UTF-8: such a string is well-formed but not valid.
    Text(Str),
    /// Major type 4: the elements in order.
    Array(Length, Seq<Item>),
    /// Major type 5: "The first item is the first key, the second item is the first value, the third
    /// item is the second key, and so on." So there is an even number of them.
    Map(Length, Seq<Item>),
    /// Major type 6: the tag number and the tag content.
    Tag(Width, u64, Box<Item>),
    /// Major type 7, §3.3: a simple value, such as 20 for `false`. It has one encoding only.
    Simple(u8),
    /// Major type 7, §3.3: the bits of a half-precision number.
    Half(u16),
    /// Major type 7, §3.3: the bits of a single-precision number.
    Single(u32),
    /// Major type 7, §3.3: the bits of a double-precision number.
    Double(u64),
}

// --- Heads (§3) -----------------------------------------------------------------------------------

/// How many bytes hold an argument after the initial byte, §3.
pub open spec fn width_bytes(w: Width) -> nat {
    match w {
        Width::Direct => 0,
        Width::One => 1,
        Width::Two => 2,
        Width::Four => 4,
        Width::Eight => 8,
    }
}

/// An argument of this width can be `n`, §3.
pub open spec fn fits(w: Width, n: nat) -> bool {
    match w {
        Width::Direct => n < 24,
        Width::One => n < 0x100,
        Width::Two => n < 0x1_0000,
        Width::Four => n < 0x1_0000_0000,
        Width::Eight => n < 0x1_0000_0000_0000_0000,
    }
}

/// `n` in `k` bytes, in network byte order (§1.2): the most significant byte first.
pub open spec fn big_endian(n: nat, k: nat) -> Seq<u8>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        big_endian(n / 256, (k - 1) as nat).push((n % 256) as u8)
    }
}

/// The initial byte, §3: the major type in the high-order 3 bits and the additional information in the
/// low-order 5 bits.
pub open spec fn initial_byte(major: int, info: int) -> u8 {
    (major * 32 + info) as u8
}

/// The additional information for an argument `n` of this width, §3.
pub open spec fn width_info(w: Width, n: nat) -> int {
    match w {
        Width::Direct => n as int,
        Width::One => 24,
        Width::Two => 25,
        Width::Four => 26,
        Width::Eight => 27,
    }
}

/// A head, §3: the initial byte, then the argument if it is not in that byte.
pub open spec fn head(major: int, w: Width, n: nat) -> Seq<u8> {
    seq![initial_byte(major, width_info(w, n))] + big_endian(n, width_bytes(w))
}

/// The head of an indefinite-length item, §3.2: additional information 31.
pub open spec fn indefinite_head(major: int) -> Seq<u8> {
    seq![initial_byte(major, 31)]
}

/// The "break" stop code, §3.2.1: major type 7 and additional information 31.
pub open spec fn break_code() -> Seq<u8> {
    seq![0xFFu8]
}

// --- Writing an item (§3.1 to §3.3) ---------------------------------------------------------------

/// A definite-length string, §3.1: the head has the number of bytes, and the bytes follow.
pub open spec fn write_chunk(major: int, c: Chunk) -> Seq<u8> {
    head(major, c.width, c.data.len()) + c.data
}

/// Chunks, one after the other, §3.2.3.
pub open spec fn write_chunks(major: int, cs: Seq<Chunk>) -> Seq<u8>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        write_chunk(major, cs[0]) + write_chunks(major, cs.drop_first())
    }
}

/// A string of major type 2 or 3, §3.1, §3.2.3.
pub open spec fn write_str(major: int, s: Str) -> Seq<u8> {
    match s {
        Str::Definite(c) => write_chunk(major, c),
        Str::Indefinite(cs) => indefinite_head(major) + write_chunks(major, cs) + break_code(),
    }
}

/// The bytes of an item, §3.1 to §3.3, with one case for each major type.
pub open spec fn write(t: Item) -> Seq<u8>
    decreases t,
{
    match t {
        Item::Unsigned(w, n) => head(0, w, n as nat),
        Item::Negative(w, n) => head(1, w, n as nat),
        Item::Bytes(s) => write_str(2, s),
        Item::Text(s) => write_str(3, s),
        Item::Array(Length::Definite(w), ts) => head(4, w, ts.len()) + write_all(ts),
        Item::Array(Length::Indefinite, ts) => indefinite_head(4) + write_all(ts) + break_code(),
        // The argument is the number of pairs.
        Item::Map(Length::Definite(w), ts) => head(5, w, ts.len() / 2) + write_all(ts),
        Item::Map(Length::Indefinite, ts) => indefinite_head(5) + write_all(ts) + break_code(),
        Item::Tag(w, n, content) => head(6, w, n as nat) + write(*content),
        Item::Simple(v) => if v < 24 {
            head(7, Width::Direct, v as nat)
        } else {
            head(7, Width::One, v as nat)
        },
        Item::Half(bits) => head(7, Width::Two, bits as nat),
        Item::Single(bits) => head(7, Width::Four, bits as nat),
        Item::Double(bits) => head(7, Width::Eight, bits as nat),
    }
}

/// Items, one after the other.
pub open spec fn write_all(ts: Seq<Item>) -> Seq<u8>
    decreases ts,
{
    if ts.len() == 0 {
        Seq::empty()
    } else {
        write(ts[0]) + write_all(ts.drop_first())
    }
}

// --- Which items there are ------------------------------------------------------------------------

/// The length of the chunk fits its width.
pub open spec fn chunk_ok(c: Chunk) -> bool {
    fits(c.width, c.data.len())
}

/// `chunk_ok` of every chunk.
pub open spec fn str_ok(s: Str) -> bool {
    match s {
        Str::Definite(c) => chunk_ok(c),
        Str::Indefinite(cs) => forall|i: int| 0 <= i < cs.len() ==> chunk_ok(#[trigger] cs[i]),
    }
}

/// `t` can be encoded: every argument fits its width, a map has a value for every key, and no simple
/// value is one of 24 to 31, which §3.3 reserves.
pub open spec fn item_ok(t: Item) -> bool
    decreases t,
{
    match t {
        Item::Unsigned(w, n) => fits(w, n as nat),
        Item::Negative(w, n) => fits(w, n as nat),
        Item::Bytes(s) => str_ok(s),
        Item::Text(s) => str_ok(s),
        Item::Array(l, ts) => all_ok(ts) && match l {
            Length::Definite(w) => fits(w, ts.len()),
            Length::Indefinite => true,
        },
        Item::Map(l, ts) => all_ok(ts) && ts.len() % 2 == 0 && match l {
            Length::Definite(w) => fits(w, ts.len() / 2),
            Length::Indefinite => true,
        },
        Item::Tag(w, n, content) => fits(w, n as nat) && item_ok(*content),
        Item::Simple(v) => v < 24 || v >= 32,
        Item::Half(_) => true,
        Item::Single(_) => true,
        Item::Double(_) => true,
    }
}

/// `item_ok` of every item.
pub open spec fn all_ok(ts: Seq<Item>) -> bool
    decreases ts,
{
    ts.len() == 0 || (item_ok(ts[0]) && all_ok(ts.drop_first()))
}

// --- Nesting (§10) --------------------------------------------------------------------------------

/// The greater of two numbers.
pub open spec fn larger(a: nat, b: nat) -> nat {
    if a >= b {
        a
    } else {
        b
    }
}

/// How deep arrays, maps and tags nest in `t`: 0 for an item that is none of them, 1 for `[]`, `[1]`
/// and a tagged integer, 2 for `[[]]`.
pub open spec fn depth(t: Item) -> nat
    decreases t,
{
    match t {
        Item::Array(_, ts) => 1 + depth_all(ts),
        Item::Map(_, ts) => 1 + depth_all(ts),
        Item::Tag(_, _, content) => 1 + depth(*content),
        _ => 0,
    }
}

/// The greatest depth of the items, 0 if there are none.
pub open spec fn depth_all(ts: Seq<Item>) -> nat
    decreases ts,
{
    if ts.len() == 0 {
        0
    } else {
        larger(depth(ts[0]), depth_all(ts.drop_first()))
    }
}

} // verus!
