//! The values of JSON, RFC 8259 §1 and §3 to §7, and which texts stand for each.
//!
//! `text_of(v)` is the language of the texts whose value is `v`. It follows the shape of `v`, using
//! the rules of `syntax` for everything around the inner values. So the grammar says which texts are
//! JSON, this module says what they mean, and `interp::value::lemma_value_has_text` proves that the
//! two agree: a text is a `value` exactly when some `v` has it.

#[cfg(verus_only)]
use crate::syntax::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
use vstd::prelude::*;

verus! {

/// A JSON value, RFC 8259 §3.
#[verifier::ext_equal]
pub enum Value {
    Null,
    Bool(bool),
    /// The number's own text, a `number` of §6. Its exact value is `decimal` of it, so nothing is
    /// rounded, and what the value does not show (`-0`, `1.0`) is kept.
    Number(Seq<u32>),
    /// The code points of a string with its escapes decoded (`decoded`). They can include lone
    /// surrogates, §8.2.
    String(Seq<u32>),
    /// The elements in order.
    Array(Seq<Value>),
    /// Every member in order, those with equal names included, §4.
    Object(Seq<Member>),
}

/// A member of an object, RFC 8259 §4.
#[verifier::ext_equal]
pub struct Member {
    pub name: Seq<u32>,
    pub value: Value,
}

// --- Strings (§7) ---------------------------------------------------------------------------------

/// The value of a hexadecimal digit, in either case.
pub open spec fn hex_digit(c: u32) -> int {
    if c <= 0x39 {
        c - 0x30
    } else if c <= 0x46 {
        c - 0x41 + 10
    } else {
        c - 0x61 + 10
    }
}

/// `s` has a `\u` escape at `i`.
pub open spec fn u_escape_at(s: Seq<u32>, i: int) -> bool {
    0 <= i && i + 6 <= s.len() && s[i] == 0x5C && s[i + 1] == 0x75
}

/// The code of the `\u` escape at `i`, from its four digits.
pub open spec fn u_code(s: Seq<u32>, i: int) -> int {
    hex_digit(s[i + 2]) * 4096 + hex_digit(s[i + 3]) * 256 + hex_digit(s[i + 4]) * 16 + hex_digit(s[i + 5])
}

/// `\uD800` to `\uDBFF`, then `\uDC00` to `\uDFFF`, from the start of `s`: the twelve characters that
/// stand for one character outside the Basic Multilingual Plane, §7.
pub open spec fn pair_at_start(s: Seq<u32>) -> bool {
    &&& u_escape_at(s, 0)
    &&& u_escape_at(s, 6)
    &&& 0xD800 <= u_code(s, 0) <= 0xDBFF
    &&& 0xDC00 <= u_code(s, 6) <= 0xDFFF
}

/// The character of a two-character escape, §7, by its second character.
pub open spec fn short_escape(c: u32) -> u32 {
    if c == 0x62 {
        0x08  // \b backspace
    } else if c == 0x66 {
        0x0C  // \f form feed
    } else if c == 0x6E {
        0x0A  // \n line feed
    } else if c == 0x72 {
        0x0D  // \r carriage return
    } else if c == 0x74 {
        0x09  // \t tab
    } else {
        c  // \" \\ \/
    }
}

/// The code points that the characters between a string's quotation marks stand for, §7, read from
/// the left. It means something only for text that matches `*char`.
pub open spec fn decoded(s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] != 0x5C {
        seq![s[0]] + decoded(s.subrange(1, s.len() as int))
    } else if pair_at_start(s) {
        seq![(0x10000 + (u_code(s, 0) - 0xD800) * 0x400 + (u_code(s, 6) - 0xDC00)) as u32] + decoded(
            s.subrange(12, s.len() as int),
        )
    } else if u_escape_at(s, 0) {
        seq![u_code(s, 0) as u32] + decoded(s.subrange(6, s.len() as int))
    } else if s.len() >= 2 {
        seq![short_escape(s[1])] + decoded(s.subrange(2, s.len() as int))
    } else {
        Seq::empty()
    }
}

/// The `string` texts, quotation marks included, that stand for the code points `c`.
pub open spec fn string_text(c: Seq<u32>) -> Lang {
    |s: Seq<u32>| p_string()(s) && decoded(s.subrange(1, s.len() - 1)) == c
}

// --- Values ---------------------------------------------------------------------------------------

/// The texts that stand for `v`, without white space around it.
pub open spec fn text_of(v: Value) -> Lang
    decreases v,
{
    match v {
        Value::Null => p_null(),
        Value::Bool(b) => if b {
            p_true()
        } else {
            p_false()
        },
        Value::Number(t) => |s: Seq<u32>| p_number()(s) && s == t,
        Value::String(c) => string_text(c),
        Value::Array(vs) => cat(
            p_begin_array(),
            if vs.len() == 0 {
                p_end_array()
            } else {
                cat(values_text(vs), p_end_array())
            },
        ),
        Value::Object(ms) => cat(
            p_begin_object(),
            if ms.len() == 0 {
                p_end_object()
            } else {
                cat(members_text(ms), p_end_object())
            },
        ),
    }
}

/// The texts of one or more values with a `value-separator` between each two.
pub open spec fn values_text(vs: Seq<Value>) -> Lang
    decreases vs,
{
    if vs.len() == 0 {
        |s: Seq<u32>| false
    } else if vs.len() == 1 {
        text_of(vs[0])
    } else {
        cat(text_of(vs[0]), cat(p_value_separator(), values_text(vs.drop_first())))
    }
}

/// The texts of one or more members with a `value-separator` between each two.
pub open spec fn members_text(ms: Seq<Member>) -> Lang
    decreases ms,
{
    if ms.len() == 0 {
        |s: Seq<u32>| false
    } else if ms.len() == 1 {
        member_text(ms[0])
    } else {
        cat(member_text(ms[0]), cat(p_value_separator(), members_text(ms.drop_first())))
    }
}

/// The texts of a member: its name, a `name-separator`, its value.
pub open spec fn member_text(m: Member) -> Lang
    decreases m,
{
    cat(string_text(m.name), cat(p_name_separator(), text_of(m.value)))
}

/// The `JSON-text`s that stand for `v`, §2: `ws value ws`.
pub open spec fn json_text_of(v: Value) -> Lang {
    cat(p_ws(), cat(text_of(v), p_ws()))
}

// --- Nesting (§9) ---------------------------------------------------------------------------------

/// How deep arrays and objects nest in `v`: 0 for a value that is neither, 1 for `[]` and `[1]`, 2
/// for `[[]]`.
pub open spec fn depth(v: Value) -> nat
    decreases v,
{
    match v {
        Value::Array(vs) => 1 + values_depth(vs),
        Value::Object(ms) => 1 + members_depth(ms),
        _ => 0,
    }
}

/// The greatest depth of the values, 0 if there are none.
pub open spec fn values_depth(vs: Seq<Value>) -> nat
    decreases vs,
{
    if vs.len() == 0 {
        0
    } else {
        let a = depth(vs[0]);
        let b = values_depth(vs.drop_first());
        if a >= b {
            a
        } else {
            b
        }
    }
}

/// The greatest depth of the members' values, 0 if there are none.
pub open spec fn members_depth(ms: Seq<Member>) -> nat
    decreases ms,
{
    if ms.len() == 0 {
        0
    } else {
        let a = depth(ms[0].value);
        let b = members_depth(ms.drop_first());
        if a >= b {
            a
        } else {
            b
        }
    }
}

// --- The exact value of a number (§6) -------------------------------------------------------------

/// The first position in `s` at or after `i` of a character in `p`, or the length of `s`.
pub open spec fn find(s: Seq<u32>, i: int, p: spec_fn(u32) -> bool) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && !p(s[i]) {
        find(s, i + 1, p)
    } else if 0 <= i <= s.len() {
        i
    } else {
        s.len() as int
    }
}

/// The natural number that decimal digits stand for, 0 for none.
pub open spec fn digits(s: Seq<u32>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        digits(s.drop_last()) * 10 + (s.last() - 0x30)
    }
}

/// The integer that digits with an optional `-` or `+` in front stand for.
pub open spec fn signed(s: Seq<u32>) -> int {
    if s.len() > 0 && s[0] == 0x2D {
        -digits(s.subrange(1, s.len() as int))
    } else if s.len() > 0 && s[0] == 0x2B {
        digits(s.subrange(1, s.len() as int))
    } else {
        digits(s)
    }
}

/// The exact value of the `number` text `t`, §6: `(m, e)` for `m * 10^e`. The exponent part is a
/// power of ten, and each digit after the decimal point takes one from it.
pub open spec fn decimal(t: Seq<u32>) -> (int, int) {
    let n = t.len() as int;
    let x = find(t, 0, |c: u32| c == 0x65 || c == 0x45);
    let p = find(t.subrange(0, x), 0, |c: u32| c == 0x2E);
    let frac = if p < x {
        t.subrange(p + 1, x)
    } else {
        Seq::empty()
    };
    let exp = if x < n {
        signed(t.subrange(x + 1, n))
    } else {
        0
    };
    (signed(t.subrange(0, p) + frac), exp - frac.len())
}

} // verus!
