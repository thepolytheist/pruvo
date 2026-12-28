//! What a node means under the Core schema (YAML 1.2.2 §10.3): the value of a scalar, and when two values are
//! equal (§3.2.1.3). `formats/yaml/docs/0004-values-scope.md`, sections 1 to 3.

#[cfg(verus_only)]
use crate::chars::*;
#[cfg(verus_only)]
use crate::compose::larger;
#[cfg(verus_only)]
use crate::tree::{Tag, hex_digit};
#[cfg(verus_only)]
use pruvo_core::grammar::*;
use vstd::prelude::*;

verus! {

/// The value of a node. A `tag` is one that the Core schema does not define, and `None` if the node has none
/// or one of the schema's own, which then says nothing that the value does not.
#[verifier::ext_equal]
pub enum Value {
    Null,
    Bool(bool),
    /// An integer as it is written. `int_value` is the number.
    Int(Seq<u32>),
    /// A float as it is written: a decimal number, an infinity or not-a-number.
    Float(Seq<u32>),
    /// A string, or with a `tag`, the text of a scalar whose meaning the schema does not know.
    Str { tag: Option<Seq<u32>>, text: Seq<u32> },
    Sequence { tag: Option<Seq<u32>>, items: Seq<Value> },
    /// The entries in the order of the text. The order is not part of what the mapping means (§3.2.1.1).
    Mapping { tag: Option<Seq<u32>>, entries: Seq<Pair> },
}

/// A key and its value.
#[verifier::ext_equal]
pub struct Pair {
    pub key: Value,
    pub value: Value,
}

// --- The table of §10.3.2 -------------------------------------------------------------------------

/// `[0-9]+`.
pub open spec fn core_digits() -> Lang {
    plus(class(|c: u32| is_ns_dec_digit(c)))
}

/// `[-+]`.
pub open spec fn core_sign() -> Lang {
    class(|c: u32| c == '-' as u32 || c == '+' as u32)
}

/// Rows 1 and 2: `null | Null | NULL | ~`, and `/* Empty */`.
pub open spec fn core_null() -> Lang {
    alt(
        alt(alt(alt(lit(str("null")), lit(str("Null"))), lit(str("NULL"))), lit(str("~"))),
        lit(Seq::empty()),
    )
}

/// `true | True | TRUE`, of row 3.
pub open spec fn core_true() -> Lang {
    alt(alt(lit(str("true")), lit(str("True"))), lit(str("TRUE")))
}

/// `false | False | FALSE`, of row 3.
pub open spec fn core_false() -> Lang {
    alt(alt(lit(str("false")), lit(str("False"))), lit(str("FALSE")))
}

/// Row 4, base 10: `[-+]? [0-9]+`.
pub open spec fn core_int_10() -> Lang {
    cat(opt(core_sign()), core_digits())
}

/// Row 5, base 8: `0o [0-7]+`.
pub open spec fn core_int_8() -> Lang {
    cat(lit(str("0o")), plus(class(|c: u32| '0' as u32 <= c <= '7' as u32)))
}

/// Row 6, base 16: `0x [0-9a-fA-F]+`.
pub open spec fn core_int_16() -> Lang {
    cat(lit(str("0x")), plus(class(|c: u32| is_ns_hex_digit(c))))
}

/// `\. [0-9]+ | [0-9]+ ( \. [0-9]* )?`, of row 7.
pub open spec fn core_decimal() -> Lang {
    alt(
        cat(lit(str(".")), core_digits()),
        cat(
            core_digits(),
            opt(cat(lit(str(".")), star(class(|c: u32| is_ns_dec_digit(c))))),
        ),
    )
}

/// `[eE] [-+]? [0-9]+`, of row 7.
pub open spec fn core_exponent() -> Lang {
    cat(
        class(|c: u32| is_exponent_mark(c)),
        cat(opt(core_sign()), core_digits()),
    )
}

/// Row 7, a number: `[-+]? ( \. [0-9]+ | [0-9]+ ( \. [0-9]* )? ) ( [eE] [-+]? [0-9]+ )?`.
pub open spec fn core_float_number() -> Lang {
    cat(opt(core_sign()), cat(core_decimal(), opt(core_exponent())))
}

/// Row 8, an infinity: `[-+]? ( \.inf | \.Inf | \.INF )`.
pub open spec fn core_infinity() -> Lang {
    cat(opt(core_sign()), alt(alt(lit(str(".inf")), lit(str(".Inf"))), lit(str(".INF"))))
}

/// Row 9, not a number: `\.nan | \.NaN | \.NAN`.
pub open spec fn core_nan() -> Lang {
    alt(alt(lit(str(".nan")), lit(str(".NaN"))), lit(str(".NAN")))
}

/// `e` or `E`.
pub open spec fn is_exponent_mark(c: u32) -> bool {
    c == 'e' as u32 || c == 'E' as u32
}

/// Rows 4 to 6: the text is an integer.
pub open spec fn is_int(t: Seq<u32>) -> bool {
    core_int_10()(t) || core_int_8()(t) || core_int_16()(t)
}

/// Rows 7 to 9: the text is a float. A decimal integer is one too, so `!!float 1` is.
pub open spec fn is_float(t: Seq<u32>) -> bool {
    core_float_number()(t) || core_infinity()(t) || core_nan()(t)
}

/// The string `t`.
pub open spec fn string(t: Seq<u32>) -> Value {
    Value::Str { tag: None, text: t }
}

/// The value of the plain scalar `t` without a tag: that of the first row that matches it, and the string if
/// none does.
pub open spec fn plain_value(t: Seq<u32>) -> Value {
    if core_null()(t) {
        Value::Null
    } else if core_true()(t) {
        Value::Bool(true)
    } else if core_false()(t) {
        Value::Bool(false)
    } else if is_int(t) {
        Value::Int(t)
    } else if is_float(t) {
        Value::Float(t)
    } else {
        string(t)
    }
}

// --- Tags (§10.1.1, §10.2.1, §3.3.2) --------------------------------------------------------------

/// The tag `tag:yaml.org,2002:` and then `name`.
pub open spec fn core_tag(name: Seq<u32>) -> Seq<u32> {
    str("tag:yaml.org,2002:") + name
}

/// `t` is one of the seven tags of the Core schema.
pub open spec fn is_core_tag(t: Seq<u32>) -> bool {
    ||| t == core_tag(str("map"))
    ||| t == core_tag(str("seq"))
    ||| t == core_tag(str("str"))
    ||| t == core_tag(str("null"))
    ||| t == core_tag(str("bool"))
    ||| t == core_tag(str("int"))
    ||| t == core_tag(str("float"))
}

/// The value of a scalar with the text `t` and the tag `tag`, or `None` if it has a tag of the Core schema that
/// does not allow the text. `plain` is whether it was written as a plain scalar.
///
/// `!` makes it a string (§3.3.2), and so do quotes. A tag that the schema does not define stays beside the text.
pub open spec fn scalar_value_of(tag: Option<Tag>, t: Seq<u32>, plain: bool) -> Option<Value> {
    match tag {
        None => Some(
            if plain {
                plain_value(t)
            } else {
                string(t)
            },
        ),
        Some(Tag::NonSpecific) => Some(string(t)),
        // An accepted document has no shorthand left (`compose::resolve`).
        Some(Tag::Shorthand { handle: _, suffix: _ }) => None,
        Some(Tag::Full(g)) => if g == core_tag(str("str")) {
            Some(string(t))
        } else if g == core_tag(str("null")) {
            if core_null()(t) {
                Some(Value::Null)
            } else {
                None
            }
        } else if g == core_tag(str("bool")) {
            if core_true()(t) {
                Some(Value::Bool(true))
            } else if core_false()(t) {
                Some(Value::Bool(false))
            } else {
                None
            }
        } else if g == core_tag(str("int")) {
            if is_int(t) {
                Some(Value::Int(t))
            } else {
                None
            }
        } else if g == core_tag(str("float")) {
            if is_float(t) {
                Some(Value::Float(t))
            } else {
                None
            }
        } else if is_core_tag(g) {
            None
        } else {
            Some(Value::Str { tag: Some(g), text: t })
        },
    }
}

/// The tag that the value of a collection keeps, if the node has the tag `tag` and `own` is the Core schema's tag
/// for its kind. The outer `None` is for another of the schema's tags, which such a node cannot have.
pub open spec fn collection_tag(tag: Option<Tag>, own: Seq<u32>) -> Option<Option<Seq<u32>>> {
    match tag {
        None => Some(None),
        Some(Tag::NonSpecific) => Some(None),
        Some(Tag::Shorthand { handle: _, suffix: _ }) => None,
        Some(Tag::Full(g)) => if g == own {
            Some(None)
        } else if is_core_tag(g) {
            None
        } else {
            Some(Some(g))
        },
    }
}

// --- Numbers --------------------------------------------------------------------------------------

/// The first position in `c` with a character that satisfies `p`, or the length of `c` if there is none.
pub open spec fn position(c: Seq<u32>, p: spec_fn(u32) -> bool) -> nat
    decreases c.len(),
{
    if c.len() == 0 {
        0
    } else if p(c[0]) {
        0
    } else {
        1 + position(c.drop_first(), p)
    }
}

/// The number that the digits of `c` stand for in base `base`. Signs and points are passed over.
pub open spec fn digits_value(c: Seq<u32>, base: int) -> int
    decreases c.len(),
{
    if c.len() == 0 {
        0
    } else if is_ns_hex_digit(c.last()) {
        digits_value(c.drop_last(), base) * base + hex_digit(c.last())
    } else {
        digits_value(c.drop_last(), base)
    }
}

/// `t` starts with `-`.
pub open spec fn is_negative(t: Seq<u32>) -> bool {
    t.len() > 0 && t[0] == '-' as u32
}

/// The decimal number that `t`, a sign if any and digits, stands for. A point is passed over.
pub open spec fn signed_value(t: Seq<u32>) -> int {
    if is_negative(t) {
        0 - digits_value(t, 10)
    } else {
        digits_value(t, 10)
    }
}

/// `t`, an integer, is written in base 8 or 16.
pub open spec fn has_prefix(t: Seq<u32>) -> bool {
    t.len() >= 2 && (t[1] == 'o' as u32 || t[1] == 'x' as u32)
}

/// The integer that `t` stands for, if `is_int(t)`.
pub open spec fn int_value(t: Seq<u32>) -> int {
    if !has_prefix(t) {
        signed_value(t)
    } else if t[1] == 'o' as u32 {
        digits_value(t.subrange(2, t.len() as int), 8)
    } else {
        digits_value(t.subrange(2, t.len() as int), 16)
    }
}

/// `t`, a number of row 7, without its exponent.
pub open spec fn mantissa(t: Seq<u32>) -> Seq<u32> {
    t.subrange(0, position(t, |c: u32| is_exponent_mark(c)) as int)
}

/// The power of ten that `t`, a number of row 7, multiplies the digits of its mantissa by: its exponent, less one
/// for each digit after the point. So `t` stands for `signed_value(mantissa(t))` times ten to this power.
pub open spec fn power_of_ten(t: Seq<u32>) -> int {
    let m = mantissa(t);
    let point = position(m, |c: u32| c == '.' as u32);
    let after_point = if point < m.len() {
        m.len() - point - 1
    } else {
        0
    };
    let exponent = if m.len() < t.len() {
        signed_value(t.subrange(m.len() as int + 1, t.len() as int))
    } else {
        0
    };
    exponent - after_point
}

/// Ten to the power `n`.
pub open spec fn ten_to(n: nat) -> int
    decreases n,
{
    if n == 0 {
        1
    } else {
        10 * ten_to((n - 1) as nat)
    }
}

/// `a` times ten to the power `i` is `b` times ten to the power `j`.
pub open spec fn same_scaled(a: int, i: int, b: int, j: int) -> bool {
    if i >= j {
        a * ten_to((i - j) as nat) == b
    } else {
        a == b * ten_to((j - i) as nat)
    }
}

/// Two floats have the same canonical form, §10.2.1.4. That is the same number, the same infinity, or both
/// not-a-number. The form has one zero, so `-0.0` is `0.0`.
pub open spec fn same_float(a: Seq<u32>, b: Seq<u32>) -> bool {
    if core_nan()(a) || core_nan()(b) {
        core_nan()(a) && core_nan()(b)
    } else if core_infinity()(a) || core_infinity()(b) {
        core_infinity()(a) && core_infinity()(b) && is_negative(a) == is_negative(b)
    } else {
        same_scaled(
            signed_value(mantissa(a)),
            power_of_ten(a),
            signed_value(mantissa(b)),
            power_of_ten(b),
        )
    }
}

// --- Equality (§3.2.1.3) --------------------------------------------------------------------------

/// `a` and `b` are equal: "Two nodes must have the same tag and content to be equal". An integer and a float have
/// different tags. The texts under a tag that the schema does not know are compared as they are.
pub open spec fn same_value(a: Value, b: Value) -> bool
    decreases a, 0nat,
{
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Int(x), Value::Int(y)) => int_value(x) == int_value(y),
        (Value::Float(x), Value::Float(y)) => same_float(x, y),
        (Value::Str { tag: g, text: x }, Value::Str { tag: h, text: y }) => g == h && x == y,
        (Value::Sequence { tag: g, items: x }, Value::Sequence { tag: h, items: y }) => g == h && same_items(
            x,
            y,
        ),
        // "An equal set of keys and each key in this set is associated with equal values in both". With unique
        // keys and as many entries, one direction gives the other.
        (Value::Mapping { tag: g, entries: x }, Value::Mapping { tag: h, entries: y }) => g == h && x.len()
            == y.len() && all_among(x, y),
        _ => false,
    }
}

/// `a` and `b` have the same length, and equal values at each place.
pub open spec fn same_items(a: Seq<Value>, b: Seq<Value>) -> bool
    decreases a, 0nat,
{
    if a.len() == 0 || b.len() == 0 {
        a.len() == b.len()
    } else {
        same_value(a[0], b[0]) && same_items(a.drop_first(), b.drop_first())
    }
}

/// Each entry of `a` is among those of `b`.
pub open spec fn all_among(a: Seq<Pair>, b: Seq<Pair>) -> bool
    decreases a, 0nat,
{
    if a.len() == 0 {
        true
    } else {
        among(a[0], b) && all_among(a.drop_first(), b)
    }
}

/// An entry of `b` has a key and a value equal to those of `p`.
pub open spec fn among(p: Pair, b: Seq<Pair>) -> bool
    decreases p, b.len(),
{
    if b.len() == 0 {
        false
    } else {
        (same_value(p.key, b[0].key) && same_value(p.value, b[0].value)) || among(p, b.drop_first())
    }
}

/// No two entries of `es` have equal keys.
pub open spec fn distinct_keys(es: Seq<Pair>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < es.len() ==> !same_value((#[trigger] es[i]).key, (#[trigger] es[j]).key)
}

/// No mapping in `v`, however deep and in keys too, has two equal keys.
pub open spec fn unique_keys(v: Value) -> bool
    decreases v,
{
    match v {
        Value::Sequence { tag: _, items } => items_unique_keys(items),
        Value::Mapping { tag: _, entries } => distinct_keys(entries) && entries_unique_keys(entries),
        _ => true,
    }
}

/// `unique_keys` of each value.
pub open spec fn items_unique_keys(vs: Seq<Value>) -> bool
    decreases vs,
{
    vs.len() > 0 ==> unique_keys(vs[0]) && items_unique_keys(vs.drop_first())
}

/// `unique_keys` of each key and value.
pub open spec fn entries_unique_keys(es: Seq<Pair>) -> bool
    decreases es,
{
    es.len() > 0 ==> unique_keys(es[0].key) && unique_keys(es[0].value) && entries_unique_keys(
        es.drop_first(),
    )
}

// --- Measures -------------------------------------------------------------------------------------

/// The size of `v`: one for each value in it, and one for each character of a number or a text. Tags are not
/// counted.
pub open spec fn size(v: Value) -> nat
    decreases v,
{
    match v {
        Value::Null => 1,
        Value::Bool(_) => 1,
        Value::Int(t) => 1 + t.len(),
        Value::Float(t) => 1 + t.len(),
        Value::Str { tag: _, text } => 1 + text.len(),
        Value::Sequence { tag: _, items } => 1 + items_size(items),
        Value::Mapping { tag: _, entries } => 1 + entries_size(entries),
    }
}

/// The sizes of the values together.
pub open spec fn items_size(vs: Seq<Value>) -> nat
    decreases vs,
{
    if vs.len() == 0 {
        0
    } else {
        size(vs[0]) + items_size(vs.drop_first())
    }
}

/// The sizes of the keys and values together.
pub open spec fn entries_size(es: Seq<Pair>) -> nat
    decreases es,
{
    if es.len() == 0 {
        0
    } else {
        size(es[0].key) + size(es[0].value) + entries_size(es.drop_first())
    }
}

/// How deep sequences and mappings nest in `v`, counted as `compose::depth` counts it for a node.
pub open spec fn nesting(v: Value) -> nat
    decreases v,
{
    match v {
        Value::Sequence { tag: _, items } => 1 + items_nesting(items),
        Value::Mapping { tag: _, entries } => 1 + entries_nesting(entries),
        _ => 0,
    }
}

/// The deepest nesting of the values, 0 if there are none.
pub open spec fn items_nesting(vs: Seq<Value>) -> nat
    decreases vs,
{
    if vs.len() == 0 {
        0
    } else {
        larger(nesting(vs[0]), items_nesting(vs.drop_first()))
    }
}

/// The deepest nesting of the keys and values, 0 if there are none.
pub open spec fn entries_nesting(es: Seq<Pair>) -> nat
    decreases es,
{
    if es.len() == 0 {
        0
    } else {
        larger(larger(nesting(es[0].key), nesting(es[0].value)), entries_nesting(es.drop_first()))
    }
}

/// Every integer in a key in `v` that is written in base 8 or 16 has at most `max` digits. `in_key` is whether `v`
/// is itself in a key.
pub open spec fn key_digits_ok(v: Value, in_key: bool, max: nat) -> bool
    decreases v,
{
    match v {
        Value::Int(t) => in_key && has_prefix(t) ==> t.len() - 2 <= max,
        Value::Sequence { tag: _, items } => items_key_digits_ok(items, in_key, max),
        Value::Mapping { tag: _, entries } => entries_key_digits_ok(entries, in_key, max),
        _ => true,
    }
}

/// `key_digits_ok` of each value.
pub open spec fn items_key_digits_ok(vs: Seq<Value>, in_key: bool, max: nat) -> bool
    decreases vs,
{
    vs.len() > 0 ==> key_digits_ok(vs[0], in_key, max) && items_key_digits_ok(
        vs.drop_first(),
        in_key,
        max,
    )
}

/// `key_digits_ok` of each key, and of each value.
pub open spec fn entries_key_digits_ok(es: Seq<Pair>, in_key: bool, max: nat) -> bool
    decreases es,
{
    es.len() > 0 ==> key_digits_ok(es[0].key, true, max) && key_digits_ok(es[0].value, in_key, max)
        && entries_key_digits_ok(es.drop_first(), in_key, max)
}

} // verus!
