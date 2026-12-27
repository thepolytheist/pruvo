//! Worked examples: what the definitions say about particular inputs, each checked by Verus. They
//! guard against a definition that is consistent but wrong.

#[cfg(verus_only)]
use crate::outcome::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::strict::*;
#[cfg(verus_only)]
use crate::syntax::*;
#[cfg(verus_only)]
use crate::value::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::utf8::*;
use vstd::prelude::*;

verus! {

/// `\uD834\uDD1E` is U+1D11E, the RFC's own example (§7).
proof fn example_surrogate_pair()
    ensures
        decoded(
            seq![0x5C, 0x75, 0x44, 0x38, 0x33, 0x34, 0x5C, 0x75, 0x44, 0x44, 0x31, 0x45],
        ) =~= seq![0x1D11Eu32],
{
    reveal_with_fuel(decoded, 2);
}

/// `\uDEAD` is a lone surrogate, kept (§8.2).
proof fn example_lone_surrogate()
    ensures
        decoded(seq![0x5C, 0x75, 0x44, 0x45, 0x41, 0x44]) =~= seq![0xDEADu32],
{
    reveal_with_fuel(decoded, 2);
}

/// In `\uD800\ud800\uDC00` the first escape is alone and the other two are a pair: U+10000.
proof fn example_surrogate_then_pair()
    ensures
        decoded(
            seq![
                0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x64, 0x38, 0x30, 0x30, 0x5C, 0x75, 0x44,
                0x43, 0x30, 0x30,
            ],
        ) =~= seq![0xD800u32, 0x10000],
{
    reveal_with_fuel(decoded, 3);
}

/// `a\n\\u0041` is `a`, a line feed, a backslash and `u0041`: an escaped backslash starts no escape.
proof fn example_short_escapes()
    ensures
        decoded(
            seq![0x61, 0x5C, 0x6E, 0x5C, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31],
        ) =~= seq![0x61u32, 0x0A, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31],
{
    reveal_with_fuel(decoded, 9);
}

/// `-1.50e2` is `-150 * 10^0`, and `10E-3` is `10 * 10^-3`.
proof fn example_decimal()
    ensures
        decimal(seq![0x2D, 0x31, 0x2E, 0x35, 0x30, 0x65, 0x32]) == (-150int, 0int),
        decimal(seq![0x31, 0x30, 0x45, 0x2D, 0x33]) == (10int, -3int),
{
    reveal_with_fuel(find, 8);
    reveal_with_fuel(digits, 5);
    let t = seq![0x2Du32, 0x31, 0x2E, 0x35, 0x30, 0x65, 0x32];
    assert(t.subrange(0, 2) + t.subrange(3, 5) =~= seq![0x2Du32, 0x31, 0x35, 0x30]);
    let d = seq![0x31u32, 0x35, 0x30];
    assert(seq![0x2Du32, 0x31, 0x35, 0x30].subrange(1, 4) =~= d);
    assert(d.drop_last() =~= seq![0x31u32, 0x35]);
    assert(d.drop_last().drop_last() =~= seq![0x31u32]);
    assert(digits(d) == 150);
    assert(t.subrange(6, 7) =~= seq![0x32u32]);
    let u = seq![0x31u32, 0x30, 0x45, 0x2D, 0x33];
    assert(u.subrange(0, 2) + Seq::<u32>::empty() =~= seq![0x31u32, 0x30]);
    assert(seq![0x31u32, 0x30].drop_last() =~= seq![0x31u32]);
    assert(u.subrange(3, 5) =~= seq![0x2Du32, 0x33]);
    assert(seq![0x2Du32, 0x33].subrange(1, 2) =~= seq![0x33u32]);
}

/// A bare `/` in a string is JSON (`formats/json/ledger/0001.md`).
proof fn example_solidus()
    ensures
        p_string()(seq![0x22u32, 0x2F, 0x22]),
        string_text(seq![0x2Fu32])(seq![0x22u32, 0x2F, 0x22]),
{
    let s = seq![0x22u32, 0x2F, 0x22];
    let m = seq![0x2Fu32];
    assert(m.subrange(0, 1) =~= m);
    assert(p_unescaped()(m));
    assert(p_char()(m.subrange(0, 1)));
    assert(in_star(p_char(), m.subrange(1, 1)));
    assert(star(p_char())(m));
    crate::interp::value::lemma_join(star(p_char()), ch(0x22), m, seq![0x22u32]);
    crate::interp::value::lemma_join(ch(0x22), cat(star(p_char()), ch(0x22)), seq![0x22u32], m + seq![0x22u32]);
    assert(s =~= seq![0x22u32] + (m + seq![0x22u32]));
    reveal_with_fuel(decoded, 2);
    assert(s.subrange(1, 2) =~= m);
    assert(decoded(m) =~= m);
}

/// `null` is JSON, and stands for `Null`.
proof fn example_null(max_depth: nat)
    ensures
        json_text_of(Value::Null)(seq![0x6Eu32, 0x75, 0x6C, 0x6C]),
        !(spec_result(seq![0x6Eu8, 0x75, 0x6C, 0x6C], max_depth) is NotJson),
{
    let x = seq![0x6Eu8, 0x75, 0x6C, 0x6C];
    let s = seq![0x6Eu32, 0x75, 0x6C, 0x6C];
    reveal_with_fuel(utf8_decode, 5);
    assert(utf8_decode(x).0 =~= s && utf8_decode(x).1);
    let e = Seq::<u32>::empty();
    crate::interp::value::lemma_join(p_null(), p_ws(), s, e);
    crate::interp::value::lemma_join(p_ws(), cat(p_null(), p_ws()), e, s + e);
    assert(e + (s + e) =~= s);
    assert(json_text_of(Value::Null)(s));
    crate::interp::value::lemma_json_text_has_value(s);
}

/// The empty input is rejected as `JSON-TEXT`.
proof fn example_empty(max_depth: nat)
    ensures
        spec_result(Seq::empty(), max_depth) == Outcome::NotJson(Rule::Text),
{
}

/// A byte order mark is rejected, whatever follows it.
proof fn example_byte_order_mark(max_depth: nat)
    ensures
        spec_result(seq![0xEFu8, 0xBB, 0xBF, 0x30], max_depth) == Outcome::NotJson(Rule::ByteOrderMark),
        spec_result(seq![0xEFu8, 0xBB, 0xBF, 0xFF], max_depth) == Outcome::NotJson(Rule::IllegalByteSequence),
{
    reveal_with_fuel(utf8_decode, 3);
}

/// `{"":1,"":1}` breaks `IJSON-UNIQUE-NAMES`, and a lone surrogate on its own `IJSON-NO-SURROGATES`.
proof fn example_strict()
    ensures
        strict_violation(
            Value::Object(
                seq![
                    Member { name: Seq::empty(), value: Value::Null },
                    Member { name: Seq::empty(), value: Value::Null },
                ],
            ),
        ) == Some(StrictRule::UniqueNames),
        strict_violation(Value::String(seq![0xDEADu32])) == Some(StrictRule::NoSurrogates),
        strict_violation(Value::String(seq![0x1FFFFu32])) == Some(StrictRule::NoNoncharacters),
        strict_violation(Value::String(seq![0x61u32])) == None::<StrictRule>,
        depth(Value::Array(Seq::empty())) == 1,
        depth(Value::Null) == 0,
{
    let ms = seq![
        Member { name: Seq::empty(), value: Value::Null },
        Member { name: Seq::empty(), value: Value::Null },
    ];
    assert(ms[0].name == ms[1].name);
    assert(!distinct_names(ms));
    assert(surrogate()(seq![0xDEADu32][0]));
    assert(noncharacter()(seq![0x1FFFFu32][0]));
}

} // verus!
