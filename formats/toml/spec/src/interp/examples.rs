//! Worked examples: what the definitions say about particular inputs, each checked by Verus. They
//! guard against a definition that is consistent but wrong. Those of the table rule follow the
//! standard's own, with one-letter names.

#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::outcome::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::scalar::*;
#[cfg(verus_only)]
use crate::table::*;
#[cfg(verus_only)]
use pruvo_core::utf8::*;
use vstd::prelude::*;

verus! {

// --- Strings --------------------------------------------------------------------------------------

/// `"\xE9\n\e"` is U+00E9, a line feed and an escape.
proof fn example_escapes()
    ensures
        string(seq![0x22, 0x5C, 0x78, 0x45, 0x39, 0x5C, 0x6E, 0x5C, 0x65, 0x22]) == seq![0xE9u32, 0x0A, 0x1B],
{
    assert(string(seq![0x22, 0x5C, 0x78, 0x45, 0x39, 0x5C, 0x6E, 0x5C, 0x65, 0x22]) =~= seq![0xE9u32, 0x0A, 0x1B])
        by (compute);
}

/// `"\uD800"` is a surrogate, kept so that `TOML-ESCAPE` can reject it, and `"\U00110000"` is above
/// every character.
proof fn example_bad_escapes()
    ensures
        string(seq![0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22]) == seq![0xD800u32],
        string(seq![0x22, 0x5C, 0x55, 0x30, 0x30, 0x31, 0x31, 0x30, 0x30, 0x30, 0x30, 0x22]) == seq![0x110000u32],
        !scalar_value(0xD800),
        !scalar_value(0x110000),
        scalar_value(0x10FFFF),
{
    assert(string(seq![0x22, 0x5C, 0x75, 0x44, 0x38, 0x30, 0x30, 0x22]) =~= seq![0xD800u32]) by (compute);
    assert(string(seq![0x22, 0x5C, 0x55, 0x30, 0x30, 0x31, 0x31, 0x30, 0x30, 0x30, 0x30, 0x22])
        =~= seq![0x110000u32]) by (compute);
}

/// In a multi-line string the first newline is trimmed, and so is a backslash that ends its line, with
/// the white space after it. Other newlines stay as they are written.
proof fn example_multi_line()
    ensures
// """ CRLF a CRLF b """
        string(
            seq![0x22, 0x22, 0x22, 0x0D, 0x0A, 0x61, 0x0D, 0x0A, 0x62, 0x22, 0x22, 0x22],
        ) == seq![0x61u32, 0x0D, 0x0A, 0x62],
// """a \ LF LF space b"""
        string(
            seq![0x22, 0x22, 0x22, 0x61, 0x5C, 0x20, 0x0A, 0x0A, 0x20, 0x62, 0x22, 0x22, 0x22],
        ) == seq![0x61u32, 0x62],
// """"a"""", quotation marks just inside the delimiters
        string(
            seq![0x22, 0x22, 0x22, 0x22, 0x61, 0x22, 0x22, 0x22, 0x22],
        ) == seq![0x22u32, 0x61, 0x22],
// ''' LF \ LF''', where a backslash is only a backslash
        string(
            seq![0x27, 0x27, 0x27, 0x0A, 0x5C, 0x0A, 0x27, 0x27, 0x27],
        ) == seq![0x5Cu32, 0x0A],
{
    assert(string(
        seq![0x22, 0x22, 0x22, 0x0D, 0x0A, 0x61, 0x0D, 0x0A, 0x62, 0x22, 0x22, 0x22],
    ) =~= seq![0x61u32, 0x0D, 0x0A, 0x62]) by (compute);
    assert(string(
        seq![0x22, 0x22, 0x22, 0x61, 0x5C, 0x20, 0x0A, 0x0A, 0x20, 0x62, 0x22, 0x22, 0x22],
    ) =~= seq![0x61u32, 0x62]) by (compute);
    assert(string(seq![0x22, 0x22, 0x22, 0x22, 0x61, 0x22, 0x22, 0x22, 0x22]) =~= seq![0x22u32, 0x61, 0x22])
        by (compute);
    assert(string(seq![0x27, 0x27, 0x27, 0x0A, 0x5C, 0x0A, 0x27, 0x27, 0x27]) =~= seq![0x5Cu32, 0x0A]) by (compute);
}

// --- Numbers, dates and times ---------------------------------------------------------------------

/// `-1_7`, `-0`, `0xfF`, `0o17` and `0b101`.
proof fn example_integers()
    ensures
        integer(seq![0x2D, 0x31, 0x5F, 0x37]) == -17,
        integer(seq![0x2D, 0x30]) == 0,
        integer(seq![0x30, 0x78, 0x66, 0x46]) == 255,
        integer(seq![0x30, 0x6F, 0x31, 0x37]) == 15,
        integer(seq![0x30, 0x62, 0x31, 0x30, 0x31]) == 5,
{
    assert(integer(seq![0x2D, 0x31, 0x5F, 0x37]) == -17) by (compute);
    assert(integer(seq![0x2D, 0x30]) == 0) by (compute);
    assert(integer(seq![0x30, 0x78, 0x66, 0x46]) == 255) by (compute);
    assert(integer(seq![0x30, 0x6F, 0x31, 0x37]) == 15) by (compute);
    assert(integer(seq![0x30, 0x62, 0x31, 0x30, 0x31]) == 5) by (compute);
}

/// `-0.0` keeps its sign, `1.5e+2` is `15 * 10^1`, and `-inf` and `nan`.
proof fn example_floats()
    ensures
        float(seq![0x2D, 0x30, 0x2E, 0x30]) == (Float::Finite { negative: true, digits: 0, exponent: -1 }),
        float(seq![0x31, 0x2E, 0x35, 0x65, 0x2B, 0x32]) == (Float::Finite {
            negative: false,
            digits: 15,
            exponent: 1,
        }),
        float(seq![0x2D, 0x69, 0x6E, 0x66]) == (Float::Infinity { negative: true }),
        float(seq![0x6E, 0x61, 0x6E]) == (Float::Nan { negative: false }),
{
    reveal(Seq::filter);
    assert(float(seq![0x2D, 0x30, 0x2E, 0x30]) == (Float::Finite { negative: true, digits: 0, exponent: -1 }))
        by (compute);
    assert(float(seq![0x31, 0x2E, 0x35, 0x65, 0x2B, 0x32]) == (Float::Finite {
        negative: false,
        digits: 15,
        exponent: 1,
    })) by (compute);
    assert(float(seq![0x2D, 0x69, 0x6E, 0x66]) == (Float::Infinity { negative: true })) by (compute);
    assert(float(seq![0x6E, 0x61, 0x6E]) == (Float::Nan { negative: false })) by (compute);
}

/// `1979-05-27 07:32-07:00` leaves its seconds out, and `07:32:09.50` keeps every digit.
proof fn example_date_times()
    ensures
        date_time(
            seq![
                0x31, 0x39, 0x37, 0x39, 0x2D, 0x30, 0x35, 0x2D, 0x32, 0x37, 0x20, 0x30, 0x37, 0x3A, 0x33, 0x32,
                0x2D, 0x30, 0x37, 0x3A, 0x30, 0x30,
            ],
        ) =~= DateTime::Offset(
            Date { year: 1979, month: 5, day: 27 },
            Time { hour: 7, minute: 32, second: 0, fraction: Seq::empty() },
            Offset::Number { negative: true, hour: 7, minute: 0 },
        ),
        date_time(seq![0x30, 0x37, 0x3A, 0x33, 0x32, 0x3A, 0x30, 0x39, 0x2E, 0x35, 0x30]) =~= DateTime::Time(
            Time { hour: 7, minute: 32, second: 9, fraction: seq![0x35, 0x30] },
        ),
{
    assert(date_time(
        seq![
            0x31, 0x39, 0x37, 0x39, 0x2D, 0x30, 0x35, 0x2D, 0x32, 0x37, 0x20, 0x30, 0x37, 0x3A, 0x33, 0x32,
            0x2D, 0x30, 0x37, 0x3A, 0x30, 0x30,
        ],
    ) =~= DateTime::Offset(
        Date { year: 1979, month: 5, day: 27 },
        Time { hour: 7, minute: 32, second: 0, fraction: Seq::empty() },
        Offset::Number { negative: true, hour: 7, minute: 0 },
    )) by (compute);
    assert(date_time(seq![0x30, 0x37, 0x3A, 0x33, 0x32, 0x3A, 0x30, 0x39, 0x2E, 0x35, 0x30]) =~= DateTime::Time(
        Time { hour: 7, minute: 32, second: 9, fraction: seq![0x35, 0x30] },
    )) by (compute);
}

/// February has 29 days in 2000 and 28 in 1900, year 0000 exists, second 60 does and hour 24 does not.
proof fn example_existence()
    ensures
        date_exists(Date { year: 2000, month: 2, day: 29 }),
        !date_exists(Date { year: 1900, month: 2, day: 29 }),
        date_exists(Date { year: 0, month: 1, day: 1 }),
        !date_exists(Date { year: 2026, month: 4, day: 31 }),
        !date_exists(Date { year: 2026, month: 13, day: 1 }),
        time_exists(Time { hour: 23, minute: 59, second: 60, fraction: Seq::empty() }),
        !time_exists(Time { hour: 24, minute: 0, second: 0, fraction: Seq::empty() }),
        !offset_exists(Offset::Number { negative: false, hour: 24, minute: 0 }),
{
}

// --- The table rule -------------------------------------------------------------------------------

/// The names `a`, `b`, `c` and `d`.
pub open spec fn a() -> Seq<u32> {
    seq![0x61]
}

/// See `a`.
pub open spec fn b() -> Seq<u32> {
    seq![0x62]
}

/// See `a`.
pub open spec fn c() -> Seq<u32> {
    seq![0x63]
}

/// See `a`.
pub open spec fn d() -> Seq<u32> {
    seq![0x64]
}

/// `true` as written.
pub open spec fn t() -> Val {
    Val::Scalar(Scalar::Boolean(true))
}

/// `true` as a value.
pub open spec fn yes() -> Value {
    Value::Scalar(Scalar::Boolean(true))
}

/// The line `k = true`.
pub open spec fn set(k: Key) -> Expression {
    Expression::KeyVal(KeyVal { key: k, val: t() })
}

/// The line `k = { }`, with these pairs in it.
pub open spec fn set_inline(k: Key, kvs: Seq<KeyVal>) -> Expression {
    Expression::KeyVal(KeyVal { key: k, val: Val::InlineTable(kvs) })
}

/// The table with one member.
pub open spec fn one(name: Seq<u32>, value: Value) -> Value {
    Value::Table(seq![Member { name, value }])
}

/// "Defining a key multiple times is invalid", in a table and in an inline one, and a value is not a
/// table.
proof fn example_keys_again()
    ensures
        document_value(seq![set(seq![a()]), set(seq![a()])]) == Err::<Value, _>(Rule::Key),
        document_value(seq![set(seq![a()]), set(seq![a(), b()])]) == Err::<Value, _>(Rule::Key),
        document_value(
            seq![set_inline(seq![a()], seq![KeyVal { key: seq![b()], val: t() }, KeyVal { key: seq![b()], val: t() }])],
        ) == Err::<Value, _>(Rule::Key),
{
    assert(document_value(seq![set(seq![a()]), set(seq![a()])]) == Err::<Value, _>(Rule::Key)) by (compute);
    assert(document_value(seq![set(seq![a()]), set(seq![a(), b()])]) == Err::<Value, _>(Rule::Key)) by (compute);
    assert(document_value(
        seq![set_inline(seq![a()], seq![KeyVal { key: seq![b()], val: t() }, KeyVal { key: seq![b()], val: t() }])],
    ) == Err::<Value, _>(Rule::Key)) by (compute);
}

/// Dotted keys may come out of order: `a.c`, `b.c`, `a.d`. Members are in the order of the names' first
/// appearance.
proof fn example_dotted_keys()
    ensures
        document_value(seq![set(seq![a(), c()]), set(seq![b(), c()]), set(seq![a(), d()])]) =~= Ok::<_, Rule>(
            Value::Table(
                seq![
                    Member {
                        name: a(),
                        value: Value::Table(
                            seq![Member { name: c(), value: yes() }, Member { name: d(), value: yes() }],
                        ),
                    },
                    Member { name: b(), value: one(c(), yes()) },
                ],
            ),
        ),
{
    assert(document_value(seq![set(seq![a(), c()]), set(seq![b(), c()]), set(seq![a(), d()])]) =~= Ok::<_, Rule>(
        Value::Table(
            seq![
                Member {
                    name: a(),
                    value: Value::Table(seq![Member { name: c(), value: yes() }, Member { name: d(), value: yes() }]),
                },
                Member { name: b(), value: one(c(), yes()) },
            ],
        ),
    )) by (compute);
}

/// "You cannot define a table more than once": `[a]` twice, or `[a.b]` after the key `b` in `[a]`. But
/// "defining a super-table afterward is ok": `[a.b]`, then `[a]`.
proof fn example_tables_again()
    ensures
        document_value(seq![Expression::Table(seq![a()]), Expression::Table(seq![a()])]) == Err::<Value, _>(
            Rule::Table,
        ),
        document_value(
            seq![Expression::Table(seq![a()]), set(seq![b()]), Expression::Table(seq![a(), b()])],
        ) == Err::<Value, _>(Rule::Table),
        document_value(
            seq![Expression::Table(seq![a(), b()]), Expression::Table(seq![a()]), set(seq![c()])],
        ) =~= Ok::<_, Rule>(
            one(
                a(),
                Value::Table(
                    seq![
                        Member { name: b(), value: Value::Table(Seq::empty()) },
                        Member { name: c(), value: yes() },
                    ],
                ),
            ),
        ),
{
    assert(document_value(seq![Expression::Table(seq![a()]), Expression::Table(seq![a()])]) == Err::<Value, _>(
        Rule::Table,
    )) by (compute);
    assert(document_value(
        seq![Expression::Table(seq![a()]), set(seq![b()]), Expression::Table(seq![a(), b()])],
    ) == Err::<Value, _>(Rule::Table)) by (compute);
    assert(document_value(
        seq![Expression::Table(seq![a(), b()]), Expression::Table(seq![a()]), set(seq![c()])],
    ) =~= Ok::<_, Rule>(
        one(
            a(),
            Value::Table(
                seq![Member { name: b(), value: Value::Table(Seq::empty()) }, Member { name: c(), value: yes() }],
            ),
        ),
    )) by (compute);
}

/// A table made by a dotted key may not be defined by a header, but a header may define one inside it:
/// `[a]`, `b.c = true`, then `[a.b]` or `[a.b.d]`.
proof fn example_headers_and_dotted_keys()
    ensures
        document_value(
            seq![Expression::Table(seq![a()]), set(seq![b(), c()]), Expression::Table(seq![a(), b()])],
        ) == Err::<Value, _>(Rule::Table),
        document_value(
            seq![Expression::Table(seq![a()]), set(seq![b(), c()]), Expression::Table(seq![a(), b(), d()])],
        ) =~= Ok::<_, Rule>(
            one(
                a(),
                one(
                    b(),
                    Value::Table(
                        seq![
                            Member { name: c(), value: yes() },
                            Member { name: d(), value: Value::Table(Seq::empty()) },
                        ],
                    ),
                ),
            ),
        ),
{
    assert(document_value(
        seq![Expression::Table(seq![a()]), set(seq![b(), c()]), Expression::Table(seq![a(), b()])],
    ) == Err::<Value, _>(Rule::Table)) by (compute);
    assert(document_value(
        seq![Expression::Table(seq![a()]), set(seq![b(), c()]), Expression::Table(seq![a(), b(), d()])],
    ) =~= Ok::<_, Rule>(
        one(
            a(),
            one(
                b(),
                Value::Table(
                    seq![Member { name: c(), value: yes() }, Member { name: d(), value: Value::Table(Seq::empty()) }],
                ),
            ),
        ),
    )) by (compute);
}

/// A dotted key may not extend a table that a header defined: `[a.b]`, `[a]`, `b.c = true`. It may
/// extend one that a header only implied: `[a.b.d]`, `[a]`, `b.c = true` (`formats/toml/ledger/0001.md`).
/// Then a header may no longer define it.
proof fn example_dotted_keys_and_headers()
    ensures
        document_value(
            seq![Expression::Table(seq![a(), b()]), Expression::Table(seq![a()]), set(seq![b(), c()])],
        ) == Err::<Value, _>(Rule::Key),
        document_value(
            seq![Expression::Table(seq![a(), b(), d()]), Expression::Table(seq![a()]), set(seq![b(), c()])],
        ) =~= Ok::<_, Rule>(
            one(
                a(),
                one(
                    b(),
                    Value::Table(
                        seq![
                            Member { name: d(), value: Value::Table(Seq::empty()) },
                            Member { name: c(), value: yes() },
                        ],
                    ),
                ),
            ),
        ),
        document_value(
            seq![
                Expression::Table(seq![a(), b(), d()]),
                Expression::Table(seq![a()]),
                set(seq![b(), c()]),
                Expression::Table(seq![a(), b()]),
            ],
        ) == Err::<Value, _>(Rule::Table),
{
    assert(document_value(
        seq![Expression::Table(seq![a(), b()]), Expression::Table(seq![a()]), set(seq![b(), c()])],
    ) == Err::<Value, _>(Rule::Key)) by (compute);
    assert(document_value(
        seq![Expression::Table(seq![a(), b(), d()]), Expression::Table(seq![a()]), set(seq![b(), c()])],
    ) =~= Ok::<_, Rule>(
        one(
            a(),
            one(
                b(),
                Value::Table(
                    seq![Member { name: d(), value: Value::Table(Seq::empty()) }, Member { name: c(), value: yes() }],
                ),
            ),
        ),
    )) by (compute);
    assert(document_value(
        seq![
            Expression::Table(seq![a(), b(), d()]),
            Expression::Table(seq![a()]),
            set(seq![b(), c()]),
            Expression::Table(seq![a(), b()]),
        ],
    ) == Err::<Value, _>(Rule::Table)) by (compute);
}

/// Inline tables "define all keys and sub-tables within them": nothing is added to one, and one is not
/// added to a table. The same holds of an array written as a value.
proof fn example_inline_tables()
    ensures
        document_value(seq![set_inline(seq![a()], Seq::empty()), set(seq![a(), b()])]) == Err::<Value, _>(Rule::Key),
        document_value(seq![set(seq![a(), b()]), set_inline(seq![a()], Seq::empty())]) == Err::<Value, _>(Rule::Key),
        document_value(
            seq![set_inline(seq![a()], Seq::empty()), Expression::Table(seq![a(), b()])],
        ) == Err::<Value, _>(Rule::Table),
        document_value(
            seq![
                Expression::KeyVal(KeyVal { key: seq![a()], val: Val::Array(Seq::empty()) }),
                Expression::ArrayTable(seq![a()]),
            ],
        ) == Err::<Value, _>(Rule::Table),
{
    assert(document_value(seq![set_inline(seq![a()], Seq::empty()), set(seq![a(), b()])]) == Err::<Value, _>(
        Rule::Key,
    )) by (compute);
    assert(document_value(seq![set(seq![a(), b()]), set_inline(seq![a()], Seq::empty())]) == Err::<Value, _>(
        Rule::Key,
    )) by (compute);
    assert(document_value(
        seq![set_inline(seq![a()], Seq::empty()), Expression::Table(seq![a(), b()])],
    ) == Err::<Value, _>(Rule::Table)) by (compute);
    assert(document_value(
        seq![
            Expression::KeyVal(KeyVal { key: seq![a()], val: Val::Array(Seq::empty()) }),
            Expression::ArrayTable(seq![a()]),
        ],
    ) == Err::<Value, _>(Rule::Table)) by (compute);
}

/// Any reference to an array of tables is to its last element: `[[a]]`, `[a.b]`, `[[a]]`, `[a.b]`,
/// `c = true`.
proof fn example_arrays_of_tables()
    ensures
        document_value(
            seq![
                Expression::ArrayTable(seq![a()]),
                Expression::Table(seq![a(), b()]),
                Expression::ArrayTable(seq![a()]),
                Expression::Table(seq![a(), b()]),
                set(seq![c()]),
            ],
        ) =~= Ok::<_, Rule>(
            one(
                a(),
                Value::Array(seq![one(b(), Value::Table(Seq::empty())), one(b(), one(c(), yes()))]),
            ),
        ),
{
    assert(document_value(
        seq![
            Expression::ArrayTable(seq![a()]),
            Expression::Table(seq![a(), b()]),
            Expression::ArrayTable(seq![a()]),
            Expression::Table(seq![a(), b()]),
            set(seq![c()]),
        ],
    ) =~= Ok::<_, Rule>(
        one(a(), Value::Array(seq![one(b(), Value::Table(Seq::empty())), one(b(), one(c(), yes()))])),
    )) by (compute);
}

/// An array of tables and a table may not have the same name, whichever comes first, and a dotted key
/// may not go through an array of tables.
proof fn example_arrays_and_tables()
    ensures
        document_value(
            seq![Expression::Table(seq![a(), b()]), Expression::ArrayTable(seq![a()])],
        ) == Err::<Value, _>(Rule::Table),
        document_value(
            seq![Expression::ArrayTable(seq![a()]), Expression::Table(seq![a()])],
        ) == Err::<Value, _>(Rule::Table),
        document_value(
            seq![Expression::ArrayTable(seq![b(), b()]), Expression::Table(seq![b()]), set(seq![b(), c(), a()])],
        ) == Err::<Value, _>(Rule::Key),
{
    assert(document_value(
        seq![Expression::Table(seq![a(), b()]), Expression::ArrayTable(seq![a()])],
    ) == Err::<Value, _>(Rule::Table)) by (compute);
    assert(document_value(
        seq![Expression::ArrayTable(seq![a()]), Expression::Table(seq![a()])],
    ) == Err::<Value, _>(Rule::Table)) by (compute);
    assert(document_value(
        seq![Expression::ArrayTable(seq![b(), b()]), Expression::Table(seq![b()]), set(seq![b(), c(), a()])],
    ) == Err::<Value, _>(Rule::Key)) by (compute);
}

// --- Outcomes -------------------------------------------------------------------------------------

/// A byte order mark is rejected, whatever well-formed text follows it.
proof fn example_byte_order_mark(max_depth: nat)
    ensures
        spec_result(seq![0xEFu8, 0xBB, 0xBF], max_depth) == Outcome::NotToml(Rule::ByteOrderMark),
        spec_result(seq![0xEFu8, 0xBB, 0xBF, 0xFF], max_depth) == Outcome::NotToml(Rule::IllegalByteSequence),
{
    reveal_with_fuel(utf8_decode, 3);
}

/// The empty input matches the grammar.
proof fn example_empty(max_depth: nat)
    ensures
        spec_result(Seq::empty(), max_depth) != Outcome::NotToml(Rule::Text),
{
    let e = Seq::<u32>::empty();
    crate::interp::document::lemma_toml_has_document(e);
    pruvo_core::interp::lists::lemma_join(
        crate::syntax::p_ws(),
        pruvo_core::grammar::opt(crate::syntax::p_comment()),
        e,
        e,
    );
    assert(e + e =~= e);
    assert(document_text(seq![Expression::Blank])(e));
    assert(utf8_decode(Seq::empty()).0 =~= e);
    crate::interp::table::lemma_document_names_distinct(document_of(e));
}

} // verus!
