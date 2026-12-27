//! The table rule: which tables a document's lines define, and which lines may not follow which. TOML
//! 1.1.0, "Keys", "Table", "Inline Table" and "Array of Tables";
//! `formats/toml/docs/0001-scope.md`, section 3.
//!
//! The standard gives the rule as prose and examples. Here it is one step per line: `header` for
//! `[key]` and `[[key]]`, `add_key` for `key = value`. Each takes the tables so far and gives the
//! tables after it, or nothing if the line breaks the rule. `interp::examples` checks the
//! standard's own examples.

#[cfg(verus_only)]
use crate::document::{Expression, Key, KeyVal, Val};
#[cfg(verus_only)]
use crate::rules::Rule;
use crate::scalar::Scalar;
use vstd::prelude::*;

verus! {

// --- The value of a document ----------------------------------------------------------------------

/// What a key stands for.
#[verifier::ext_equal]
pub enum Value {
    Scalar(Scalar),
    /// The elements in order: an array, or an array of tables.
    Array(Seq<Value>),
    /// The members, each name once, in the order the names first appear. TOML gives them no order.
    Table(Seq<Member>),
}

/// A name in a table, and its value.
#[verifier::ext_equal]
pub struct Member {
    pub name: Seq<u32>,
    pub value: Value,
}

/// How deep arrays and tables nest in `v`: 0 for a scalar, 1 for `[]`, 2 for `[[]]`. A document is a
/// table, so it is at least 1 deep, as the same data in JSON would be.
pub open spec fn depth(v: Value) -> nat
    decreases v,
{
    match v {
        Value::Scalar(_) => 0,
        Value::Array(vs) => 1 + values_depth(vs),
        Value::Table(ms) => 1 + members_depth(ms),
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

// --- The tables while the document is read --------------------------------------------------------

/// What made a table, which decides what may still extend it.
pub enum Origin {
    /// A `[header]`, a `[[header]]`, or the document itself. "You cannot define a table more than
    /// once", and dotted keys may not extend it.
    Defined,
    /// An earlier part of a header. "Defining a super-table afterward is ok", and so is extending it
    /// by a dotted key.
    Implied,
    /// An earlier part of a dotted key. Dotted keys may extend it, and headers may define tables
    /// within it, but not define it again.
    Dotted,
}

/// A table while the document is read.
#[verifier::ext_equal]
pub struct Table {
    pub origin: Origin,
    pub entries: Seq<Entry>,
}

/// A name in a table being read, and what it stands for so far.
#[verifier::ext_equal]
pub struct Entry {
    pub name: Seq<u32>,
    pub item: Item,
}

/// What a name stands for so far.
#[verifier::ext_equal]
pub enum Item {
    /// The value of a key. Nothing may be added to one, so an inline table is closed ("Inline tables
    /// are fully self-contained"), and so is an array written as a value.
    Value(Value),
    Table(Table),
    /// An array of tables, made by `[[header]]`. It is never empty.
    Tables(Seq<Table>),
}

/// The table with no entries.
pub open spec fn empty(origin: Origin) -> Table {
    Table { origin, entries: Seq::empty() }
}

/// The position of the first entry named `name`, or the number of entries if there is none.
pub open spec fn position(es: Seq<Entry>, name: Seq<u32>) -> int
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else if es[0].name == name {
        0
    } else {
        1 + position(es.drop_first(), name)
    }
}

/// What `name` stands for in `t`, if anything.
pub open spec fn get(t: Table, name: Seq<u32>) -> Option<Item> {
    let i = position(t.entries, name);
    if 0 <= i < t.entries.len() {
        Some(t.entries[i].item)
    } else {
        None
    }
}

/// `t` with `name` standing for `item`: in its place if `t` has the name, otherwise last.
pub open spec fn put(t: Table, name: Seq<u32>, item: Item) -> Table {
    let i = position(t.entries, name);
    let e = Entry { name, item };
    Table {
        entries: if 0 <= i < t.entries.len() {
            t.entries.update(i, e)
        } else {
            t.entries.push(e)
        },
        ..t
    }
}

/// `t` with `name` standing for `item`, if there is an `item`.
pub open spec fn put_table(t: Table, name: Seq<u32>, u: Option<Table>) -> Option<Table> {
    match u {
        Some(u) => Some(put(t, name, Item::Table(u))),
        None => None,
    }
}

/// `t` with the last table of `ts`, an array of tables named `name`, replaced by `u`, if there is a
/// `u`.
pub open spec fn put_last(t: Table, name: Seq<u32>, ts: Seq<Table>, u: Option<Table>) -> Option<Table> {
    match u {
        Some(u) => Some(put(t, name, Item::Tables(ts.drop_last().push(u)))),
        None => None,
    }
}

/// `t` after `key = v` in it, or `None` if the pair may not be there.
///
/// - The key's last part must be new: "Defining a key multiple times is invalid".
/// - Each part before the last goes into the table with that name. "Dotted keys create and define a
///   table for each key part before the last one": one is made if there is none, and one that a header
///   implied is now defined by the dotted key. A table that a header defined may not be extended, and a
///   value or an array of tables is not a table.
pub open spec fn add_key(t: Table, key: Key, v: Value) -> Option<Table>
    decreases key.len(),
{
    if key.len() == 0 {
        None
    } else if key.len() == 1 {
        match get(t, key[0]) {
            None => Some(put(t, key[0], Item::Value(v))),
            Some(_) => None,
        }
    } else {
        let rest = key.drop_first();
        match get(t, key[0]) {
            None => put_table(t, key[0], add_key(empty(Origin::Dotted), rest, v)),
            Some(Item::Table(u)) => if u.origin is Defined {
                None
            } else {
                put_table(t, key[0], add_key(Table { origin: Origin::Dotted, ..u }, rest, v))
            },
            Some(_) => None,
        }
    }
}

/// `t` after the header `[key]`, or `[[key]]` if `array`, or `None` if it may not be there.
///
/// - `[key]`'s last part defines a table. It may turn an implied table into a defined one, and nothing
///   else may have the name.
/// - `[[key]]`'s last part adds a table to the array of tables with that name, or makes one if nothing
///   has the name. Nothing else may.
/// - Each part before the last goes into the table with that name, made if there is none. For an array
///   of tables that is the last one, "the most recently defined table element". A value is not a table
///   to go into.
pub open spec fn header(t: Table, key: Key, array: bool) -> Option<Table>
    decreases key.len(),
{
    let new = empty(Origin::Defined);
    if key.len() == 0 {
        None
    } else if key.len() == 1 {
        match get(t, key[0]) {
            None => Some(
                put(
                    t,
                    key[0],
                    if array {
                        Item::Tables(seq![new])
                    } else {
                        Item::Table(new)
                    },
                ),
            ),
            Some(Item::Table(u)) => if !array && u.origin is Implied {
                Some(put(t, key[0], Item::Table(Table { origin: Origin::Defined, ..u })))
            } else {
                None
            },
            Some(Item::Tables(ts)) => if array {
                Some(put(t, key[0], Item::Tables(ts.push(new))))
            } else {
                None
            },
            Some(Item::Value(_)) => None,
        }
    } else {
        let rest = key.drop_first();
        match get(t, key[0]) {
            None => put_table(t, key[0], header(empty(Origin::Implied), rest, array)),
            Some(Item::Table(u)) => put_table(t, key[0], header(u, rest, array)),
            Some(Item::Tables(ts)) => put_last(t, key[0], ts, header(ts.last(), rest, array)),
            Some(Item::Value(_)) => None,
        }
    }
}

/// `t` after `key = v` in the table that the header `at` defined last, `t` itself if `at` is empty.
pub open spec fn add_key_at(t: Table, at: Key, key: Key, v: Value) -> Option<Table>
    decreases at.len(),
{
    if at.len() == 0 {
        add_key(t, key, v)
    } else {
        let rest = at.drop_first();
        match get(t, at[0]) {
            Some(Item::Table(u)) => put_table(t, at[0], add_key_at(u, rest, key, v)),
            Some(Item::Tables(ts)) => put_last(t, at[0], ts, add_key_at(ts.last(), rest, key, v)),
            _ => None,
        }
    }
}

// --- The value of what was read -------------------------------------------------------------------

/// The value of a table.
pub open spec fn table_value(t: Table) -> Value
    decreases t,
{
    Value::Table(members(t.entries))
}

/// The members that the entries stand for.
pub open spec fn members(es: Seq<Entry>) -> Seq<Member>
    decreases es,
{
    if es.len() == 0 {
        Seq::empty()
    } else {
        seq![Member { name: es[0].name, value: item_value(es[0].item) }] + members(es.drop_first())
    }
}

/// The value of what a name stands for. An array of tables is an array.
pub open spec fn item_value(x: Item) -> Value
    decreases x,
{
    match x {
        Item::Value(v) => v,
        Item::Table(t) => table_value(t),
        Item::Tables(ts) => Value::Array(tables_values(ts)),
    }
}

/// The values of the tables, in order.
pub open spec fn tables_values(ts: Seq<Table>) -> Seq<Value>
    decreases ts,
{
    if ts.len() == 0 {
        Seq::empty()
    } else {
        seq![table_value(ts[0])] + tables_values(ts.drop_first())
    }
}

/// The value of `v`, or `None` if an inline table in it breaks the rule. The pairs of an inline table
/// follow `add_key`, in a table of their own.
pub open spec fn val_value(v: Val) -> Option<Value>
    decreases v,
{
    match v {
        Val::Scalar(x) => Some(Value::Scalar(x)),
        Val::Array(vs) => match vals_values(vs) {
            Some(xs) => Some(Value::Array(xs)),
            None => None,
        },
        Val::InlineTable(kvs) => match add_keyvals(empty(Origin::Defined), kvs) {
            Some(t) => Some(table_value(t)),
            None => None,
        },
    }
}

/// The values of `vs` in order, or `None` if one has none.
pub open spec fn vals_values(vs: Seq<Val>) -> Option<Seq<Value>>
    decreases vs,
{
    if vs.len() == 0 {
        Some(Seq::empty())
    } else {
        match (val_value(vs[0]), vals_values(vs.drop_first())) {
            (Some(x), Some(xs)) => Some(seq![x] + xs),
            _ => None,
        }
    }
}

/// `t` after each of the pairs in order, or `None` if one breaks the rule.
pub open spec fn add_keyvals(t: Table, kvs: Seq<KeyVal>) -> Option<Table>
    decreases kvs,
{
    if kvs.len() == 0 {
        Some(t)
    } else {
        match val_value(kvs[0].val) {
            Some(x) => match add_key(t, kvs[0].key, x) {
                Some(u) => add_keyvals(u, kvs.drop_first()),
                None => None,
            },
            None => None,
        }
    }
}

// --- The document ---------------------------------------------------------------------------------

/// The value of the expressions `es`, read with the tables `t` made so far and the header `at` above
/// them, or the rule that the first line to break one breaks: `TOML-KEY` for `key = value`,
/// `TOML-TABLE` for a header.
pub open spec fn read(t: Table, at: Key, es: Seq<Expression>) -> Result<Value, Rule>
    decreases es.len(),
{
    if es.len() == 0 {
        Ok(table_value(t))
    } else {
        let rest = es.drop_first();
        match es[0] {
            Expression::Blank => read(t, at, rest),
            Expression::KeyVal(kv) => match val_value(kv.val) {
                Some(x) => match add_key_at(t, at, kv.key, x) {
                    Some(u) => read(u, at, rest),
                    None => Err(Rule::Key),
                },
                None => Err(Rule::Key),
            },
            Expression::Table(k) => match header(t, k, false) {
                Some(u) => read(u, k, rest),
                None => Err(Rule::Table),
            },
            Expression::ArrayTable(k) => match header(t, k, true) {
                Some(u) => read(u, k, rest),
                None => Err(Rule::Table),
            },
        }
    }
}

/// The value of a document, a table, or the rule that its first line to break one breaks. It starts in
/// the root table.
pub open spec fn document_value(es: Seq<Expression>) -> Result<Value, Rule> {
    read(empty(Origin::Defined), Seq::empty(), es)
}

} // verus!
