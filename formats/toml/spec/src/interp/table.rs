//! What the table rule guarantees: in the value of a document, no table has two members with the same
//! name (`lemma_document_names_distinct`), and an array of tables always has a last one.

#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::rules::Rule;
#[cfg(verus_only)]
use crate::table::*;
use vstd::prelude::*;

verus! {

// --- What is guaranteed ---------------------------------------------------------------------------

/// No table in `v` has two members with the same name.
pub open spec fn value_ok(v: Value) -> bool
    decreases v,
{
    match v {
        Value::Scalar(_) => true,
        Value::Array(vs) => values_ok(vs),
        Value::Table(ms) => members_distinct(ms) && members_ok(ms),
    }
}

/// `value_ok` of each value.
pub open spec fn values_ok(vs: Seq<Value>) -> bool
    decreases vs,
{
    vs.len() == 0 || (value_ok(vs[0]) && values_ok(vs.drop_first()))
}

/// `value_ok` of each member's value.
pub open spec fn members_ok(ms: Seq<Member>) -> bool
    decreases ms,
{
    ms.len() == 0 || (value_ok(ms[0].value) && members_ok(ms.drop_first()))
}

/// No two members have the same name.
pub open spec fn members_distinct(ms: Seq<Member>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ms.len() ==> #[trigger] ms[i].name != #[trigger] ms[j].name
}

/// The same of a table while the document is read, and every array of tables in it has a table.
pub open spec fn table_ok(t: Table) -> bool
    decreases t,
{
    entries_distinct(t.entries) && entries_ok(t.entries)
}

/// `item_ok` of each entry's item.
pub open spec fn entries_ok(es: Seq<Entry>) -> bool
    decreases es,
{
    es.len() == 0 || (item_ok(es[0].item) && entries_ok(es.drop_first()))
}

/// `table_ok`, for what a name stands for.
pub open spec fn item_ok(x: Item) -> bool
    decreases x,
{
    match x {
        Item::Value(v) => value_ok(v),
        Item::Table(t) => table_ok(t),
        Item::Tables(ts) => ts.len() > 0 && tables_ok(ts),
    }
}

/// `table_ok` of each table.
pub open spec fn tables_ok(ts: Seq<Table>) -> bool
    decreases ts,
{
    ts.len() == 0 || (table_ok(ts[0]) && tables_ok(ts.drop_first()))
}

/// No two entries have the same name.
pub open spec fn entries_distinct(es: Seq<Entry>) -> bool {
    forall|i: int, j: int| 0 <= i < j < es.len() ==> #[trigger] es[i].name != #[trigger] es[j].name
}

// --- The recursions as quantifiers ----------------------------------------------------------------

/// `entries_ok`, entry by entry.
proof fn lemma_entries_ok(es: Seq<Entry>)
    ensures
        entries_ok(es) <==> forall|i: int| 0 <= i < es.len() ==> item_ok(#[trigger] es[i].item),
    decreases es.len(),
{
    if es.len() > 0 {
        let rest = es.drop_first();
        lemma_entries_ok(rest);
        if entries_ok(es) {
            assert forall|i: int| 0 <= i < es.len() implies item_ok(#[trigger] es[i].item) by {
                if i > 0 {
                    assert(es[i] == rest[i - 1]);
                }
            }
        }
        if forall|i: int| 0 <= i < es.len() ==> item_ok(#[trigger] es[i].item) {
            assert forall|i: int| 0 <= i < rest.len() implies item_ok(#[trigger] rest[i].item) by {
                assert(rest[i] == es[i + 1]);
            }
        }
    }
}

/// `tables_ok`, table by table.
proof fn lemma_tables_ok(ts: Seq<Table>)
    ensures
        tables_ok(ts) <==> forall|i: int| 0 <= i < ts.len() ==> table_ok(#[trigger] ts[i]),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let rest = ts.drop_first();
        lemma_tables_ok(rest);
        if tables_ok(ts) {
            assert forall|i: int| 0 <= i < ts.len() implies table_ok(#[trigger] ts[i]) by {
                if i > 0 {
                    assert(ts[i] == rest[i - 1]);
                }
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> table_ok(#[trigger] ts[i]) {
            assert forall|i: int| 0 <= i < rest.len() implies table_ok(#[trigger] rest[i]) by {
                assert(rest[i] == ts[i + 1]);
            }
        }
    }
}

// --- Looking up and adding a name -----------------------------------------------------------------

/// `position` finds the first entry with the name, or says that there is none.
pub proof fn lemma_position(es: Seq<Entry>, name: Seq<u32>)
    ensures
        0 <= position(es, name) <= es.len(),
        position(es, name) < es.len() ==> es[position(es, name)].name == name,
        forall|i: int| 0 <= i < position(es, name) ==> #[trigger] es[i].name != name,
    decreases es.len(),
{
    if es.len() > 0 && es[0].name != name {
        let rest = es.drop_first();
        lemma_position(rest, name);
        assert forall|i: int| 0 <= i < position(es, name) implies #[trigger] es[i].name != name by {
            if i > 0 {
                assert(es[i] == rest[i - 1]);
            }
        }
    }
}

/// What a name stands for is `item_ok`.
proof fn lemma_get_ok(t: Table, name: Seq<u32>)
    requires
        table_ok(t),
    ensures
        get(t, name) matches Some(x) ==> item_ok(x),
{
    lemma_position(t.entries, name);
    lemma_entries_ok(t.entries);
}

/// `put` keeps the names distinct.
proof fn lemma_put_ok(t: Table, name: Seq<u32>, x: Item)
    requires
        table_ok(t),
        item_ok(x),
    ensures
        table_ok(put(t, name, x)),
{
    let es = t.entries;
    let fs = put(t, name, x).entries;
    lemma_position(es, name);
    lemma_entries_ok(es);
    lemma_entries_ok(fs);
    assert forall|i: int| 0 <= i < fs.len() implies item_ok(#[trigger] fs[i].item) by {
        if i < es.len() && i != position(es, name) {
            assert(fs[i] == es[i]);
        }
    }
}

/// The table with no entries.
proof fn lemma_empty_ok(origin: Origin)
    ensures
        table_ok(empty(origin)),
{
}

/// Replacing the last table of an array of tables.
proof fn lemma_put_last_ok(t: Table, name: Seq<u32>, ts: Seq<Table>, u: Table)
    requires
        table_ok(t),
        tables_ok(ts),
        ts.len() > 0,
        table_ok(u),
    ensures
        table_ok(put(t, name, Item::Tables(ts.drop_last().push(u)))),
{
    let us = ts.drop_last().push(u);
    lemma_tables_ok(ts);
    lemma_tables_ok(us);
    assert forall|i: int| 0 <= i < us.len() implies table_ok(#[trigger] us[i]) by {
        if i < us.len() - 1 {
            assert(us[i] == ts[i]);
        }
    }
    lemma_put_ok(t, name, Item::Tables(us));
}

// --- Each line ------------------------------------------------------------------------------------

/// `add_key` keeps the names distinct.
proof fn lemma_add_key_ok(t: Table, key: Key, v: Value)
    requires
        table_ok(t),
        value_ok(v),
    ensures
        add_key(t, key, v) matches Some(u) ==> table_ok(u),
    decreases key.len(),
{
    if key.len() == 1 {
        lemma_put_ok(t, key[0], Item::Value(v));
    } else if key.len() > 1 {
        let rest = key.drop_first();
        lemma_get_ok(t, key[0]);
        let from = match get(t, key[0]) {
            Some(Item::Table(u)) => Table { origin: Origin::Dotted, ..u },
            _ => empty(Origin::Dotted),
        };
        lemma_add_key_ok(from, rest, v);
        if let Some(u) = add_key(from, rest, v) {
            lemma_put_ok(t, key[0], Item::Table(u));
        }
    }
}

/// `header` keeps the names distinct.
proof fn lemma_header_ok(t: Table, key: Key, array: bool)
    requires
        table_ok(t),
    ensures
        header(t, key, array) matches Some(u) ==> table_ok(u),
    decreases key.len(),
{
    let new = empty(Origin::Defined);
    if key.len() == 1 {
        lemma_get_ok(t, key[0]);
        lemma_put_ok(t, key[0], Item::Table(new));
        lemma_tables_ok(seq![new]);
        lemma_put_ok(t, key[0], Item::Tables(seq![new]));
        match get(t, key[0]) {
            Some(Item::Table(u)) => {
                lemma_put_ok(t, key[0], Item::Table(Table { origin: Origin::Defined, ..u }));
            },
            Some(Item::Tables(ts)) => {
                lemma_tables_ok(ts);
                lemma_tables_ok(ts.push(new));
                lemma_put_ok(t, key[0], Item::Tables(ts.push(new)));
            },
            _ => {},
        }
    } else if key.len() > 1 {
        let rest = key.drop_first();
        lemma_get_ok(t, key[0]);
        match get(t, key[0]) {
            None => {
                lemma_header_ok(empty(Origin::Implied), rest, array);
                if let Some(u) = header(empty(Origin::Implied), rest, array) {
                    lemma_put_ok(t, key[0], Item::Table(u));
                }
            },
            Some(Item::Table(w)) => {
                lemma_header_ok(w, rest, array);
                if let Some(u) = header(w, rest, array) {
                    lemma_put_ok(t, key[0], Item::Table(u));
                }
            },
            Some(Item::Tables(ts)) => {
                lemma_tables_ok(ts);
                lemma_header_ok(ts.last(), rest, array);
                if let Some(u) = header(ts.last(), rest, array) {
                    lemma_put_last_ok(t, key[0], ts, u);
                }
            },
            Some(Item::Value(_)) => {},
        }
    }
}

/// `add_key_at` keeps the names distinct.
proof fn lemma_add_key_at_ok(t: Table, at: Key, key: Key, v: Value)
    requires
        table_ok(t),
        value_ok(v),
    ensures
        add_key_at(t, at, key, v) matches Some(u) ==> table_ok(u),
    decreases at.len(),
{
    if at.len() == 0 {
        lemma_add_key_ok(t, key, v);
    } else {
        let rest = at.drop_first();
        lemma_get_ok(t, at[0]);
        match get(t, at[0]) {
            Some(Item::Table(w)) => {
                lemma_add_key_at_ok(w, rest, key, v);
                if let Some(u) = add_key_at(w, rest, key, v) {
                    lemma_put_ok(t, at[0], Item::Table(u));
                }
            },
            Some(Item::Tables(ts)) => {
                lemma_tables_ok(ts);
                lemma_add_key_at_ok(ts.last(), rest, key, v);
                if let Some(u) = add_key_at(ts.last(), rest, key, v) {
                    lemma_put_last_ok(t, at[0], ts, u);
                }
            },
            _ => {},
        }
    }
}

// --- Values ---------------------------------------------------------------------------------------

/// The value of a table whose names are distinct.
proof fn lemma_table_value_ok(t: Table)
    requires
        table_ok(t),
    ensures
        value_ok(table_value(t)),
    decreases t,
{
    lemma_members_ok(t.entries);
    let ms = members(t.entries);
    assert forall|i: int, j: int| 0 <= i < j < ms.len() implies #[trigger] ms[i].name != #[trigger] ms[j].name by {
        assert(t.entries[i].name != t.entries[j].name);
    }
}

/// The members keep the entries' names, in order.
proof fn lemma_members_ok(es: Seq<Entry>)
    requires
        entries_ok(es),
    ensures
        members(es).len() == es.len(),
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] members(es)[i]).name == es[i].name,
        members_ok(members(es)),
    decreases es,
{
    if es.len() > 0 {
        let rest = es.drop_first();
        lemma_members_ok(rest);
        lemma_item_value_ok(es[0].item);
        assert(members(es).drop_first() =~= members(rest));
        assert forall|i: int| 0 <= i < es.len() implies (#[trigger] members(es)[i]).name == es[i].name by {
            if i > 0 {
                assert(members(es)[i] == members(rest)[i - 1]);
                assert(es[i] == rest[i - 1]);
            }
        }
    }
}

/// The value of an item.
proof fn lemma_item_value_ok(x: Item)
    requires
        item_ok(x),
    ensures
        value_ok(item_value(x)),
    decreases x,
{
    match x {
        Item::Value(v) => {},
        Item::Table(t) => lemma_table_value_ok(t),
        Item::Tables(ts) => lemma_tables_values_ok(ts),
    }
}

/// The values of the tables.
proof fn lemma_tables_values_ok(ts: Seq<Table>)
    requires
        tables_ok(ts),
    ensures
        values_ok(tables_values(ts)),
    decreases ts,
{
    if ts.len() > 0 {
        lemma_table_value_ok(ts[0]);
        lemma_tables_values_ok(ts.drop_first());
        assert(tables_values(ts).drop_first() =~= tables_values(ts.drop_first()));
    }
}

/// The value of what is written.
proof fn lemma_val_value_ok(v: Val)
    ensures
        val_value(v) matches Some(x) ==> value_ok(x),
    decreases v,
{
    match v {
        Val::Scalar(_) => {},
        Val::Array(vs) => lemma_vals_values_ok(vs),
        Val::InlineTable(kvs) => {
            lemma_empty_ok(Origin::Defined);
            lemma_add_keyvals_ok(empty(Origin::Defined), kvs);
            if let Some(t) = add_keyvals(empty(Origin::Defined), kvs) {
                lemma_table_value_ok(t);
            }
        },
    }
}

/// The values of what is written.
proof fn lemma_vals_values_ok(vs: Seq<Val>)
    ensures
        vals_values(vs) matches Some(xs) ==> values_ok(xs),
    decreases vs,
{
    if vs.len() > 0 {
        lemma_val_value_ok(vs[0]);
        lemma_vals_values_ok(vs.drop_first());
        if let (Some(x), Some(xs)) = (val_value(vs[0]), vals_values(vs.drop_first())) {
            assert((seq![x] + xs).drop_first() =~= xs);
        }
    }
}

/// The pairs of an inline table.
proof fn lemma_add_keyvals_ok(t: Table, kvs: Seq<KeyVal>)
    requires
        table_ok(t),
    ensures
        add_keyvals(t, kvs) matches Some(u) ==> table_ok(u),
    decreases kvs,
{
    if kvs.len() > 0 {
        lemma_val_value_ok(kvs[0].val);
        if let Some(x) = val_value(kvs[0].val) {
            lemma_add_key_ok(t, kvs[0].key, x);
            if let Some(u) = add_key(t, kvs[0].key, x) {
                lemma_add_keyvals_ok(u, kvs.drop_first());
            }
        }
    }
}

/// The lines of a document.
proof fn lemma_read_ok(t: Table, at: Key, es: Seq<Expression>)
    requires
        table_ok(t),
    ensures
        read(t, at, es) matches Ok(v) ==> v is Table && value_ok(v),
        read(t, at, es) matches Err(rule) ==> rule is Key || rule is Table,
    decreases es.len(),
{
    if es.len() == 0 {
        lemma_table_value_ok(t);
    } else {
        let rest = es.drop_first();
        match es[0] {
            Expression::Blank => lemma_read_ok(t, at, rest),
            Expression::KeyVal(kv) => {
                lemma_val_value_ok(kv.val);
                if let Some(x) = val_value(kv.val) {
                    lemma_add_key_at_ok(t, at, kv.key, x);
                    if let Some(u) = add_key_at(t, at, kv.key, x) {
                        lemma_read_ok(u, at, rest);
                    }
                }
            },
            Expression::Table(k) => {
                lemma_header_ok(t, k, false);
                if let Some(u) = header(t, k, false) {
                    lemma_read_ok(u, k, rest);
                }
            },
            Expression::ArrayTable(k) => {
                lemma_header_ok(t, k, true);
                if let Some(u) = header(t, k, true) {
                    lemma_read_ok(u, k, rest);
                }
            },
        }
    }
}

/// The value of a document is a table, and no table in it has two members with the same name. If a line
/// breaks the table rule, the rule it names is `TOML-KEY` or `TOML-TABLE`.
pub proof fn lemma_document_names_distinct(es: Seq<Expression>)
    ensures
        document_value(es) matches Ok(v) ==> v is Table && value_ok(v),
        document_value(es) matches Err(rule) ==> rule is Key || rule is Table,
{
    lemma_empty_ok(Origin::Defined);
    lemma_read_ok(empty(Origin::Defined), Seq::empty(), es);
}

} // verus!
