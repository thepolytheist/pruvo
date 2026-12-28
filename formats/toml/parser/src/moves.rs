//! The changes a line makes to one table in the list of tables (`arena`), and what each is in the
//! spec's tables. Every change is to one table, so with `arena::lemma_change` it is one to the
//! document's.

#[cfg(verus_only)]
use crate::arena::*;
#[cfg(verus_only)]
use pruvo_toml_spec::document::Key;
#[cfg(verus_only)]
use pruvo_toml_spec::interp::table::lemma_position;
#[cfg(verus_only)]
use pruvo_toml_spec::table::{
    Item, Origin, Table, Value, add_key, add_key_at, empty, get, header, position, put, put_last,
    put_table,
};
use vstd::prelude::*;

verus! {

// --- How much there is ----------------------------------------------------------------------------

/// How much there is in an entry, whatever its value holds.
pub open spec fn entry_size(e: EntV) -> nat {
    e.name.len() + 3 + match e.item {
        ItV::Tabs(cs) => cs.len(),
        _ => 0,
    }
}

pub open spec fn entries_size(es: Seq<EntV>) -> nat
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        entries_size(es.drop_last()) + entry_size(es.last())
    }
}

/// How much there is in all the tables.
pub open spec fn tables_size(a: Seq<NodeV>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        tables_size(a.drop_last()) + entries_size(a.last().entries) + 3
    }
}

pub proof fn lemma_entries_size_push(es: Seq<EntV>, e: EntV)
    ensures
        entries_size(es.push(e)) == entries_size(es) + entry_size(e),
{
    assert(es.push(e).drop_last() =~= es);
}

/// No part of the entries is more than all of them.
pub proof fn lemma_entries_size_part(es: Seq<EntV>, n: int)
    requires
        0 <= n <= es.len(),
    ensures
        entries_size(es.subrange(0, n)) <= entries_size(es),
    decreases es.len() - n,
{
    if n < es.len() {
        assert(es.subrange(0, n + 1) =~= es.subrange(0, n).push(es[n]));
        lemma_entries_size_push(es.subrange(0, n), es[n]);
        lemma_entries_size_part(es, n + 1);
    } else {
        assert(es.subrange(0, n) =~= es);
    }
}

pub proof fn lemma_entries_size_update(es: Seq<EntV>, i: int, e: EntV)
    requires
        0 <= i < es.len(),
    ensures
        entries_size(es.update(i, e)) + entry_size(es[i]) == entries_size(es) + entry_size(e),
    decreases es.len(),
{
    let u = es.update(i, e);
    if i == es.len() - 1 {
        assert(u.drop_last() =~= es.drop_last());
    } else {
        assert(u.drop_last() =~= es.drop_last().update(i, e));
        lemma_entries_size_update(es.drop_last(), i, e);
    }
}

pub proof fn lemma_tables_size_push(a: Seq<NodeV>, n: NodeV)
    ensures
        tables_size(a.push(n)) == tables_size(a) + entries_size(n.entries) + 3,
{
    assert(a.push(n).drop_last() =~= a);
}

pub proof fn lemma_tables_size_update(a: Seq<NodeV>, x: int, n: NodeV)
    requires
        0 <= x < a.len(),
    ensures
        tables_size(a.update(x, n)) + entries_size(a[x].entries) == tables_size(a) + entries_size(n.entries),
    decreases a.len(),
{
    let u = a.update(x, n);
    if x == a.len() - 1 {
        assert(u.drop_last() =~= a.drop_last());
    } else {
        assert(u.drop_last() =~= a.drop_last().update(x, n));
        lemma_tables_size_update(a.drop_last(), x, n);
    }
}

// --- The changes ----------------------------------------------------------------------------------

/// What the entries of the table at `x` stand for does not change with the table itself.
proof fn lemma_kept(a: Seq<NodeV>, up: Seq<Up>, b: Seq<NodeV>, x: int)
    requires
        wf(a, up),
        changed(a, b, x),
        0 <= x < a.len(),
    ensures
        forall|e: int| 0 <= e < a[x].entries.len() ==> iview(b, x, (#[trigger] a[x].entries[e]).item) == iview(a, x, a[x].entries[e].item),
{
    assert forall|e: int| 0 <= e < a[x].entries.len() implies iview(b, x, (#[trigger] a[x].entries[e]).item) == iview(a, x, a[x].entries[e].item) by {
        lemma_kept_item(a, up, b, x, e);
    }
}

/// The table `x` with one entry more, for a name it does not have.
pub open spec fn with_entry(n: NodeV, k: Seq<u32>, it: ItV) -> NodeV {
    NodeV { entries: n.entries.push(EntV { name: k, item: it }), ..n }
}

/// The table `x` with another item for the name at `i`.
pub open spec fn with_item(n: NodeV, i: int, it: ItV) -> NodeV {
    NodeV { entries: n.entries.update(i, EntV { item: it, ..n.entries[i] }), ..n }
}

proof fn lemma_missing(a: Seq<NodeV>, x: int, k: Seq<u32>)
    requires
        0 <= x < a.len(),
        pos(a[x].entries, k) == a[x].entries.len(),
    ensures
        get(tview(a, x), k) is None,
{
    lemma_pos_view(a, x, k);
}

/// A new name with a value.
pub proof fn lemma_add_value(a: Seq<NodeV>, up: Seq<Up>, x: int, k: Seq<u32>, v: Value)
    requires
        wf(a, up),
        0 <= x < a.len(),
        pos(a[x].entries, k) == a[x].entries.len(),
    ensures
        ({
            let b = a.update(x, with_entry(a[x], k, ItV::Val(v)));
            &&& wf(b, up)
            &&& changed(a, b, x)
            &&& get(tview(a, x), k) is None
            &&& tview(b, x) == put(tview(a, x), k, Item::Value(v))
            &&& tables_size(b) == tables_size(a) + k.len() + 3
        }),
{
    let b = a.update(x, with_entry(a[x], k, ItV::Val(v)));
    lemma_missing(a, x, k);
    lemma_pos_view(a, x, k);
    lemma_kept(a, up, b, x);
    lemma_pos(a[x].entries, k);
    assert(tview(b, x).entries =~= put(tview(a, x), k, Item::Value(v)).entries);
    assert forall|y: int| 0 <= y < b.len() implies node_ok(up, y, #[trigger] b[y]) by {
        assert(node_ok(up, y, a[y]));
        if y == x {
            lemma_node_push(up, x, a[x], EntV { name: k, item: ItV::Val(v) });
        }
    }
    lemma_tables_size_update(a, x, b[x]);
    lemma_entries_size_push(a[x].entries, EntV { name: k, item: ItV::Val(v) });
}

proof fn lemma_node_push(up: Seq<Up>, x: int, n: NodeV, e: EntV)
    requires
        node_ok(up, x, n),
        pos(n.entries, e.name) == n.entries.len(),
        item_ok(up, x, n.entries.len() as int, e.item),
    ensures
        node_ok(up, x, with_entry(n, e.name, e.item)),
{
    lemma_pos(n.entries, e.name);
    let m = with_entry(n, e.name, e.item);
    assert forall|i: int| 0 <= i < m.entries.len() implies item_ok(up, x, i, (#[trigger] m.entries[i]).item) by {
        if i < n.entries.len() {
            assert(m.entries[i] == n.entries[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < m.entries.len() implies (#[trigger] m.entries[i]).name != (#[trigger] m.entries[j]).name by {
        assert(m.entries[i] == n.entries[i]);
        if j < n.entries.len() {
            assert(m.entries[j] == n.entries[j]);
        }
    }
}

/// One table more leaves the others as they should be.
proof fn lemma_node_up(up: Seq<Up>, u: Up, y: int, n: NodeV)
    requires
        node_ok(up, y, n),
    ensures
        node_ok(up.push(u), y, n),
{
    assert forall|e: int| 0 <= e < n.entries.len() implies item_ok(up.push(u), y, e, (#[trigger] n.entries[e]).item) by {
        assert(item_ok(up, y, e, n.entries[e].item));
    }
}

/// The item of one new table: the table, or the only one of an array.
pub open spec fn new_item(n: int, array: bool) -> ItV {
    if array {
        ItV::Tabs(seq![n])
    } else {
        ItV::Tab(n)
    }
}

/// A new name with a new table.
pub proof fn lemma_add_table(a: Seq<NodeV>, up: Seq<Up>, x: int, k: Seq<u32>, origin: Origin, array: bool)
    requires
        wf(a, up),
        0 <= x < a.len(),
        pos(a[x].entries, k) == a[x].entries.len(),
    ensures
        ({
            let n = a.len() as int;
            let b = a.update(x, with_entry(a[x], k, new_item(n, array))).push(NodeV { origin, entries: Seq::empty() });
            &&& wf(b, up.push(Up { table: x, entry: a[x].entries.len() as int, nth: 0 }))
            &&& changed(a, b, x)
            &&& get(tview(a, x), k) is None
            &&& tview(b, n) == empty(origin)
            &&& tview(b, x) == put(
                tview(a, x),
                k,
                if array {
                    Item::Tables(seq![empty(origin)])
                } else {
                    Item::Table(empty(origin))
                },
            )
            &&& child(b[x], k) == Some(n)
            &&& tables_size(b) <= tables_size(a) + k.len() + 7
        }),
{
    let n = a.len() as int;
    let it = new_item(n, array);
    let c = a.update(x, with_entry(a[x], k, it));
    let leaf = NodeV { origin, entries: Seq::empty() };
    let b = c.push(leaf);
    let u = Up { table: x, entry: a[x].entries.len() as int, nth: 0 };
    let up2 = up.push(u);
    lemma_missing(a, x, k);
    lemma_pos_view(a, x, k);
    lemma_kept(a, up, b, x);
    lemma_pos(a[x].entries, k);
    lemma_pos(b[x].entries, k);
    let i = pos(b[x].entries, k);
    assert(b[x].entries[a[x].entries.len() as int].name == k);
    if i < a[x].entries.len() {
        assert(b[x].entries[i] == a[x].entries[i]);
    }
    assert(tview(b, n).entries =~= Seq::empty());
    let item = if array {
        Item::Tables(seq![empty(origin)])
    } else {
        Item::Table(empty(origin))
    };
    if array {
        assert(iview(b, x, it)->Tables_0 =~= seq![empty(origin)]);
    }
    assert(iview(b, x, it) == item);
    assert(tview(b, x).entries =~= put(tview(a, x), k, item).entries);
    assert forall|y: int| 0 <= y < b.len() implies node_ok(up2, y, #[trigger] b[y]) by {
        if y < n {
            assert(node_ok(up, y, a[y]));
            lemma_node_up(up, u, y, a[y]);
            if y == x {
                lemma_node_push(up2, x, a[x], EntV { name: k, item: it });
            }
        }
    }
    lemma_tables_size_push(c, leaf);
    lemma_tables_size_update(a, x, c[x]);
    lemma_entries_size_push(a[x].entries, EntV { name: k, item: it });
}

/// A table more in an array of tables.
pub proof fn lemma_add_last(a: Seq<NodeV>, up: Seq<Up>, x: int, k: Seq<u32>, i: int, cs: Seq<int>, origin: Origin)
    requires
        wf(a, up),
        0 <= x < a.len(),
        0 <= i < a[x].entries.len(),
        i == pos(a[x].entries, k),
        a[x].entries[i].item == ItV::Tabs(cs),
    ensures
        ({
            let n = a.len() as int;
            let b = a.update(x, with_item(a[x], i, ItV::Tabs(cs.push(n)))).push(NodeV { origin, entries: Seq::empty() });
            &&& wf(b, up.push(Up { table: x, entry: i, nth: cs.len() as int }))
            &&& changed(a, b, x)
            &&& get(tview(a, x), k) is Some && get(tview(a, x), k)->Some_0 is Tables
            &&& tview(b, x) == put(tview(a, x), k, Item::Tables(get(tview(a, x), k)->Some_0->Tables_0.push(empty(origin))))
            &&& child(b[x], k) == Some(n)
            &&& tables_size(b) == tables_size(a) + 4
        }),
{
    let n = a.len() as int;
    let it = ItV::Tabs(cs.push(n));
    let c = a.update(x, with_item(a[x], i, it));
    let leaf = NodeV { origin, entries: Seq::empty() };
    let b = c.push(leaf);
    let u = Up { table: x, entry: i, nth: cs.len() as int };
    let up2 = up.push(u);
    lemma_pos_view(a, x, k);
    lemma_kept(a, up, b, x);
    lemma_pos(a[x].entries, k);
    lemma_pos(b[x].entries, k);
    assert(b[x].entries[i].name == k);
    let j = pos(b[x].entries, k);
    if j < i {
        assert(b[x].entries[j] == a[x].entries[j]);
    }
    assert(tview(b, n).entries =~= Seq::empty());
    let old_item = iview(a, x, a[x].entries[i].item);
    assert(old_item == iview(b, x, a[x].entries[i].item));
    let ts = old_item->Tables_0;
    assert(iview(b, x, it)->Tables_0 =~= ts.push(empty(origin))) by {
        assert forall|m: int| 0 <= m < cs.len() implies iview(b, x, it)->Tables_0[m] == ts[m] by {
            assert(cs.push(n)[m] == cs[m]);
        }
    }
    assert(tview(b, x).entries =~= put(tview(a, x), k, Item::Tables(ts.push(empty(origin)))).entries);
    assert forall|y: int| 0 <= y < b.len() implies node_ok(up2, y, #[trigger] b[y]) by {
        if y < n {
            assert(node_ok(up, y, a[y]));
            lemma_node_up(up, u, y, a[y]);
            if y == x {
                assert(item_ok(up2, x, i, a[x].entries[i].item));
                assert(item_ok(up2, x, i, it)) by {
                    assert forall|m: int| 0 <= m < cs.push(n).len() implies x < #[trigger] cs.push(n)[m] < up2.len() && up2[cs.push(n)[m]] == (Up {
                        table: x,
                        entry: i,
                        nth: m,
                    }) by {
                        if m < cs.len() {
                            assert(cs.push(n)[m] == cs[m]);
                        }
                    }
                }
                lemma_node_item(up2, x, a[x], i, it);
            }
        }
    }
    lemma_tables_size_push(c, leaf);
    lemma_tables_size_update(a, x, c[x]);
    lemma_entries_size_update(a[x].entries, i, EntV { item: it, ..a[x].entries[i] });
}

proof fn lemma_node_item(up: Seq<Up>, x: int, n: NodeV, i: int, it: ItV)
    requires
        node_ok(up, x, n),
        0 <= i < n.entries.len(),
        item_ok(up, x, i, it),
    ensures
        node_ok(up, x, with_item(n, i, it)),
{
    let m = with_item(n, i, it);
    assert forall|j: int| 0 <= j < m.entries.len() implies item_ok(up, x, j, (#[trigger] m.entries[j]).item) by {
        if j != i {
            assert(m.entries[j] == n.entries[j]);
        }
    }
    assert forall|j: int, k: int| 0 <= j < k < m.entries.len() implies (#[trigger] m.entries[j]).name != (#[trigger] m.entries[k]).name by {
        assert(n.entries[j].name != n.entries[k].name);
    }
}

/// Another origin.
pub proof fn lemma_set_origin(a: Seq<NodeV>, up: Seq<Up>, x: int, origin: Origin)
    requires
        wf(a, up),
        0 <= x < a.len(),
    ensures
        ({
            let b = a.update(x, NodeV { origin, ..a[x] });
            &&& wf(b, up)
            &&& changed(a, b, x)
            &&& tview(b, x) == (Table { origin, ..tview(a, x) })
            &&& tables_size(b) == tables_size(a)
        }),
{
    let b = a.update(x, NodeV { origin, ..a[x] });
    lemma_kept(a, up, b, x);
    assert(tview(b, x).entries =~= tview(a, x).entries);
    assert forall|y: int| 0 <= y < b.len() implies node_ok(up, y, #[trigger] b[y]) by {
        assert(node_ok(up, y, a[y]));
    }
    lemma_tables_size_update(a, x, b[x]);
}

// --- The spec's steps -----------------------------------------------------------------------------

/// What the spec finds in the table at `x`.
pub proof fn lemma_get(a: Seq<NodeV>, up: Seq<Up>, x: int, k: Seq<u32>)
    requires
        wf(a, up),
        0 <= x < a.len(),
    ensures
        ({
            let i = pos(a[x].entries, k);
            let g = get(tview(a, x), k);
            if i < a[x].entries.len() {
                match a[x].entries[i].item {
                    ItV::Val(v) => g == Some(Item::Value(v)) && child(a[x], k) is None,
                    ItV::Tab(c) => g == Some(Item::Table(tview(a, c))) && child(a[x], k) == Some(c) && x < c < a.len(),
                    ItV::Tabs(cs) => {
                        &&& cs.len() > 0
                        &&& child(a[x], k) == Some(cs.last())
                        &&& x < cs.last() < a.len()
                        &&& g is Some && g->Some_0 is Tables
                        &&& g->Some_0->Tables_0.len() == cs.len()
                        &&& g->Some_0->Tables_0.last() == tview(a, cs.last())
                    },
                }
            } else {
                g is None
            }
        }),
{
    lemma_pos_view(a, x, k);
    lemma_pos(a[x].entries, k);
    let i = pos(a[x].entries, k);
    if i < a[x].entries.len() {
        assert(item_ok(up, x, i, a[x].entries[i].item));
    }
}

/// `add_key` with more than one name left goes one name down.
pub proof fn lemma_add_key_down(t: Table, key: Key, v: Value)
    requires
        key.len() > 1,
    ensures
        ({
            let k = key[0];
            let rest = key.drop_first();
            match get(t, k) {
                None => add_key(t, key, v) == then(
                    put(t, k, Item::Table(empty(Origin::Dotted))),
                    seq![k],
                    add_key(empty(Origin::Dotted), rest, v),
                ),
                Some(Item::Table(u)) => add_key(t, key, v) == if u.origin is Defined {
                    None
                } else {
                    then(t, seq![k], add_key(Table { origin: Origin::Dotted, ..u }, rest, v))
                },
                Some(_) => add_key(t, key, v) is None,
            }
        }),
{
    let k = key[0];
    let new = empty(Origin::Dotted);
    let t2 = put(t, k, Item::Table(new));
    if let Some(w) = add_key(new, key.drop_first(), v) {
        lemma_replace_one(t, k, new);
        lemma_replace_one(t2, k, w);
    }
    if let Some(Item::Table(u)) = get(t, k) {
        if let Some(w) = add_key(Table { origin: Origin::Dotted, ..u }, key.drop_first(), v) {
            lemma_replace_one(t, k, w);
        }
    }
}

/// `header` with more than one name left goes one name down.
pub proof fn lemma_header_down(t: Table, key: Key, array: bool)
    requires
        key.len() > 1,
    ensures
        ({
            let k = key[0];
            let rest = key.drop_first();
            match get(t, k) {
                None => header(t, key, array) == then(
                    put(t, k, Item::Table(empty(Origin::Implied))),
                    seq![k],
                    header(empty(Origin::Implied), rest, array),
                ),
                Some(Item::Table(u)) => header(t, key, array) == then(t, seq![k], header(u, rest, array)),
                Some(Item::Tables(ts)) => header(t, key, array) == then(t, seq![k], header(ts.last(), rest, array)),
                Some(Item::Value(_)) => header(t, key, array) is None,
            }
        }),
{
    let k = key[0];
    let new = empty(Origin::Implied);
    let t2 = put(t, k, Item::Table(new));
    if let Some(w) = header(new, key.drop_first(), array) {
        lemma_replace_one(t, k, new);
        lemma_replace_one(t2, k, w);
    }
    match get(t, k) {
        Some(Item::Table(u)) => if let Some(w) = header(u, key.drop_first(), array) {
            lemma_replace_one(t, k, w);
        },
        Some(Item::Tables(ts)) => if let Some(w) = header(ts.last(), key.drop_first(), array) {
            lemma_replace_one(t, k, w);
        },
        _ => {},
    }
}

/// `add_key_at` is `add_key` in the table that `at` leads to.
pub proof fn lemma_add_key_at(t: Table, at: Key, key: Key, v: Value)
    requires
        resolve(t, at) is Some,
    ensures
        add_key_at(t, at, key, v) == then(t, at, add_key(resolve(t, at)->Some_0, key, v)),
    decreases at.len(),
{
    if at.len() > 0 {
        match get(t, at[0]) {
            Some(Item::Table(u)) => lemma_add_key_at(u, at.drop_first(), key, v),
            Some(Item::Tables(ts)) => lemma_add_key_at(ts.last(), at.drop_first(), key, v),
            _ => {},
        }
    }
}

/// What is left to do in the table at `x`, which `at` leads to, is not changed by a change to it.
pub proof fn lemma_then_change(a: Seq<NodeV>, up: Seq<Up>, b: Seq<NodeV>, at: Key, x: int, r: Option<Table>)
    requires
        wf(a, up),
        changed(a, b, x),
        0 < a.len(),
        path(a, 0, at) == Some(x),
    ensures
        path(b, 0, at) == Some(x),
        then(tview(b, 0), at, r) == then(tview(a, 0), at, r),
        tview(b, 0) == replace(tview(a, 0), at, tview(b, x)),
{
    lemma_change(a, up, b, 0, at, x);
    lemma_path(a, up, 0, at);
    if r is Some {
        lemma_replace_twice(tview(a, 0), at, tview(b, x), r->Some_0);
    }
}

/// What is left to do, one name further down.
pub proof fn lemma_then_down(a: Seq<NodeV>, up: Seq<Up>, at: Key, x: int, k: Seq<u32>, r: Option<Table>)
    requires
        wf(a, up),
        0 < a.len(),
        path(a, 0, at) == Some(x),
        child(a[x], k) is Some,
    ensures
        path(a, 0, at.push(k)) == child(a[x], k),
        then(tview(a, 0), at, then(tview(a, x), seq![k], r)) == then(tview(a, 0), at.push(k), r),
{
    lemma_path(a, up, 0, at);
    lemma_path_push(a, 0, at, k);
    lemma_down(tview(a, 0), at, k, r);
}

} // verus!
