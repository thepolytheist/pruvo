//! The tables of a document kept in one list, each entry with a table naming it by its place in the
//! list, and how changing one of them changes the document's table.
//!
//! The spec's `add_key` and `header` go down from a table and rebuild everything on the way back up.
//! The parser changes one table and keeps its place in it, so that a line costs what its key does,
//! however deep the header above it is. [`path`] is that place, `resolve` and `replace` are the same
//! on the spec's tables, and [`lemma_change`] says the two agree.

#[cfg(verus_only)]
use pruvo_toml_spec::document::Key;
#[cfg(verus_only)]
use pruvo_toml_spec::interp::table::lemma_position;
#[cfg(verus_only)]
use pruvo_toml_spec::table::{Entry, Item, Table, get, position, put};
use pruvo_toml_spec::table::{Origin, Value};
use vstd::prelude::*;

verus! {

/// What a name stands for, its tables by their places in the list.
#[verifier::ext_equal]
pub ghost enum ItV {
    Val(Value),
    Tab(int),
    Tabs(Seq<int>),
}

#[verifier::ext_equal]
pub ghost struct EntV {
    pub name: Seq<u32>,
    pub item: ItV,
}

/// One table.
#[verifier::ext_equal]
pub ghost struct NodeV {
    pub origin: Origin,
    pub entries: Seq<EntV>,
}

/// The spec's table for the one at `x`. Every table in it comes after it.
pub open spec fn tview(a: Seq<NodeV>, x: int) -> Table
    decreases a.len() - x, 1int,
{
    if 0 <= x < a.len() {
        Table {
            origin: a[x].origin,
            entries: Seq::new(a[x].entries.len(), |i: int| Entry { name: a[x].entries[i].name, item: iview(a, x, a[x].entries[i].item) }),
        }
    } else {
        arbitrary()
    }
}

/// The spec's item for one in the table at `x`.
pub open spec fn iview(a: Seq<NodeV>, x: int, it: ItV) -> Item
    decreases a.len() - x, 0int,
{
    match it {
        ItV::Val(v) => Item::Value(v),
        ItV::Tab(c) => if 0 <= x < c < a.len() {
            Item::Table(tview(a, c))
        } else {
            arbitrary()
        },
        ItV::Tabs(cs) => Item::Tables(
            Seq::new(
                cs.len(),
                |k: int|
                    if 0 <= x < cs[k] < a.len() {
                        tview(a, cs[k])
                    } else {
                        arbitrary()
                    },
            ),
        ),
    }
}

/// Where a table hangs: in which table, in which of its entries, and which of an array's tables it is.
pub ghost struct Up {
    pub table: int,
    pub entry: int,
    pub nth: int,
}

/// The item's tables come after `x` and hang from it here and nowhere else.
pub open spec fn item_ok(up: Seq<Up>, x: int, e: int, it: ItV) -> bool {
    match it {
        ItV::Val(_) => true,
        ItV::Tab(c) => x < c < up.len() && up[c] == (Up { table: x, entry: e, nth: 0 }),
        ItV::Tabs(cs) => {
            &&& cs.len() > 0
            &&& forall|k: int| 0 <= k < cs.len() ==> x < #[trigger] cs[k] < up.len() && up[cs[k]] == (Up { table: x, entry: e, nth: k })
        },
    }
}

/// The table at `x` is as it should be: no name twice, and its items as `item_ok` says.
pub open spec fn node_ok(up: Seq<Up>, x: int, n: NodeV) -> bool {
    &&& forall|e: int| 0 <= e < n.entries.len() ==> item_ok(up, x, e, (#[trigger] n.entries[e]).item)
    &&& forall|i: int, j: int| 0 <= i < j < n.entries.len() ==> (#[trigger] n.entries[i]).name != (#[trigger] n.entries[j]).name
}

pub open spec fn wf(a: Seq<NodeV>, up: Seq<Up>) -> bool {
    &&& up.len() == a.len()
    &&& forall|x: int| 0 <= x < a.len() ==> node_ok(up, x, #[trigger] a[x])
}

/// The entry of a name, or the number of entries.
pub open spec fn pos(es: Seq<EntV>, name: Seq<u32>) -> int
    decreases es.len(),
{
    if es.len() == 0 || es[0].name == name {
        0
    } else {
        1 + pos(es.drop_first(), name)
    }
}

/// The table to go into for a name: its table, or the last of its array of tables.
pub open spec fn child(n: NodeV, name: Seq<u32>) -> Option<int> {
    let i = pos(n.entries, name);
    if 0 <= i < n.entries.len() {
        match n.entries[i].item {
            ItV::Tab(c) => Some(c),
            ItV::Tabs(cs) => if cs.len() > 0 {
                Some(cs.last())
            } else {
                None
            },
            ItV::Val(_) => None,
        }
    } else {
        None
    }
}

/// The table that the key leads to from the one at `x`.
pub open spec fn path(a: Seq<NodeV>, x: int, at: Key) -> Option<int>
    decreases at.len(),
{
    if at.len() == 0 {
        Some(x)
    } else if 0 <= x < a.len() {
        match child(a[x], at[0]) {
            Some(c) => path(a, c, at.drop_first()),
            None => None,
        }
    } else {
        None
    }
}

/// The same in the spec's tables.
pub open spec fn resolve(t: Table, at: Key) -> Option<Table>
    decreases at.len(),
{
    if at.len() == 0 {
        Some(t)
    } else {
        match get(t, at[0]) {
            Some(Item::Table(u)) => resolve(u, at.drop_first()),
            Some(Item::Tables(ts)) => if ts.len() > 0 {
                resolve(ts.last(), at.drop_first())
            } else {
                None
            },
            _ => None,
        }
    }
}

/// `t` with `w` in place of the table that the key leads to.
pub open spec fn replace(t: Table, at: Key, w: Table) -> Table
    decreases at.len(),
{
    if at.len() == 0 {
        w
    } else {
        match get(t, at[0]) {
            Some(Item::Table(u)) => put(t, at[0], Item::Table(replace(u, at.drop_first(), w))),
            Some(Item::Tables(ts)) => put(t, at[0], Item::Tables(ts.drop_last().push(replace(ts.last(), at.drop_first(), w)))),
            _ => t,
        }
    }
}

/// `replace` by a table there may not be.
pub open spec fn then(t: Table, at: Key, w: Option<Table>) -> Option<Table> {
    match w {
        Some(w) => Some(replace(t, at, w)),
        None => None,
    }
}

// --- Entries --------------------------------------------------------------------------------------

pub proof fn lemma_pos(es: Seq<EntV>, name: Seq<u32>)
    ensures
        0 <= pos(es, name) <= es.len(),
        pos(es, name) < es.len() ==> es[pos(es, name)].name == name,
        forall|i: int| 0 <= i < pos(es, name) ==> (#[trigger] es[i]).name != name,
    decreases es.len(),
{
    if es.len() > 0 && es[0].name != name {
        let rest = es.drop_first();
        lemma_pos(rest, name);
        assert forall|i: int| 0 <= i < pos(es, name) implies (#[trigger] es[i]).name != name by {
            if i > 0 {
                assert(es[i] == rest[i - 1]);
            }
        }
    }
}

/// The spec looks at the same entry.
pub proof fn lemma_pos_view(a: Seq<NodeV>, x: int, name: Seq<u32>)
    requires
        0 <= x < a.len(),
    ensures
        position(tview(a, x).entries, name) == pos(a[x].entries, name),
{
    let es = tview(a, x).entries;
    lemma_pos(a[x].entries, name);
    lemma_position(es, name);
    let i = pos(a[x].entries, name);
    let j = position(es, name);
    if i < j {
        assert(es[i].name == name);
    }
    if j < i {
        assert(a[x].entries[j].name == es[j].name);
    }
}

/// Putting an item for a name leaves the name where it was.
proof fn lemma_put(t: Table, name: Seq<u32>, x: Item)
    ensures
        get(put(t, name, x), name) == Some(x),
        forall|y: Item| #[trigger] put(put(t, name, x), name, y) == put(t, name, y),
{
    let i = position(t.entries, name);
    let u = put(t, name, x);
    lemma_position(t.entries, name);
    lemma_position(u.entries, name);
    let j = position(u.entries, name);
    if j < i {
        assert(u.entries[j] == t.entries[j]);
    }
    assert(u.entries[i].name == name);
    assert(i == j);
    assert forall|y: Item| #[trigger] put(put(t, name, x), name, y) == put(t, name, y) by {
        assert(put(u, name, y).entries =~= put(t, name, y).entries);
    }
}

// --- The spec's tables ----------------------------------------------------------------------------

/// What was put at a place is there, and what is put there next takes its place.
pub proof fn lemma_replace_twice(t: Table, at: Key, v: Table, w: Table)
    requires
        resolve(t, at) is Some,
    ensures
        resolve(replace(t, at, v), at) == Some(v),
        replace(replace(t, at, v), at, w) == replace(t, at, w),
    decreases at.len(),
{
    if at.len() > 0 {
        let rest = at.drop_first();
        match get(t, at[0]) {
            Some(Item::Table(u)) => {
                lemma_replace_twice(u, rest, v, w);
                lemma_put(t, at[0], Item::Table(replace(u, rest, v)));
            },
            Some(Item::Tables(ts)) => {
                lemma_replace_twice(ts.last(), rest, v, w);
                let ts2 = ts.drop_last().push(replace(ts.last(), rest, v));
                lemma_put(t, at[0], Item::Tables(ts2));
                assert(ts2.drop_last() =~= ts.drop_last());
            },
            _ => {},
        }
    }
}

/// Replacing a table one name further.
pub proof fn lemma_replace_push(t: Table, at: Key, k: Seq<u32>, w: Table)
    requires
        resolve(t, at) is Some,
    ensures
        replace(t, at.push(k), w) == replace(t, at, replace(resolve(t, at)->Some_0, seq![k], w)),
    decreases at.len(),
{
    let all = at.push(k);
    if at.len() == 0 {
        assert(all =~= seq![k]);
    } else {
        let rest = at.drop_first();
        assert(all.drop_first() =~= rest.push(k));
        match get(t, at[0]) {
            Some(Item::Table(u)) => lemma_replace_push(u, rest, k, w),
            Some(Item::Tables(ts)) => lemma_replace_push(ts.last(), rest, k, w),
            _ => {},
        }
    }
}

/// `replace` for a single name.
pub proof fn lemma_replace_one(t: Table, k: Seq<u32>, w: Table)
    ensures
        get(t, k) is Some && get(t, k)->Some_0 is Table ==> replace(t, seq![k], w) == put(t, k, Item::Table(w)),
        get(t, k) is Some && get(t, k)->Some_0 is Tables ==> replace(t, seq![k], w) == put(
            t,
            k,
            Item::Tables(get(t, k)->Some_0->Tables_0.drop_last().push(w)),
        ),
        get(put(t, k, Item::Table(w)), k) == Some(Item::Table(w)),
        forall|x: Item| #[trigger] put(put(t, k, Item::Table(w)), k, x) == put(t, k, x),
{
    let s = seq![k];
    assert(s.drop_first().len() == 0);
    assert(s[0] == k);
    reveal_with_fuel(replace, 2);
    lemma_put(t, k, Item::Table(w));
}

/// Going one name further down.
pub proof fn lemma_down(t: Table, at: Key, k: Seq<u32>, r: Option<Table>)
    requires
        resolve(t, at) is Some,
    ensures
        then(t, at, then(resolve(t, at)->Some_0, seq![k], r)) == then(t, at.push(k), r),
{
    if r is Some {
        lemma_replace_push(t, at, k, r->Some_0);
    }
}

// --- The list -------------------------------------------------------------------------------------

/// The table at `x` is in the one at `j`, or is it.
pub open spec fn within(up: Seq<Up>, j: int, x: int) -> bool
    decreases x,
{
    x == j || (j < x < up.len() && 0 <= up[x].table < x && within(up, j, up[x].table))
}

/// So is what is in a table of it.
proof fn lemma_within_up(up: Seq<Up>, c: int, x: int)
    requires
        0 <= c < up.len(),
        0 <= up[c].table < c,
        within(up, c, x),
        x < up.len(),
    ensures
        within(up, up[c].table, x),
        up[c].table < x,
    decreases x,
{
    if x != c {
        lemma_within_up(up, c, up[x].table);
    } else {
        assert(within(up, up[c].table, up[c].table));
    }
}

/// Two tables that hang from the same one have nothing in common.
proof fn lemma_apart(up: Seq<Up>, c: int, d: int, x: int)
    requires
        0 <= c < up.len(),
        0 <= d < up.len(),
        c != d,
        up[c].table == up[d].table,
        0 <= up[c].table < c,
        up[d].table < d,
        within(up, c, x),
        within(up, d, x),
    ensures
        false,
    decreases x,
{
    reveal_with_fuel(within, 3);
    if x != c && x != d {
        lemma_apart(up, c, d, up[x].table);
    }
}

pub proof fn lemma_child(a: Seq<NodeV>, up: Seq<Up>, x: int, name: Seq<u32>)
    requires
        wf(a, up),
        0 <= x < a.len(),
        child(a[x], name) is Some,
    ensures
        ({
            let c = child(a[x], name)->Some_0;
            x < c < a.len() && up[c].table == x
        }),
{
    lemma_pos(a[x].entries, name);
    let i = pos(a[x].entries, name);
    assert(item_ok(up, x, i, a[x].entries[i].item));
}

/// A path ends within the table it starts from, and is one of the spec's.
pub proof fn lemma_path(a: Seq<NodeV>, up: Seq<Up>, y: int, at: Key)
    requires
        wf(a, up),
        0 <= y < a.len(),
        path(a, y, at) is Some,
    ensures
        ({
            let x = path(a, y, at)->Some_0;
            &&& y <= x < a.len()
            &&& at.len() > 0 ==> y < x
            &&& within(up, y, x)
            &&& resolve(tview(a, y), at) == Some(tview(a, x))
        }),
    decreases at.len(),
{
    if at.len() > 0 {
        let c = child(a[y], at[0])->Some_0;
        lemma_child(a, up, y, at[0]);
        lemma_path(a, up, c, at.drop_first());
        lemma_within_up(up, c, path(a, y, at)->Some_0);
        lemma_pos_view(a, y, at[0]);
        lemma_pos(a[y].entries, at[0]);
    }
}

/// A path one name longer.
pub proof fn lemma_path_push(a: Seq<NodeV>, y: int, at: Key, k: Seq<u32>)
    requires
        path(a, y, at) is Some,
        0 <= path(a, y, at)->Some_0 < a.len(),
    ensures
        path(a, y, at.push(k)) == child(a[path(a, y, at)->Some_0], k),
    decreases at.len(),
{
    let all = at.push(k);
    reveal_with_fuel(path, 2);
    if at.len() > 0 {
        assert(all.drop_first() =~= at.drop_first().push(k));
        lemma_path_push(a, child(a[y], at[0])->Some_0, at.drop_first(), k);
    } else {
        assert(all.drop_first().len() == 0);
    }
}

/// `b` is `a` but for the table at `x`, and perhaps more tables after them.
pub open spec fn changed(a: Seq<NodeV>, b: Seq<NodeV>, x: int) -> bool {
    &&& a.len() <= b.len()
    &&& forall|j: int| 0 <= j < a.len() && j != x ==> #[trigger] b[j] == a[j]
}

/// A table that does not hold the one at `x` stays as it was.
proof fn lemma_frame(a: Seq<NodeV>, up: Seq<Up>, b: Seq<NodeV>, x: int, j: int)
    requires
        wf(a, up),
        changed(a, b, x),
        0 <= j < a.len(),
        0 <= x < a.len(),
        !within(up, j, x),
    ensures
        tview(b, j) == tview(a, j),
    decreases a.len() - j,
{
    assert(b[j] == a[j]);
    let es = a[j].entries;
    assert forall|e: int| 0 <= e < es.len() implies iview(b, j, (#[trigger] es[e]).item) == iview(a, j, es[e].item) by {
        assert(item_ok(up, j, e, es[e].item));
        match es[e].item {
            ItV::Val(_) => {},
            ItV::Tab(c) => {
                if within(up, c, x) {
                    lemma_within_up(up, c, x);
                }
                lemma_frame(a, up, b, x, c);
            },
            ItV::Tabs(cs) => {
                assert forall|k: int| 0 <= k < cs.len() implies tview(b, #[trigger] cs[k]) == tview(a, cs[k]) by {
                    if within(up, cs[k], x) {
                        lemma_within_up(up, cs[k], x);
                    }
                    lemma_frame(a, up, b, x, cs[k]);
                }
                assert(iview(b, j, es[e].item)->Tables_0 =~= iview(a, j, es[e].item)->Tables_0);
            },
        }
    }
    assert(tview(b, j).entries =~= tview(a, j).entries);
}

/// So does what an entry of the table at `x` itself stands for.
pub proof fn lemma_kept_item(a: Seq<NodeV>, up: Seq<Up>, b: Seq<NodeV>, x: int, e: int)
    requires
        wf(a, up),
        changed(a, b, x),
        0 <= x < a.len(),
        0 <= e < a[x].entries.len(),
    ensures
        iview(b, x, a[x].entries[e].item) == iview(a, x, a[x].entries[e].item),
{
    let it = a[x].entries[e].item;
    assert(item_ok(up, x, e, it));
    match it {
        ItV::Val(_) => {},
        ItV::Tab(c) => lemma_frame(a, up, b, x, c),
        ItV::Tabs(cs) => {
            assert forall|k: int| 0 <= k < cs.len() implies tview(b, #[trigger] cs[k]) == tview(a, cs[k]) by {
                lemma_frame(a, up, b, x, cs[k]);
            }
            assert(iview(b, x, it)->Tables_0 =~= iview(a, x, it)->Tables_0);
        },
    }
}

/// Changing the table a path leads to changes the table the path starts from there only.
pub proof fn lemma_change(a: Seq<NodeV>, up: Seq<Up>, b: Seq<NodeV>, y: int, at: Key, x: int)
    requires
        wf(a, up),
        changed(a, b, x),
        0 <= y < a.len(),
        path(a, y, at) == Some(x),
    ensures
        path(b, y, at) == Some(x),
        tview(b, y) == replace(tview(a, y), at, tview(b, x)),
    decreases at.len(),
{
    if at.len() > 0 {
        let rest = at.drop_first();
        let c = child(a[y], at[0])->Some_0;
        lemma_path(a, up, y, at);
        lemma_child(a, up, y, at[0]);
        lemma_path(a, up, c, rest);
        lemma_change(a, up, b, c, rest, x);
        assert(b[y] == a[y]);
        lemma_pos_view(a, y, at[0]);
        lemma_pos(a[y].entries, at[0]);
        let i = pos(a[y].entries, at[0]);
        let es = a[y].entries;
        let r = replace(tview(a, y), at, tview(b, x));
        assert forall|e: int| 0 <= e < es.len() implies #[trigger] tview(b, y).entries[e] == r.entries[e] by {
            let _ = es[e];
            let _ = es[i];
            assert(item_ok(up, y, e, es[e].item));
            assert(item_ok(up, y, i, es[i].item));
            lemma_other(a, up, b, y, e, c, x);
            let p = iview(a, y, es[e].item);
            let q = iview(b, y, es[e].item);
            if e == i {
                assert(tview(b, y).entries[e].name == at[0]);
                match es[e].item {
                    ItV::Tabs(cs) => {
                        assert forall|k: int| 0 <= k < cs.len() - 1 implies #[trigger] cs[k] != c by {
                            assert(cs[cs.len() - 1] == c);
                        }
                        let ts = p->Tables_0;
                        assert(ts.last() == tview(a, c));
                        assert(q->Tables_0 =~= ts.drop_last().push(replace(ts.last(), rest, tview(b, x))));
                    },
                    _ => {},
                }
            } else {
                match es[e].item {
                    ItV::Tabs(cs) => {
                        assert forall|k: int| 0 <= k < cs.len() implies #[trigger] cs[k] != c by {}
                        assert(q->Tables_0 =~= p->Tables_0);
                    },
                    _ => {},
                }
                assert(p == q);
                assert(r.entries[e] == tview(a, y).entries[e]);
            }
        }
        assert(tview(b, y).entries =~= r.entries);
    }
}

/// The entry `e` of the table at `y`, all of whose tables but `c` stay as they were.
proof fn lemma_other(a: Seq<NodeV>, up: Seq<Up>, b: Seq<NodeV>, y: int, e: int, c: int, x: int)
    requires
        wf(a, up),
        changed(a, b, x),
        0 <= y < a.len(),
        0 <= x < a.len(),
        y < c < a.len(),
        up[c].table == y,
        within(up, c, x),
        0 <= e < a[y].entries.len(),
    ensures
        match a[y].entries[e].item {
            ItV::Val(_) => true,
            ItV::Tab(d) => d == c || tview(b, d) == tview(a, d),
            ItV::Tabs(ds) => forall|k: int| 0 <= k < ds.len() ==> #[trigger] ds[k] == c || tview(b, ds[k]) == tview(a, ds[k]),
        },
{
    assert(item_ok(up, y, e, a[y].entries[e].item));
    match a[y].entries[e].item {
        ItV::Val(_) => {},
        ItV::Tab(d) => {
            if d != c {
                if within(up, d, x) {
                    lemma_apart(up, c, d, x);
                }
                lemma_frame(a, up, b, x, d);
            }
        },
        ItV::Tabs(ds) => {
            assert forall|k: int| 0 <= k < ds.len() implies #[trigger] ds[k] == c || tview(b, ds[k]) == tview(a, ds[k]) by {
                if ds[k] != c {
                    if within(up, ds[k], x) {
                        lemma_apart(up, c, ds[k], x);
                    }
                    lemma_frame(a, up, b, x, ds[k]);
                }
            }
        },
    }
}

/// A path stays when only tables from its end on change.
pub proof fn lemma_path_kept(a: Seq<NodeV>, up: Seq<Up>, b: Seq<NodeV>, y: int, at: Key, x: int)
    requires
        wf(a, up),
        a.len() <= b.len(),
        forall|j: int| 0 <= j < x ==> #[trigger] b[j] == a[j],
        0 <= y < a.len(),
        path(a, y, at) == Some(x),
    ensures
        path(b, y, at) == Some(x),
    decreases at.len(),
{
    if at.len() > 0 {
        lemma_path(a, up, y, at);
        lemma_child(a, up, y, at[0]);
        lemma_path_kept(a, up, b, child(a[y], at[0])->Some_0, at.drop_first(), x);
    }
}

} // verus!
