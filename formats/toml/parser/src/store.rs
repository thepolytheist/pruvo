//! The tables of a document while its lines are read, and the two things a line does to them:
//! [`add_key`] and [`header`]. Each goes from table to table by the key's names, looks each name up
//! by its number (`tree`), and changes at most one table at a time (`moves`).

use crate::arena::Up;
#[cfg(verus_only)]
use crate::arena::*;
#[cfg(verus_only)]
use crate::key::{key_ok, key_view, lemma_weight_split, weight};
#[cfg(verus_only)]
use crate::moves::*;
#[cfg(verus_only)]
use crate::names::ranked;
use crate::result::ValueX;
#[cfg(verus_only)]
use crate::result::view;
#[cfg(verus_only)]
use crate::theorems::lg;
use crate::tree;
use crate::tree::{Node, Place};
#[cfg(verus_only)]
use pruvo_toml_spec::document::Key;
#[cfg(verus_only)]
use pruvo_toml_spec::table;
use pruvo_toml_spec::table::{Origin, Value};
#[cfg(verus_only)]
use pruvo_toml_spec::table::{Table, depth, empty};
use vstd::prelude::*;

verus! {

/// A value, or only that it nests too deep.
pub enum Cell {
    Deep,
    Good(ValueX, usize),
}

/// The cell is `v`'s, with nesting allowed up to `max`.
pub open spec fn cell_ok(c: Cell, v: Value, max: nat) -> bool {
    match c {
        Cell::Deep => depth(v) > max,
        Cell::Good(x, d) => view(x) == v && depth(v) == d && d <= max,
    }
}

/// What a name stands for: a value, a table by its place in the list, or an array of them.
pub enum ItemX {
    Value(Cell, Ghost<Value>),
    Tab(usize),
    Tabs(Vec<usize>),
}

/// An entry. Its name is one of the document's names, by its position.
pub struct EntryX {
    pub name: usize,
    pub item: ItemX,
}

/// One table, with the tree that finds its names.
pub struct TableX {
    pub origin: Origin,
    pub entries: Vec<EntryX>,
    pub tree: Vec<Node>,
}

/// All the tables made so far. The first is the document's.
pub struct Store {
    pub tables: Vec<TableX>,
    /// Where each table hangs.
    pub up: Ghost<Seq<Up>>,
}

pub open spec fn ids(v: Seq<usize>) -> Seq<int> {
    v.map_values(|c: usize| c as int)
}

pub open spec fn item_view(it: ItemX) -> ItV {
    match it {
        ItemX::Value(_, v) => ItV::Val(v@),
        ItemX::Tab(c) => ItV::Tab(c as int),
        ItemX::Tabs(cs) => ItV::Tabs(ids(cs@)),
    }
}

pub open spec fn entry_view(names: Seq<Vec<u32>>, e: EntryX) -> EntV {
    EntV { name: names[e.name as int]@, item: item_view(e.item) }
}

pub open spec fn entry_views(names: Seq<Vec<u32>>, es: Seq<EntryX>) -> Seq<EntV> {
    es.map_values(|e: EntryX| entry_view(names, e))
}

pub open spec fn table_view(names: Seq<Vec<u32>>, t: TableX) -> NodeV {
    NodeV { origin: t.origin, entries: entry_views(names, t.entries@) }
}

pub open spec fn tables_view(names: Seq<Vec<u32>>, ts: Seq<TableX>) -> Seq<NodeV> {
    ts.map_values(|t: TableX| table_view(names, t))
}

/// What the parser keeps for each entry is right.
pub open spec fn entry_ok(e: EntryX, n: Node, names: Seq<Vec<u32>>, ranks: Seq<usize>, max: nat) -> bool {
    &&& e.name < names.len()
    &&& n.rank == ranks[e.name as int]
    &&& match e.item {
        ItemX::Value(c, v) => cell_ok(c, v@, max),
        _ => true,
    }
}

pub open spec fn table_ok(t: TableX, names: Seq<Vec<u32>>, ranks: Seq<usize>, max: nat) -> bool {
    &&& tree::tree_ok(t.tree@)
    &&& t.tree@.len() == t.entries@.len()
    &&& forall|i: int| 0 <= i < t.entries@.len() ==> entry_ok(#[trigger] t.entries@[i], t.tree@[i], names, ranks, max)
}

pub open spec fn store_ok(st: Store, names: Seq<Vec<u32>>, ranks: Seq<usize>, max: nat) -> bool {
    &&& ranked(names, ranks)
    &&& st.tables@.len() > 0
    &&& wf(tables_view(names, st.tables@), st.up@)
    &&& forall|i: int| 0 <= i < st.tables@.len() ==> table_ok(#[trigger] st.tables@[i], names, ranks, max)
}

/// The document's table.
pub open spec fn root(st: Store, names: Seq<Vec<u32>>) -> Table {
    tview(tables_view(names, st.tables@), 0)
}

/// How much there is in the store.
pub open spec fn store_size(st: Store, names: Seq<Vec<u32>>) -> nat {
    tables_size(tables_view(names, st.tables@))
}

/// The key leads to the table at `x`.
pub open spec fn leads(st: Store, names: Seq<Vec<u32>>, at: Key, x: int) -> bool {
    path(tables_view(names, st.tables@), 0, at) == Some(x) && 0 <= x < st.tables@.len()
}

/// A store with one empty table.
pub fn new(origin: Origin, Ghost(names): Ghost<Seq<Vec<u32>>>, Ghost(ranks): Ghost<Seq<usize>>, Ghost(max): Ghost<nat>) -> (st: Store)
    requires
        ranked(names, ranks),
    ensures
        store_ok(st, names, ranks, max),
        root(st, names) == empty(origin),
        store_size(st, names) == 3,
        leads(st, names, Seq::empty(), 0),
{
    let tables: Vec<TableX> = vec![empty_table(origin)];
    let ghost up = seq![Up { table: 0, entry: 0, nth: 0 }];
    let st = Store { tables, up: Ghost(up) };
    proof {
        let a = tables_view(names, st.tables@);
        let n = table_view(names, st.tables@[0]);
        assert(n.entries =~= Seq::empty());
        assert(a =~= Seq::empty().push(n));
        lemma_tables_size_push(Seq::empty(), n);
        assert(tview(a, 0).entries =~= Seq::empty());
    }
    st
}

fn empty_table(origin: Origin) -> (t: TableX)
    ensures
        t.origin == origin,
        t.entries@ == Seq::<EntryX>::empty(),
        t.tree@ == Seq::<Node>::empty(),
        tree::tree_ok(t.tree@),
{
    let t = TableX { origin, entries: Vec::new(), tree: Vec::new() };
    proof {
        tree::lemma_tree_empty(t.tree@);
    }
    t
}

/// Looks a name up in a table.
pub fn look_up(t: &TableX, Ghost(names): Ghost<Seq<Vec<u32>>>, ranks: &[usize], k: usize, Ghost(max): Ghost<nat>) -> (p: (Place, Ghost<nat>))
    requires
        table_ok(*t, names, ranks@, max),
        ranked(names, ranks@),
        k < names.len(),
        node_names(table_view(names, *t)),
    ensures
        tree::place_ok(t.tree@, ranks@[k as int] as nat, p.0),
        ({
            let es = table_view(names, *t).entries;
            match p.0 {
                Place::At(i) => i < es.len() && pos(es, names[k as int]@) == i,
                _ => pos(es, names[k as int]@) == es.len(),
            }
        }),
        p.1@ <= lg(names.len()) + 2,
{
    proof {
        assert forall|i: int| 0 <= i < t.tree@.len() implies (#[trigger] t.tree@[i]).rank <= names.len() by {
            assert(entry_ok(t.entries@[i], t.tree@[i], names, ranks@, max));
        }
    }
    let r = ranks[k];
    let (p, Ghost(c)) = tree::look_up(&t.tree, r, Ghost(names.len()));
    proof {
        let es = table_view(names, *t).entries;
        let name = names[k as int]@;
        lemma_pos(es, name);
        let j = pos(es, name);
        if j < es.len() {
            assert(entry_ok(t.entries@[j], t.tree@[j], names, ranks@, max));
            assert(t.tree@[j].rank == r);
        }
        if let Place::At(i) = p {
            assert(entry_ok(t.entries@[i as int], t.tree@[i as int], names, ranks@, max));
            assert(es[i as int].name == name);
            assert(j <= i);
            if j < i {
                assert(es[j].name != es[i as int].name);
            }
        }
    }
    (p, Ghost(c))
}

/// No two entries of the table have the same name.
pub open spec fn node_names(n: NodeV) -> bool {
    forall|i: int, j: int| 0 <= i < j < n.entries.len() ==> (#[trigger] n.entries[i]).name != (#[trigger] n.entries[j]).name
}

/// Puts a new entry last.
fn push_entry(
    t: &mut TableX,
    p: Place,
    k: usize,
    item: ItemX,
    Ghost(names): Ghost<Seq<Vec<u32>>>,
    ranks: &[usize],
    Ghost(max): Ghost<nat>,
)
    requires
        table_ok(*old(t), names, ranks@, max),
        ranked(names, ranks@),
        k < names.len(),
        !(p is At),
        tree::place_ok(old(t).tree@, ranks@[k as int] as nat, p),
        match item {
            ItemX::Value(c, v) => cell_ok(c, v@, max),
            _ => true,
        },
    ensures
        table_ok(*final(t), names, ranks@, max),
        table_view(names, *final(t)) == with_entry(table_view(names, *old(t)), names[k as int]@, item_view(item)),
{
    let ghost t0 = *t;
    tree::add(&mut t.tree, ranks[k], p);
    t.entries.push(EntryX { name: k, item });
    proof {
        assert(table_view(names, *t).entries =~= with_entry(table_view(names, t0), names[k as int]@, item_view(item)).entries);
        assert forall|i: int| 0 <= i < t.entries@.len() implies entry_ok(#[trigger] t.entries@[i], t.tree@[i], names, ranks@, max) by {
            if i < t0.entries@.len() {
                assert(entry_ok(t0.entries@[i], t0.tree@[i], names, ranks@, max));
                assert(t.tree@[i].rank == t0.tree@[i].rank);
            }
        }
    }
}

/// A new entry with a value.
#[allow(clippy::too_many_arguments)]
pub fn put_value(
    st: &mut Store,
    x: usize,
    p: Place,
    k: usize,
    c: Cell,
    Ghost(v): Ghost<Value>,
    Ghost(names): Ghost<Seq<Vec<u32>>>,
    ranks: &[usize],
    Ghost(max): Ghost<nat>,
)
    requires
        store_ok(*old(st), names, ranks@, max),
        x < old(st).tables@.len(),
        k < names.len(),
        !(p is At),
        tree::place_ok(old(st).tables@[x as int].tree@, ranks@[k as int] as nat, p),
        pos(table_view(names, old(st).tables@[x as int]).entries, names[k as int]@) == old(st).tables@[x as int].entries@.len(),
        cell_ok(c, v, max),
    ensures
        store_ok(*final(st), names, ranks@, max),
        final(st).up == old(st).up,
        ({
            let a = tables_view(names, old(st).tables@);
            tables_view(names, final(st).tables@) == a.update(x as int, with_entry(a[x as int], names[k as int]@, ItV::Val(v)))
        }),
{
    let ghost ts = st.tables@;
    let ghost a = tables_view(names, ts);
    proof {
        lemma_add_value(a, st.up@, x as int, names[k as int]@, v);
    }
    push_entry(&mut st.tables[x], p, k, ItemX::Value(c, Ghost(v)), Ghost(names), ranks, Ghost(max));
    proof {
        let b = a.update(x as int, with_entry(a[x as int], names[k as int]@, ItV::Val(v)));
        assert(tables_view(names, st.tables@) =~= b);
        assert forall|i: int| 0 <= i < st.tables@.len() implies table_ok(#[trigger] st.tables@[i], names, ranks@, max) by {
            assert(table_ok(ts[i], names, ranks@, max));
        }
    }
}

/// A new entry with a new table, or an array of one.
#[allow(clippy::too_many_arguments)]
pub fn put_new(
    st: &mut Store,
    x: usize,
    p: Place,
    k: usize,
    origin: Origin,
    array: bool,
    Ghost(names): Ghost<Seq<Vec<u32>>>,
    ranks: &[usize],
    Ghost(max): Ghost<nat>,
) -> (n: usize)
    requires
        store_ok(*old(st), names, ranks@, max),
        x < old(st).tables@.len(),
        k < names.len(),
        !(p is At),
        tree::place_ok(old(st).tables@[x as int].tree@, ranks@[k as int] as nat, p),
        pos(table_view(names, old(st).tables@[x as int]).entries, names[k as int]@) == old(st).tables@[x as int].entries@.len(),
    ensures
        store_ok(*final(st), names, ranks@, max),
        n == old(st).tables@.len(),
        ({
            let a = tables_view(names, old(st).tables@);
            &&& tables_view(names, final(st).tables@) == a.update(x as int, with_entry(a[x as int], names[k as int]@, new_item(n as int, array))).push(
                NodeV { origin, entries: Seq::empty() },
            )
            &&& final(st).up@ == old(st).up@.push(Up { table: x as int, entry: a[x as int].entries.len() as int, nth: 0 })
        }),
{
    let ghost ts = st.tables@;
    let ghost a = tables_view(names, ts);
    let n = st.tables.len();
    let ghost it = new_item(n as int, array);
    proof {
        lemma_add_table(a, st.up@, x as int, names[k as int]@, origin, array);
    }
    let item = if array {
        let v: Vec<usize> = vec![n];
        assert(ids(v@) =~= seq![n as int]);
        ItemX::Tabs(v)
    } else {
        ItemX::Tab(n)
    };
    assert(item_view(item) == it);
    push_entry(&mut st.tables[x], p, k, item, Ghost(names), ranks, Ghost(max));
    let t = empty_table(origin);
    st.tables.push(t);
    let ghost u = Up { table: x as int, entry: a[x as int].entries.len() as int, nth: 0 };
    st.up = Ghost(st.up@.push(u));
    proof {
        let b = a.update(x as int, with_entry(a[x as int], names[k as int]@, it)).push(NodeV { origin, entries: Seq::empty() });
        assert(table_view(names, t).entries =~= Seq::empty());
        assert(tables_view(names, st.tables@) =~= b);
        assert forall|i: int| 0 <= i < st.tables@.len() implies table_ok(#[trigger] st.tables@[i], names, ranks@, max) by {
            if i < n {
                assert(table_ok(ts[i], names, ranks@, max));
            }
        }
    }
    n
}

/// A new table at the end of an array of tables.
pub fn put_last(
    st: &mut Store,
    x: usize,
    i: usize,
    origin: Origin,
    Ghost(names): Ghost<Seq<Vec<u32>>>,
    Ghost(ranks): Ghost<Seq<usize>>,
    Ghost(max): Ghost<nat>,
) -> (n: usize)
    requires
        store_ok(*old(st), names, ranks, max),
        x < old(st).tables@.len(),
        i < old(st).tables@[x as int].entries@.len(),
        old(st).tables@[x as int].entries@[i as int].item is Tabs,
        ({
            let es = table_view(names, old(st).tables@[x as int]).entries;
            pos(es, es[i as int].name) == i
        }),
    ensures
        store_ok(*final(st), names, ranks, max),
        n == old(st).tables@.len(),
        ({
            let a = tables_view(names, old(st).tables@);
            let cs = a[x as int].entries[i as int].item->Tabs_0;
            &&& tables_view(names, final(st).tables@) == a.update(x as int, with_item(a[x as int], i as int, ItV::Tabs(cs.push(n as int)))).push(
                NodeV { origin, entries: Seq::empty() },
            )
            &&& final(st).up@ == old(st).up@.push(Up { table: x as int, entry: i as int, nth: cs.len() as int })
        }),
{
    let ghost ts = st.tables@;
    let ghost a = tables_view(names, ts);
    let ghost cs = a[x as int].entries[i as int].item->Tabs_0;
    let n = st.tables.len();
    proof {
        lemma_add_last(a, st.up@, x as int, a[x as int].entries[i as int].name, i as int, cs, origin);
        assert(table_ok(ts[x as int], names, ranks, max));
    }
    push_id(&mut st.tables[x], i, n, Ghost(names), Ghost(ranks), Ghost(max));
    let t = empty_table(origin);
    st.tables.push(t);
    st.up = Ghost(st.up@.push(Up { table: x as int, entry: i as int, nth: cs.len() as int }));
    proof {
        let b = a.update(x as int, with_item(a[x as int], i as int, ItV::Tabs(cs.push(n as int)))).push(NodeV { origin, entries: Seq::empty() });
        assert(table_view(names, t).entries =~= Seq::empty());
        assert(tables_view(names, st.tables@) =~= b);
        assert forall|j: int| 0 <= j < st.tables@.len() implies table_ok(#[trigger] st.tables@[j], names, ranks, max) by {
            if j < n {
                assert(table_ok(ts[j], names, ranks, max));
            }
        }
    }
    n
}

fn push_id(
    t: &mut TableX,
    i: usize,
    n: usize,
    Ghost(names): Ghost<Seq<Vec<u32>>>,
    Ghost(ranks): Ghost<Seq<usize>>,
    Ghost(max): Ghost<nat>,
)
    requires
        table_ok(*old(t), names, ranks, max),
        i < old(t).entries@.len(),
        old(t).entries@[i as int].item is Tabs,
    ensures
        table_ok(*final(t), names, ranks, max),
        table_view(names, *final(t)) == with_item(
            table_view(names, *old(t)),
            i as int,
            ItV::Tabs(ids(old(t).entries@[i as int].item->Tabs_0@).push(n as int)),
        ),
{
    let ghost t0 = *t;
    let ghost cs = t0.entries@[i as int].item->Tabs_0@;
    assert(entry_ok(t0.entries@[i as int], t0.tree@[i as int], names, ranks, max));
    if let ItemX::Tabs(v) = &mut t.entries[i].item {
        v.push(n);
    }
    proof {
        assert(ids(cs.push(n)) =~= ids(cs).push(n as int));
        assert(table_view(names, *t).entries =~= with_item(table_view(names, t0), i as int, ItV::Tabs(ids(cs).push(n as int))).entries);
        assert forall|j: int| 0 <= j < t.entries@.len() implies entry_ok(#[trigger] t.entries@[j], t.tree@[j], names, ranks, max) by {
            assert(entry_ok(t0.entries@[j], t0.tree@[j], names, ranks, max));
        }
    }
}

/// Another origin for a table.
pub fn set_origin(
    st: &mut Store,
    x: usize,
    origin: Origin,
    Ghost(names): Ghost<Seq<Vec<u32>>>,
    Ghost(ranks): Ghost<Seq<usize>>,
    Ghost(max): Ghost<nat>,
)
    requires
        store_ok(*old(st), names, ranks, max),
        x < old(st).tables@.len(),
    ensures
        store_ok(*final(st), names, ranks, max),
        final(st).up == old(st).up,
        ({
            let a = tables_view(names, old(st).tables@);
            tables_view(names, final(st).tables@) == a.update(x as int, NodeV { origin, ..a[x as int] })
        }),
{
    let ghost ts = st.tables@;
    let ghost a = tables_view(names, ts);
    proof {
        lemma_set_origin(a, st.up@, x as int, origin);
    }
    st.tables[x].origin = origin;
    proof {
        assert(tables_view(names, st.tables@) =~= a.update(x as int, NodeV { origin, ..a[x as int] }));
        assert forall|i: int| 0 <= i < st.tables@.len() implies table_ok(#[trigger] st.tables@[i], names, ranks, max) by {
            assert(table_ok(ts[i], names, ranks, max));
        }
    }
}

} // verus!
