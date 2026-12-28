//! The value of the document from its tables, or of an inline table from its own.
//!
//! Every table comes after the one it is in, so they are made from the last to the first, each taking
//! the values made of the tables in it. So nothing here recurses.

#[cfg(verus_only)]
use crate::arena::*;
use crate::arena::{NodeV, Up};
#[cfg(verus_only)]
use crate::moves::*;
use crate::result::{MemberX, ValueX};
#[cfg(verus_only)]
use crate::result::{member_views, view};
use crate::scalar::copy;
use crate::store::*;
use crate::values::*;
#[cfg(verus_only)]
use pruvo_toml_spec::table::{
    Member, Table, Value, depth, item_value, members, members_depth, table_value, tables_values,
};
use vstd::prelude::*;

verus! {

/// The table at `c` has not been taken yet, when those of the table at `x` were up to the `k`th of its
/// entry `e`.
pub open spec fn left(u: Up, x: int, e: int, k: int) -> bool {
    u.table < x || (u.table == x && (u.entry > e || (u.entry == e && u.nth >= k)))
}

/// The values of the tables after `x` that have not been taken.
pub open spec fn made(a: Seq<NodeV>, up: Seq<Up>, built: Seq<Cell>, max: nat, x: int, e: int, k: int) -> bool {
    &&& built.len() == a.len()
    &&& forall|c: int| x < c < a.len() && left(up[c], x, e, k) ==> cell_ok(#[trigger] built[c], table_value(tview(a, c)), max)
}

fn take(built: &mut Vec<Cell>, c: usize) -> (r: Cell)
    requires
        c < old(built)@.len(),
    ensures
        r == old(built)@[c as int],
        final(built)@.len() == old(built)@.len(),
        forall|j: int| 0 <= j < old(built)@.len() && j != c ==> #[trigger] final(built)@[j] == old(built)@[j],
{
    let mut x = Cell::Deep;
    built.set_and_swap(c, &mut x);
    x
}

/// The array of an array of tables, entry `e` of the table at `x`.
fn array_of_tables(
    cs: &[usize],
    built: &mut Vec<Cell>,
    max: usize,
    Ghost(a): Ghost<Seq<NodeV>>,
    Ghost(up): Ghost<Seq<Up>>,
    Ghost(x): Ghost<int>,
    Ghost(e): Ghost<int>,
) -> (r: (Cell, Ghost<nat>))
    requires
        wf(a, up),
        0 <= x < a.len(),
        0 <= e < a[x].entries.len(),
        a[x].entries[e].item == ItV::Tabs(ids(cs@)),
        made(a, up, old(built)@, max as nat, x, e, 0),
    ensures
        made(a, up, final(built)@, max as nat, x, e + 1, 0),
        cell_ok(r.0, item_value(iview(a, x, a[x].entries[e].item)), max as nat),
        r.1@ <= 4 * cs@.len() + 1,
{
    let ghost it = a[x].entries[e].item;
    let ghost ts = iview(a, x, it)->Tables_0;
    let ghost vals = tables_values(ts);
    proof {
        assert(item_ok(up, x, e, it));
        lemma_tables_values(ts);
    }
    let mut cells: Vec<Cell> = Vec::new();
    let mut k: usize = 0;
    while k < cs.len()
        invariant
            wf(a, up),
            item_ok(up, x, e, it),
            it == ItV::Tabs(ids(cs@)),
            ts == iview(a, x, it)->Tables_0,
            ts.len() == cs@.len(),
            vals == ts.map_values(|t: Table| table_value(t)),
            0 <= x < a.len(),
            k <= cs@.len(),
            cells@.len() == k,
            forall|j: int| 0 <= j < k ==> cell_ok(#[trigger] cells@[j], vals[j], max as nat),
            made(a, up, built@, max as nat, x, e, k as int),
        decreases cs@.len() - k,
    {
        let c = cs[k];
        assert(ids(cs@)[k as int] == c);
        let ghost b0 = built@;
        assert(cell_ok(b0[c as int], table_value(tview(a, c as int)), max as nat));
        assert(vals[k as int] == table_value(ts[k as int]));
        let y = take(built, c);
        cells.push(y);
        assert forall|d: int| x < d < a.len() && left(up[d], x, e, k + 1) implies cell_ok(#[trigger] built@[d], table_value(tview(a, d)), max as nat) by {
            assert(d != c);
            assert(built@[d] == b0[d]);
        }
        k += 1;
    }
    proof {
        assert forall|d: int| x < d < a.len() && left(up[d], x, e + 1, 0) implies cell_ok(#[trigger] built@[d], table_value(tview(a, d)), max as nat) by {
            assert(left(up[d], x, e, k as int));
        }
    }
    let (r, Ghost(c)) = array_of(cells, max, Ghost(vals));
    (r, Ghost(c + 2 * cs@.len()))
}

/// The value of an entry of the table at `x`.
fn item_cell(
    it: ItemX,
    built: &mut Vec<Cell>,
    max: usize,
    Ghost(a): Ghost<Seq<NodeV>>,
    Ghost(up): Ghost<Seq<Up>>,
    Ghost(x): Ghost<int>,
    Ghost(e): Ghost<int>,
) -> (r: (Cell, Ghost<nat>))
    requires
        wf(a, up),
        0 <= x < a.len(),
        0 <= e < a[x].entries.len(),
        a[x].entries[e].item == item_view(it),
        match it {
            ItemX::Value(c, v) => cell_ok(c, v@, max as nat),
            _ => true,
        },
        made(a, up, old(built)@, max as nat, x, e, 0),
    ensures
        made(a, up, final(built)@, max as nat, x, e + 1, 0),
        cell_ok(r.0, item_value(iview(a, x, a[x].entries[e].item)), max as nat),
        r.1@ <= 4 * entry_size(a[x].entries[e]),
{
    let ghost b0 = built@;
    assert(item_ok(up, x, e, item_view(it)));
    match it {
        ItemX::Value(c, _) => {
            assert forall|d: int| x < d < a.len() && left(up[d], x, e + 1, 0) implies cell_ok(#[trigger] built@[d], table_value(tview(a, d)), max as nat) by {
                assert(left(up[d], x, e, 0));
            }
            (c, Ghost(1))
        },
        ItemX::Tab(c) => {
            assert(cell_ok(b0[c as int], table_value(tview(a, c as int)), max as nat));
            let y = take(built, c);
            assert forall|d: int| x < d < a.len() && left(up[d], x, e + 1, 0) implies cell_ok(#[trigger] built@[d], table_value(tview(a, d)), max as nat) by {
                assert(left(up[d], x, e, 0));
                assert(d != c);
                assert(built@[d] == b0[d]);
            }
            (y, Ghost(1))
        },
        ItemX::Tabs(cs) => array_of_tables(&cs, built, max, Ghost(a), Ghost(up), Ghost(x), Ghost(e)),
    }
}

/// The value of the table at `x`.
#[allow(clippy::too_many_arguments)]
fn table_cell(
    t: TableX,
    built: &mut Vec<Cell>,
    names: &[Vec<u32>],
    max: usize,
    Ghost(ranks): Ghost<Seq<usize>>,
    Ghost(a): Ghost<Seq<NodeV>>,
    Ghost(up): Ghost<Seq<Up>>,
    Ghost(x): Ghost<int>,
) -> (r: (Cell, Ghost<nat>))
    requires
        wf(a, up),
        0 <= x < a.len(),
        a[x] == table_view(names@, t),
        table_ok(t, names@, ranks, max as nat),
        made(a, up, old(built)@, max as nat, x, 0, 0),
    ensures
        final(built)@.len() == a.len(),
        forall|c: int| x < c < a.len() && up[c].table < x ==> cell_ok(#[trigger] final(built)@[c], table_value(tview(a, c)), max as nat),
        cell_ok(r.0, table_value(tview(a, x)), max as nat),
        r.1@ <= 8 * entries_size(a[x].entries) + 1,
{
    let ghost es = tview(a, x).entries;
    let ghost all = members(es);
    if max == 0 {
        assert(depth(table_value(tview(a, x))) == 1 + members_depth(all));
        assert forall|c: int| x < c < a.len() && up[c].table < x implies cell_ok(#[trigger] built@[c], table_value(tview(a, c)), max as nat) by {
            assert(left(up[c], x, 0, 0));
        }
        return (Cell::Deep, Ghost(1));
    }
    let ghost t0 = t.entries@;
    let mut entries = t.entries;
    let mut ms: Vec<MemberX> = Vec::new();
    let mut d: usize = 0;
    let mut e: usize = 0;
    let ghost mut cost: nat = 1;
    assert(es.subrange(0, 0) =~= Seq::empty());
    assert(a[x].entries.subrange(0, 0) =~= Seq::empty());
    while e < entries.len()
        invariant
            wf(a, up),
            0 <= x < a.len(),
            a[x].entries == entry_views(names@, t0),
            es == tview(a, x).entries,
            es.len() == t0.len(),
            all == members(es),
            entries@.len() == t0.len(),
            forall|j: int| e <= j < t0.len() ==> #[trigger] entries@[j] == t0[j],
            t0 == t.entries@,
            table_ok(t, names@, ranks, max as nat),
            e <= t0.len(),
            made(a, up, built@, max as nat, x, e as int, 0),
            member_views(ms@) == members(es.subrange(0, e as int)),
            members_depth(members(es.subrange(0, e as int))) == d,
            d < max,
            cost <= 8 * entries_size(a[x].entries.subrange(0, e as int)) + 1,
        decreases t0.len() - e,
    {
        let ghost name = es[e as int].name;
        let ghost v = item_value(es[e as int].item);
        proof {
            assert(entry_ok(t.entries@[e as int], t.tree@[e as int], names@, ranks, max as nat));
            assert(a[x].entries[e as int] == entry_view(names@, t0[e as int]));
            lemma_members_at(es, e as int);
            lemma_members_depth_at(all, e as int);
            assert(es.subrange(0, e + 1) =~= es.subrange(0, e as int).push(es[e as int]));
            lemma_members_push(es.subrange(0, e as int), es[e as int]);
            lemma_members_depth_push(members(es.subrange(0, e as int)), Member { name, value: v });
            assert(a[x].entries.subrange(0, e + 1) =~= a[x].entries.subrange(0, e as int).push(a[x].entries[e as int]));
            lemma_entries_size_push(a[x].entries.subrange(0, e as int), a[x].entries[e as int]);
            lemma_entries_size_part(a[x].entries, e + 1);
        }
        let mut y = EntryX { name: 0, item: ItemX::Tab(0) };
        entries.set_and_swap(e, &mut y);
        assert(y == t0[e as int]);
        let (c, Ghost(c1)) = item_cell(y.item, built, max, Ghost(a), Ghost(up), Ghost(x), Ghost(e as int));
        let (xv, dx) = match c {
            Cell::Good(xv, dx) if dx < max => (xv, dx),
            _ => {
                proof {
                    lemma_done(a, up, built@, max as nat, x, e + 1);
                }
                return (Cell::Deep, Ghost(cost + c1 + 1));
            },
        };
        let (name_x, Ghost(c2)) = copy(&names[y.name]);
        let m = MemberX { name: name_x, value: xv };
        proof {
            lemma_member_views_push(ms@, m);
            cost = cost + c1 + c2 + 2;
        }
        ms.push(m);
        if dx > d {
            d = dx;
        }
        e += 1;
    }
    proof {
        assert(es.subrange(0, e as int) =~= es);
        assert(a[x].entries.subrange(0, e as int) =~= a[x].entries);
        lemma_done(a, up, built@, max as nat, x, e as int);
    }
    (Cell::Good(ValueX::Table(ms), d + 1), Ghost(cost))
}

proof fn lemma_done(a: Seq<NodeV>, up: Seq<Up>, built: Seq<Cell>, max: nat, x: int, e: int)
    requires
        made(a, up, built, max, x, e, 0),
    ensures
        forall|c: int| x < c < a.len() && up[c].table < x ==> cell_ok(#[trigger] built[c], table_value(tview(a, c)), max),
{
    assert forall|c: int| x < c < a.len() && up[c].table < x implies cell_ok(#[trigger] built[c], table_value(tview(a, c)), max) by {
        assert(left(up[c], x, e, 0));
    }
}

/// The value of every table, and so the first.
pub fn build(st: Store, names: &[Vec<u32>], max: usize, Ghost(ranks): Ghost<Seq<usize>>) -> (r: (Cell, Ghost<nat>))
    requires
        store_ok(st, names@, ranks, max as nat),
    ensures
        cell_ok(r.0, table_value(root(st, names@)), max as nat),
        r.1@ <= 8 * store_size(st, names@),
{
    let ghost ts = st.tables@;
    let ghost a = tables_view(names@, ts);
    let ghost up = st.up@;
    let mut tables = st.tables;
    let mut built: Vec<Cell> = Vec::new();
    let mut i: usize = 0;
    while i < tables.len()
        invariant
            i <= tables@.len(),
            built@.len() == i,
        decreases tables@.len() - i,
    {
        built.push(Cell::Deep);
        i += 1;
    }
    let ghost n = ts.len();
    let ghost mut cost: nat = 2 * n;
    assert(ts.subrange(0, n as int) =~= ts);
    assert(a.subrange(0, n as int) =~= a);
    while tables.len() > 1
        invariant
            ts == st.tables@,
            a == tables_view(names@, ts),
            up == st.up@,
            n == ts.len(),
            store_ok(st, names@, ranks, max as nat),
            1 <= tables@.len() <= n,
            tables@ == ts.subrange(0, tables@.len() as int),
            built@.len() == n,
            forall|c: int| tables@.len() <= c < n && up[c].table < tables@.len() ==> cell_ok(#[trigger] built@[c], table_value(tview(a, c)), max as nat),
            cost + 8 * tables_size(a.subrange(0, tables@.len() as int)) <= 8 * tables_size(a) + 2 * n - 20 * (n - tables@.len()),
        decreases tables@.len(),
    {
        let ghost x = tables@.len() - 1;
        if let Some(t) = tables.pop() {
            proof {
                assert(t == ts[x]);
                assert(table_ok(ts[x], names@, ranks, max as nat));
                assert(node_ok(up, x, a[x]));
                assert(a.subrange(0, x + 1) =~= a.subrange(0, x).push(a[x]));
                lemma_tables_size_push(a.subrange(0, x), a[x]);
            }
            let (c, Ghost(c1)) = table_cell(t, &mut built, names, max, Ghost(ranks), Ghost(a), Ghost(up), Ghost(x));
            let ghost b = built@;
            built.set(tables.len(), c);
            proof {
                assert forall|c: int| x <= c < n && up[c].table < x implies cell_ok(#[trigger] built@[c], table_value(tview(a, c)), max as nat) by {
                    if c > x {
                        assert(built@[c] == b[c]);
                    }
                }
                cost = cost + c1 + 2;
            }
        }
    }
    match tables.pop() {
        Some(t) => {
            proof {
                assert(t == ts[0]);
                assert(table_ok(ts[0], names@, ranks, max as nat));
                assert(a.subrange(0, 1) =~= a.subrange(0, 0).push(a[0]));
                lemma_tables_size_push(a.subrange(0, 0), a[0]);
                assert forall|c: int| 0 < c < n && left(up[c], 0, 0, 0) implies cell_ok(#[trigger] built@[c], table_value(tview(a, c)), max as nat) by {
                    if up[c].table < 1 {
                    }
                }
            }
            let (c, Ghost(c1)) = table_cell(t, &mut built, names, max, Ghost(ranks), Ghost(a), Ghost(up), Ghost(0int));
            (c, Ghost(cost + c1 + 1))
        },
        None => (Cell::Deep, Ghost(cost)),
    }
}

} // verus!
