//! Values one element at a time, and [`array_of`], which makes an array of values already read.

use crate::result::ValueX;
#[cfg(verus_only)]
use crate::result::{MemberX, member_views, view, views};
use crate::store::Cell;
#[cfg(verus_only)]
use crate::store::cell_ok;
use pruvo_toml_spec::table::Value;
#[cfg(verus_only)]
use pruvo_toml_spec::table::{
    Entry, Member, Table, depth, item_value, members, members_depth, table_value, tables_values,
    values_depth,
};
use vstd::prelude::*;

verus! {

/// `views` of one more value.
pub proof fn lemma_views_push(xs: Seq<ValueX>, x: ValueX)
    ensures
        views(xs.push(x)) == views(xs).push(view(x)),
    decreases xs.len(),
{
    let all = xs.push(x);
    if xs.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(views(all.drop_first()) =~= Seq::empty());
        assert(views(all) =~= views(xs).push(view(x)));
    } else {
        assert(all.drop_first() =~= xs.drop_first().push(x));
        lemma_views_push(xs.drop_first(), x);
        assert(views(all) =~= views(xs).push(view(x)));
    }
}

/// `member_views` of one more member.
pub proof fn lemma_member_views_push(xs: Seq<MemberX>, x: MemberX)
    ensures
        member_views(xs.push(x)) == member_views(xs).push(Member { name: x.name@, value: view(x.value) }),
    decreases xs.len(),
{
    let all = xs.push(x);
    let y = Member { name: x.name@, value: view(x.value) };
    if xs.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(member_views(all.drop_first()) =~= Seq::empty());
        assert(member_views(all) =~= member_views(xs).push(y));
    } else {
        assert(all.drop_first() =~= xs.drop_first().push(x));
        lemma_member_views_push(xs.drop_first(), x);
        assert(member_views(all) =~= member_views(xs).push(y));
    }
}

/// The depth of values with one more.
pub proof fn lemma_values_depth_push(vs: Seq<Value>, v: Value)
    ensures
        values_depth(vs.push(v)) == if values_depth(vs) >= depth(v) {
            values_depth(vs)
        } else {
            depth(v)
        },
    decreases vs.len(),
{
    let all = vs.push(v);
    if vs.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(all[0] == v);
        assert(values_depth(all.drop_first()) == 0);
    } else {
        assert(all.drop_first() =~= vs.drop_first().push(v));
        assert(all[0] == vs[0]);
        lemma_values_depth_push(vs.drop_first(), v);
    }
}

/// The depth of members with one more.
pub proof fn lemma_members_depth_push(ms: Seq<Member>, m: Member)
    ensures
        members_depth(ms.push(m)) == if members_depth(ms) >= depth(m.value) {
            members_depth(ms)
        } else {
            depth(m.value)
        },
    decreases ms.len(),
{
    let all = ms.push(m);
    if ms.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(all[0] == m);
        assert(members_depth(all.drop_first()) == 0);
    } else {
        assert(all.drop_first() =~= ms.drop_first().push(m));
        assert(all[0] == ms[0]);
        lemma_members_depth_push(ms.drop_first(), m);
    }
}

/// The members of one more entry.
pub proof fn lemma_members_push(es: Seq<Entry>, e: Entry)
    ensures
        members(es.push(e)) == members(es).push(Member { name: e.name, value: item_value(e.item) }),
    decreases es.len(),
{
    let all = es.push(e);
    let y = Member { name: e.name, value: item_value(e.item) };
    if es.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(members(all.drop_first()) =~= Seq::empty());
        assert(members(all) =~= members(es).push(y));
    } else {
        assert(all.drop_first() =~= es.drop_first().push(e));
        lemma_members_push(es.drop_first(), e);
        assert(members(all) =~= members(es).push(y));
    }
}

/// The members of entries, entry by entry.
pub proof fn lemma_members_at(es: Seq<Entry>, i: int)
    requires
        0 <= i < es.len(),
    ensures
        members(es).len() == es.len(),
        members(es)[i] == (Member { name: es[i].name, value: item_value(es[i].item) }),
    decreases es.len(),
{
    let rest = es.drop_first();
    if rest.len() > 0 {
        lemma_members_at(rest, if i > 0 { i - 1 } else { 0 });
        if i > 0 {
            assert(rest[i - 1] == es[i]);
        }
    } else {
        assert(members(rest).len() == 0);
    }
}

/// The values of tables, table by table.
pub proof fn lemma_tables_values(ts: Seq<Table>)
    ensures
        tables_values(ts) == ts.map_values(|t: Table| table_value(t)),
    decreases ts.len(),
{
    if ts.len() > 0 {
        lemma_tables_values(ts.drop_first());
    }
    assert(tables_values(ts) =~= ts.map_values(|t: Table| table_value(t)));
}

/// No value is deeper than all of them.
pub proof fn lemma_values_depth_at(vs: Seq<Value>, i: int)
    requires
        0 <= i < vs.len(),
    ensures
        depth(vs[i]) <= values_depth(vs),
    decreases vs.len(),
{
    if i > 0 {
        assert(vs.drop_first()[i - 1] == vs[i]);
        lemma_values_depth_at(vs.drop_first(), i - 1);
    }
}

pub proof fn lemma_members_depth_at(ms: Seq<Member>, i: int)
    requires
        0 <= i < ms.len(),
    ensures
        depth(ms[i].value) <= members_depth(ms),
    decreases ms.len(),
{
    if i > 0 {
        assert(ms.drop_first()[i - 1] == ms[i]);
        lemma_members_depth_at(ms.drop_first(), i - 1);
    }
}

/// The array of the values in `cells`.
pub fn array_of(cells: Vec<Cell>, max: usize, Ghost(vals): Ghost<Seq<Value>>) -> (r: (Cell, Ghost<nat>))
    requires
        cells@.len() == vals.len(),
        forall|i: int| 0 <= i < vals.len() ==> cell_ok(#[trigger] cells@[i], vals[i], max as nat),
    ensures
        cell_ok(r.0, Value::Array(vals), max as nat),
        r.1@ <= 2 * vals.len() + 1,
{
    if max == 0 {
        return (Cell::Deep, Ghost(1));
    }
    let mut cells = cells;
    let mut xs: Vec<ValueX> = Vec::new();
    let mut d: usize = 0;
    let mut i: usize = 0;
    assert(vals.subrange(0, 0) =~= Seq::empty());
    while i < cells.len()
        invariant
            i <= cells@.len() == vals.len(),
            forall|j: int| i <= j < vals.len() ==> cell_ok(#[trigger] cells@[j], vals[j], max as nat),
            views(xs@) == vals.subrange(0, i as int),
            values_depth(vals.subrange(0, i as int)) == d,
            d < max,
        decreases vals.len() - i,
    {
        let mut c = Cell::Deep;
        cells.set_and_swap(i, &mut c);
        proof {
            let v = vals[i as int];
            lemma_values_depth_at(vals, i as int);
            assert(vals.subrange(0, i + 1) =~= vals.subrange(0, i as int).push(v));
            lemma_values_depth_push(vals.subrange(0, i as int), v);
        }
        match c {
            Cell::Deep => {
                return (Cell::Deep, Ghost((2 * i + 1) as nat));
            },
            Cell::Good(x, dx) => {
                if dx >= max {
                    return (Cell::Deep, Ghost((2 * i + 1) as nat));
                }
                proof {
                    lemma_views_push(xs@, x);
                }
                xs.push(x);
                if dx > d {
                    d = dx;
                }
            },
        }
        i += 1;
    }
    proof {
        assert(vals.subrange(0, i as int) =~= vals);
    }
    (Cell::Good(ValueX::Array(xs), d + 1), Ghost((2 * i + 1) as nat))
}

} // verus!
