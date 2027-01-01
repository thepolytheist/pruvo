//! Builds the item that a well-formed input is. It recurses once for each level of nesting, which the
//! caller has checked to be within the depth limit.

#[cfg(verus_only)]
use crate::interp::bytes::*;
#[cfg(verus_only)]
use crate::interp::lists::*;
#[cfg(verus_only)]
use crate::interp::read::*;
use crate::interp::result::*;
use crate::interp::scan::argument;
use crate::item::*;
#[cfg(verus_only)]
use crate::read::*;
use vstd::prelude::*;

verus! {

/// The bytes from `i` to `j`.
fn copy(x: &[u8], i: usize, j: usize) -> (r: Vec<u8>)
    requires
        i <= j <= x@.len(),
    ensures
        r@ == x@.subrange(i as int, j as int),
{
    let mut r = Vec::new();
    let mut k = i;
    while k < j
        invariant
            i <= k <= j <= x@.len(),
            r@ =~= x@.subrange(i as int, k as int),
        decreases j - k,
    {
        r.push(x[k]);
        k += 1;
    }
    r
}

/// The string at `i`, which is well-formed.
fn build_chunk(x: &[u8], i: usize) -> (r: (ChunkX, usize))
    requires
        i < x@.len(),
        info(x@[i as int]) < 28,
        read_chunk(x@, i as int) is Ok,
    ensures
        read_chunk(x@, i as int)->Ok_0 == (chunk_view(r.0), r.1 as int),
        i < r.1 <= x@.len(),
{
    match argument(x, i) {
        Ok(a) => {
            assert(a.end + a.value <= x.len());
            let end = a.end + a.value as usize;
            let data = copy(x, a.end, end);
            (ChunkX { width: a.width, data }, end)
        },
        Err(_) => (ChunkX { width: Width::Direct, data: Vec::new() }, i),
    }
}

fn build_chunks(x: &[u8], i: usize, Ghost(m): Ghost<int>) -> (r: (Vec<ChunkX>, usize))
    requires
        i <= x@.len(),
        read_chunks(x@, i as int, m) is Ok,
    ensures
        read_chunks(x@, i as int, m)->Ok_0 == (chunk_views(r.0@), r.1 as int),
        r.1 <= x@.len(),
{
    let ghost (all, end) = read_chunks(x@, i as int, m)->Ok_0;
    let mut cs: Vec<ChunkX> = Vec::new();
    let mut j = i;
    proof {
        assert(chunk_views(cs@) + all =~= all);
        lemma_read_chunks_end(x@, i as int, m);
    }
    while x[j] != 0xFF
        invariant
            j < x@.len(),
            read_chunks(x@, j as int, m) is Ok,
            read_chunks(x@, j as int, m)->Ok_0.1 == end,
            chunk_views(cs@) + read_chunks(x@, j as int, m)->Ok_0.0 =~= all,
        decreases x@.len() - j,
    {
        proof {
            lemma_initial_back(x@[j as int]);
        }
        let ghost rest = read_chunks(x@, j as int, m)->Ok_0.0;
        let ghost done = cs@;
        let (c, k) = build_chunk(x, j);
        cs.push(c);
        proof {
            lemma_read_chunks_end(x@, k as int, m);
            let more = read_chunks(x@, k as int, m)->Ok_0.0;
            assert(rest == seq![chunk_view(c)] + more);
            assert(chunk_views(cs@) =~= chunk_views(done).push(chunk_view(c)));
        }
        j = k;
    }
    assert(read_chunks(x@, j as int, m)->Ok_0.0 =~= Seq::empty());
    assert(chunk_views(cs@) =~= all);
    (cs, j + 1)
}

proof fn lemma_read_chunks_end(x: Seq<u8>, i: int, m: int)
    requires
        0 <= i,
        read_chunks(x, i, m) is Ok,
    ensures
        i < x.len(),
{
}

fn build_str(x: &[u8], i: usize) -> (r: (StrX, usize))
    requires
        i < x@.len(),
        !(28 <= info(x@[i as int]) <= 30),
        read_str(x@, i as int, major(x@[i as int])) is Ok,
    ensures
        read_str(x@, i as int, major(x@[i as int]))->Ok_0 == (str_view(r.0), r.1 as int),
        r.1 <= x@.len(),
{
    if x[i] % 32 == 31 {
        let (cs, j) = build_chunks(x, i + 1, Ghost(major(x@[i as int])));
        (StrX::Indefinite(cs), j)
    } else {
        let (c, j) = build_chunk(x, i);
        (StrX::Definite(c), j)
    }
}

/// The item at `i`, which is well-formed and nests no deeper than `max_depth`.
pub fn build_item(x: &[u8], i: usize, max_depth: usize) -> (r: (ItemX, usize))
    requires
        i < x@.len(),
        read_item(x@, i as int) is Ok,
        depth(read_item(x@, i as int)->Ok_0.0) <= max_depth,
    ensures
        read_item(x@, i as int)->Ok_0 == (view(r.0), r.1 as int),
        i < r.1 <= x@.len(),
    decreases max_depth, 0nat, 0nat,
{
    let b = x[i];
    proof {
        lemma_initial_back(b);
        lemma_read_item_sound(x@, i as int);
    }
    let (m, ai) = (b / 32, b % 32);
    if m == 2 {
        let (s, j) = build_str(x, i);
        return (ItemX::Bytes(s), j);
    }
    if m == 3 {
        let (s, j) = build_str(x, i);
        return (ItemX::Text(s), j);
    }
    if ai == 31 {
        let (ts, j) = build_until_break(x, i + 1, m == 5, max_depth - 1);
        return if m == 4 {
            (ItemX::Array(Length::Indefinite, ts), j)
        } else {
            (ItemX::Map(Length::Indefinite, ts), j)
        };
    }
    let a = match argument(x, i) {
        Ok(a) => a,
        Err(_) => {
            return (ItemX::Simple(0), i);
        },
    };
    if m == 0 {
        (ItemX::Unsigned(a.width, a.value), a.end)
    } else if m == 1 {
        (ItemX::Negative(a.width, a.value), a.end)
    } else if m == 4 {
        let (ts, j) = build_items(x, a.end, a.value as u128, max_depth - 1);
        (ItemX::Array(Length::Definite(a.width), ts), j)
    } else if m == 5 {
        let (ts, j) = build_items(x, a.end, 2 * a.value as u128, max_depth - 1);
        (ItemX::Map(Length::Definite(a.width), ts), j)
    } else if m == 6 {
        proof {
            lemma_read_item_sound(x@, a.end as int);
        }
        let (t, j) = build_item(x, a.end, max_depth - 1);
        (ItemX::Tag(a.width, a.value, Box::new(t)), j)
    } else {
        match a.width {
            Width::Direct | Width::One => (ItemX::Simple(a.value as u8), a.end),
            Width::Two => (ItemX::Half(a.value as u16), a.end),
            Width::Four => (ItemX::Single(a.value as u32), a.end),
            Width::Eight => (ItemX::Double(a.value), a.end),
        }
    }
}

/// `ts` is `done` and then `rest`, and `t` is the first of `rest`.
proof fn lemma_push(done: Seq<ItemX>, t: ItemX, rest: Seq<Item>, more: Seq<Item>, d: nat)
    requires
        rest == seq![view(t)] + more,
    ensures
        views(done.push(t)) + more =~= views(done) + rest,
        depth_all(rest) <= d ==> depth(view(t)) <= d && depth_all(more) <= d,
{
    lemma_views(done);
    lemma_views(done.push(t));
    assert(rest.drop_first() =~= more);
}

proof fn lemma_split(rest: Seq<Item>, t: Item, more: Seq<Item>, d: nat)
    requires
        rest == seq![t] + more,
        depth_all(rest) <= d,
    ensures
        depth(t) <= d,
        depth_all(more) <= d,
{
    assert(rest.drop_first() =~= more);
}

fn build_items(x: &[u8], i: usize, n: u128, max_depth: usize) -> (r: (Vec<ItemX>, usize))
    requires
        i <= x@.len(),
        read_items(x@, i as int, n as nat) is Ok,
        depth_all(read_items(x@, i as int, n as nat)->Ok_0.0) <= max_depth,
    ensures
        read_items(x@, i as int, n as nat)->Ok_0 == (views(r.0@), r.1 as int),
        r.1 <= x@.len(),
    decreases max_depth, 1nat, 0nat,
{
    let ghost (all, end) = read_items(x@, i as int, n as nat)->Ok_0;
    let mut ts: Vec<ItemX> = Vec::new();
    let mut j = i;
    let mut left = n;
    assert(views(ts@) + all =~= all);
    while left > 0
        invariant
            j <= x@.len(),
            read_items(x@, j as int, left as nat) is Ok,
            read_items(x@, j as int, left as nat)->Ok_0.1 == end,
            views(ts@) + read_items(x@, j as int, left as nat)->Ok_0.0 =~= all,
            depth_all(read_items(x@, j as int, left as nat)->Ok_0.0) <= max_depth,
        decreases left,
    {
        let ghost rest = read_items(x@, j as int, left as nat)->Ok_0.0;
        proof {
            lemma_read_item_sound(x@, j as int);
            let (t, k) = read_item(x@, j as int)->Ok_0;
            lemma_split(rest, t, read_items(x@, k, (left - 1) as nat)->Ok_0.0, max_depth as nat);
        }
        let (t, k) = build_item(x, j, max_depth);
        proof {
            lemma_push(ts@, t, rest, read_items(x@, k as int, (left - 1) as nat)->Ok_0.0, max_depth as nat);
        }
        ts.push(t);
        j = k;
        left -= 1;
    }
    assert(views(ts@) =~= all);
    (ts, j)
}

fn build_until_break(x: &[u8], i: usize, map: bool, max_depth: usize) -> (r: (Vec<ItemX>, usize))
    requires
        i <= x@.len(),
        read_until_break(x@, i as int, map, false) is Ok,
        depth_all(read_until_break(x@, i as int, map, false)->Ok_0.0) <= max_depth,
    ensures
        read_until_break(x@, i as int, map, false)->Ok_0 == (views(r.0@), r.1 as int),
        r.1 <= x@.len(),
    decreases max_depth, 1nat, 0nat,
{
    let ghost (all, end) = read_until_break(x@, i as int, map, false)->Ok_0;
    let mut ts: Vec<ItemX> = Vec::new();
    let mut j = i;
    let mut due = false;
    proof {
        assert(views(ts@) + all =~= all);
        lemma_read_until_sound(x@, i as int, map, false);
    }
    while x[j] != 0xFF || due
        invariant
            j < x@.len(),
            due ==> map,
            read_until_break(x@, j as int, map, due) is Ok,
            read_until_break(x@, j as int, map, due)->Ok_0.1 == end,
            views(ts@) + read_until_break(x@, j as int, map, due)->Ok_0.0 =~= all,
            depth_all(read_until_break(x@, j as int, map, due)->Ok_0.0) <= max_depth,
        decreases x@.len() - j,
    {
        let ghost rest = read_until_break(x@, j as int, map, due)->Ok_0.0;
        proof {
            lemma_read_item_sound(x@, j as int);
            let (t, k) = read_item(x@, j as int)->Ok_0;
            lemma_split(rest, t, read_until_break(x@, k, map, map && !due)->Ok_0.0, max_depth as nat);
        }
        let (t, k) = build_item(x, j, max_depth);
        proof {
            lemma_read_until_sound(x@, k as int, map, map && !due);
            lemma_push(
                ts@,
                t,
                rest,
                read_until_break(x@, k as int, map, map && !due)->Ok_0.0,
                max_depth as nat,
            );
        }
        ts.push(t);
        j = k;
        due = map && !due;
    }
    assert(views(ts@) =~= all);
    (ts, j + 1)
}

} // verus!
