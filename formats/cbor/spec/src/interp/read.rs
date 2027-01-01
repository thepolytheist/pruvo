//! Reading and writing agree: `read_item` gives an item exactly where the bytes that `write` gives for
//! it are. So an input has at most one item, and no well-formed input starts with another.

#[cfg(verus_only)]
use crate::interp::bytes::*;
#[cfg(verus_only)]
use crate::item::*;
#[cfg(verus_only)]
use crate::outcome::*;
#[cfg(verus_only)]
use crate::read::*;
#[cfg(verus_only)]
use crate::rules::Rule;
use vstd::prelude::*;

verus! {

// --- What is read is what is written there ----------------------------------------------------------

proof fn lemma_read_chunk_sound(x: Seq<u8>, i: int)
    requires
        0 <= i < x.len(),
        info(x[i]) < 28,
        read_chunk(x, i) is Ok,
    ensures
        ({
            let (c, j) = read_chunk(x, i)->Ok_0;
            chunk_ok(c) && i < j <= x.len() && at(x, i, write_chunk(major(x[i]), c)) && j == i + write_chunk(
                major(x[i]),
                c,
            ).len()
        }),
{
    lemma_head_of_argument(x, i);
    let a = read_argument(x, i)->Ok_0;
    let (c, j) = read_chunk(x, i)->Ok_0;
    lemma_at_add(x, i, head(major(x[i]), a.width, a.value), c.data);
}

proof fn lemma_read_chunks_sound(x: Seq<u8>, i: int, m: int)
    requires
        0 <= i,
        read_chunks(x, i, m) is Ok,
    ensures
        ({
            let (cs, j) = read_chunks(x, i, m)->Ok_0;
            &&& forall|k: int| 0 <= k < cs.len() ==> chunk_ok(#[trigger] cs[k])
            &&& i < j <= x.len()
            &&& at(x, i, write_chunks(m, cs) + break_code())
            &&& j == i + (write_chunks(m, cs) + break_code()).len()
        }),
    decreases x.len() - i,
{
    let (cs, j) = read_chunks(x, i, m)->Ok_0;
    lemma_initial_back(x[i]);
    if x[i] == 0xFF {
        lemma_at_one(x, i, 0xFF);
        assert(write_chunks(m, cs) + break_code() =~= seq![0xFFu8]);
    } else {
        lemma_read_chunk_sound(x, i);
        let (c, k) = read_chunk(x, i)->Ok_0;
        lemma_read_chunks_sound(x, k, m);
        let (ds, _) = read_chunks(x, k, m)->Ok_0;
        assert(cs.drop_first() =~= ds);
        lemma_at_add(x, i, write_chunk(m, c), write_chunks(m, ds) + break_code());
        assert(write_chunks(m, cs) + break_code() =~= write_chunk(m, c) + (write_chunks(m, ds) + break_code()));
        assert forall|n: int| 0 <= n < cs.len() implies chunk_ok(#[trigger] cs[n]) by {
            if n > 0 {
                assert(cs[n] == ds[n - 1]);
            }
        }
    }
}

proof fn lemma_read_str_sound(x: Seq<u8>, i: int)
    requires
        0 <= i < x.len(),
        !(28 <= info(x[i]) <= 30),
        read_str(x, i, major(x[i])) is Ok,
    ensures
        ({
            let m = major(x[i]);
            let (s, j) = read_str(x, i, m)->Ok_0;
            str_ok(s) && i < j <= x.len() && at(x, i, write_str(m, s)) && j == i + write_str(m, s).len()
        }),
{
    let m = major(x[i]);
    lemma_initial_back(x[i]);
    if info(x[i]) == 31 {
        lemma_read_chunks_sound(x, i + 1, m);
        let (cs, j) = read_chunks(x, i + 1, m)->Ok_0;
        lemma_at_one(x, i, x[i]);
        lemma_at_add(x, i, indefinite_head(m), write_chunks(m, cs) + break_code());
        assert(write_str(m, Str::Indefinite(cs)) =~= indefinite_head(m) + (write_chunks(m, cs) + break_code()));
    } else {
        lemma_read_chunk_sound(x, i);
    }
}

pub proof fn lemma_read_item_sound(x: Seq<u8>, i: int)
    requires
        0 <= i,
        read_item(x, i) is Ok,
    ensures
        ({
            let (t, j) = read_item(x, i)->Ok_0;
            item_ok(t) && i < j <= x.len() && at(x, i, write(t)) && j == i + write(t).len()
        }),
    decreases x.len() - i, 0nat,
{
    let b = x[i];
    let (t, j) = read_item(x, i)->Ok_0;
    lemma_initial_back(b);
    if major(b) == 2 || major(b) == 3 {
        lemma_read_str_sound(x, i);
    } else if info(b) == 31 {
        lemma_read_until_sound(x, i + 1, major(b) == 5, false);
        let (ts, _) = read_until_break(x, i + 1, major(b) == 5, false)->Ok_0;
        lemma_at_one(x, i, b);
        lemma_at_add(x, i, indefinite_head(major(b)), write_all(ts) + break_code());
        assert(write(t) =~= indefinite_head(major(b)) + (write_all(ts) + break_code()));
    } else {
        lemma_head_of_argument(x, i);
        let a = read_argument(x, i)->Ok_0;
        let h = head(major(b), a.width, a.value);
        if major(b) == 4 || major(b) == 5 {
            let n = if major(b) == 4 {
                a.value
            } else {
                2 * a.value
            };
            lemma_read_items_sound(x, a.end, n);
            let (ts, _) = read_items(x, a.end, n)->Ok_0;
            lemma_at_add(x, i, h, write_all(ts));
        } else if major(b) == 6 {
            lemma_read_item_sound(x, a.end);
            let (u, _) = read_item(x, a.end)->Ok_0;
            lemma_at_add(x, i, h, write(u));
        }
    }
}

pub proof fn lemma_read_items_sound(x: Seq<u8>, i: int, n: nat)
    requires
        0 <= i <= x.len(),
        read_items(x, i, n) is Ok,
    ensures
        ({
            let (ts, j) = read_items(x, i, n)->Ok_0;
            all_ok(ts) && ts.len() == n && i <= j <= x.len() && at(x, i, write_all(ts)) && j == i + write_all(
                ts,
            ).len()
        }),
    decreases x.len() - i, 1nat,
{
    if n > 0 {
        lemma_read_item_sound(x, i);
        let (t, j) = read_item(x, i)->Ok_0;
        lemma_read_items_sound(x, j, (n - 1) as nat);
        let (us, _) = read_items(x, j, (n - 1) as nat)->Ok_0;
        let (ts, _) = read_items(x, i, n)->Ok_0;
        assert(ts.drop_first() =~= us);
        lemma_at_add(x, i, write(t), write_all(us));
    }
}

pub proof fn lemma_read_until_sound(x: Seq<u8>, i: int, map: bool, due: bool)
    requires
        0 <= i,
        due ==> map,
        read_until_break(x, i, map, due) is Ok,
    ensures
        ({
            let (ts, j) = read_until_break(x, i, map, due)->Ok_0;
            &&& all_ok(ts)
            &&& map ==> ts.len() % 2 == if due { 1int } else { 0int }
            &&& i < j <= x.len()
            &&& at(x, i, write_all(ts) + break_code())
            &&& j == i + (write_all(ts) + break_code()).len()
        }),
    decreases x.len() - i, 1nat,
{
    let (ts, k) = read_until_break(x, i, map, due)->Ok_0;
    if i < x.len() && x[i] == 0xFF && !due {
        lemma_at_one(x, i, 0xFF);
        assert(write_all(ts) + break_code() =~= seq![0xFFu8]);
    } else {
        lemma_read_item_sound(x, i);
        let (t, j) = read_item(x, i)->Ok_0;
        lemma_read_until_sound(x, j, map, map && !due);
        let (us, _) = read_until_break(x, j, map, map && !due)->Ok_0;
        assert(ts.drop_first() =~= us);
        lemma_at_add(x, i, write(t), write_all(us) + break_code());
        assert(write_all(ts) + break_code() =~= write(t) + (write_all(us) + break_code()));
    }
}

// --- What is written there is what is read ----------------------------------------------------------

proof fn lemma_read_chunk_complete(x: Seq<u8>, i: int, m: int, c: Chunk)
    requires
        0 <= m < 8,
        chunk_ok(c),
        at(x, i, write_chunk(m, c)),
    ensures
        0 <= i < x.len(),
        major(x[i]) == m,
        info(x[i]) < 28,
        write_chunk(m, c).len() > 0,
        read_chunk(x, i) == Ok::<(Chunk, int), Rule>((c, i + write_chunk(m, c).len())),
{
    let h = head(m, c.width, c.data.len());
    lemma_at_add(x, i, h, c.data);
    lemma_argument_of_head(x, i, m, c.width, c.data.len());
    assert(x.subrange(i + h.len(), i + h.len() + c.data.len()) =~= c.data);
}

proof fn lemma_read_chunks_complete(x: Seq<u8>, i: int, m: int, cs: Seq<Chunk>)
    requires
        m == 2 || m == 3,
        forall|k: int| 0 <= k < cs.len() ==> chunk_ok(#[trigger] cs[k]),
        at(x, i, write_chunks(m, cs) + break_code()),
    ensures
        read_chunks(x, i, m) == Ok::<(Seq<Chunk>, int), Rule>(
            (cs, i + (write_chunks(m, cs) + break_code()).len()),
        ),
    decreases cs.len(),
{
    if cs.len() == 0 {
        assert(write_chunks(m, cs) + break_code() =~= seq![0xFFu8]);
        lemma_at_one(x, i, 0xFF);
        assert(cs =~= Seq::empty());
    } else {
        let c = cs[0];
        let ds = cs.drop_first();
        assert(write_chunks(m, cs) + break_code() =~= write_chunk(m, c) + (write_chunks(m, ds) + break_code()));
        lemma_at_add(x, i, write_chunk(m, c), write_chunks(m, ds) + break_code());
        lemma_read_chunk_complete(x, i, m, c);
        lemma_initial_back(x[i]);
        assert forall|k: int| 0 <= k < ds.len() implies chunk_ok(#[trigger] ds[k]) by {
            assert(ds[k] == cs[k + 1]);
        }
        lemma_read_chunks_complete(x, i + write_chunk(m, c).len(), m, ds);
        assert(seq![c] + ds =~= cs);
    }
}

proof fn lemma_read_str_complete(x: Seq<u8>, i: int, m: int, s: Str)
    requires
        m == 2 || m == 3,
        str_ok(s),
        at(x, i, write_str(m, s)),
    ensures
        0 <= i < x.len(),
        major(x[i]) == m,
        !(28 <= info(x[i]) <= 30),
        read_str(x, i, m) == Ok::<(Str, int), Rule>((s, i + write_str(m, s).len())),
{
    match s {
        Str::Definite(c) => lemma_read_chunk_complete(x, i, m, c),
        Str::Indefinite(cs) => {
            lemma_initial(m, 31);
            let rest = write_chunks(m, cs) + break_code();
            assert(write_str(m, s) =~= indefinite_head(m) + rest);
            lemma_at_add(x, i, indefinite_head(m), rest);
            lemma_at_one(x, i, initial_byte(m, 31));
            lemma_read_chunks_complete(x, i + 1, m, cs);
        },
    }
}

/// An item that is a head only.
proof fn lemma_read_leaf_complete(x: Seq<u8>, i: int, t: Item)
    requires
        item_ok(t),
        at(x, i, write(t)),
        t is Unsigned || t is Negative || t is Simple || t is Half || t is Single || t is Double,
    ensures
        0 <= i < x.len(),
        x[i] != 0xFF,
        write(t).len() > 0,
        read_item(x, i) == Ok::<(Item, int), Rule>((t, i + write(t).len())),
{
    let (m, w, n) = match t {
        Item::Unsigned(w, n) => (0int, w, n as nat),
        Item::Negative(w, n) => (1, w, n as nat),
        Item::Simple(v) => (
            7,
            if v < 24 {
                Width::Direct
            } else {
                Width::One
            },
            v as nat,
        ),
        Item::Half(f) => (7, Width::Two, f as nat),
        Item::Single(f) => (7, Width::Four, f as nat),
        Item::Double(f) => (7, Width::Eight, f as nat),
        _ => (0, Width::Direct, 0),
    };
    lemma_argument_of_head(x, i, m, w, n);
}

/// The first byte of an item is not the "break", and there is one.
pub proof fn lemma_write_first(t: Item)
    requires
        item_ok(t),
    ensures
        write(t).len() > 0,
        write(t)[0] != 0xFF,
{
    let x = write(t);
    assert(at(x, 0, x));
    lemma_read_item_complete(x, 0, t);
}

pub proof fn lemma_read_item_complete(x: Seq<u8>, i: int, t: Item)
    requires
        item_ok(t),
        at(x, i, write(t)),
    ensures
        0 <= i < x.len(),
        x[i] != 0xFF,
        write(t).len() > 0,
        read_item(x, i) == Ok::<(Item, int), Rule>((t, i + write(t).len())),
    decreases t, 0nat,
{
    match t {
        Item::Bytes(s) => {
            lemma_read_str_complete(x, i, 2, s);
        },
        Item::Text(s) => {
            lemma_read_str_complete(x, i, 3, s);
        },
        Item::Array(l, ts) => {
            lemma_read_list_complete(x, i, false, l, ts);
        },
        Item::Map(l, ts) => {
            lemma_read_list_complete(x, i, true, l, ts);
        },
        Item::Tag(w, n, content) => {
            let h = head(6, w, n as nat);
            lemma_at_add(x, i, h, write(*content));
            lemma_argument_of_head(x, i, 6, w, n as nat);
            lemma_read_item_complete(x, i + h.len(), *content);
        },
        _ => lemma_read_leaf_complete(x, i, t),
    }
}

/// An array, or a `map`.
spec fn list(map: bool, l: Length, ts: Seq<Item>) -> Item {
    if map {
        Item::Map(l, ts)
    } else {
        Item::Array(l, ts)
    }
}

proof fn lemma_read_list_complete(x: Seq<u8>, i: int, map: bool, l: Length, ts: Seq<Item>)
    requires
        item_ok(list(map, l, ts)),
        at(x, i, write(list(map, l, ts))),
    ensures
        0 <= i < x.len(),
        x[i] != 0xFF,
        write(list(map, l, ts)).len() > 0,
        read_item(x, i) == Ok::<(Item, int), Rule>((list(map, l, ts), i + write(list(map, l, ts)).len())),
    decreases ts, 1nat,
{
    let t = list(map, l, ts);
    let m = if map {
        5int
    } else {
        4int
    };
    match l {
        Length::Definite(w) => {
            let n = if map {
                ts.len() / 2
            } else {
                ts.len()
            };
            let h = head(m, w, n);
            assert(write(t) == h + write_all(ts));
            lemma_at_add(x, i, h, write_all(ts));
            lemma_argument_of_head(x, i, m, w, n);
            lemma_read_items_complete(x, i + h.len(), ts);
        },
        Length::Indefinite => {
            let rest = write_all(ts) + break_code();
            assert(write(t) =~= indefinite_head(m) + rest);
            lemma_initial(m, 31);
            lemma_at_add(x, i, indefinite_head(m), rest);
            lemma_at_one(x, i, initial_byte(m, 31));
            lemma_read_until_complete(x, i + 1, ts, map, false);
        },
    }
}

proof fn lemma_read_items_complete(x: Seq<u8>, i: int, ts: Seq<Item>)
    requires
        all_ok(ts),
        at(x, i, write_all(ts)),
    ensures
        read_items(x, i, ts.len()) == Ok::<(Seq<Item>, int), Rule>((ts, i + write_all(ts).len())),
    decreases ts, 0nat,
{
    if ts.len() == 0 {
        assert(ts =~= Seq::empty());
    } else {
        let us = ts.drop_first();
        lemma_at_add(x, i, write(ts[0]), write_all(us));
        lemma_read_item_complete(x, i, ts[0]);
        lemma_read_items_complete(x, i + write(ts[0]).len(), us);
        assert(seq![ts[0]] + us =~= ts);
    }
}

proof fn lemma_read_until_complete(x: Seq<u8>, i: int, ts: Seq<Item>, map: bool, due: bool)
    requires
        all_ok(ts),
        due ==> map,
        map ==> ts.len() % 2 == if due { 1int } else { 0int },
        at(x, i, write_all(ts) + break_code()),
    ensures
        read_until_break(x, i, map, due) == Ok::<(Seq<Item>, int), Rule>(
            (ts, i + (write_all(ts) + break_code()).len()),
        ),
    decreases ts, 0nat,
{
    if ts.len() == 0 {
        assert(write_all(ts) + break_code() =~= seq![0xFFu8]);
        lemma_at_one(x, i, 0xFF);
        assert(ts =~= Seq::empty());
    } else {
        let us = ts.drop_first();
        let rest = write_all(us) + break_code();
        assert(write_all(ts) + break_code() =~= write(ts[0]) + rest);
        lemma_at_add(x, i, write(ts[0]), rest);
        lemma_read_item_complete(x, i, ts[0]);
        lemma_read_until_complete(x, i + write(ts[0]).len(), us, map, map && !due);
        assert(seq![ts[0]] + us =~= ts);
    }
}

// --- The theorems -----------------------------------------------------------------------------------

/// Reading gives `t` exactly for the bytes `t` is written as.
pub proof fn theorem_read(x: Seq<u8>, t: Item)
    ensures
        encodes(x, t) <==> read(x) == Ok::<Item, Rule>(t),
{
    if encodes(x, t) {
        assert(at(x, 0, write(t)));
        lemma_read_item_complete(x, 0, t);
    }
    if read(x) == Ok::<Item, Rule>(t) {
        lemma_read_item_sound(x, 0);
        assert(x.subrange(0, x.len() as int) =~= x);
    }
}

/// `x` is well-formed exactly when reading it gives an item.
pub proof fn theorem_well_formed(x: Seq<u8>)
    ensures
        well_formed(x) <==> read(x) is Ok,
{
    if well_formed(x) {
        let t = choose|t: Item| encodes(x, t);
        theorem_read(x, t);
    }
    if read(x) is Ok {
        theorem_read(x, read(x)->Ok_0);
    }
}

/// No input is the encoding of two items.
pub proof fn theorem_one_item(x: Seq<u8>, t: Item, u: Item)
    requires
        encodes(x, t),
        encodes(x, u),
    ensures
        t == u,
{
    theorem_read(x, t);
    theorem_read(x, u);
}

/// No well-formed input starts with another: an item ends where its own bytes say, whatever follows.
pub proof fn theorem_prefix_free(x: Seq<u8>, y: Seq<u8>)
    requires
        well_formed(x),
        well_formed(x + y),
    ensures
        y.len() == 0,
{
    let t = choose|t: Item| encodes(x, t);
    let u = choose|u: Item| encodes(x + y, u);
    assert(at(x + y, 0, write(t)));
    assert(at(x + y, 0, write(u)));
    lemma_read_item_complete(x + y, 0, t);
    lemma_read_item_complete(x + y, 0, u);
}

/// The outcome of level 1, by reading.
pub proof fn lemma_well_formed_result(x: Seq<u8>, max_depth: nat)
    ensures
        well_formed_result(x, max_depth) == match read(x) {
            Err(r) => Outcome::Rejected(r),
            Ok(t) => if depth(t) > max_depth {
                Outcome::ResourceLimit(crate::rules::Limit::NestingDepth)
            } else {
                Outcome::Accepted(t)
            },
        },
{
    theorem_well_formed(x);
    if well_formed(x) {
        let t = choose|t: Item| encodes(x, t);
        theorem_read(x, t);
    }
}

} // verus!
