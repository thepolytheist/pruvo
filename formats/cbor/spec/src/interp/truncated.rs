//! `Rule::Truncated` is given exactly when some bytes added at the end give a well-formed item, so a
//! caller reading a stream knows when to wait for more.

#[cfg(verus_only)]
use crate::interp::bytes::*;
#[cfg(verus_only)]
use crate::interp::read::*;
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

// --- What is settled stays so when bytes are added --------------------------------------------------

proof fn lemma_more_argument(x: Seq<u8>, y: Seq<u8>, i: int)
    requires
        0 <= i < x.len(),
        read_argument(x, i) is Ok,
    ensures
        read_argument(x + y, i) == read_argument(x, i),
{
    let e = read_argument(x, i)->Ok_0.end;
    assert((x + y)[i] == x[i]);
    assert((x + y).subrange(i + 1, e) =~= x.subrange(i + 1, e));
}

proof fn lemma_more_chunk(x: Seq<u8>, y: Seq<u8>, i: int)
    requires
        0 <= i < x.len(),
        read_chunk(x, i) is Ok,
    ensures
        read_chunk(x + y, i) == read_chunk(x, i),
{
    lemma_more_argument(x, y, i);
    let a = read_argument(x, i)->Ok_0;
    assert((x + y).subrange(a.end, a.end + a.value) =~= x.subrange(a.end, a.end + a.value));
}

proof fn lemma_more_chunks(x: Seq<u8>, y: Seq<u8>, i: int, m: int)
    requires
        0 <= i,
        read_chunks(x, i, m) != Err::<(Seq<Chunk>, int), Rule>(Rule::Truncated),
    ensures
        read_chunks(x + y, i, m) == read_chunks(x, i, m),
    decreases x.len() - i,
{
    assert((x + y)[i] == x[i]);
    if initial_rule(x[i], Place::ChunkOrBreak(m)) is None && x[i] != 0xFF {
        lemma_initial_back(x[i]);
        lemma_more_chunk(x, y, i);
        let (_, j) = read_chunk(x, i)->Ok_0;
        lemma_more_chunks(x, y, j, m);
    }
}

proof fn lemma_more_item(x: Seq<u8>, y: Seq<u8>, i: int)
    requires
        0 <= i,
        read_item(x, i) != Err::<(Item, int), Rule>(Rule::Truncated),
    ensures
        read_item(x + y, i) == read_item(x, i),
    decreases x.len() - i, 0nat,
{
    let b = x[i];
    assert((x + y)[i] == b);
    lemma_initial_back(b);
    if initial_rule(b, Place::Item) is None {
        if major(b) == 2 || major(b) == 3 {
            if info(b) == 31 {
                lemma_more_chunks(x, y, i + 1, major(b));
            } else {
                lemma_more_chunk(x, y, i);
            }
        } else if info(b) == 31 {
            lemma_more_until(x, y, i + 1, major(b) == 5, false);
        } else {
            lemma_more_argument(x, y, i);
            lemma_head_of_argument(x, i);
            let a = read_argument(x, i)->Ok_0;
            if major(b) == 4 {
                lemma_more_items(x, y, a.end, a.value);
            } else if major(b) == 5 {
                lemma_more_items(x, y, a.end, 2 * a.value);
            } else if major(b) == 6 {
                lemma_more_item(x, y, a.end);
            }
        }
    }
}

proof fn lemma_more_items(x: Seq<u8>, y: Seq<u8>, i: int, n: nat)
    requires
        0 <= i <= x.len(),
        read_items(x, i, n) != Err::<(Seq<Item>, int), Rule>(Rule::Truncated),
    ensures
        read_items(x + y, i, n) == read_items(x, i, n),
    decreases x.len() - i, 1nat,
{
    if n > 0 {
        lemma_more_item(x, y, i);
        if read_item(x, i) is Ok {
            lemma_more_items(x, y, read_item(x, i)->Ok_0.1, (n - 1) as nat);
        }
    }
}

proof fn lemma_more_until(x: Seq<u8>, y: Seq<u8>, i: int, map: bool, due: bool)
    requires
        0 <= i,
        read_until_break(x, i, map, due) != Err::<(Seq<Item>, int), Rule>(Rule::Truncated),
    ensures
        read_until_break(x + y, i, map, due) == read_until_break(x, i, map, due),
    decreases x.len() - i, 1nat,
{
    if i < x.len() {
        assert((x + y)[i] == x[i]);
    }
    if !(i < x.len() && x[i] == 0xFF && !due) {
        lemma_more_item(x, y, i);
        if read_item(x, i) is Ok {
            lemma_more_until(x, y, read_item(x, i)->Ok_0.1, map, map && !due);
        }
    }
}

// --- Bytes that complete an item --------------------------------------------------------------------

/// What was read ends where the bytes end.
spec fn full<T>(r: Result<(T, int), Rule>, x: Seq<u8>) -> bool {
    r is Ok && r->Ok_0.1 == x.len()
}

/// `n` bytes `b`.
spec fn fill(n: nat, b: u8) -> Seq<u8> {
    Seq::new(n, |k: int| b)
}

proof fn lemma_finish_argument(x: Seq<u8>, i: int) -> (y: Seq<u8>)
    requires
        0 <= i < x.len(),
        info(x[i]) < 28,
        read_argument(x, i) is Err,
    ensures
        read_argument(x + y, i) is Ok,
        ({
            let a = read_argument(x + y, i)->Ok_0;
            a.end == (x + y).len() && (a.width is One ==> a.value >= 32) && !(a.width is Direct)
        }),
{
    let w = info_width(info(x[i]));
    let y = fill((i + 1 + width_bytes(w) - x.len()) as nat, 0xFF);
    assert((x + y)[i] == x[i]);
    if w is One {
        let s = (x + y).subrange(i + 1, i + 2);
        assert(s[0] == 0xFF);
        assert(s.drop_last().len() == 0);
        assert(number(s) == 255) by {
            reveal_with_fuel(number, 2);
        }
    }
    y
}

proof fn lemma_finish_chunk(x: Seq<u8>, i: int) -> (y: Seq<u8>)
    requires
        0 <= i < x.len(),
        info(x[i]) < 28,
        read_chunk(x, i) is Err,
    ensures
        full(read_chunk(x + y, i), x + y),
{
    if read_argument(x, i) is Err {
        let y1 = lemma_finish_argument(x, i);
        let a = read_argument(x + y1, i)->Ok_0;
        let y2 = fill(a.value, 0);
        lemma_more_argument(x + y1, y2, i);
        assert(x + (y1 + y2) =~= (x + y1) + y2);
        y1 + y2
    } else {
        let a = read_argument(x, i)->Ok_0;
        lemma_head_of_argument(x, i);
        let y = fill((a.end + a.value - x.len()) as nat, 0);
        lemma_more_argument(x, y, i);
        y
    }
}

proof fn lemma_finish_chunks(x: Seq<u8>, i: int, m: int) -> (y: Seq<u8>)
    requires
        0 <= i <= x.len(),
        m == 2 || m == 3,
        read_chunks(x, i, m) == Err::<(Seq<Chunk>, int), Rule>(Rule::Truncated),
    ensures
        full(read_chunks(x + y, i, m), x + y),
    decreases x.len() - i,
{
    if i >= x.len() {
        let y = seq![0xFFu8];
        assert((x + y)[i] == 0xFF);
        y
    } else {
        lemma_initial_back(x[i]);
        if read_chunk(x, i) is Err {
            let y1 = lemma_finish_chunk(x, i);
            let z = x + y1;
            let y2 = seq![0xFFu8];
            lemma_more_chunk(z, y2, i);
            assert(z[i] == x[i]);
            assert((z + y2)[i] == x[i]);
            assert((z + y2)[z.len() as int] == 0xFF);
            assert(read_chunks(z + y2, z.len() as int, m) is Ok);
            assert(x + (y1 + y2) =~= z + y2);
            lemma_head_of_argument(z, i);
            y1 + y2
        } else {
            let (_, j) = read_chunk(x, i)->Ok_0;
            lemma_head_of_argument(x, i);
            let y = lemma_finish_chunks(x, j, m);
            lemma_more_chunk(x, y, i);
            assert((x + y)[i] == x[i]);
            y
        }
    }
}

/// The byte `00` is the integer 0.
proof fn lemma_zero_item(x: Seq<u8>, i: int)
    requires
        0 <= i < x.len(),
        x[i] == 0,
    ensures
        read_item(x, i) is Ok,
        read_item(x, i)->Ok_0.1 == i + 1,
{
}

proof fn lemma_zero_items(x: Seq<u8>, i: int)
    requires
        0 <= i <= x.len(),
        forall|k: int| i <= k < x.len() ==> x[k] == 0,
    ensures
        full(read_items(x, i, (x.len() - i) as nat), x),
    decreases x.len() - i,
{
    if i < x.len() {
        lemma_zero_item(x, i);
        lemma_zero_items(x, i + 1);
    }
}

/// Ends an array or a map that is complete so far.
proof fn lemma_close(x: Seq<u8>, map: bool, due: bool) -> (y: Seq<u8>)
    requires
        due ==> map,
    ensures
        full(read_until_break(x + y, x.len() as int, map, due), x + y),
{
    let n = x.len() as int;
    if due {
        let y = seq![0u8, 0xFFu8];
        assert((x + y)[n] == 0 && (x + y)[n + 1] == 0xFF);
        lemma_zero_item(x + y, n);
        assert(read_until_break(x + y, n + 1, map, false) is Ok);
        y
    } else {
        let y = seq![0xFFu8];
        assert((x + y)[n] == 0xFF);
        y
    }
}

proof fn lemma_finish_item(x: Seq<u8>, i: int) -> (y: Seq<u8>)
    requires
        0 <= i <= x.len(),
        read_item(x, i) == Err::<(Item, int), Rule>(Rule::Truncated),
    ensures
        full(read_item(x + y, i), x + y),
    decreases x.len() - i, 0nat,
{
    if i >= x.len() {
        let y = seq![0u8];
        assert((x + y)[i] == 0);
        lemma_zero_item(x + y, i);
        y
    } else {
        let b = x[i];
        lemma_initial_back(b);
        if major(b) == 2 || major(b) == 3 {
            let y = if info(b) == 31 {
                lemma_finish_chunks(x, i + 1, major(b))
            } else {
                lemma_finish_chunk(x, i)
            };
            assert((x + y)[i] == b);
            y
        } else if info(b) == 31 {
            let y = lemma_finish_until(x, i + 1, major(b) == 5, false);
            assert((x + y)[i] == b);
            y
        } else if read_argument(x, i) is Err {
            lemma_finish_head(x, i)
        } else {
            lemma_head_of_argument(x, i);
            let a = read_argument(x, i)->Ok_0;
            let y = if major(b) == 4 {
                lemma_finish_items(x, a.end, a.value)
            } else if major(b) == 5 {
                lemma_finish_items(x, a.end, 2 * a.value)
            } else {
                lemma_finish_item(x, a.end)
            };
            lemma_more_argument(x, y, i);
            assert((x + y)[i] == b);
            y
        }
    }
}

/// An item that is no string, whose argument is cut.
proof fn lemma_finish_head(x: Seq<u8>, i: int) -> (y: Seq<u8>)
    requires
        0 <= i < x.len(),
        info(x[i]) < 28,
        major(x[i]) != 2,
        major(x[i]) != 3,
        read_argument(x, i) is Err,
    ensures
        full(read_item(x + y, i), x + y),
{
    let b = x[i];
    let y1 = lemma_finish_argument(x, i);
    let z = x + y1;
    assert(z[i] == b);
    let a = read_argument(z, i)->Ok_0;
    let n: nat = if major(b) == 4 {
        a.value
    } else if major(b) == 5 {
        2 * a.value
    } else if major(b) == 6 {
        1
    } else {
        0
    };
    let y2 = fill(n, 0);
    lemma_more_argument(z, y2, i);
    assert((z + y2)[i] == b);
    assert(x + (y1 + y2) =~= z + y2);
    if major(b) == 6 {
        lemma_zero_item(z + y2, a.end);
    } else if major(b) == 4 || major(b) == 5 {
        lemma_zero_items(z + y2, a.end);
    }
    y1 + y2
}

proof fn lemma_finish_items(x: Seq<u8>, i: int, n: nat) -> (y: Seq<u8>)
    requires
        0 <= i <= x.len(),
        read_items(x, i, n) == Err::<(Seq<Item>, int), Rule>(Rule::Truncated),
    ensures
        full(read_items(x + y, i, n), x + y),
    decreases x.len() - i, 1nat,
{
    if read_item(x, i) is Err {
        let y1 = lemma_finish_item(x, i);
        let z = x + y1;
        let y2 = fill((n - 1) as nat, 0);
        lemma_more_item(z, y2, i);
        lemma_read_item_sound(z, i);
        lemma_zero_items(z + y2, z.len() as int);
        assert(x + (y1 + y2) =~= z + y2);
        y1 + y2
    } else {
        lemma_read_item_sound(x, i);
        let y = lemma_finish_items(x, read_item(x, i)->Ok_0.1, (n - 1) as nat);
        lemma_more_item(x, y, i);
        y
    }
}

proof fn lemma_finish_until(x: Seq<u8>, i: int, map: bool, due: bool) -> (y: Seq<u8>)
    requires
        0 <= i <= x.len(),
        due ==> map,
        read_until_break(x, i, map, due) == Err::<(Seq<Item>, int), Rule>(Rule::Truncated),
    ensures
        full(read_until_break(x + y, i, map, due), x + y),
    decreases x.len() - i, 1nat,
{
    if i >= x.len() {
        lemma_close(x, map, due)
    } else if read_item(x, i) is Err {
        let y1 = lemma_finish_item(x, i);
        let z = x + y1;
        let y2 = lemma_close(z, map, map && !due);
        lemma_more_item(z, y2, i);
        lemma_read_item_sound(z, i);
        assert((z + y2)[i] == x[i]);
        assert(x + (y1 + y2) =~= z + y2);
        y1 + y2
    } else {
        lemma_read_item_sound(x, i);
        let y = lemma_finish_until(x, read_item(x, i)->Ok_0.1, map, map && !due);
        lemma_more_item(x, y, i);
        assert((x + y)[i] == x[i]);
        y
    }
}

// --- The theorem ------------------------------------------------------------------------------------

/// The rule is `Truncated` exactly when `x` is the start of a longer well-formed input.
pub proof fn theorem_truncated(x: Seq<u8>)
    ensures
        read(x) == Err::<Item, Rule>(Rule::Truncated) <==> exists|y: Seq<u8>|
            y.len() > 0 && #[trigger] well_formed(x + y),
{
    if read(x) == Err::<Item, Rule>(Rule::Truncated) {
        let y = lemma_finish_item(x, 0);
        theorem_well_formed(x + y);
        if y.len() == 0 {
            assert(x + y =~= x);
        }
        assert(well_formed(x + y));
    }
    if exists|y: Seq<u8>| y.len() > 0 && #[trigger] well_formed(x + y) {
        let y = choose|y: Seq<u8>| y.len() > 0 && #[trigger] well_formed(x + y);
        theorem_well_formed(x + y);
        if read_item(x, 0) != Err::<(Item, int), Rule>(Rule::Truncated) {
            lemma_more_item(x, y, 0);
            lemma_read_item_sound(x, 0);
        }
    }
}

} // verus!
