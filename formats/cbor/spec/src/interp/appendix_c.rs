//! The RFC's pseudocode (`crate::appendix_c`) accepts the well-formed inputs, and no others.

#[cfg(verus_only)]
use crate::appendix_c::*;
#[cfg(verus_only)]
use crate::interp::bytes::*;
#[cfg(verus_only)]
use crate::interp::read::*;
#[cfg(verus_only)]
use crate::outcome::well_formed;
#[cfg(verus_only)]
use crate::read::*;
#[cfg(verus_only)]
use crate::rules::Rule;
use vstd::prelude::*;

verus! {

/// The end that reading gives, as the pseudocode gives one.
pub open spec fn end_of<T>(r: Result<(T, int), Rule>) -> Option<int> {
    match r {
        Ok((_, j)) => Some(j),
        Err(_) => None,
    }
}

/// What `well_formed()` returns for an item with this initial byte.
spec fn kind(b: u8) -> int {
    if info(b) == 31 {
        99
    } else {
        major(b)
    }
}

/// `well_formed(true)` is `well_formed()` except at a "break".
proof fn lemma_breakable(x: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        well_formed_c(x, i, true) == if i < x.len() && x[i] == 0xFF {
            Some((-1int, i + 1))
        } else {
            well_formed_c(x, i, false)
        },
{
    if i < x.len() {
        let m = major(x[i]);
        lemma_initial_back(x[i]);
        assert(m != 7 ==> well_formed_indefinite(x, i + 1, m, true) == well_formed_indefinite(x, i + 1, m, false));
        assert(well_formed_indefinite(x, i + 1, 7, true) == Some((-1int, i + 1)));
        assert(well_formed_indefinite(x, i + 1, 7, false) is None);
        assert(info(x[i]) < 28 ==> well_formed_c(x, i, true) == well_formed_c(x, i, false));
    }
}

proof fn lemma_item(x: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        well_formed_c(x, i, false) == match read_item(x, i) {
            Ok((_, j)) => Some((kind(x[i]), j)),
            Err(_) => None,
        },
    decreases x.len() - i, 0nat,
{
    if i < x.len() {
        let b = x[i];
        lemma_initial_back(b);
        if info(b) == 31 {
            assert(well_formed_c(x, i, false) == well_formed_indefinite(x, i + 1, major(b), false));
            if major(b) == 2 || major(b) == 3 {
                lemma_chunks(x, i + 1, major(b));
            } else if major(b) == 4 {
                lemma_array(x, i + 1);
            } else if major(b) == 5 {
                lemma_map(x, i + 1);
            }
        } else if info(b) < 28 && read_argument(x, i) is Ok {
            lemma_head_of_argument(x, i);
            let a = read_argument(x, i)->Ok_0;
            if major(b) == 4 {
                lemma_items(x, a.end, a.value);
            } else if major(b) == 5 {
                lemma_items(x, a.end, 2 * a.value);
            } else if major(b) == 6 {
                lemma_item(x, a.end);
            }
        }
    }
}

proof fn lemma_items(x: Seq<u8>, i: int, n: nat)
    requires
        0 <= i <= x.len(),
    ensures
        repeat(x, i, n) == end_of(read_items(x, i, n)),
    decreases x.len() - i, 1nat,
{
    if n > 0 {
        lemma_item(x, i);
        if read_item(x, i) is Ok {
            lemma_read_item_sound(x, i);
            lemma_items(x, read_item(x, i)->Ok_0.1, (n - 1) as nat);
        }
    }
}

proof fn lemma_chunks(x: Seq<u8>, i: int, m: int)
    requires
        0 <= i,
        m == 2 || m == 3,
    ensures
        while_chunks(x, i, m) == end_of(read_chunks(x, i, m)),
    decreases x.len() - i, 2nat,
{
    lemma_breakable(x, i);
    if i < x.len() {
        let b = x[i];
        lemma_initial_back(b);
        lemma_item(x, i);
        if b != 0xFF && !(28 <= info(b) <= 30) && major(b) == m && info(b) != 31 && read_argument(x, i) is Ok {
            lemma_head_of_argument(x, i);
            if read_chunk(x, i) is Ok {
                lemma_chunks(x, read_chunk(x, i)->Ok_0.1, m);
            }
        }
    }
}

proof fn lemma_array(x: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        while_items(x, i) == end_of(read_until_break(x, i, false, false)),
    decreases x.len() - i, 1nat,
{
    lemma_breakable(x, i);
    if !(i < x.len() && x[i] == 0xFF) {
        lemma_item(x, i);
        if read_item(x, i) is Ok {
            lemma_read_item_sound(x, i);
            lemma_initial_back(x[i]);
            lemma_array(x, read_item(x, i)->Ok_0.1);
        }
    }
}

proof fn lemma_map(x: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        while_pairs(x, i) == end_of(read_until_break(x, i, true, false)),
    decreases x.len() - i, 1nat,
{
    lemma_breakable(x, i);
    if !(i < x.len() && x[i] == 0xFF) {
        lemma_item(x, i);
        if read_item(x, i) is Ok {
            lemma_read_item_sound(x, i);
            lemma_initial_back(x[i]);
            let j = read_item(x, i)->Ok_0.1;
            lemma_item(x, j);
            if read_item(x, j) is Ok {
                lemma_read_item_sound(x, j);
                lemma_map(x, read_item(x, j)->Ok_0.1);
            }
            assert(read_until_break(x, i, true, false) is Ok <==> read_until_break(x, j, true, true) is Ok);
            assert(end_of(read_until_break(x, i, true, false)) == end_of(read_until_break(x, j, true, true)));
        }
    }
}

/// Appendix C accepts exactly the well-formed inputs.
pub proof fn theorem_appendix_c(x: Seq<u8>)
    ensures
        accepts(x) <==> well_formed(x),
{
    lemma_item(x, 0);
    theorem_well_formed(x);
    if read_item(x, 0) is Ok {
        lemma_read_item_sound(x, 0);
    }
}

} // verus!
