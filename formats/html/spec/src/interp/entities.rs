//! The table of character references is in the order of its names, and the names are short: what a
//! parser needs to search it. `names` proves this row by row, and `spelling` name by name.

#[cfg(verus_only)]
use crate::entities::*;
#[cfg(verus_only)]
use crate::interp::names::*;
#[cfg(verus_only)]
use crate::interp::spelling::*;
use vstd::prelude::*;

verus! {

/// Every name but the last is short, and comes before the next one.
proof fn lemma_row(k: int)
    requires
        0 <= k < 2230,
    ensures
        row_ok(k),
{
    if 0 <= k < 250 {
        ok_0(k);
    } else if 250 <= k < 500 {
        ok_250(k);
    } else if 500 <= k < 750 {
        ok_500(k);
    } else if 750 <= k < 1000 {
        ok_750(k);
    } else if 1000 <= k < 1250 {
        ok_1000(k);
    } else if 1250 <= k < 1500 {
        ok_1250(k);
    } else if 1500 <= k < 1750 {
        ok_1500(k);
    } else if 1750 <= k < 2000 {
        ok_1750(k);
    } else if 2000 <= k < 2230 {
        ok_2000(k);
    }
}

/// Every name is short.
pub proof fn lemma_short(k: int)
    requires
        0 <= k < rows(),
    ensures
        short(name(k)),
{
    last_row();
    if k < 2230 {
        lemma_row(k);
    }
}

/// The names are in strictly increasing order.
pub proof fn lemma_sorted(j: int, k: int)
    requires
        0 <= j < k < rows(),
    ensures
        lt(name(j), name(k)),
    decreases k - j,
{
    last_row();
    lemma_row(j);
    if j + 1 < k {
        lemma_sorted(j + 1, k);
        lemma_lt_trans(name(j), name(j + 1), name(k));
    }
}

/// There are 2,231 names.
pub proof fn lemma_rows()
    ensures
        rows() == 2231,
{
    last_row();
}

pub proof fn lemma_lt_trans(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>)
    requires
        lt(a, b),
        lt(b, c),
    ensures
        lt(a, c),
{
    let p = choose|p: int| #[trigger] lt_at(a, b, p);
    let q = choose|q: int| #[trigger] lt_at(b, c, q);
    let m = if p <= q {
        p
    } else {
        q
    };
    assert forall|i: int| 0 <= i < m implies #[trigger] a[i] == c[i] by {
        assert(a[i] == b[i]);
        assert(b[i] == c[i]);
    }
    assert(p < q ==> b[p] == c[p]);
    assert(q < p ==> a[q] == b[q]);
    assert(lt_at(a, c, m));
}

} // verus!
