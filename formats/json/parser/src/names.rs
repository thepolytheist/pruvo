//! Finding two members of an object with the same name, by sorting the names. No hashing, so no input
//! can make it slow.
//!
//! The members' indices are merge sorted by name. Two equal names meet in some merge, which stops the
//! sort; if the sort finishes, the names are in strictly increasing order, so no two are equal.

use crate::result::MemberX;
#[cfg(verus_only)]
use crate::theorems::lg;
use vstd::prelude::*;

verus! {

// --- The order ------------------------------------------------------------------------------------

/// `a` and `b` agree up to `p`, where `a` ends or has the smaller code point.
pub open spec fn lt_at(a: Seq<u32>, b: Seq<u32>, p: int) -> bool {
    &&& 0 <= p <= a.len()
    &&& p < b.len()
    &&& forall|i: int| 0 <= i < p ==> #[trigger] a[i] == b[i]
    &&& p < a.len() ==> a[p] < b[p]
}

/// `a` comes before `b`, code point by code point.
pub open spec fn lt(a: Seq<u32>, b: Seq<u32>) -> bool {
    exists|p: int| #[trigger] lt_at(a, b, p)
}

proof fn lemma_lt_trans(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>)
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

proof fn lemma_lt_not_eq(a: Seq<u32>, b: Seq<u32>)
    requires
        lt(a, b),
    ensures
        a != b,
{
}

/// How two names compare.
enum Order {
    Less,
    Equal,
    Greater,
}

/// Compares two names. The cost is within the length of either, and one.
fn compare(a: &[u32], b: &[u32]) -> (r: (Order, Ghost<nat>))
    ensures
        match r.0 {
            Order::Less => lt(a@, b@),
            Order::Equal => a@ == b@,
            Order::Greater => lt(b@, a@),
        },
        r.1@ <= a@.len() + 1,
        r.1@ <= b@.len() + 1,
{
    let mut i: usize = 0;
    while i < a.len() && i < b.len() && a[i] == b[i]
        invariant
            i <= a@.len(),
            i <= b@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases a@.len() - i,
    {
        i += 1;
    }
    let ghost c = (i + 1) as nat;
    if i < a.len() && i < b.len() {
        if a[i] < b[i] {
            assert(lt_at(a@, b@, i as int));
            (Order::Less, Ghost(c))
        } else {
            assert(lt_at(b@, a@, i as int));
            (Order::Greater, Ghost(c))
        }
    } else if i < b.len() {
        assert(lt_at(a@, b@, i as int));
        (Order::Less, Ghost(c))
    } else if i < a.len() {
        assert(lt_at(b@, a@, i as int));
        (Order::Greater, Ghost(c))
    } else {
        assert(a@ =~= b@);
        (Order::Equal, Ghost(c))
    }
}

// --- Weights --------------------------------------------------------------------------------------

/// The weight of the first `k` names: their characters, and one for each.
pub open spec fn weight(ms: Seq<MemberX>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        weight(ms, k - 1) + ms[k - 1].name@.len() + 1
    }
}

/// The weight of the first `k` names that `r` lists.
spec fn listed(ms: Seq<MemberX>, r: Seq<usize>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        listed(ms, r, k - 1) + ms[r[k - 1] as int].name@.len() + 1
    }
}

proof fn lemma_listed_push(ms: Seq<MemberX>, r: Seq<usize>, x: usize, k: int)
    requires
        k <= r.len(),
    ensures
        listed(ms, r.push(x), k) == listed(ms, r, k),
    decreases k,
{
    if k > 0 {
        lemma_listed_push(ms, r, x, k - 1);
    }
}

proof fn lemma_listed_mono(ms: Seq<MemberX>, r: Seq<usize>, i: int, j: int)
    requires
        i <= j,
    ensures
        listed(ms, r, i) <= listed(ms, r, j),
    decreases j - i,
{
    if i < j {
        lemma_listed_mono(ms, r, i, j - 1);
    }
}

/// How many times `n` is halved, rounding up, before it is 1.
spec fn levels(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + levels(((n + 1) / 2) as nat)
    }
}

proof fn lemma_levels_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        levels(a) <= levels(b),
    decreases b,
{
    if a > 1 {
        lemma_levels_mono(((a + 1) / 2) as nat, ((b + 1) / 2) as nat);
    }
}

proof fn lemma_levels(n: nat)
    ensures
        n >= 2 ==> levels(n) == lg((n - 1) as nat) + 1,
    decreases n,
{
    if n >= 3 {
        lemma_levels(((n + 1) / 2) as nat);
        assert((n + 1) / 2 - 1 == (n - 1) / 2);
    } else if n == 2 {
        assert(levels(1) == 0);
    }
}

/// `lg` grows.
pub proof fn lemma_lg_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        lg(a) <= lg(b),
    decreases b,
{
    if a > 1 {
        lemma_lg_mono(a / 2, b / 2);
    }
}

// --- The sort -------------------------------------------------------------------------------------

/// `r` lists indices from `lo` to `hi`, with their names in strictly increasing order.
spec fn sorted(ms: Seq<MemberX>, r: Seq<usize>, lo: int, hi: int) -> bool {
    &&& 0 <= lo <= hi <= ms.len()
    &&& forall|i: int| 0 <= i < r.len() ==> lo <= #[trigger] r[i] < hi
    &&& forall|i: int, j: int| 0 <= i < j < r.len() ==> lt((#[trigger] ms[r[i] as int]).name@, (#[trigger] ms[r[j] as int]).name@)
}

/// `r` lists `k`.
spec fn lists(r: Seq<usize>, k: int) -> bool {
    exists|i: int| 0 <= i < r.len() && #[trigger] r[i] == k
}

/// `r` lists every index from `lo` to `hi`.
spec fn covers(r: Seq<usize>, lo: int, hi: int) -> bool {
    forall|k: int| lo <= k < hi ==> #[trigger] lists(r, k)
}

/// Two members have the same name.
pub open spec fn repeated(ms: Seq<MemberX>) -> bool {
    exists|i: int, j: int| 0 <= i < j < ms.len() && (#[trigger] ms[i]).name@ == (#[trigger] ms[j]).name@
}

/// `out` is what the merge has listed when it has taken `i` of `x` and `j` of `y`.
spec fn merging(ms: Seq<MemberX>, x: Seq<usize>, y: Seq<usize>, i: int, j: int, out: Seq<usize>) -> bool {
    &&& 0 <= i <= x.len()
    &&& 0 <= j <= y.len()
    &&& out.len() == i + j
    &&& forall|a: int, b: int| 0 <= a < out.len() && i <= b < x.len() ==> lt((#[trigger] ms[out[a] as int]).name@, (#[trigger] ms[x[b] as int]).name@)
    &&& forall|a: int, b: int| 0 <= a < out.len() && j <= b < y.len() ==> lt((#[trigger] ms[out[a] as int]).name@, (#[trigger] ms[y[b] as int]).name@)
    &&& forall|a: int| 0 <= a < i ==> lists(out, #[trigger] x[a] as int)
    &&& forall|a: int| 0 <= a < j ==> lists(out, #[trigger] y[a] as int)
    &&& listed(ms, out, out.len() as int) == listed(ms, x, i) + listed(ms, y, j)
}

proof fn lemma_lists_push(r: Seq<usize>, x: usize)
    ensures
        lists(r.push(x), x as int),
        forall|k: int| #[trigger] lists(r, k) ==> lists(r.push(x), k),
{
    assert(r.push(x)[r.len() as int] == x);
    assert forall|k: int| #[trigger] lists(r, k) implies lists(r.push(x), k) by {
        let i = choose|i: int| 0 <= i < r.len() && #[trigger] r[i] == k;
        assert(r.push(x)[i] == k);
    }
}

/// The next name of `x` comes before the next of `y`, or `y` is done: it is listed next. The two lists
/// can swap roles.
proof fn lemma_take(ms: Seq<MemberX>, x: Seq<usize>, y: Seq<usize>, i: int, j: int, out: Seq<usize>, lo: int, hi: int)
    requires
        merging(ms, x, y, i, j, out) || merging(ms, y, x, j, i, out),
        sorted(ms, x, lo, hi),
        sorted(ms, y, lo, hi),
        sorted(ms, out, lo, hi),
        i < x.len(),
        j < y.len() ==> lt(ms[x[i] as int].name@, ms[y[j] as int].name@),
    ensures
        merging(ms, x, y, i + 1, j, out.push(x[i])),
        merging(ms, y, x, j, i + 1, out.push(x[i])),
        sorted(ms, out.push(x[i]), lo, hi),
{
    let o2 = out.push(x[i]);
    let e = ms[x[i] as int].name@;
    lemma_lists_push(out, x[i]);
    lemma_listed_push(ms, out, x[i], out.len() as int);
    assert forall|b: int| j <= b < y.len() implies lt(e, (#[trigger] ms[y[b] as int]).name@) by {
        if b > j {
            lemma_lt_trans(e, ms[y[j] as int].name@, ms[y[b] as int].name@);
        }
    }
    assert forall|a: int, b: int| 0 <= a < o2.len() && i + 1 <= b < x.len() implies lt(
        (#[trigger] ms[o2[a] as int]).name@,
        (#[trigger] ms[x[b] as int]).name@,
    ) by {
        if a < out.len() {
            assert(o2[a] == out[a]);
        }
    }
    assert forall|a: int, b: int| 0 <= a < o2.len() && j <= b < y.len() implies lt(
        (#[trigger] ms[o2[a] as int]).name@,
        (#[trigger] ms[y[b] as int]).name@,
    ) by {
        if a < out.len() {
            assert(o2[a] == out[a]);
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < o2.len() implies lt(
        (#[trigger] ms[o2[a] as int]).name@,
        (#[trigger] ms[o2[b] as int]).name@,
    ) by {
        assert(o2[a] == out[a]);
        if b < out.len() {
            assert(o2[b] == out[b]);
        }
    }
}

/// Merges two sorted lists of different indices into one, or finds two equal names.
fn merge(ms: &[MemberX], x: Vec<usize>, y: Vec<usize>, Ghost(lo): Ghost<int>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>) -> (r: (
    Option<Vec<usize>>,
    Ghost<nat>,
))
    requires
        sorted(ms@, x@, lo, mid),
        sorted(ms@, y@, mid, hi),
        covers(x@, lo, mid),
        covers(y@, mid, hi),
    ensures
        match r.0 {
            Some(z) => {
                &&& sorted(ms@, z@, lo, hi)
                &&& covers(z@, lo, hi)
                &&& listed(ms@, z@, z@.len() as int) == listed(ms@, x@, x@.len() as int) + listed(ms@, y@, y@.len() as int)
            },
            None => repeated(ms@),
        },
        r.1@ <= 3 * (listed(ms@, x@, x@.len() as int) + listed(ms@, y@, y@.len() as int)),
{
    let ghost s = ms@;
    let ghost nx = x@.len() as int;
    let ghost ny = y@.len() as int;
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    let ghost mut cost: nat = 0;
    while i < x.len() || j < y.len()
        invariant
            s == ms@,
            nx == x@.len(),
            ny == y@.len(),
            0 <= lo <= mid <= hi <= s.len(),
            sorted(s, x@, lo, mid),
            sorted(s, y@, mid, hi),
            sorted(s, x@, lo, hi),
            sorted(s, y@, lo, hi),
            sorted(s, out@, lo, hi),
            merging(s, x@, y@, i as int, j as int, out@),
            cost <= 3 * (listed(s, x@, i as int) + listed(s, y@, j as int)),
        decreases nx - i + ny - j,
    {
        proof {
            lemma_listed_mono(s, x@, i as int, nx);
            lemma_listed_mono(s, y@, j as int, ny);
            if i < nx {
                lemma_listed_mono(s, x@, i + 1, nx);
            }
            if j < ny {
                lemma_listed_mono(s, y@, j + 1, ny);
            }
        }
        let first = if j >= y.len() {
            true
        } else if i >= x.len() {
            false
        } else {
            assert(lo <= x@[i as int] < mid && mid <= y@[j as int] < hi);
            let (o, Ghost(c)) = compare(&ms[x[i]].name, &ms[y[j]].name);
            proof {
                cost = cost + c;
            }
            match o {
                Order::Less => true,
                Order::Greater => false,
                Order::Equal => {
                    assert(s[x@[i as int] as int].name@ == s[y@[j as int] as int].name@);
                    return (None, Ghost(cost + 1));
                },
            }
        };
        if first {
            proof {
                lemma_take(s, x@, y@, i as int, j as int, out@, lo, hi);
            }
            out.push(x[i]);
            i += 1;
        } else {
            proof {
                lemma_take(s, y@, x@, j as int, i as int, out@, lo, hi);
            }
            out.push(y[j]);
            j += 1;
        }
        proof {
            cost = cost + 2;
        }
    }
    proof {
        assert forall|k: int| lo <= k < hi implies #[trigger] lists(out@, k) by {
            if k < mid {
                assert(lists(x@, k));
                let a = choose|a: int| 0 <= a < x@.len() && #[trigger] x@[a] == k;
                assert(lists(out@, x@[a] as int));
            } else {
                assert(lists(y@, k));
                let a = choose|a: int| 0 <= a < y@.len() && #[trigger] y@[a] == k;
                assert(lists(out@, y@[a] as int));
            }
        }
    }
    (Some(out), Ghost(cost))
}

/// Sorts the indices from `lo` to `hi` by name, or finds two equal names. The calls nest as deep as the
/// range can be halved.
#[allow(clippy::vec_init_then_push)]
fn sort(ms: &[MemberX], lo: usize, hi: usize) -> (r: (Option<Vec<usize>>, Ghost<nat>))
    requires
        lo < hi <= ms@.len(),
    ensures
        match r.0 {
            Some(z) => {
                &&& sorted(ms@, z@, lo as int, hi as int)
                &&& covers(z@, lo as int, hi as int)
                &&& listed(ms@, z@, z@.len() as int) == weight(ms@, hi as int) - weight(ms@, lo as int)
            },
            None => repeated(ms@),
        },
        r.1@ <= 5 * (weight(ms@, hi as int) - weight(ms@, lo as int)) * (levels((hi - lo) as nat) + 1),
    decreases hi - lo,
{
    let ghost s = ms@;
    let ghost w = weight(s, hi as int) - weight(s, lo as int);
    let ghost l = levels((hi - lo) as nat);
    if hi - lo == 1 {
        let mut z: Vec<usize> = Vec::new();
        z.push(lo);
        proof {
            assert(z@[0] == lo);
            assert(lists(z@, lo as int));
            assert(listed(s, z@, 0) == 0);
            assert(listed(s, z@, 1) == s[lo as int].name@.len() + 1);
            assert(weight(s, lo + 1) == weight(s, lo as int) + s[lo as int].name@.len() + 1);
            assert(l == 0);
            assert(5 * w * (l + 1) == 5 * w) by (nonlinear_arith)
                requires
                    l == 0,
            ;
        }
        return (Some(z), Ghost(2));
    }
    let mid = lo + (hi - lo) / 2;
    let (x, Ghost(cx)) = sort(ms, lo, mid);
    let ghost wx = weight(s, mid as int) - weight(s, lo as int);
    let ghost wy = weight(s, hi as int) - weight(s, mid as int);
    proof {
        lemma_weight(s, lo as int, mid as int);
        lemma_weight(s, mid as int, hi as int);
        let h = ((hi - lo + 1) / 2) as nat;
        lemma_levels_mono((mid - lo) as nat, h);
        lemma_levels_mono((hi - mid) as nat, h);
        assert(l == 1 + levels(h));
        let a = levels((mid - lo) as nat) + 1;
        let b = levels((hi - mid) as nat) + 1;
        assert(5 * wx * a <= 5 * wx * l) by (nonlinear_arith)
            requires
                0 <= a <= l,
                0 <= wx,
        ;
        assert(5 * wy * b <= 5 * wy * l) by (nonlinear_arith)
            requires
                0 <= b <= l,
                0 <= wy,
        ;
        assert(5 * wx * l + 5 * wy * l + 5 * w == 5 * w * (l + 1)) by (nonlinear_arith)
            requires
                w == wx + wy,
        ;
        assert(0 <= 5 * wy * l) by (nonlinear_arith)
            requires
                0 <= wy,
                0 <= l,
        ;
    }
    let x = match x {
        Some(x) => x,
        None => {
            return (None, Ghost(cx + 1));
        },
    };
    let (y, Ghost(cy)) = sort(ms, mid, hi);
    let y = match y {
        Some(y) => y,
        None => {
            return (None, Ghost(cx + cy + 1));
        },
    };
    let (z, Ghost(cz)) = merge(ms, x, y, Ghost(lo as int), Ghost(mid as int), Ghost(hi as int));
    (z, Ghost(cx + cy + cz + 1))
}

/// Every name weighs at least one.
proof fn lemma_weight(ms: Seq<MemberX>, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        weight(ms, j) >= weight(ms, i) + (j - i),
    decreases j - i,
{
    if i < j {
        lemma_weight(ms, i, j - 1);
    }
}

/// Whether two of the members have the same name.
#[allow(unused_variables)]
pub fn has_repeated(ms: &[MemberX]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == repeated(ms@),
        r.1@ <= 10 * weight(ms@, ms@.len() as int) * (lg(ms@.len()) + 1) + 1,
{
    let ghost s = ms@;
    let ghost n = s.len();
    let ghost w = weight(s, n as int);
    if ms.len() < 2 {
        assert(0 <= 10 * w * (lg(n) + 1)) by (nonlinear_arith)
            requires
                0 <= w,
                0 <= lg(n),
        ;
        return (false, Ghost(1));
    }
    let (z, Ghost(c)) = sort(ms, 0, ms.len());
    proof {
        lemma_levels(n);
        lemma_lg_mono((n - 1) as nat, n);
        let l = levels(n) + 1;
        let g = lg(n) + 1;
        assert(weight(s, 0) == 0);
        assert(5 * w * l <= 10 * w * g) by (nonlinear_arith)
            requires
                0 <= w,
                0 <= l <= 2 * g,
        ;
    }
    match z {
        None => (true, Ghost(c)),
        Some(z) => {
            proof {
                assert forall|i: int, j: int| 0 <= i < j < s.len() implies (#[trigger] s[i]).name@ != (#[trigger] s[j]).name@ by {
                    assert(lists(z@, i) && lists(z@, j));
                    let a = choose|a: int| 0 <= a < z@.len() && #[trigger] z@[a] == i;
                    let b = choose|b: int| 0 <= b < z@.len() && #[trigger] z@[b] == j;
                    if a < b {
                        lemma_lt_not_eq(s[z@[a] as int].name@, s[z@[b] as int].name@);
                    } else {
                        lemma_lt_not_eq(s[z@[b] as int].name@, s[z@[a] as int].name@);
                    }
                }
            }
            (false, Ghost(c))
        },
    }
}

} // verus!
