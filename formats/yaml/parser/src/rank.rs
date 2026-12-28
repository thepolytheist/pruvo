//! Giving equal names equal numbers, by sorting them. No hashing, so no input can make it slow.
//!
//! The names' indices are merge sorted by name, and by index where names are equal, so equal names end
//! up side by side. [`rank`] then numbers them from left to right. This is `names.rs` of the TOML parser.

#[cfg(verus_only)]
use crate::theorems::lg;
use vstd::prelude::*;

verus! {

// --- The size of names ----------------------------------------------------------------------------

/// The weight of the names from `i` to `j`: their characters, and one for each.
pub open spec fn weight(names: Seq<Vec<u32>>, i: int, j: int) -> nat
    decreases j - i,
{
    if j <= i {
        0
    } else {
        weight(names, i, j - 1) + names[j - 1]@.len() + 1
    }
}

pub proof fn lemma_weight_same(a: Seq<Vec<u32>>, b: Seq<Vec<u32>>, i: int, j: int)
    requires
        0 <= i,
        j <= a.len(),
        j <= b.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] a[k] == b[k],
    ensures
        weight(a, i, j) == weight(b, i, j),
    decreases j - i,
{
    if i < j {
        lemma_weight_same(a, b, i, j - 1);
        assert(a[j - 1] == b[j - 1]);
    }
}

pub proof fn lemma_weight_split(names: Seq<Vec<u32>>, i: int, m: int, j: int)
    requires
        i <= m <= j,
    ensures
        weight(names, i, j) == weight(names, i, m) + weight(names, m, j),
        weight(names, m, j) >= j - m,
    decreases j - m,
{
    if m < j {
        lemma_weight_split(names, i, m, j - 1);
    }
}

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

/// The name at `i` comes before the one at `j`, or they are equal and `i` does.
pub open spec fn before(ns: Seq<Vec<u32>>, i: int, j: int) -> bool {
    lt(ns[i]@, ns[j]@) || (ns[i]@ == ns[j]@ && i < j)
}

proof fn lemma_before_trans(ns: Seq<Vec<u32>>, i: int, j: int, k: int)
    requires
        before(ns, i, j),
        before(ns, j, k),
    ensures
        before(ns, i, k),
{
    if lt(ns[i]@, ns[j]@) && lt(ns[j]@, ns[k]@) {
        lemma_lt_trans(ns[i]@, ns[j]@, ns[k]@);
    }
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

/// The weight of the first `k` names that `r` lists.
spec fn listed(ns: Seq<Vec<u32>>, r: Seq<usize>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        listed(ns, r, k - 1) + ns[r[k - 1] as int]@.len() + 1
    }
}

proof fn lemma_listed_push(ns: Seq<Vec<u32>>, r: Seq<usize>, x: usize, k: int)
    requires
        k <= r.len(),
    ensures
        listed(ns, r.push(x), k) == listed(ns, r, k),
    decreases k,
{
    if k > 0 {
        lemma_listed_push(ns, r, x, k - 1);
    }
}

proof fn lemma_listed_mono(ns: Seq<Vec<u32>>, r: Seq<usize>, i: int, j: int)
    requires
        i <= j,
    ensures
        listed(ns, r, i) <= listed(ns, r, j),
    decreases j - i,
{
    if i < j {
        lemma_listed_mono(ns, r, i, j - 1);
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
spec fn sorted(ns: Seq<Vec<u32>>, r: Seq<usize>, lo: int, hi: int) -> bool {
    &&& 0 <= lo <= hi <= ns.len()
    &&& forall|i: int| 0 <= i < r.len() ==> lo <= #[trigger] r[i] < hi
    &&& forall|i: int, j: int| 0 <= i < j < r.len() ==> before(ns, #[trigger] r[i] as int, #[trigger] r[j] as int)
}

/// `r` lists `k`.
pub open spec fn lists(r: Seq<usize>, k: int) -> bool {
    exists|i: int| 0 <= i < r.len() && #[trigger] r[i] == k
}

/// `r` lists every index from `lo` to `hi`.
spec fn covers(r: Seq<usize>, lo: int, hi: int) -> bool {
    forall|k: int| lo <= k < hi ==> #[trigger] lists(r, k)
}

/// `out` is what the merge has listed when it has taken `i` of `x` and `j` of `y`.
spec fn merging(ns: Seq<Vec<u32>>, x: Seq<usize>, y: Seq<usize>, i: int, j: int, out: Seq<usize>) -> bool {
    &&& 0 <= i <= x.len()
    &&& 0 <= j <= y.len()
    &&& out.len() == i + j
    &&& forall|a: int, b: int| 0 <= a < out.len() && i <= b < x.len() ==> before(ns, #[trigger] out[a] as int, #[trigger] x[b] as int)
    &&& forall|a: int, b: int| 0 <= a < out.len() && j <= b < y.len() ==> before(ns, #[trigger] out[a] as int, #[trigger] y[b] as int)
    &&& forall|a: int| 0 <= a < i ==> lists(out, #[trigger] x[a] as int)
    &&& forall|a: int| 0 <= a < j ==> lists(out, #[trigger] y[a] as int)
    &&& listed(ns, out, out.len() as int) == listed(ns, x, i) + listed(ns, y, j)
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
proof fn lemma_take(ns: Seq<Vec<u32>>, x: Seq<usize>, y: Seq<usize>, i: int, j: int, out: Seq<usize>, lo: int, hi: int)
    requires
        merging(ns, x, y, i, j, out) || merging(ns, y, x, j, i, out),
        sorted(ns, x, lo, hi),
        sorted(ns, y, lo, hi),
        sorted(ns, out, lo, hi),
        i < x.len(),
        j < y.len() ==> before(ns, x[i] as int, y[j] as int),
    ensures
        merging(ns, x, y, i + 1, j, out.push(x[i])),
        merging(ns, y, x, j, i + 1, out.push(x[i])),
        sorted(ns, out.push(x[i]), lo, hi),
{
    let o2 = out.push(x[i]);
    let e = x[i] as int;
    lemma_lists_push(out, x[i]);
    lemma_listed_push(ns, out, x[i], out.len() as int);
    assert forall|b: int| j <= b < y.len() implies before(ns, e, #[trigger] y[b] as int) by {
        if b > j {
            lemma_before_trans(ns, e, y[j] as int, y[b] as int);
        }
    }
    assert forall|a: int, b: int| 0 <= a < o2.len() && i + 1 <= b < x.len() implies before(ns, #[trigger] o2[a] as int, #[trigger] x[b] as int) by {
        if a < out.len() {
            assert(o2[a] == out[a]);
        }
    }
    assert forall|a: int, b: int| 0 <= a < o2.len() && j <= b < y.len() implies before(ns, #[trigger] o2[a] as int, #[trigger] y[b] as int) by {
        if a < out.len() {
            assert(o2[a] == out[a]);
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < o2.len() implies before(ns, #[trigger] o2[a] as int, #[trigger] o2[b] as int) by {
        assert(o2[a] == out[a]);
        if b < out.len() {
            assert(o2[b] == out[b]);
        }
    }
}

/// Merges two sorted lists of different indices into one.
fn merge(ns: &[Vec<u32>], x: Vec<usize>, y: Vec<usize>, Ghost(lo): Ghost<int>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>) -> (z: (
    Vec<usize>,
    Ghost<nat>,
))
    requires
        sorted(ns@, x@, lo, mid),
        sorted(ns@, y@, mid, hi),
        covers(x@, lo, mid),
        covers(y@, mid, hi),
    ensures
        sorted(ns@, z.0@, lo, hi),
        covers(z.0@, lo, hi),
        z.0@.len() == x@.len() + y@.len(),
        listed(ns@, z.0@, z.0@.len() as int) == listed(ns@, x@, x@.len() as int) + listed(ns@, y@, y@.len() as int),
        z.1@ <= 3 * (listed(ns@, x@, x@.len() as int) + listed(ns@, y@, y@.len() as int)),
{
    let ghost s = ns@;
    let ghost nx = x@.len() as int;
    let ghost ny = y@.len() as int;
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    let ghost mut cost: nat = 0;
    while i < x.len() || j < y.len()
        invariant
            s == ns@,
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
            let (o, Ghost(c)) = compare(&ns[x[i]], &ns[y[j]]);
            proof {
                cost = cost + c;
            }
            match o {
                Order::Less | Order::Equal => true,
                Order::Greater => false,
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
    (out, Ghost(cost))
}

/// Sorts the indices from `lo` to `hi` by name. The calls nest as deep as the
/// range can be halved.
#[allow(clippy::vec_init_then_push)]
fn sort(ns: &[Vec<u32>], lo: usize, hi: usize) -> (z: (Vec<usize>, Ghost<nat>))
    requires
        lo < hi <= ns@.len(),
    ensures
        sorted(ns@, z.0@, lo as int, hi as int),
        covers(z.0@, lo as int, hi as int),
        z.0@.len() == hi - lo,
        listed(ns@, z.0@, z.0@.len() as int) == weight(ns@, lo as int, hi as int),
        z.1@ <= 5 * weight(ns@, lo as int, hi as int) * (levels((hi - lo) as nat) + 1),
    decreases hi - lo,
{
    let ghost s = ns@;
    let ghost w = weight(s, lo as int, hi as int);
    let ghost l = levels((hi - lo) as nat);
    if hi - lo == 1 {
        let mut z: Vec<usize> = Vec::new();
        z.push(lo);
        proof {
            assert(z@[0] == lo);
            assert(lists(z@, lo as int));
            assert(listed(s, z@, 0) == 0);
            assert(listed(s, z@, 1) == s[lo as int]@.len() + 1);
            assert(weight(s, lo as int, lo as int) == 0);
            assert(weight(s, lo as int, lo + 1) == s[lo as int]@.len() + 1);
            assert(l == 0);
            assert(5 * w * (l + 1) == 5 * w) by (nonlinear_arith)
                requires
                    l == 0,
            ;
        }
        return (z, Ghost(2));
    }
    let mid = lo + (hi - lo) / 2;
    let (x, Ghost(cx)) = sort(ns, lo, mid);
    let ghost wx = weight(s, lo as int, mid as int);
    let ghost wy = weight(s, mid as int, hi as int);
    proof {
        lemma_weight_split(s, lo as int, mid as int, hi as int);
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
    let (y, Ghost(cy)) = sort(ns, mid, hi);
    let (z, Ghost(cz)) = merge(ns, x, y, Ghost(lo as int), Ghost(mid as int), Ghost(hi as int));
    (z, Ghost(cx + cy + cz + 1))
}

/// The numbers say which of the names are equal.
pub open spec fn ranked(ns: Seq<Vec<u32>>, r: Seq<usize>) -> bool {
    &&& r.len() == ns.len()
    &&& forall|i: int| 0 <= i < r.len() ==> #[trigger] r[i] < ns.len()
    &&& forall|i: int, j: int| 0 <= i < ns.len() && 0 <= j < ns.len() ==> (#[trigger] r[i] == #[trigger] r[j] <==> ns[i]@ == ns[j]@)
}

/// The first `n` of the sorted names have their numbers, the last of them `cur`.
spec fn ranking(ns: Seq<Vec<u32>>, z: Seq<usize>, r: Seq<usize>, n: int, cur: int) -> bool {
    &&& r.len() == ns.len()
    &&& forall|a: int| 0 <= a < n ==> #[trigger] r[z[a] as int] <= cur
    &&& n > 0 ==> r[z[n - 1] as int] == cur
    &&& forall|a: int, b: int| 0 <= a < b < n ==> (r[#[trigger] z[a] as int] == r[#[trigger] z[b] as int] <==> ns[z[a] as int]@ == ns[z[b] as int]@)
}

/// The next name has the same number as the one before it, or the next number.
proof fn lemma_ranking(ns: Seq<Vec<u32>>, z: Seq<usize>, r: Seq<usize>, n: int, cur: int, next: usize)
    requires
        sorted(ns, z, 0, ns.len() as int),
        0 < n < z.len(),
        ranking(ns, z, r, n, cur),
        next == if ns[z[n - 1] as int]@ == ns[z[n] as int]@ {
            cur
        } else {
            cur + 1
        },
    ensures
        ranking(ns, z, r.update(z[n] as int, next), n + 1, next as int),
{
    let r2 = r.update(z[n] as int, next);
    let e = z[n] as int;
    let d = z[n - 1] as int;
    assert(before(ns, d, e));
    assert forall|a: int| 0 <= a < n implies r2[#[trigger] z[a] as int] == r[z[a] as int] by {
        assert(before(ns, z[a] as int, e));
        assert(z[a] != z[n]) by {
            if lt(ns[e]@, ns[e]@) {
                lemma_lt_irrefl(ns[e]@);
            }
        }
    }
    assert forall|a: int| 0 <= a < n implies (r2[#[trigger] z[a] as int] == r2[e] <==> ns[z[a] as int]@ == ns[e]@) by {
        let x = z[a] as int;
        if a < n - 1 {
            assert(before(ns, x, d));
            if ns[d]@ != ns[e]@ && ns[x]@ == ns[e]@ {
                // Then the one between them is both after and before that name.
                assert(lt(ns[d]@, ns[e]@));
                if lt(ns[x]@, ns[d]@) {
                    lemma_lt_trans(ns[x]@, ns[d]@, ns[e]@);
                }
                lemma_lt_irrefl(ns[e]@);
            }
        }
    }
}

pub proof fn lemma_lt_irrefl(a: Seq<u32>)
    ensures
        !lt(a, a),
{
}

/// Numbers the names so that equal ones have the same number.
pub fn rank(ns: &[Vec<u32>]) -> (r: (Vec<usize>, Ghost<nat>))
    ensures
        ranked(ns@, r.0@),
        r.1@ <= 14 * weight(ns@, 0, ns@.len() as int) * (lg(ns@.len()) + 1) + 1,
{
    let ghost s = ns@;
    let ghost n = s.len();
    let ghost w = weight(s, 0, n as int);
    let ghost g = lg(n) + 1;
    let mut r: Vec<usize> = Vec::new();
    if ns.is_empty() {
        assert(0 <= 14 * w * g) by (nonlinear_arith)
            requires
                0 <= w,
                0 <= g,
        ;
        return (r, Ghost(1));
    }
    let (z, Ghost(c)) = sort(ns, 0, ns.len());
    let ghost zs = z@;
    proof {
        lemma_levels(n);
        lemma_lg_mono((n - 1) as nat, n);
        let l = levels(n) + 1;
        assert(l <= 2 * g);
        lemma_weight_split(s, 0, 0, n as int);
        assert(5 * w * l <= 10 * w * g) by (nonlinear_arith)
            requires
                0 <= w,
                0 <= l <= 2 * g,
        ;
        assert(10 * w * g + 4 * w <= 14 * w * g) by (nonlinear_arith)
            requires
                0 <= w,
                1 <= g,
        ;
        lemma_listed_count(s, zs, zs.len() as int);
        assert(lists(zs, 0));
    }
    let mut i: usize = 0;
    while i < ns.len()
        invariant
            i <= ns@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] r@[k] == 0,
        decreases ns@.len() - i,
    {
        r.push(0);
        i += 1;
    }
    let mut cur: usize = 0;
    let mut i: usize = 1;
    // Each comparison is within the length of the names it compares, and one.
    let ghost mut c2: nat = 0;
    while i < z.len()
        invariant
            s == ns@,
            zs == z@,
            n == s.len(),
            sorted(s, zs, 0, n as int),
            zs.len() == n,
            1 <= i <= zs.len(),
            cur < i,
            ranking(s, zs, r@, i as int, cur as int),
            forall|k: int| 0 <= k < n ==> #[trigger] r@[k] < i,
            c2 <= listed(s, zs, i as int),
        decreases zs.len() - i,
    {
        let a = z[i - 1];
        let b = z[i];
        let (o, Ghost(c3)) = compare(&ns[a], &ns[b]);
        let next = match o {
            Order::Equal => cur,
            _ => cur + 1,
        };
        proof {
            match o {
                Order::Equal => {},
                _ => {
                    lemma_lt_irrefl(s[a as int]@);
                },
            }
            lemma_ranking(s, zs, r@, i as int, cur as int, next);
            c2 = c2 + c3;
        }
        r.set(b, next);
        cur = next;
        i += 1;
    }
    proof {
        assert forall|x: int, y: int| 0 <= x < n && 0 <= y < n implies (#[trigger] r@[x] == #[trigger] r@[y] <==> s[x]@ == s[y]@) by {
            assert(lists(zs, x) && lists(zs, y));
            let a = choose|a: int| 0 <= a < zs.len() && #[trigger] zs[a] == x;
            let b = choose|b: int| 0 <= b < zs.len() && #[trigger] zs[b] == y;
            if a < b {
                assert(r@[zs[a] as int] == r@[zs[b] as int] <==> s[zs[a] as int]@ == s[zs[b] as int]@);
            } else if b < a {
                assert(r@[zs[b] as int] == r@[zs[a] as int] <==> s[zs[b] as int]@ == s[zs[a] as int]@);
            }
        }
    }
    // One step to make each number, and one and a comparison to set it.
    (r, Ghost((c + 2 * n + c2 + 1) as nat))
}

/// The names' indices in the order of the names.
pub open spec fn ordered(ns: Seq<Vec<u32>>, r: Seq<usize>) -> bool {
    &&& r.len() == ns.len()
    &&& forall|i: int| 0 <= i < r.len() ==> #[trigger] r[i] < ns.len()
    &&& forall|k: int| 0 <= k < ns.len() ==> #[trigger] lists(r, k)
    &&& forall|i: int, j: int|
        0 <= i < j < r.len() ==> before(ns, #[trigger] r[i] as int, #[trigger] r[j] as int)
}

/// Sorts the names, and gives their indices.
pub fn order(ns: &[Vec<u32>]) -> (r: (Vec<usize>, Ghost<nat>))
    ensures
        ordered(ns@, r.0@),
        r.1@ <= 10 * weight(ns@, 0, ns@.len() as int) * (lg(ns@.len()) + 1) + 1,
{
    let ghost w = weight(ns@, 0, ns@.len() as int);
    let ghost g = lg(ns@.len()) + 1;
    if ns.is_empty() {
        assert(0 <= 10 * w * g) by (nonlinear_arith)
            requires
                0 <= w,
                0 <= g,
        ;
        return (Vec::new(), Ghost(1));
    }
    proof {
        let n = ns@.len();
        lemma_levels(n);
        lemma_lg_mono((n - 1) as nat, n);
        let l = levels(n) + 1;
        assert(5 * w * l <= 10 * w * g) by (nonlinear_arith)
            requires
                0 <= w,
                0 <= l <= 2 * g,
        ;
    }
    sort(ns, 0, ns.len())
}

/// Every name listed weighs at least one.
proof fn lemma_listed_count(ns: Seq<Vec<u32>>, r: Seq<usize>, k: int)
    requires
        0 <= k,
    ensures
        listed(ns, r, k) >= k,
    decreases k,
{
    if k > 0 {
        lemma_listed_count(ns, r, k - 1);
    }
}

} // verus!
