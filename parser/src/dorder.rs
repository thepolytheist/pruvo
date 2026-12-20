//! The order of each element type's defaults (decision 0018, step 6: the tree; `tree::tag_attributes`
//! lists the defaulted attributes by where they bind): a group's entries sorted by their place in
//! the flat list of values (`dntab`), which is the order of the bindings. Each place is written as
//! a key of two characters, its high and low 32 bits, so the sort by name (`sortnames::sort_atts`)
//! sorts by place.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::sortnames::{lex_le, nm, sorted_perm, spans_ok, wrange};
use vstd::prelude::*;

verus! {

/// 2^32.
pub const SPLIT: u64 = 0x1_0000_0000;

/// The key of the place `e`: its high and low 32 bits.
pub open spec fn key2(e: nat) -> Seq<u32> {
    seq![(e / SPLIT as nat) as u32, (e % SPLIT as nat) as u32]
}

/// Keys of two characters are in the order of their places.
proof fn lemma_key2(e1: nat, e2: nat)
    requires
        e1 < 0x1_0000_0000_0000_0000,
        e2 < 0x1_0000_0000_0000_0000,
    ensures
        lex_le(key2(e1), key2(e2)) == (e1 <= e2),
{
    let s = SPLIT as nat;
    let (h1, l1) = (e1 / s, e1 % s);
    let (h2, l2) = (e2 / s, e2 % s);
    assert(e1 == h1 * s + l1 && l1 < s) by (nonlinear_arith)
        requires
            s == 0x1_0000_0000,
            h1 == e1 / s,
            l1 == e1 % s,
    ;
    assert(e2 == h2 * s + l2 && l2 < s) by (nonlinear_arith)
        requires
            s == 0x1_0000_0000,
            h2 == e2 / s,
            l2 == e2 % s,
    ;
    assert(h1 < s && h2 < s) by (nonlinear_arith)
        requires
            s == 0x1_0000_0000,
            e1 < 0x1_0000_0000_0000_0000,
            e2 < 0x1_0000_0000_0000_0000,
            h1 == e1 / s,
            h2 == e2 / s,
    ;
    let k1 = key2(e1);
    let k2 = key2(e2);
    assert(k1[0] == h1 as u32 && k1[1] == l1 as u32 && k2[0] == h2 as u32 && k2[1] == l2 as u32);
    assert(k1.drop_first() =~= seq![l1 as u32]);
    assert(k2.drop_first() =~= seq![l2 as u32]);
    assert(seq![l1 as u32].drop_first() =~= Seq::<u32>::empty());
    assert(seq![l2 as u32].drop_first() =~= Seq::<u32>::empty());
    reveal_with_fuel(lex_le, 3);
    if h1 < h2 {
        assert(e1 < e2) by (nonlinear_arith)
            requires
                e1 == h1 * s + l1,
                e2 == h2 * s + l2,
                l1 < s,
                h1 < h2,
        ;
    } else if h2 < h1 {
        assert(e2 < e1) by (nonlinear_arith)
            requires
                e1 == h1 * s + l1,
                e2 == h2 * s + l2,
                l2 < s,
                h2 < h1,
        ;
    }
}

/// The entries `v` sorted by place: `r` lists each once, in order of `end`.
pub open spec fn by_place(v: Seq<Att>, r: Seq<usize>) -> bool {
    &&& r.len() == v.len()
    &&& forall|k: int| 0 <= k < r.len() ==> #[trigger] r[k] < v.len()
    &&& forall|x: usize| x < v.len() ==> #[trigger] r.contains(x)
    &&& forall|p: int, q: int| 0 <= p < q < r.len() ==> v[#[trigger] r[p] as int].end < v[#[trigger] r[q] as int].end
}

/// What sorting `m` entries may cost: the keys, and the sort of keys of two characters.
pub open spec fn order_cost(m: nat) -> nat {
    crate::sortnames::sort_bound(4 * m, m) + 4 * m + 2
}

/// **The entries `v`, whose places differ, sorted by place.**
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn group_order(v: &[Att]) -> (r: (Vec<usize>, Ghost<nat>))
    requires
        forall|x: int, y: int| 0 <= x < y < v@.len() ==> (#[trigger] v@[x]).end != (#[trigger] v@[y]).end,
        v@.len() < usize::MAX / 4,
    ensures
        by_place(v@, r.0@),
        r.1@ <= order_cost(v@.len() as nat),
{
    let n = v.len();
    if n == 0 {
        let out: Vec<usize> = Vec::new();
        return (out, Ghost(1));
    }
    let mut u: Vec<u32> = Vec::new();
    let mut kv: Vec<Att> = Vec::new();
    let mut x: usize = 0;
    while x < n
        invariant
            n == v@.len(),
            n < usize::MAX / 4,
            x <= n,
            u@.len() == 2 * x,
            kv@.len() == x,
            forall|y: int|
                0 <= y < x ==> (#[trigger] kv@[y]).start == 2 * y && kv@[y].name_end == 2 * y + 2 && u@[2 * y] == key2(v@[y].end as nat)[0]
                    && u@[2 * y + 1] == key2(v@[y].end as nat)[1],
        decreases n - x,
    {
        let e = v[x].end as u64;
        let hi = (e / SPLIT) as u32;
        let lo = (e % SPLIT) as u32;
        let ghost u0 = u@;
        u.push(hi);
        u.push(lo);
        kv.push(Att { start: 2 * x, name_end: 2 * x + 2, end: 2 * x + 2 });
        proof {
            assert(hi == key2(v@[x as int].end as nat)[0] && lo == key2(v@[x as int].end as nat)[1]);
            assert(u@.subrange(0, 2 * x as int) =~= u0);
        }
        x += 1;
    }
    proof {
        assert(spans_ok(u@, kv@, 0, n as int));
        assert forall|y: int| 0 <= y < n implies nm(u@, kv@, y) == key2(v@[y].end as nat) by {
            assert(kv@[y].start == 2 * y);
            assert(nm(u@, kv@, y) =~= key2(v@[y].end as nat));
        }
        lemma_wrange_keys(kv@, n as int);
    }
    let (s, Ghost(c)) = crate::sortnames::sort_atts(u.as_slice(), kv.as_slice(), 0, n);
    proof {
        assert forall|p: int, q: int| 0 <= p < q < s@.len() implies v@[#[trigger] s@[p] as int].end < v@[#[trigger] s@[q] as int].end by {
            let a = s@[p] as int;
            let b = s@[q] as int;
            assert(lex_le(nm(u@, kv@, a), nm(u@, kv@, b)));
            lemma_key2(v@[a].end as nat, v@[b].end as nat);
            assert(a != b);
        }
        assert forall|xx: usize| xx < v@.len() implies #[trigger] s@.contains(xx) by {
            assert(0 <= xx < n);
        }
    }
    (s, Ghost(c + 4 * n as nat + 2))
}

/// The keys weigh four each.
proof fn lemma_wrange_keys(kv: Seq<Att>, n: int)
    requires
        0 <= n <= kv.len(),
        forall|y: int| 0 <= y < n ==> (#[trigger] kv[y]).start + 2 == kv[y].name_end,
    ensures
        wrange(kv, 0, n) == 4 * n,
    decreases n,
{
    if n > 0 {
        lemma_wrange_keys(kv, n - 1);
    }
}


/// Sorting a part costs no more than its share of sorting the whole.
proof fn lemma_order_part(m: nat, tot: nat, acc: nat, done: nat, i: nat)
    requires
        done + m <= tot,
        acc <= 100 * done * (crate::sortnames::clog(tot) + 1) + 28 * done + 4 * i,
    ensures
        acc + order_cost(m) + 1 <= 100 * (done + m) * (crate::sortnames::clog(tot) + 1) + 28 * (done + m) + 4 * (i + 1),
{
    crate::sortnames::lemma_clog_mono(m, tot);
    let c = crate::sortnames::clog(tot);
    let cm = crate::sortnames::clog(m);
    assert(20 * (4 * m + m) * (cm + 1) <= 100 * m * (c + 1)) by (nonlinear_arith)
        requires
            cm <= c,
    ;
    assert(100 * (done + m) * (c + 1) == 100 * done * (c + 1) + 100 * m * (c + 1)) by (nonlinear_arith);
}

/// Sizes of more groups are no smaller.
proof fn lemma_gsize_mono(gs: Seq<crate::firstdef::BGroup>, k: int, n: int)
    requires
        0 <= k <= n,
    ensures
        crate::dtag::gsize(gs, k) <= crate::dtag::gsize(gs, n),
    decreases n - k,
{
    if k < n {
        lemma_gsize_mono(gs, k, n - 1);
    }
}

/// What ordering groups of `tot` entries in all, `g` groups, may cost.
pub open spec fn orders_cost(tot: nat, g: nat) -> nat {
    100 * tot * (crate::sortnames::clog(tot) + 1) + 28 * tot + 4 * g + 1
}

/// **Each group's entries sorted by place** (`by_place`).
#[verifier::spinoff_prover]
pub fn group_orders(gs: &[crate::firstdef::BGroup]) -> (r: (Vec<Vec<usize>>, Ghost<nat>))
    requires
        forall|i: int, x: int, y: int|
            0 <= i < gs@.len() && 0 <= x < y < gs@[i].atts@.len() ==> (#[trigger] gs@[i].atts@[x]).end != (#[trigger] gs@[i].atts@[y]).end,
        forall|i: int| 0 <= i < gs@.len() ==> (#[trigger] gs@[i]).atts@.len() < usize::MAX / 4,
    ensures
        r.0@.len() == gs@.len(),
        forall|i: int| 0 <= i < gs@.len() ==> by_place(gs@[i].atts@, (#[trigger] r.0@[i])@),
        r.1@ <= orders_cost(crate::dtag::gsize(gs@, gs@.len() as int), gs@.len() as nat),
{
    let ghost tot = crate::dtag::gsize(gs@, gs@.len() as int);
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        assert forall|k: int| 0 <= k <= gs@.len() implies #[trigger] crate::dtag::gsize(gs@, k) <= tot by {
            lemma_gsize_mono(gs@, k, gs@.len() as int);
        }
    }
    while i < gs.len()
        invariant
            i <= gs@.len(),
            out@.len() == i,
            tot == crate::dtag::gsize(gs@, gs@.len() as int),
            forall|k: int| 0 <= k <= gs@.len() ==> #[trigger] crate::dtag::gsize(gs@, k) <= tot,
            forall|i2: int, x: int, y: int|
                0 <= i2 < gs@.len() && 0 <= x < y < gs@[i2].atts@.len() ==> (#[trigger] gs@[i2].atts@[x]).end != (#[trigger] gs@[i2].atts@[y]).end,
            forall|i2: int| 0 <= i2 < gs@.len() ==> (#[trigger] gs@[i2]).atts@.len() < usize::MAX / 4,
            forall|k: int| 0 <= k < i ==> by_place(gs@[k].atts@, (#[trigger] out@[k])@),
            cost <= 100 * crate::dtag::gsize(gs@, i as int) * (crate::sortnames::clog(tot) + 1) + 28 * crate::dtag::gsize(gs@, i as int) + 4 * i,
        decreases gs@.len() - i,
    {
        let (o, Ghost(c)) = group_order(gs[i].atts.as_slice());
        proof {
            let done = crate::dtag::gsize(gs@, i as int);
            let m = gs@[i as int].atts@.len() as nat;
            assert(crate::dtag::gsize(gs@, i + 1) == done + m);
            assert(done + m <= tot);
            lemma_order_part(m, tot, cost, done, i as nat);
            cost = cost + c + 1;
        }
        out.push(o);
        i += 1;
    }
    (out, Ghost(cost + 1))
}

} // verus!
