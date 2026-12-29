//! Numbering the nodes of a graph without cycles so that equal ones have the same number. Two nodes are equal if
//! their labels are the same and so are what they link to.
//!
//! The nodes go level by level, those that link to nothing first. A node's name is its label and the numbers of
//! what it links to, so equal nodes of a level have equal names, which [`crate::rank`] finds by sorting. So each
//! node is read a few times, however deep it is and however many link to it.

#[cfg(verus_only)]
use crate::checks::*;
#[cfg(verus_only)]
use crate::rank::{
    before, lemma_lg_mono, lemma_lt_irrefl, lists, lt, lt_at, ordered, ranked, weight,
};
use crate::rank::{order, rank};
#[cfg(verus_only)]
use crate::theorems::lg;
use vstd::prelude::*;

verus! {

/// A node. If it is a `map`, its links are keys and values in turn, whose order does not matter.
pub struct Link {
    pub label: Vec<u32>,
    pub map: bool,
    pub kids: Vec<usize>,
}

// --- What the numbers say -------------------------------------------------------------------------

/// Every node links to nodes before it, and a map to as many values as keys.
pub open spec fn linked(ls: Seq<Link>) -> bool {
    &&& forall|k: int, i: int|
        0 <= k < ls.len() && 0 <= i < ls[k].kids@.len() ==> (#[trigger] ls[k].kids@[i]) < k
    &&& forall|k: int| 0 <= k < ls.len() && (#[trigger] ls[k]).map ==> ls[k].kids@.len() % 2 == 0
}

/// The number of the `i`th node that `a` links to.
pub open spec fn kid(a: Link, i: int, ids: Seq<usize>) -> usize {
    ids[a.kids@[i] as int]
}

/// The `i`th entry of `a` is the `j`th of `b`.
pub open spec fn same_pair(a: Link, i: int, b: Link, j: int, ids: Seq<usize>) -> bool {
    kid(a, 2 * i, ids) == kid(b, 2 * j, ids) && kid(a, 2 * i + 1, ids) == kid(b, 2 * j + 1, ids)
}

/// `a` has an entry like the `i`th of `b`.
pub open spec fn has_pair(a: Link, b: Link, i: int, ids: Seq<usize>) -> bool {
    exists|j: int| 0 <= 2 * j < a.kids@.len() && #[trigger] same_pair(b, i, a, j, ids)
}

pub open spec fn same_links(a: Link, b: Link, ids: Seq<usize>) -> bool {
    &&& a.map == b.map
    &&& a.label@ == b.label@
    &&& a.kids@.len() == b.kids@.len()
    &&& if a.map {
        forall|i: int| 0 <= 2 * i < a.kids@.len() ==> #[trigger] has_pair(b, a, i, ids)
    } else {
        forall|i: int| 0 <= i < a.kids@.len() ==> #[trigger] kid(a, i, ids) == kid(b, i, ids)
    }
}

/// The `i`th and the `j`th key of `a` have the same number.
pub open spec fn same_keys(a: Link, i: int, j: int, ids: Seq<usize>) -> bool {
    kid(a, 2 * i, ids) == kid(a, 2 * j, ids)
}

/// No two keys have the same number.
pub open spec fn distinct(a: Link, ids: Seq<usize>) -> bool {
    a.map ==> forall|i: int, j: int| 0 <= i < j && 2 * j < a.kids@.len() ==> !#[trigger] same_keys(a, i, j, ids)
}

/// The numbers of the nodes `done` are right.
pub open spec fn numbered(ls: Seq<Link>, ids: Seq<usize>, done: spec_fn(int) -> bool) -> bool {
    &&& ids.len() == ls.len()
    &&& forall|k: int, i: int|
        0 <= k < ls.len() && done(k) && 0 <= i < ls[k].kids@.len() ==> done(#[trigger] ls[k].kids@[i] as int)
    &&& forall|k: int| 0 <= k < ls.len() && #[trigger] done(k) ==> distinct(ls[k], ids)
    &&& forall|a: int, b: int|
        0 <= a < ls.len() && 0 <= b < ls.len() && #[trigger] done(a) && #[trigger] done(b) ==> (ids[a] == ids[b]
            <==> same_links(ls[a], ls[b], ids))
}

/// The keys `i` and `j` of the node `k` are equal, and everything under it has its number.
pub open spec fn repeated(ls: Seq<Link>, ids: Seq<usize>, done: spec_fn(int) -> bool, k: int, i: int, j: int) -> bool {
    &&& numbered(ls, ids, done)
    &&& 0 <= k < ls.len()
    &&& ls[k].map
    &&& 0 <= i < j
    &&& 2 * j < ls[k].kids@.len()
    &&& forall|i: int| 0 <= i < ls[k].kids@.len() ==> done(#[trigger] ls[k].kids@[i] as int)
    &&& same_keys(ls[k], i, j, ids)
}

/// The size of a node.
pub open spec fn link_size(a: Link) -> nat {
    1 + a.label@.len() + a.kids@.len()
}

pub open spec fn links_size(ls: Seq<Link>) -> nat
    decreases ls.len(),
{
    if ls.len() == 0 {
        0
    } else {
        links_size(ls.drop_last()) + link_size(ls.last())
    }
}

// --- Numbers in names -----------------------------------------------------------------------------

pub open spec fn high(x: usize) -> u32 {
    (x as u64 / 0x1_0000_0000) as u32
}

pub open spec fn low(x: usize) -> u32 {
    (x as u64 % 0x1_0000_0000) as u32
}

pub fn split(x: usize) -> (r: (u32, u32))
    ensures
        r.0 == high(x),
        r.1 == low(x),
{
    ((x as u64 / 0x1_0000_0000) as u32, (x as u64 % 0x1_0000_0000) as u32)
}

pub proof fn lemma_split(x: usize, y: usize)
    ensures
        high(x) == high(y) && low(x) == low(y) ==> x == y,
        x < y <==> high(x) < high(y) || (high(x) == high(y) && low(x) < low(y)),
{
    let a = x as u64;
    let b = y as u64;
    assert(a / 0x1_0000_0000 < 0x1_0000_0000);
    assert(b / 0x1_0000_0000 < 0x1_0000_0000);
}

/// The numbers `xs` as characters.
spec fn spelled(xs: Seq<usize>) -> Seq<u32> {
    Seq::new(
        2 * xs.len(),
        |i: int|
            if i % 2 == 0 {
                high(xs[i / 2])
            } else {
                low(xs[i / 2])
            },
    )
}

proof fn lemma_spelled(a: Seq<usize>, b: Seq<usize>)
    requires
        spelled(a) == spelled(b),
    ensures
        a == b,
{
    assert(spelled(a).len() == 2 * a.len() && spelled(b).len() == 2 * b.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(spelled(a)[2 * i] == high(a[i]));
        assert(spelled(b)[2 * i] == high(b[i]));
        assert(spelled(a)[2 * i + 1] == low(a[i]));
        assert(spelled(b)[2 * i + 1] == low(b[i]));
        lemma_split(a[i], b[i]);
    }
    assert(a =~= b);
}

proof fn lemma_spelled_push(a: Seq<usize>, x: usize)
    ensures
        spelled(a.push(x)) == spelled(a).push(high(x)).push(low(x)),
{
    assert(spelled(a.push(x)) =~= spelled(a).push(high(x)).push(low(x)));
}

// --- The name of a node ---------------------------------------------------------------------------

/// `xs` has the `i`th entry of `a` at `j`.
spec fn pair_in(a: Link, i: int, xs: Seq<usize>, j: int, ids: Seq<usize>) -> bool {
    xs[2 * j] == kid(a, 2 * i, ids) && xs[2 * j + 1] == kid(a, 2 * i + 1, ids)
}

spec fn placed(a: Link, i: int, xs: Seq<usize>, ids: Seq<usize>) -> bool {
    exists|j: int| 0 <= 2 * j < xs.len() && #[trigger] pair_in(a, i, xs, j, ids)
}

spec fn found(a: Link, xs: Seq<usize>, j: int, ids: Seq<usize>) -> bool {
    exists|i: int| 0 <= 2 * i < a.kids@.len() && #[trigger] pair_in(a, i, xs, j, ids)
}

/// The keys in `xs` increase.
spec fn increasing(xs: Seq<usize>) -> bool {
    forall|i: int, j: int| 0 <= i < j && 2 * j < xs.len() ==> #[trigger] key_of(xs, i) < #[trigger] key_of(xs, j)
}

spec fn key_of(xs: Seq<usize>, i: int) -> usize {
    xs[2 * i]
}

/// `ys` has the `i`th entry of `xs`.
spec fn key_among(xs: Seq<usize>, i: int, ys: Seq<usize>) -> bool {
    exists|j: int|
        0 <= j && 2 * j < ys.len() && #[trigger] key_of(ys, j) == key_of(xs, i) && ys[2 * j + 1] == xs[2 * i + 1]
}

/// `xs` lists the numbers of what `a` links to, in the order of the keys if it is a map.
spec fn listing(a: Link, ids: Seq<usize>, xs: Seq<usize>) -> bool {
    &&& xs.len() == a.kids@.len()
    &&& if a.map {
        &&& increasing(xs)
        &&& forall|i: int| 0 <= 2 * i < xs.len() ==> #[trigger] placed(a, i, xs, ids)
        &&& forall|j: int| 0 <= 2 * j < xs.len() ==> #[trigger] found(a, xs, j, ids)
    } else {
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] == kid(a, i, ids)
    }
}

/// If the keys of `xs` are among those of `ys`, as many and in order too, they are the same ones.
proof fn lemma_increasing(xs: Seq<usize>, ys: Seq<usize>, f: spec_fn(int) -> int)
    requires
        increasing(xs),
        increasing(ys),
        xs.len() == ys.len(),
        forall|i: int|
            0 <= i && 2 * i < xs.len() ==> 0 <= #[trigger] f(i) && 2 * f(i) < ys.len() && key_of(xs, i) == key_of(ys, f(i)),
    ensures
        forall|i: int| 0 <= i && 2 * i < xs.len() ==> #[trigger] f(i) == i,
{
    assert forall|i: int| 0 <= i && 2 * i < xs.len() implies #[trigger] f(i) == i by {
        lemma_at_least(xs, ys, f, i);
        lemma_at_most(xs, ys, f, i);
    }
}

proof fn lemma_at_least(xs: Seq<usize>, ys: Seq<usize>, f: spec_fn(int) -> int, i: int)
    requires
        increasing(xs),
        increasing(ys),
        xs.len() == ys.len(),
        0 <= i,
        2 * i < xs.len(),
        forall|i: int|
            0 <= i && 2 * i < xs.len() ==> 0 <= #[trigger] f(i) && 2 * f(i) < ys.len() && key_of(xs, i) == key_of(ys, f(i)),
    ensures
        f(i) >= i,
    decreases i,
{
    if i > 0 {
        lemma_at_least(xs, ys, f, i - 1);
        assert(key_of(xs, i - 1) < key_of(xs, i));
        let a = f(i - 1);
        let b = f(i);
        if b < a {
            assert(key_of(ys, b) < key_of(ys, a));
        }
    }
}

proof fn lemma_at_most(xs: Seq<usize>, ys: Seq<usize>, f: spec_fn(int) -> int, i: int)
    requires
        increasing(xs),
        increasing(ys),
        xs.len() == ys.len(),
        0 <= i,
        2 * i < xs.len(),
        forall|i: int|
            0 <= i && 2 * i < xs.len() ==> 0 <= #[trigger] f(i) && 2 * f(i) < ys.len() && key_of(xs, i) == key_of(ys, f(i)),
    ensures
        f(i) <= i,
    decreases xs.len() - i,
{
    if 2 * (i + 1) < xs.len() {
        lemma_at_most(xs, ys, f, i + 1);
        assert(key_of(xs, i) < key_of(xs, i + 1));
        let a = f(i + 1);
        let b = f(i);
        if a < b {
            assert(key_of(ys, a) < key_of(ys, b));
        }
    }
}

proof fn lemma_listing(a: Link, b: Link, ids: Seq<usize>, xs: Seq<usize>, ys: Seq<usize>)
    requires
        listing(a, ids, xs),
        listing(b, ids, ys),
        a.map == b.map,
        a.label@ == b.label@,
        a.map ==> a.kids@.len() % 2 == 0,
    ensures
        xs == ys <==> same_links(a, b, ids),
{
    if !a.map {
        if xs == ys {
            assert forall|i: int| 0 <= i < a.kids@.len() implies #[trigger] kid(a, i, ids) == kid(b, i, ids) by {
                assert(xs[i] == ys[i]);
            }
        }
        if same_links(a, b, ids) {
            assert forall|i: int| 0 <= i < xs.len() implies xs[i] == ys[i] by {
                assert(kid(a, i, ids) == kid(b, i, ids));
            }
            assert(xs =~= ys);
        }
        return;
    }
    if xs == ys {
        assert forall|i: int| 0 <= 2 * i < a.kids@.len() implies #[trigger] has_pair(b, a, i, ids) by {
            assert(placed(a, i, xs, ids));
            let j = choose|j: int| 0 <= 2 * j < xs.len() && #[trigger] pair_in(a, i, xs, j, ids);
            assert(found(b, ys, j, ids));
            let l = choose|l: int| 0 <= 2 * l < b.kids@.len() && #[trigger] pair_in(b, l, ys, j, ids);
            assert(same_pair(a, i, b, l, ids));
        }
    }
    if same_links(a, b, ids) {
        assert forall|i: int| 0 <= i && 2 * i < xs.len() implies #[trigger] key_among(xs, i, ys) by {
            assert(found(a, xs, i, ids));
            let l = choose|l: int| 0 <= 2 * l < a.kids@.len() && #[trigger] pair_in(a, l, xs, i, ids);
            assert(has_pair(b, a, l, ids));
            let m = choose|m: int| 0 <= 2 * m < b.kids@.len() && #[trigger] same_pair(a, l, b, m, ids);
            assert(placed(b, m, ys, ids));
            let j = choose|j: int| 0 <= 2 * j < ys.len() && #[trigger] pair_in(b, m, ys, j, ids);
            assert(key_of(ys, j) == key_of(xs, i));
        }
        let f = |i: int|
            choose|j: int|
                0 <= j && 2 * j < ys.len() && #[trigger] key_of(ys, j) == key_of(xs, i) && ys[2 * j + 1] == xs[2 * i + 1];
        assert forall|i: int| 0 <= i && 2 * i < xs.len() implies 0 <= #[trigger] f(i) && 2 * f(i) < ys.len() && key_of(
            xs,
            i,
        ) == key_of(ys, f(i)) by {
            assert(key_among(xs, i, ys));
        }
        lemma_increasing(xs, ys, f);
        assert forall|i: int| 0 <= i < xs.len() implies xs[i] == ys[i] by {
            assert(key_among(xs, i / 2, ys));
            assert(f(i / 2) == i / 2);
            assert(key_of(ys, i / 2) == key_of(xs, i / 2));
        }
        assert(xs =~= ys);
    }
}

/// The name of a node that lists `xs`.
spec fn name(a: Link, xs: Seq<usize>) -> Seq<u32> {
    seq![
        if a.map {
            1u32
        } else {
            0
        },
        high(a.kids.len()),
        low(a.kids.len()),
    ] + spelled(xs) + a.label@
}

proof fn lemma_name(a: Link, b: Link, ids: Seq<usize>, xs: Seq<usize>, ys: Seq<usize>)
    requires
        listing(a, ids, xs),
        listing(b, ids, ys),
        a.map ==> a.kids@.len() % 2 == 0,
    ensures
        name(a, xs) == name(b, ys) <==> same_links(a, b, ids),
{
    let x = name(a, xs);
    let y = name(b, ys);
    let n = xs.len() as int;
    if x == y {
        assert(x[0] == y[0] && x[1] == y[1] && x[2] == y[2]);
        lemma_split(a.kids.len(), b.kids.len());
        assert(spelled(xs) =~= x.subrange(3, 3 + 2 * n));
        assert(spelled(ys) =~= y.subrange(3, 3 + 2 * n));
        assert(a.label@ =~= x.subrange(3 + 2 * n, x.len() as int));
        assert(b.label@ =~= y.subrange(3 + 2 * n, y.len() as int));
        lemma_spelled(xs, ys);
        lemma_listing(a, b, ids, xs, ys);
    } else if same_links(a, b, ids) {
        lemma_listing(a, b, ids, xs, ys);
    }
}

// --- Making a name --------------------------------------------------------------------------------

/// The numbers of the keys of `a`, each as a name to sort.
#[allow(clippy::ptr_arg)]
fn key_names(a: &Link, ids: &Vec<usize>) -> (r: (Vec<Vec<u32>>, Ghost<nat>))
    requires
        a.kids@.len() % 2 == 0,
        forall|i: int| 0 <= i < a.kids@.len() ==> (#[trigger] a.kids@[i]) < ids@.len(),
    ensures
        2 * r.0@.len() == a.kids@.len(),
        forall|i: int|
            0 <= i < r.0@.len() ==> (#[trigger] r.0@[i])@ == seq![high(kid(*a, 2 * i, ids@)), low(kid(*a, 2 * i, ids@))],
        weight(r.0@, 0, r.0@.len() as int) == 3 * r.0@.len(),
        r.1@ == 3 * r.0@.len(),
{
    let mut out: Vec<Vec<u32>> = Vec::new();
    let mut i: usize = 0;
    let n = a.kids.len() / 2;
    while i < n
        invariant
            i <= n,
            2 * n == a.kids@.len(),
            a.kids@.len() <= usize::MAX,
            forall|i: int| 0 <= i < a.kids@.len() ==> (#[trigger] a.kids@[i]) < ids@.len(),
            out@.len() == i,
            forall|i: int|
                0 <= i < out@.len() ==> (#[trigger] out@[i])@ == seq![
                    high(kid(*a, 2 * i, ids@)),
                    low(kid(*a, 2 * i, ids@)),
                ],
            weight(out@, 0, i as int) == 3 * i,
        decreases n - i,
    {
        let (x, y) = split(ids[a.kids[2 * i]]);
        let v: Vec<u32> = vec![x, y];
        proof {
            assert(v@ =~= seq![x, y]);
            lemma_weight_push(out@, v);
        }
        out.push(v);
        i += 1;
    }
    (out, Ghost(3 * i as nat))
}

proof fn lemma_before(ns: Seq<Vec<u32>>, i: int, j: int, x: usize, y: usize)
    requires
        before(ns, i, j),
        ns[i]@ == seq![high(x), low(x)],
        ns[j]@ == seq![high(y), low(y)],
    ensures
        x <= y,
{
    lemma_split(x, y);
    let a = ns[i]@;
    let b = ns[j]@;
    assert(a.len() == 2 && a[0] == high(x) && a[1] == low(x));
    assert(b.len() == 2 && b[0] == high(y) && b[1] == low(y));
    if lt(a, b) {
        let p = choose|p: int| #[trigger] lt_at(a, b, p);
        if p == 1 {
            assert(a[0] == b[0]);
        }
    }
}

/// The numbers of what `a` links to, in the order of the keys if it is a map. `None` if two keys have the same
/// number.
fn list_of(a: &Link, ids: &Vec<usize>, Ghost(n): Ghost<nat>) -> (r: (Option<Vec<usize>>, Ghost<nat>))
    requires
        a.map ==> a.kids@.len() % 2 == 0,
        forall|i: int| 0 <= i < a.kids@.len() ==> (#[trigger] a.kids@[i]) < ids@.len(),
        a.kids@.len() <= n,
    ensures
        match r.0 {
            Some(xs) => listing(*a, ids@, xs@) && distinct(*a, ids@),
            None => a.map && exists|i: int, j: int|
                0 <= i < j && 2 * j < a.kids@.len() && #[trigger] same_keys(*a, i, j, ids@),
        },
        r.1@ <= pass_room(18, a.kids@.len(), n) + 1,
{
    let ghost l = a.kids@.len();
    let mut xs: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    proof {
        lemma_pass_add(18, 0, l, n);
        lemma_pass_add(3, 0, l, n);
    }
    if !a.map {
        while i < a.kids.len()
            invariant
                i <= a.kids@.len(),
                forall|i: int| 0 <= i < a.kids@.len() ==> (#[trigger] a.kids@[i]) < ids@.len(),
                xs@.len() == i,
                forall|k: int| 0 <= k < i ==> #[trigger] xs@[k] == kid(*a, k, ids@),
            decreases a.kids@.len() - i,
        {
            xs.push(ids[a.kids[i]]);
            i += 1;
        }
        return (Some(xs), Ghost(i as nat));
    }
    let (names, Ghost(c0)) = key_names(a, ids);
    let (r, Ghost(c1)) = order(&names);
    let ghost m = names@.len() as int;
    let ghost ns = names@;
    let ghost g = ids@;
    proof {
        lemma_lg_mono(m as nat, n);
        let w = weight(ns, 0, m);
        let p = lg(m as nat) + 1;
        let q = lg(n) + 1;
        assert(10 * w * p <= 15 * (l * q)) by (nonlinear_arith)
            requires
                2 * w == 3 * l,
                0 <= p <= q,
                0 <= l,
        ;
        assert(l <= l * q) by (nonlinear_arith)
            requires
                0 <= l,
                1 <= q,
        ;
        assert(c0 + c1 + l <= pass_room(18, l, n) + 1);
        assert(l == a.kids.len());
    }
    while i < r.len()
        invariant
            g == ids@,
            ns == names@,
            m == ns.len(),
            l == a.kids@.len(),
            2 * m == l,
            l <= usize::MAX,
            c0 + c1 + l <= pass_room(18, l, n) + 1,
            a.map,
            ordered(ns, r@),
            forall|i: int| 0 <= i < a.kids@.len() ==> (#[trigger] a.kids@[i]) < g.len(),
            forall|i: int|
                0 <= i < m ==> (#[trigger] ns[i])@ == seq![high(kid(*a, 2 * i, g)), low(kid(*a, 2 * i, g))],
            i <= m,
            xs@.len() == 2 * i,
            increasing(xs@),
            forall|j: int| 0 <= j < i ==> pair_in(*a, r@[j] as int, xs@, #[trigger] triv(j), g),
        decreases m - i,
    {
        let k = r[i];
        assert(2 * k + 1 < a.kids@.len());
        let key = ids[a.kids[2 * k]];
        let value = ids[a.kids[2 * k + 1]];
        assert(key == kid(*a, 2 * k, g) && value == kid(*a, 2 * k + 1, g));
        if i > 0 {
            proof {
                assert(triv(i - 1) == i - 1);
                assert(pair_in(*a, r@[i - 1] as int, xs@, i - 1, g));
                assert(xs@[2 * (i - 1)] == key_of(xs@, i - 1));
                assert(before(ns, r@[i - 1] as int, r@[i as int] as int));
                lemma_before(ns, r@[i - 1] as int, k as int, key_of(xs@, i - 1), key);
            }
            if xs[2 * (i - 1)] == key {
                proof {
                    let p = r@[i - 1] as int;
                    assert(p != k) by {
                        lemma_lt_irrefl(ns[p]@);
                    }
                    if p < k {
                        assert(same_keys(*a, p, k as int, g));
                    } else {
                        assert(same_keys(*a, k as int, p, g));
                    }
                }
                return (None, Ghost(c0 + c1 + 2 * i as nat));
            }
        }
        let ghost x0 = xs@;
        xs.push(key);
        xs.push(value);
        i += 1;
        proof {
            let n = i - 1;
            assert forall|p: int, q: int| 0 <= p < q && 2 * q < xs@.len() implies #[trigger] key_of(xs@, p)
                < #[trigger] key_of(xs@, q) by {
                assert(key_of(xs@, p) == key_of(x0, p));
                if q < n {
                    assert(key_of(xs@, q) == key_of(x0, q));
                } else if p < n - 1 {
                    assert(key_of(x0, p) < key_of(x0, n - 1));
                }
            }
            assert forall|j: int| 0 <= j < i implies pair_in(*a, r@[j] as int, xs@, #[trigger] triv(j), g) by {
                if j < n {
                    assert(pair_in(*a, r@[j] as int, x0, triv(j), g));
                }
            }
        }
    }
    proof {
        assert forall|i: int| 0 <= 2 * i < xs@.len() implies #[trigger] placed(*a, i, xs@, g) by {
            assert(lists(r@, i));
            let j = choose|j: int| 0 <= j < r@.len() && #[trigger] r@[j] == i;
            assert(pair_in(*a, r@[j] as int, xs@, triv(j), g));
        }
        assert forall|j: int| 0 <= 2 * j < xs@.len() implies #[trigger] found(*a, xs@, j, g) by {
            assert(pair_in(*a, r@[j] as int, xs@, triv(j), g));
        }
        assert forall|p: int, q: int| 0 <= p < q && 2 * q < a.kids@.len() implies !#[trigger] same_keys(*a, p, q, g) by {
            assert(lists(r@, p) && lists(r@, q));
            let x = choose|j: int| 0 <= j < r@.len() && #[trigger] r@[j] == p;
            let y = choose|j: int| 0 <= j < r@.len() && #[trigger] r@[j] == q;
            assert(pair_in(*a, r@[x] as int, xs@, triv(x), g));
            assert(pair_in(*a, r@[y] as int, xs@, triv(y), g));
            assert(key_of(xs@, x) == kid(*a, 2 * p, g));
            assert(key_of(xs@, y) == kid(*a, 2 * q, g));
            if x < y {
                assert(key_of(xs@, x) < key_of(xs@, y));
            } else {
                assert(key_of(xs@, y) < key_of(xs@, x));
            }
        }
    }
    (Some(xs), Ghost(c0 + c1 + 2 * i as nat))
}

spec fn triv(j: int) -> int {
    j
}

/// The name of `a`, or `None` if two of its keys have the same number.
fn name_of(a: &Link, ids: &Vec<usize>, Ghost(n): Ghost<nat>) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    requires
        a.map ==> a.kids@.len() % 2 == 0,
        forall|i: int| 0 <= i < a.kids@.len() ==> (#[trigger] a.kids@[i]) < ids@.len(),
        link_size(*a) <= n,
    ensures
        match r.0 {
            Some(x) => {
                &&& exists|xs: Seq<usize>| listing(*a, ids@, xs) && x@ == #[trigger] name(*a, xs)
                &&& distinct(*a, ids@)
                &&& x@.len() + 1 <= 4 * link_size(*a)
            },
            None => a.map && exists|i: int, j: int|
                0 <= i < j && 2 * j < a.kids@.len() && #[trigger] same_keys(*a, i, j, ids@),
        },
        r.1@ <= pass_room(22, link_size(*a), n),
{
    let ghost l = link_size(*a);
    let (xs, Ghost(c0)) = list_of(a, ids, Ghost(n));
    proof {
        lemma_pass_mono(18, a.kids@.len(), l, n);
        lemma_pass_add(4, 0, l, n);
        let z = l * (lg(n) + 1);
        assert(pass_room(18, l, n) + pass_room(4, l, n) == pass_room(22, l, n)) by (nonlinear_arith)
            requires
                pass_room(18, l, n) == 18 * z,
                pass_room(4, l, n) == 4 * z,
                pass_room(22, l, n) == 22 * z,
        ;
    }
    let xs = match xs {
        Some(xs) => xs,
        None => {
            return (None, Ghost(c0));
        },
    };
    let (h, w) = split(a.kids.len());
    let mut out: Vec<u32> = vec![
        if a.map {
            1
        } else {
            0
        },
        h,
        w,
    ];
    let ghost head = out@;
    let mut i: usize = 0;
    proof {
        assert(xs@.take(0) =~= Seq::empty());
        assert(out@ =~= head + spelled(xs@.take(0)));
    }
    while i < xs.len()
        invariant
            i <= xs@.len(),
            out@ == head + spelled(xs@.take(i as int)),
        decreases xs@.len() - i,
    {
        let (x, y) = split(xs[i]);
        proof {
            assert(xs@.take(i + 1) =~= xs@.take(i as int).push(xs@[i as int]));
            lemma_spelled_push(xs@.take(i as int), xs@[i as int]);
        }
        out.push(x);
        out.push(y);
        i += 1;
        proof {
            assert(out@ =~= head + spelled(xs@.take(i as int)));
        }
    }
    proof {
        assert(xs@.take(i as int) =~= xs@);
    }
    let ghost both = out@;
    let mut j: usize = 0;
    while j < a.label.len()
        invariant
            j <= a.label@.len(),
            out@ == both + a.label@.take(j as int),
        decreases a.label@.len() - j,
    {
        out.push(a.label[j]);
        j += 1;
        proof {
            assert(out@ =~= both + a.label@.take(j as int));
        }
    }
    proof {
        assert(a.label@.take(j as int) =~= a.label@);
        assert(out@ =~= name(*a, xs@));
    }
    (Some(out), Ghost(c0 + 3 + 2 * i as nat + j as nat))
}

// --- Levels ---------------------------------------------------------------------------------------

/// A node's level is one more than the highest of those it links to, and 0 if there are none.
spec fn leveled(ls: Seq<Link>, lv: Seq<usize>, n: int) -> bool {
    &&& lv.len() == n
    &&& forall|k: int, i: int|
        0 <= k < n && 0 <= i < ls[k].kids@.len() ==> lv[(#[trigger] ls[k].kids@[i]) as int] < lv[k]
    &&& forall|k: int| 0 <= k < n ==> #[trigger] rises(ls[k], lv, lv[k])
}

/// `a` links to a node of the level before `l`, if there is one.
spec fn rises(a: Link, lv: Seq<usize>, l: usize) -> bool {
    l > 0 ==> below(a, lv, l as int)
}

/// `a` links to a node of the level before `l`.
spec fn below(a: Link, lv: Seq<usize>, l: int) -> bool {
    exists|i: int| 0 <= i < a.kids@.len() && lv[(#[trigger] a.kids@[i]) as int] + 1 == l
}

/// `bs` has the first `n` nodes by level, and `pos` is where.
spec fn shelved(bs: Seq<Vec<usize>>, lv: Seq<usize>, pos: Seq<int>, n: int) -> bool {
    &&& lv.len() == n
    &&& pos.len() == n
    &&& forall|k: int|
        0 <= k < n ==> (#[trigger] lv[k]) < bs.len() && 0 <= pos[k] < bs[lv[k] as int]@.len() && bs[lv[k] as int]@[pos[k]] == k
    &&& forall|h: int, j: int|
        0 <= h < bs.len() && 0 <= j < bs[h]@.len() ==> {
            let k = #[trigger] bs[h]@[j];
            k < n && lv[k as int] == h && pos[k as int] == j
        }
}

spec fn shelf_size(ls: Seq<Link>, b: Seq<usize>) -> nat
    decreases b.len(),
{
    if b.len() == 0 {
        0
    } else {
        shelf_size(ls, b.drop_last()) + link_size(ls[b.last() as int])
    }
}

spec fn shelves_size(ls: Seq<Link>, bs: Seq<Vec<usize>>) -> nat
    decreases bs.len(),
{
    if bs.len() == 0 {
        0
    } else {
        shelves_size(ls, bs.drop_last()) + shelf_size(ls, bs.last()@)
    }
}

proof fn lemma_shelves_set(ls: Seq<Link>, bs: Seq<Vec<usize>>, h: int, b: Vec<usize>)
    requires
        0 <= h < bs.len(),
    ensures
        shelves_size(ls, bs.update(h, b)) + shelf_size(ls, bs[h]@) == shelves_size(ls, bs) + shelf_size(ls, b@),
    decreases bs.len(),
{
    let cs = bs.update(h, b);
    if h == bs.len() - 1 {
        assert(cs.drop_last() =~= bs.drop_last());
    } else {
        lemma_shelves_set(ls, bs.drop_last(), h, b);
        assert(cs.drop_last() =~= bs.drop_last().update(h, b));
    }
}

proof fn lemma_links_take(ls: Seq<Link>, i: int)
    requires
        0 <= i < ls.len(),
    ensures
        links_size(ls.take(i + 1)) == links_size(ls.take(i)) + link_size(ls[i]),
{
    assert(ls.take(i + 1).drop_last() =~= ls.take(i));
}

proof fn lemma_links_part(ls: Seq<Link>, i: int)
    requires
        0 <= i <= ls.len(),
    ensures
        i <= links_size(ls.take(i)) <= links_size(ls),
        i < ls.len() ==> link_size(ls[i]) <= links_size(ls),
    decreases ls.len() - i,
{
    lemma_links_count(ls.take(i));
    if i < ls.len() {
        lemma_links_take(ls, i);
        lemma_links_part(ls, i + 1);
    } else {
        assert(ls.take(i) =~= ls);
    }
}

proof fn lemma_links_count(ls: Seq<Link>)
    ensures
        ls.len() <= links_size(ls),
    decreases ls.len(),
{
    if ls.len() > 0 {
        lemma_links_count(ls.drop_last());
    }
}

/// The level of `a`.
#[allow(clippy::ptr_arg)]
fn level_of(a: &Link, lv: &Vec<usize>) -> (r: usize)
    requires
        forall|i: int| 0 <= i < a.kids@.len() ==> (#[trigger] a.kids@[i]) < lv@.len(),
        forall|k: int| 0 <= k < lv@.len() ==> #[trigger] lv@[k] <= k,
    ensures
        r <= lv@.len(),
        forall|i: int| 0 <= i < a.kids@.len() ==> lv@[(#[trigger] a.kids@[i]) as int] < r,
        r > 0 ==> below(*a, lv@, r as int),
{
    let mut l: usize = 0;
    let mut i: usize = 0;
    let ghost n = lv.len();
    while i < a.kids.len()
        invariant
            i <= a.kids@.len(),
            n == lv@.len(),
            forall|i: int| 0 <= i < a.kids@.len() ==> (#[trigger] a.kids@[i]) < lv@.len(),
            forall|k: int| 0 <= k < lv@.len() ==> #[trigger] lv@[k] <= k,
            l <= lv@.len(),
            forall|j: int| 0 <= j < i ==> lv@[(#[trigger] a.kids@[j]) as int] < l,
            l > 0 ==> below(*a, lv@, l as int),
        decreases a.kids@.len() - i,
    {
        let m = lv[a.kids[i]];
        assert(m < n);
        if m >= l {
            l = m + 1;
            assert(lv@[a.kids@[i as int] as int] + 1 == l);
        }
        i += 1;
    }
    l
}

/// The level of each node, and the nodes of each level.
#[allow(clippy::ptr_arg, clippy::type_complexity)]
fn shelves(ls: &Vec<Link>) -> (r: (Vec<usize>, Vec<Vec<usize>>, Ghost<Seq<int>>, Ghost<nat>))
    requires
        linked(ls@),
    ensures
        leveled(ls@, r.0@, ls@.len() as int),
        shelved(r.1@, r.0@, r.2@, ls@.len() as int),
        shelves_size(ls@, r.1@) == links_size(ls@),
        r.1@.len() <= ls@.len(),
        r.3@ <= 4 * links_size(ls@),
{
    let mut lv: Vec<usize> = Vec::new();
    let mut bs: Vec<Vec<usize>> = Vec::new();
    let ghost mut pos: Seq<int> = Seq::empty();
    let ghost mut cost: nat = 0;
    let mut k: usize = 0;
    while k < ls.len()
        invariant
            linked(ls@),
            k <= ls@.len(),
            leveled(ls@, lv@, k as int),
            shelved(bs@, lv@, pos, k as int),
            forall|i: int| 0 <= i < k ==> #[trigger] lv@[i] <= i,
            bs@.len() <= k,
            shelves_size(ls@, bs@) == links_size(ls@.take(k as int)),
            cost <= 4 * links_size(ls@.take(k as int)),
        decreases ls@.len() - k,
    {
        let a = &ls[k];
        let l = level_of(a, &lv);
        let ghost lv0 = lv@;
        proof {
            assert(*a == ls@[k as int]);
            lemma_links_take(ls@, k as int);
            if l > 0 {
                let i = choose|i: int| 0 <= i < a.kids@.len() && lv@[(#[trigger] a.kids@[i]) as int] + 1 == l;
                assert(lv@[a.kids@[i] as int] < bs@.len());
            }
        }
        if l == bs.len() {
            let ghost b0 = bs@;
            bs.push(Vec::new());
            proof {
                assert(bs@.drop_last() =~= b0);
                assert(shelf_size(ls@, bs@.last()@) == 0);
                assert(shelved(bs@, lv@, pos, k as int)) by {
                    assert forall|h: int, j: int| 0 <= h < bs@.len() && 0 <= j < bs@[h]@.len() implies {
                        let x = #[trigger] bs@[h]@[j];
                        x < k && lv@[x as int] == h && pos[x as int] == j
                    } by {
                        assert(bs@[h] == b0[h]);
                    }
                    assert forall|x: int| 0 <= x < k implies (#[trigger] lv@[x]) < bs@.len() && 0 <= pos[x] < bs@[lv@[x] as int]@.len() && bs@[lv@[x] as int]@[pos[x]] == x by {
                        assert(bs@[lv@[x] as int] == b0[lv@[x] as int]);
                    }
                }
            }
        }
        let ghost b1 = bs@;
        let mut b: Vec<usize> = Vec::new();
        core::mem::swap(&mut bs[l], &mut b);
        let ghost before = b@;
        b.push(k);
        let ghost after = b;
        core::mem::swap(&mut bs[l], &mut b);
        lv.push(l);
        proof {
            pos = pos.push(before.len() as int);
            assert(bs@ =~= b1.update(l as int, after));
            assert(before == b1[l as int]@);
            lemma_shelves_set(ls@, b1, l as int, after);
            assert(after@.drop_last() =~= before);
            let n = k + 1;
            assert forall|x: int, i: int| 0 <= x < n && 0 <= i < ls@[x].kids@.len() implies lv@[(#[trigger] ls@[x].kids@[i]) as int]
                < lv@[x] by {
                assert(ls@[x].kids@[i] < x);
                assert(lv@[ls@[x].kids@[i] as int] == lv0[ls@[x].kids@[i] as int]);
                if x < k {
                    assert(lv@[x] == lv0[x]);
                }
            }
            assert forall|x: int| 0 <= x < n implies #[trigger] rises(ls@[x], lv@, lv@[x]) by {
                if x < k {
                    assert(lv@[x] == lv0[x]);
                    assert(rises(ls@[x], lv0, lv0[x]));
                }
                if lv@[x] > 0 {
                    let i = choose|i: int| 0 <= i < ls@[x].kids@.len() && lv0[(#[trigger] ls@[x].kids@[i]) as int] + 1 == lv@[x];
                    assert(ls@[x].kids@[i] < x);
                    assert(lv@[ls@[x].kids@[i] as int] == lv0[ls@[x].kids@[i] as int]);
                }
            }
            assert forall|h: int, j: int| 0 <= h < bs@.len() && 0 <= j < bs@[h]@.len() implies {
                let x = #[trigger] bs@[h]@[j];
                x < n && lv@[x as int] == h && pos[x as int] == j
            } by {
                if h == l && j == before.len() {
                } else {
                    assert(bs@[h]@[j] == b1[h]@[j]);
                }
            }
            assert forall|x: int| 0 <= x < n implies (#[trigger] lv@[x]) < bs@.len() && 0 <= pos[x] < bs@[lv@[x] as int]@.len() && bs@[lv@[x] as int]@[pos[x]] == x by {
                if x < k {
                    assert(lv@[x] == lv0[x]);
                    assert(b1[lv0[x] as int]@[pos[x]] == x);
                }
            }
            cost = cost + a.kids@.len() + 4;
        }
        k += 1;
    }
    proof {
        assert(ls@.take(k as int) =~= ls@);
    }
    (lv, bs, Ghost(pos), Ghost(cost))
}

// --- One level ------------------------------------------------------------------------------------

/// `x` is the name of `a`.
spec fn named(a: Link, ids: Seq<usize>, x: Seq<u32>) -> bool {
    exists|xs: Seq<usize>| listing(a, ids, xs) && x == #[trigger] name(a, xs)
}

/// The names of the nodes `b`, or `None` if one has two keys with the same number.
#[allow(clippy::ptr_arg)]
fn shelf_names(ls: &Vec<Link>, b: &Vec<usize>, ids: &Vec<usize>, Ghost(n): Ghost<nat>) -> (r: (
    Option<Vec<Vec<u32>>>,
    Ghost<nat>,
))
    requires
        linked(ls@),
        ids@.len() == ls@.len(),
        forall|j: int| 0 <= j < b@.len() ==> (#[trigger] b@[j]) < ls@.len(),
        links_size(ls@) <= n,
    ensures
        match r.0 {
            Some(ns) => {
                &&& ns@.len() == b@.len()
                &&& forall|j: int| 0 <= j < b@.len() ==> named(ls@[b@[j] as int], ids@, (#[trigger] ns@[j])@)
                &&& forall|j: int| 0 <= j < b@.len() ==> distinct(ls@[(#[trigger] b@[j]) as int], ids@)
                &&& weight(ns@, 0, ns@.len() as int) <= 4 * shelf_size(ls@, b@)
            },
            None => exists|j: int, x: int, y: int|
                0 <= j < b@.len() && ls@[b@[j] as int].map && 0 <= x < y && 2 * y < ls@[b@[j] as int].kids@.len()
                    && #[trigger] same_keys(ls@[b@[j] as int], x, y, ids@),
        },
        r.1@ <= pass_room(24, shelf_size(ls@, b@), n),
{
    let mut ns: Vec<Vec<u32>> = Vec::new();
    let ghost mut cost: nat = 0;
    let mut j: usize = 0;
    proof {
        lemma_pass_add(24, 0, 0, n);
    }
    while j < b.len()
        invariant
            linked(ls@),
            ids@.len() == ls@.len(),
            forall|j: int| 0 <= j < b@.len() ==> (#[trigger] b@[j]) < ls@.len(),
            links_size(ls@) <= n,
            j <= b@.len(),
            ns@.len() == j,
            forall|i: int| 0 <= i < j ==> named(ls@[b@[i] as int], ids@, (#[trigger] ns@[i])@),
            forall|i: int| 0 <= i < j ==> distinct(ls@[(#[trigger] b@[i]) as int], ids@),
            weight(ns@, 0, ns@.len() as int) <= 4 * shelf_size(ls@, b@.take(j as int)),
            cost <= pass_room(24, shelf_size(ls@, b@.take(j as int)), n),
        decreases b@.len() - j,
    {
        let k = b[j];
        let ghost w = link_size(ls@[k as int]);
        proof {
            assert(b@.take(j + 1).drop_last() =~= b@.take(j as int));
            lemma_links_part(ls@, k as int);
            lemma_shelf_part(ls@, b@, j + 1);
        }
        let (x, Ghost(g)) = name_of(&ls[k], ids, Ghost(n));
        proof {
            let s = shelf_size(ls@, b@.take(j as int));
            cost = cost + g + 2;
            lemma_pass_add(24, s, w, n);
            lemma_pass_add(2, 0, w, n);
            let z = w * (lg(n) + 1);
            assert(pass_room(24, w, n) == pass_room(22, w, n) + pass_room(2, w, n)) by (nonlinear_arith)
                requires
                    pass_room(24, w, n) == 24 * z,
                    pass_room(22, w, n) == 22 * z,
                    pass_room(2, w, n) == 2 * z,
            ;
            lemma_pass_mono(24, s + w, shelf_size(ls@, b@), n);
        }
        match x {
            Some(x) => {
                proof {
                    lemma_weight_push(ns@, x);
                }
                ns.push(x);
            },
            None => {
                return (None, Ghost(cost));
            },
        }
        j += 1;
    }
    proof {
        assert(b@.take(j as int) =~= b@);
    }
    (Some(ns), Ghost(cost))
}

proof fn lemma_shelf_part(ls: Seq<Link>, b: Seq<usize>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        shelf_size(ls, b.take(i)) <= shelf_size(ls, b),
    decreases b.len() - i,
{
    if i < b.len() {
        assert(b.take(i + 1).drop_last() =~= b.take(i));
        lemma_shelf_part(ls, b, i + 1);
    } else {
        assert(b.take(i) =~= b);
    }
}

/// For each number of a name, one of the nodes `b` whose name has it.
#[allow(clippy::ptr_arg)]
fn first_of(b: &Vec<usize>, ranks: &Vec<usize>) -> (r: (Vec<usize>, Ghost<Seq<int>>))
    requires
        ranks@.len() == b@.len(),
        forall|j: int| 0 <= j < b@.len() ==> #[trigger] ranks@[j] < b@.len(),
    ensures
        r.0@.len() == b@.len(),
        r.1@.len() == b@.len(),
        forall|j: int|
            0 <= j < b@.len() ==> {
                let q = r.1@[(#[trigger] ranks@[j]) as int];
                0 <= q < b@.len() && ranks@[q] == ranks@[j] && r.0@[ranks@[j] as int] == b@[q]
            },
{
    let mut out: Vec<usize> = Vec::new();
    let ghost mut src: Seq<int> = Seq::empty();
    let n = b.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            out@.len() == i,
            src.len() == i,
        decreases n - i,
    {
        out.push(0);
        proof {
            src = src.push(0);
        }
        i += 1;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == b@.len(),
            ranks@.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] ranks@[j] < n,
            out@.len() == n,
            src.len() == n,
            forall|j: int|
                0 <= j < i ==> {
                    let q = src[(#[trigger] ranks@[j]) as int];
                    0 <= q < n && ranks@[q] == ranks@[j] && out@[ranks@[j] as int] == b@[q]
                },
        decreases n - i,
    {
        out.set(ranks[i], b[i]);
        proof {
            src = src.update(ranks@[i as int] as int, i as int);
        }
        i += 1;
    }
    (out, Ghost(src))
}

/// Numbers that say the levels apart.
spec fn apart(ls: Seq<Link>, lv: Seq<usize>, ids: Seq<usize>, h: int) -> bool {
    forall|k: int| 0 <= k < ls.len() && lv[k] < h ==> #[trigger] levelled(lv, ids, k)
}

/// The number of `k` is a node of its level.
spec fn levelled(lv: Seq<usize>, ids: Seq<usize>, k: int) -> bool {
    ids[k] < lv.len() && lv[ids[k] as int] == lv[k]
}

spec fn has_name(a: Link, ids: Seq<usize>) -> bool {
    exists|x: Seq<u32>| named(a, ids, x)
}

/// Every node below the level `h` has a name.
spec fn all_named(ls: Seq<Link>, lv: Seq<usize>, ids: Seq<usize>, h: int) -> bool {
    forall|k: int| 0 <= k < ls.len() && lv[k] < h ==> #[trigger] has_name(ls[k], ids)
}

spec fn under(lv: Seq<usize>, h: int) -> spec_fn(int) -> bool {
    |k: int| lv[k] < h
}

/// Equal names have equal links, either way round.
proof fn lemma_named(a: Link, b: Link, ids: Seq<usize>, x: Seq<u32>, y: Seq<u32>)
    requires
        named(a, ids, x),
        named(b, ids, y),
        a.map ==> a.kids@.len() % 2 == 0,
    ensures
        x == y <==> same_links(a, b, ids),
{
    let xs = choose|xs: Seq<usize>| listing(a, ids, xs) && x == #[trigger] name(a, xs);
    let ys = choose|ys: Seq<usize>| listing(b, ids, ys) && y == #[trigger] name(b, ys);
    lemma_name(a, b, ids, xs, ys);
}

/// Nodes with the same links are not of different levels.
proof fn lemma_same_level(ls: Seq<Link>, lv: Seq<usize>, ids: Seq<usize>, a: int, b: int)
    requires
        linked(ls),
        leveled(ls, lv, ls.len() as int),
        ids.len() == ls.len(),
        0 <= a < ls.len(),
        0 <= b < ls.len(),
        apart(ls, lv, ids, lv[a] as int),
        lv[b] < lv[a],
    ensures
        !same_links(ls[a], ls[b], ids),
{
    if same_links(ls[a], ls[b], ids) {
        let x = ls[a];
        let y = ls[b];
        assert(rises(ls[a], lv, lv[a]));
        let i = choose|i: int| 0 <= i < x.kids@.len() && lv[(#[trigger] x.kids@[i]) as int] + 1 == lv[a];
        let j = if x.map {
            assert(has_pair(y, x, i / 2, ids));
            let j = choose|j: int| 0 <= 2 * j < y.kids@.len() && #[trigger] same_pair(x, i / 2, y, j, ids);
            assert(ls[b].kids@.len() % 2 == 0);
            2 * j + i % 2
        } else {
            i
        };
        assert(kid(x, i, ids) == kid(y, j, ids));
        let p = ls[a].kids@[i] as int;
        let q = ls[b].kids@[j] as int;
        assert(p < a && q < b);
        assert(lv[q] < lv[b]);
        assert(levelled(lv, ids, p));
        assert(levelled(lv, ids, q));
    }
}

/// `same_links` and `distinct` only look at the numbers of what the nodes link to.
proof fn lemma_kids_same(a: Link, b: Link, x: Seq<usize>, y: Seq<usize>)
    requires
        a.map ==> a.kids@.len() % 2 == 0,
        b.map ==> b.kids@.len() % 2 == 0,
        forall|i: int| 0 <= i < a.kids@.len() ==> x[(#[trigger] a.kids@[i]) as int] == y[a.kids@[i] as int],
        forall|i: int| 0 <= i < b.kids@.len() ==> x[(#[trigger] b.kids@[i]) as int] == y[b.kids@[i] as int],
    ensures
        same_links(a, b, x) ==> same_links(a, b, y),
        distinct(a, x) ==> distinct(a, y),
        forall|s: Seq<u32>| named(a, x, s) ==> #[trigger] named(a, y, s),
{
    assert forall|i: int| 0 <= i < a.kids@.len() implies #[trigger] kid(a, i, x) == kid(a, i, y) by {
        assert(x[a.kids@[i] as int] == y[a.kids@[i] as int]);
    }
    assert forall|i: int| 0 <= i < b.kids@.len() implies #[trigger] kid(b, i, x) == kid(b, i, y) by {
        assert(x[b.kids@[i] as int] == y[b.kids@[i] as int]);
    }
    if same_links(a, b, x) {
        if a.map {
            assert forall|i: int| 0 <= 2 * i < a.kids@.len() implies #[trigger] has_pair(b, a, i, y) by {
                assert(has_pair(b, a, i, x));
                let j = choose|j: int| 0 <= 2 * j < b.kids@.len() && #[trigger] same_pair(a, i, b, j, x);
                assert(same_pair(a, i, b, j, y));
            }
        } else {
            assert forall|i: int| 0 <= i < a.kids@.len() implies #[trigger] kid(a, i, y) == kid(b, i, y) by {
                assert(kid(a, i, x) == kid(b, i, x));
            }
        }
    }
    if distinct(a, x) && a.map {
        assert forall|i: int, j: int| 0 <= i < j && 2 * j < a.kids@.len() implies !#[trigger] same_keys(a, i, j, y) by {
            assert(!same_keys(a, i, j, x));
        }
    }
    assert forall|s: Seq<u32>| named(a, x, s) implies #[trigger] named(a, y, s) by {
        let xs = choose|xs: Seq<usize>| listing(a, x, xs) && s == #[trigger] name(a, xs);
        if a.map {
            assert forall|i: int| 0 <= 2 * i < xs.len() implies #[trigger] placed(a, i, xs, y) by {
                assert(placed(a, i, xs, x));
                let j = choose|j: int| 0 <= 2 * j < xs.len() && #[trigger] pair_in(a, i, xs, j, x);
                assert(pair_in(a, i, xs, j, y));
            }
            assert forall|j: int| 0 <= 2 * j < xs.len() implies #[trigger] found(a, xs, j, y) by {
                assert(found(a, xs, j, x));
                let i = choose|i: int| 0 <= 2 * i < a.kids@.len() && #[trigger] pair_in(a, i, xs, j, x);
                assert(pair_in(a, i, xs, j, y));
            }
        }
        assert(listing(a, y, xs));
    }
}

/// The numbers `y` have those of the level `h` too.
proof fn lemma_level(
    ls: Seq<Link>,
    lv: Seq<usize>,
    pos: Seq<int>,
    bs: Seq<Vec<usize>>,
    h: int,
    x: Seq<usize>,
    y: Seq<usize>,
    ns: Seq<Vec<u32>>,
    ranks: Seq<usize>,
)
    requires
        linked(ls),
        leveled(ls, lv, ls.len() as int),
        shelved(bs, lv, pos, ls.len() as int),
        0 <= h < bs.len(),
        numbered(ls, x, under(lv, h)),
        apart(ls, lv, x, h),
        all_named(ls, lv, x, h),
        ns.len() == bs[h]@.len(),
        ranked(ns, ranks),
        forall|j: int| 0 <= j < ns.len() ==> named(ls[bs[h]@[j] as int], x, (#[trigger] ns[j])@),
        forall|j: int| 0 <= j < ns.len() ==> distinct(ls[(#[trigger] bs[h]@[j]) as int], x),
        y.len() == ls.len(),
        forall|k: int| 0 <= k < ls.len() && #[trigger] lv[k] < h ==> y[k] == x[k],
        forall|j: int|
            0 <= j < ns.len() ==> (#[trigger] y[bs[h]@[j] as int]) < ls.len() && lv[y[bs[h]@[j] as int] as int] == h,
        forall|i: int, j: int|
            0 <= i < ns.len() && 0 <= j < ns.len() ==> (#[trigger] y[bs[h]@[i] as int] == #[trigger] y[bs[h]@[j] as int]
                <==> ranks[i] == ranks[j]),
    ensures
        numbered(ls, y, under(lv, h + 1)),
        apart(ls, lv, y, h + 1),
        all_named(ls, lv, y, h + 1),
{
    let n = ls.len() as int;
    let d = under(lv, h + 1);
    let b = bs[h]@;
    // What a node of these levels links to is below `h`.
    assert forall|k: int, i: int| 0 <= k < n && lv[k] < h + 1 && 0 <= i < ls[k].kids@.len() implies {
        let q = (#[trigger] ls[k].kids@[i]) as int;
        q < n && lv[q] < h && x[q] == y[q]
    } by {
        let q = ls[k].kids@[i] as int;
        assert(q < k);
        assert(lv[q] < lv[k]);
    }
    assert forall|k: int| 0 <= k < n && lv[k] < h + 1 implies #[trigger] levelled(lv, y, k) by {
        if lv[k] == h {
            assert(b[pos[k]] == k);
        } else {
            assert(levelled(lv, x, k));
        }
    }
    assert forall|k: int| 0 <= k < n && lv[k] < h + 1 implies #[trigger] triv(k) == k && distinct(ls[k], y) && exists|s: Seq<u32>|
        named(ls[k], x, s) && named(ls[k], y, s) by {
        lemma_kids_same(ls[k], ls[k], x, y);
        if lv[k] == h {
            assert(b[pos[k]] == k);
            assert(named(ls[k], x, ns[pos[k]]@));
            assert(named(ls[k], y, ns[pos[k]]@));
        } else {
            assert(under(lv, h)(k));
            assert(has_name(ls[k], x));
            let s = choose|s: Seq<u32>| named(ls[k], x, s);
            assert(named(ls[k], y, s));
        }
    }
    assert forall|k: int| 0 <= k < n && #[trigger] d(k) implies distinct(ls[k], y) by {
        assert(triv(k) == k);
    }
    assert forall|k: int| 0 <= k < n && lv[k] < h + 1 implies #[trigger] has_name(ls[k], y) by {
        assert(triv(k) == k);
    }
    assert forall|p: int, q: int| 0 <= p < n && 0 <= q < n && #[trigger] d(p) && #[trigger] d(q) implies (y[p] == y[q]
        <==> same_links(ls[p], ls[q], y)) by {
        lemma_kids_same(ls[p], ls[q], x, y);
        lemma_kids_same(ls[p], ls[q], y, x);
        lemma_kids_same(ls[q], ls[p], x, y);
        lemma_kids_same(ls[q], ls[p], y, x);
        if lv[p] == h && lv[q] == h {
            let i = pos[p];
            let j = pos[q];
            assert(b[i] == p && b[j] == q);
            assert(named(ls[p], x, ns[i]@));
            assert(named(ls[q], x, ns[j]@));
            lemma_named(ls[p], ls[q], x, ns[i]@, ns[j]@);
            assert(y[b[i] as int] == y[b[j] as int] <==> ranks[i] == ranks[j]);
            assert(ranks[i] == ranks[j] <==> ns[i]@ == ns[j]@);
        } else if lv[p] < h && lv[q] < h {
            assert(under(lv, h)(p) && under(lv, h)(q));
        } else {
            assert(levelled(lv, y, p) && levelled(lv, y, q));
            assert(y[p] != y[q]);
            assert(triv(p) == p && triv(q) == q);
            let s = choose|s: Seq<u32>| named(ls[p], x, s) && named(ls[p], y, s);
            let t = choose|t: Seq<u32>| named(ls[q], x, t) && named(ls[q], y, t);
            lemma_named(ls[p], ls[q], x, s, t);
            lemma_named(ls[q], ls[p], x, t, s);
            if lv[p] == h {
                lemma_same_level(ls, lv, x, p, q);
            } else {
                lemma_same_level(ls, lv, x, q, p);
            }
        }
    }
    assert forall|k: int, i: int| 0 <= k < n && d(k) && 0 <= i < ls[k].kids@.len() implies d(
        #[trigger] ls[k].kids@[i] as int,
    ) by {}
}

// --- The numbers ----------------------------------------------------------------------------------

/// Everything has its number.
pub open spec fn all() -> spec_fn(int) -> bool {
    |k: int| true
}

/// What `number` takes for nodes of the size `s`.
pub open spec fn number_room(s: nat) -> nat {
    pass_room(90, s, s)
}

proof fn lemma_shelves_take(ls: Seq<Link>, bs: Seq<Vec<usize>>, h: int)
    requires
        0 <= h < bs.len(),
    ensures
        shelves_size(ls, bs.take(h + 1)) == shelves_size(ls, bs.take(h)) + shelf_size(ls, bs[h]@),
{
    assert(bs.take(h + 1).drop_last() =~= bs.take(h));
}

proof fn lemma_shelves_part(ls: Seq<Link>, bs: Seq<Vec<usize>>, h: int)
    requires
        0 <= h <= bs.len(),
    ensures
        shelves_size(ls, bs.take(h)) <= shelves_size(ls, bs),
    decreases bs.len() - h,
{
    if h < bs.len() {
        lemma_shelves_take(ls, bs, h);
        lemma_shelves_part(ls, bs, h + 1);
    } else {
        assert(bs.take(h) =~= bs);
    }
}

proof fn lemma_shelf_count(ls: Seq<Link>, b: Seq<usize>)
    ensures
        b.len() <= shelf_size(ls, b),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_shelf_count(ls, b.drop_last());
    }
}

/// The work of a level whose nodes have the size `w`, and names the size `4 * w` at most.
proof fn lemma_shelf_cost(ns: Seq<Vec<u32>>, w: nat, n: nat)
    requires
        weight(ns, 0, ns.len() as int) <= 4 * w,
        ns.len() <= w,
        w <= n,
    ensures
        pass_room(24, w, n) + 14 * weight(ns, 0, ns.len() as int) * (lg(ns.len()) + 1) + 4 * w <= pass_room(84, w, n),
{
    let a = lg(ns.len()) + 1;
    let q = lg(n) + 1;
    let u = weight(ns, 0, ns.len() as int);
    lemma_lg_mono(ns.len(), n);
    let z = w * q;
    assert(14 * u * a <= 56 * z) by (nonlinear_arith)
        requires
            0 <= u <= 4 * w,
            0 <= a <= q,
            z == w * q,
    ;
    assert(w <= z) by (nonlinear_arith)
        requires
            0 <= w,
            1 <= q,
            z == w * q,
    ;
}

/// Numbers the nodes, or finds a map with two equal keys. In that case everything under the map has its number.
#[allow(unused_variables)]
pub fn number(ls: &Vec<Link>) -> (r: (Option<Vec<usize>>, Ghost<nat>))
    requires
        linked(ls@),
    ensures
        match r.0 {
            Some(ids) => numbered(ls@, ids@, all()),
            None => exists|ids: Seq<usize>, done: spec_fn(int) -> bool, k: int, i: int, j: int|
                #[trigger] repeated(ls@, ids, done, k, i, j),
        },
        r.1@ <= number_room(links_size(ls@)),
{
    let ghost n = ls@.len() as int;
    let ghost s = links_size(ls@);
    let (lv, bs, Ghost(pos), Ghost(c0)) = shelves(ls);
    let mut ids: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < ls.len()
        invariant
            i <= ls@.len(),
            ids@.len() == i,
        decreases ls@.len() - i,
    {
        ids.push(0);
        i += 1;
    }
    let mut h: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        lemma_links_part(ls@, n);
        lemma_pass_add(84, 0, 0, s);
        lemma_pass_add(6, 0, s, s);
        assert(ls@.take(n) =~= ls@);
        let z = s * (lg(s) + 1);
        assert(pass_room(90, s, s) == pass_room(84, s, s) + pass_room(6, s, s)) by (nonlinear_arith)
            requires
                pass_room(90, s, s) == 90 * z,
                pass_room(84, s, s) == 84 * z,
                pass_room(6, s, s) == 6 * z,
        ;
    }
    while h < bs.len()
        invariant
            linked(ls@),
            n == ls@.len(),
            s == links_size(ls@),
            leveled(ls@, lv@, n),
            shelved(bs@, lv@, pos, n),
            shelves_size(ls@, bs@) == s,
            h <= bs@.len(),
            bs@.len() <= n <= s,
            numbered(ls@, ids@, under(lv@, h as int)),
            apart(ls@, lv@, ids@, h as int),
            all_named(ls@, lv@, ids@, h as int),
            cost <= pass_room(84, shelves_size(ls@, bs@.take(h as int)), s) + h,
            c0 + n + s + pass_room(84, s, s) <= pass_room(90, s, s),
        decreases bs@.len() - h,
    {
        let b = &bs[h];
        let ghost x = ids@;
        let ghost w = shelf_size(ls@, b@);
        proof {
            assert(*b == bs@[h as int]);
            lemma_shelves_take(ls@, bs@, h as int);
            lemma_shelves_part(ls@, bs@, h + 1);
            lemma_shelf_count(ls@, b@);
            let t = shelves_size(ls@, bs@.take(h as int));
            lemma_pass_add(84, t, w, s);
            lemma_pass_mono(84, t + w, s, s);
            let z = w * (lg(s) + 1);
            assert(pass_room(24, w, s) <= pass_room(84, w, s)) by (nonlinear_arith)
                requires
                    pass_room(24, w, s) == 24 * z,
                    pass_room(84, w, s) == 84 * z,
                    0 <= z,
            ;
        }
        let (r, Ghost(c1)) = shelf_names(ls, b, &ids, Ghost(s));
        let ns = match r {
            Some(ns) => ns,
            None => {
                proof {
                    let d = under(lv@, h as int);
                    let (j, p, q) = choose|j: int, p: int, q: int|
                        0 <= j < b@.len() && ls@[b@[j] as int].map && 0 <= p < q && 2 * q < ls@[b@[j] as int].kids@.len()
                            && #[trigger] same_keys(ls@[b@[j] as int], p, q, ids@);
                    let k = b@[j] as int;
                    assert(lv@[k] == h);
                    assert(repeated(ls@, ids@, d, k, p, q));
                }
                return (None, Ghost(c0 + n as nat + cost + c1));
            },
        };
        let (ranks, Ghost(c2)) = rank(&ns);
        proof {
            lemma_shelf_cost(ns@, w, s);
        }
        let (first, Ghost(src)) = first_of(b, &ranks);
        let ghost m = b@.len() as int;
        let mut j: usize = 0;
        while j < b.len()
            invariant
                *b == bs@[h as int],
                h < bs@.len(),
                m == b@.len(),
                n == ls@.len(),
                shelved(bs@, lv@, pos, n),
                j <= m,
                ranks@.len() == m,
                first@.len() == m,
                ids@.len() == n,
                forall|i: int| 0 <= i < m ==> #[trigger] ranks@[i] < m,
                forall|k: int| 0 <= k < n && #[trigger] lv@[k] < h ==> ids@[k] == x[k],
                forall|i: int| 0 <= i < j ==> (#[trigger] ids@[b@[i] as int]) == first@[ranks@[i] as int],
            decreases m - j,
        {
            let k = b[j];
            let ghost before = ids@;
            assert(lv@[k as int] == h && pos[k as int] == j);
            ids.set(k, first[ranks[j]]);
            proof {
                assert forall|i: int| 0 <= i < j + 1 implies (#[trigger] ids@[b@[i] as int]) == first@[ranks@[i] as int] by {
                    let q = bs@[h as int]@[i];
                    assert(pos[q as int] == i);
                    if i < j {
                        assert(before[b@[i] as int] == first@[ranks@[i] as int]);
                    }
                }
            }
            j += 1;
        }
        proof {
            assert forall|i: int| 0 <= i < m implies (#[trigger] ids@[b@[i] as int]) < n && lv@[ids@[b@[i] as int] as int] == h by {
                let q = src[ranks@[i] as int];
                assert(first@[ranks@[i] as int] == b@[q]);
                assert(lv@[bs@[h as int]@[q] as int] == h);
            }
            assert forall|i: int, j: int| 0 <= i < m && 0 <= j < m implies (#[trigger] ids@[b@[i] as int] == #[trigger] ids@[b@[j] as int]
                <==> ranks@[i] == ranks@[j]) by {
                let p = src[ranks@[i] as int];
                let q = src[ranks@[j] as int];
                assert(first@[ranks@[i] as int] == b@[p] && ranks@[p] == ranks@[i]);
                assert(first@[ranks@[j] as int] == b@[q] && ranks@[q] == ranks@[j]);
                assert(pos[bs@[h as int]@[p] as int] == p);
                assert(pos[bs@[h as int]@[q] as int] == q);
            }
            lemma_level(ls@, lv@, pos, bs@, h as int, x, ids@, ns@, ranks@);
            cost = cost + c1 + c2 + 4 * m as nat;
        }
        h += 1;
    }
    proof {
        assert(bs@.take(h as int) =~= bs@);
        assert forall|k: int| 0 <= k < n implies #[trigger] lv@[k] < h by {
            assert(lv@[k] < bs@.len());
        }
        let d = under(lv@, h as int);
        assert forall|k: int| 0 <= k < ls@.len() && #[trigger] all()(k) implies distinct(ls@[k], ids@) by {
            assert(d(k));
        }
        assert forall|a: int, b: int| 0 <= a < ls@.len() && 0 <= b < ls@.len() && #[trigger] all()(a) && #[trigger] all()(b) implies (
        ids@[a] == ids@[b] <==> same_links(ls@[a], ls@[b], ids@)) by {
            assert(d(a) && d(b));
        }
    }
    (Some(ids), Ghost(c0 + n as nat + cost))
}

} // verus!
