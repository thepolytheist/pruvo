//! A value has at most one deterministic encoding, floating-point numbers included.

#[cfg(verus_only)]
use crate::deterministic::*;
#[cfg(verus_only)]
use crate::float::*;
#[cfg(verus_only)]
use crate::interp::float::*;
#[cfg(verus_only)]
use crate::interp::lists::*;
#[cfg(verus_only)]
use crate::interp::read::*;
#[cfg(verus_only)]
use crate::item::*;
#[cfg(verus_only)]
use crate::outcome::*;
#[cfg(verus_only)]
use crate::valid::*;
use vstd::prelude::*;

verus! {

/// `a` and `b` stand for the same value, and -0.0 and 0.0 are two values: §4.2.1 gives each its own
/// encoding, although §5.6.1 makes them the same map key.
pub open spec fn same_value(a: Item, b: Item) -> bool {
    same(a, b, |m: u64, n: u64| m == n)
}

/// An item in the deterministic form.
spec fn det(t: Item) -> bool {
    item_ok(t) && not_deterministic(t) is None
}

proof fn lemma_det_all(ts: Seq<Item>, i: int)
    requires
        0 <= i < ts.len(),
        all_ok(ts),
        all_arguments_shortest(ts),
        all_floats_shortest(ts),
        all_lengths_definite(ts),
        all_maps_sorted(ts),
    ensures
        det(ts[i]),
{
    lemma_all_ok_iff(ts);
    lemma_all_arguments_shortest_iff(ts);
    lemma_all_floats_shortest_iff(ts);
    lemma_all_lengths_definite_iff(ts);
    lemma_all_maps_sorted_iff(ts);
}

// --- Order ------------------------------------------------------------------------------------------

proof fn lemma_irreflexive(a: Seq<u8>)
    ensures
        !bytes_before(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_irreflexive(a.drop_first());
    }
}

proof fn lemma_before_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        bytes_before(a, b),
        bytes_before(b, c),
    ensures
        bytes_before(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_before_transitive(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

/// In a sorted list of pairs, the first key is before every other.
proof fn lemma_first_is_least(ts: Seq<Item>, i: int)
    requires
        keys_sorted(ts),
        0 < i,
        2 * i < ts.len(),
    ensures
        bytes_before(write(ts[0]), write(ts[2 * i])),
    decreases i,
{
    assert(bytes_before(write(ts[2 * (i - 1)]), write(ts[2 * (i - 1) + 2])));
    if i > 1 {
        lemma_first_is_least(ts, i - 1);
        lemma_before_transitive(write(ts[0]), write(ts[2 * (i - 1)]), write(ts[2 * i]));
    }
}

/// Pair `i` of `xs` is pair `k` of `ys`.
spec fn eq_pair(xs: Seq<Item>, i: int, ys: Seq<Item>, k: int) -> bool {
    xs[2 * i] == ys[2 * k] && xs[2 * i + 1] == ys[2 * k + 1]
}

/// Every pair of `xs` is one of `ys`.
spec fn among(xs: Seq<Item>, ys: Seq<Item>) -> bool {
    forall|i: int| #[trigger] is_pair(xs, i) ==> exists|k: int| is_pair(ys, k) && #[trigger] eq_pair(xs, i, ys, k)
}

proof fn lemma_among_next(xs: Seq<Item>, ys: Seq<Item>)
    requires
        keys_sorted(xs),
        xs.len() >= 2,
        ys.len() >= 2,
        xs[0] == ys[0],
        among(xs, ys),
    ensures
        among(next_pairs(xs), next_pairs(ys)),
        keys_sorted(next_pairs(xs)),
{
    let us = next_pairs(xs);
    let vs = next_pairs(ys);
    assert forall|i: int| #[trigger] is_pair(us, i) implies exists|k: int|
        is_pair(vs, k) && #[trigger] eq_pair(us, i, vs, k) by {
        assert(is_pair(xs, i + 1));
        let k = choose|k: int| is_pair(ys, k) && #[trigger] eq_pair(xs, i + 1, ys, k);
        lemma_first_is_least(xs, i + 1);
        lemma_irreflexive(write(xs[0]));
        assert(k != 0);
        assert(us[2 * i] == xs[2 * (i + 1)] && us[2 * i + 1] == xs[2 * (i + 1) + 1]);
        assert(vs[2 * (k - 1)] == ys[2 * k] && vs[2 * (k - 1) + 1] == ys[2 * k + 1]);
        assert(is_pair(vs, k - 1) && eq_pair(us, i, vs, k - 1));
    }
    assert forall|i: int| 0 <= i && 2 * i + 2 < us.len() implies bytes_before(
        write(#[trigger] us[2 * i]),
        write(us[2 * i + 2]),
    ) by {
        assert(us[2 * i] == xs[2 * (i + 1)] && us[2 * i + 2] == xs[2 * (i + 1) + 2]);
    }
}

/// Two sorted lists of the same pairs start with the same pair.
proof fn lemma_sorted_first(xs: Seq<Item>, ys: Seq<Item>)
    requires
        xs.len() >= 2,
        ys.len() >= 2,
        keys_sorted(xs),
        keys_sorted(ys),
        among(xs, ys),
        among(ys, xs),
    ensures
        eq_pair(xs, 0, ys, 0),
{
    assert(is_pair(xs, 0));
    let k = choose|k: int| is_pair(ys, k) && #[trigger] eq_pair(xs, 0, ys, k);
    assert(is_pair(ys, 0));
    let i = choose|i: int| is_pair(xs, i) && #[trigger] eq_pair(ys, 0, xs, i);
    if k != 0 {
        lemma_first_is_least(ys, k);
        if i != 0 {
            lemma_first_is_least(xs, i);
            lemma_before_transitive(write(xs[0]), write(ys[0]), write(xs[0]));
        }
        lemma_irreflexive(write(xs[0]));
    }
}

/// Two sorted lists of the same pairs are one list.
proof fn lemma_sorted_same(xs: Seq<Item>, ys: Seq<Item>)
    requires
        xs.len() % 2 == 0,
        ys.len() % 2 == 0,
        keys_sorted(xs),
        keys_sorted(ys),
        among(xs, ys),
        among(ys, xs),
    ensures
        xs == ys,
    decreases xs.len(),
{
    if xs.len() == 0 {
        if ys.len() > 0 {
            assert(is_pair(ys, 0));
        }
        assert(xs =~= ys);
    } else {
        assert(is_pair(xs, 0));
        assert(ys.len() >= 2);
        lemma_sorted_first(xs, ys);
        let us = next_pairs(xs);
        let vs = next_pairs(ys);
        lemma_among_next(xs, ys);
        lemma_among_next(ys, xs);
        lemma_sorted_same(us, vs);
        assert forall|i: int| 0 <= i < xs.len() implies xs[i] == ys[i] by {
            if i >= 2 {
                assert(us[i - 2] == xs[i] && vs[i - 2] == ys[i]);
            }
        }
        assert(us.len() == xs.len() - 2 && vs.len() == ys.len() - 2);
        assert(xs =~= ys);
    }
}

// --- The theorem ------------------------------------------------------------------------------------

proof fn lemma_unique(a: Item, b: Item)
    requires
        det(a),
        det(b),
        same_value(a, b),
    ensures
        a == b,
    decreases a,
{
    let floats = |m: u64, n: u64| m == n;
    match (a, b) {
        (Item::Bytes(Str::Definite(c)), Item::Bytes(Str::Definite(d))) => {
            assert(c =~= d);
        },
        (Item::Text(Str::Definite(c)), Item::Text(Str::Definite(d))) => {
            assert(c =~= d);
        },
        (Item::Array(_, xs), Item::Array(_, ys)) => {
            lemma_same_all_iff(xs, ys, floats);
            assert forall|i: int| 0 <= i < xs.len() implies xs[i] == ys[i] by {
                lemma_det_all(xs, i);
                lemma_det_all(ys, i);
                lemma_unique(xs[i], ys[i]);
            }
            assert(xs =~= ys);
        },
        (Item::Map(_, xs), Item::Map(_, ys)) => {
            lemma_pairs_within_iff(xs, ys, floats);
            lemma_pairs_covered_iff(xs, ys, floats);
            assert forall|i: int| #[trigger] is_pair(xs, i) implies exists|k: int|
                is_pair(ys, k) && #[trigger] eq_pair(xs, i, ys, k) by {
                assert(has_pair(xs, i, ys, floats));
                let k = choose|k: int| is_pair(ys, k) && #[trigger] same_pair(xs, i, ys, k, floats);
                lemma_unique_pair(xs, i, ys, k);
            }
            assert forall|k: int| #[trigger] is_pair(ys, k) implies exists|i: int|
                is_pair(xs, i) && #[trigger] eq_pair(ys, k, xs, i) by {
                assert(covers_pair(xs, ys, k, floats));
                let i = choose|i: int| is_pair(xs, i) && #[trigger] same_pair(xs, i, ys, k, floats);
                lemma_unique_pair(xs, i, ys, k);
                assert(eq_pair(ys, k, xs, i));
            }
            lemma_sorted_same(xs, ys);
        },
        (Item::Tag(_, _, x), Item::Tag(_, _, y)) => {
            lemma_unique(*x, *y);
        },
        _ => {
            theorem_widen_injective();
        },
    }
}

proof fn lemma_unique_pair(xs: Seq<Item>, i: int, ys: Seq<Item>, k: int)
    requires
        is_pair(xs, i),
        is_pair(ys, k),
        all_ok(xs) && all_arguments_shortest(xs) && all_floats_shortest(xs) && all_lengths_definite(xs)
            && all_maps_sorted(xs),
        all_ok(ys) && all_arguments_shortest(ys) && all_floats_shortest(ys) && all_lengths_definite(ys)
            && all_maps_sorted(ys),
        same_pair(xs, i, ys, k, |m: u64, n: u64| m == n),
    ensures
        eq_pair(xs, i, ys, k),
    decreases xs,
{
    lemma_det_all(xs, 2 * i);
    lemma_det_all(xs, 2 * i + 1);
    lemma_det_all(ys, 2 * k);
    lemma_det_all(ys, 2 * k + 1);
    lemma_unique(xs[2 * i], ys[2 * k]);
    lemma_unique(xs[2 * i + 1], ys[2 * k + 1]);
}

/// Two inputs that are accepted at level 3 and stand for the same value are the same bytes.
pub proof fn theorem_deterministic_unique(x: Seq<u8>, y: Seq<u8>, t: Item, u: Item, max_depth: nat)
    requires
        deterministic_result(x, max_depth) == Outcome::Accepted(t),
        deterministic_result(y, max_depth) == Outcome::Accepted(u),
        same_value(t, u),
    ensures
        x == y,
{
    lemma_well_formed_result(x, max_depth);
    lemma_well_formed_result(y, max_depth);
    theorem_read(x, t);
    theorem_read(y, u);
    lemma_unique(t, u);
}

} // verus!
