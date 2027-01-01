//! Equality of items is an equivalence, so "two equal keys" does not depend on their order.

#[cfg(verus_only)]
use crate::float::*;
#[cfg(verus_only)]
use crate::interp::lists::*;
#[cfg(verus_only)]
use crate::item::*;
#[cfg(verus_only)]
use crate::valid::*;
use vstd::prelude::*;

verus! {

proof fn lemma_reflexive(a: Item, floats: SameFloat)
    requires
        forall|m: u64| #[trigger] floats(m, m),
    ensures
        same(a, a, floats),
    decreases a,
{
    match a {
        Item::Array(_, xs) => {
            lemma_same_all_iff(xs, xs, floats);
            assert forall|i: int| 0 <= i < xs.len() implies same(#[trigger] xs[i], xs[i], floats) by {
                lemma_reflexive(xs[i], floats);
            }
        },
        Item::Map(_, xs) => {
            lemma_pairs_within_iff(xs, xs, floats);
            lemma_pairs_covered_iff(xs, xs, floats);
            assert forall|i: int| is_pair(xs, i) implies #[trigger] same_pair(xs, i, xs, i, floats) by {
                lemma_reflexive(xs[2 * i], floats);
                lemma_reflexive(xs[2 * i + 1], floats);
            }
            assert forall|i: int| is_pair(xs, i) implies #[trigger] has_pair(xs, i, xs, floats) by {
                assert(same_pair(xs, i, xs, i, floats));
            }
            assert forall|i: int| is_pair(xs, i) implies #[trigger] covers_pair(xs, xs, i, floats) by {
                assert(same_pair(xs, i, xs, i, floats));
            }
        },
        Item::Tag(_, _, x) => lemma_reflexive(*x, floats),
        _ => {},
    }
}

proof fn lemma_symmetric(a: Item, b: Item, floats: SameFloat)
    requires
        forall|m: u64, n: u64| #[trigger] floats(m, n) ==> floats(n, m),
        same(a, b, floats),
    ensures
        same(b, a, floats),
    decreases a,
{
    match (a, b) {
        (Item::Array(_, xs), Item::Array(_, ys)) => {
            lemma_same_all_iff(xs, ys, floats);
            lemma_same_all_iff(ys, xs, floats);
            assert forall|i: int| 0 <= i < ys.len() implies same(#[trigger] ys[i], xs[i], floats) by {
                lemma_symmetric(xs[i], ys[i], floats);
            }
        },
        (Item::Map(_, xs), Item::Map(_, ys)) => {
            lemma_pairs_within_iff(xs, ys, floats);
            lemma_pairs_covered_iff(xs, ys, floats);
            lemma_pairs_within_iff(ys, xs, floats);
            lemma_pairs_covered_iff(ys, xs, floats);
            assert forall|k: int| is_pair(ys, k) implies #[trigger] has_pair(ys, k, xs, floats) by {
                assert(covers_pair(xs, ys, k, floats));
                let i = choose|i: int| is_pair(xs, i) && #[trigger] same_pair(xs, i, ys, k, floats);
                lemma_symmetric(xs[2 * i], ys[2 * k], floats);
                lemma_symmetric(xs[2 * i + 1], ys[2 * k + 1], floats);
                assert(same_pair(ys, k, xs, i, floats));
            }
            assert forall|i: int| is_pair(xs, i) implies #[trigger] covers_pair(ys, xs, i, floats) by {
                assert(has_pair(xs, i, ys, floats));
                let k = choose|k: int| is_pair(ys, k) && #[trigger] same_pair(xs, i, ys, k, floats);
                lemma_symmetric(xs[2 * i], ys[2 * k], floats);
                lemma_symmetric(xs[2 * i + 1], ys[2 * k + 1], floats);
                assert(same_pair(ys, k, xs, i, floats));
            }
        },
        (Item::Tag(_, _, x), Item::Tag(_, _, y)) => lemma_symmetric(*x, *y, floats),
        _ => {},
    }
}

proof fn lemma_transitive(a: Item, b: Item, c: Item, floats: SameFloat)
    requires
        forall|m: u64, n: u64, o: u64| #[trigger] floats(m, n) && #[trigger] floats(n, o) ==> floats(m, o),
        same(a, b, floats),
        same(b, c, floats),
    ensures
        same(a, c, floats),
    decreases a,
{
    match (a, b, c) {
        (Item::Array(_, xs), Item::Array(_, ys), Item::Array(_, zs)) => {
            lemma_same_all_iff(xs, ys, floats);
            lemma_same_all_iff(ys, zs, floats);
            lemma_same_all_iff(xs, zs, floats);
            assert forall|i: int| 0 <= i < xs.len() implies same(#[trigger] xs[i], zs[i], floats) by {
                assert(same(ys[i], zs[i], floats));
                lemma_transitive(xs[i], ys[i], zs[i], floats);
            }
        },
        (Item::Map(_, xs), Item::Map(_, ys), Item::Map(_, zs)) => {
            lemma_pairs_within_iff(xs, ys, floats);
            lemma_pairs_within_iff(ys, zs, floats);
            lemma_pairs_within_iff(xs, zs, floats);
            lemma_pairs_covered_iff(xs, ys, floats);
            lemma_pairs_covered_iff(ys, zs, floats);
            lemma_pairs_covered_iff(xs, zs, floats);
            assert forall|i: int| is_pair(xs, i) implies #[trigger] has_pair(xs, i, zs, floats) by {
                assert(has_pair(xs, i, ys, floats));
                let j = choose|j: int| is_pair(ys, j) && #[trigger] same_pair(xs, i, ys, j, floats);
                assert(has_pair(ys, j, zs, floats));
                let k = choose|k: int| is_pair(zs, k) && #[trigger] same_pair(ys, j, zs, k, floats);
                lemma_transitive(xs[2 * i], ys[2 * j], zs[2 * k], floats);
                lemma_transitive(xs[2 * i + 1], ys[2 * j + 1], zs[2 * k + 1], floats);
                assert(same_pair(xs, i, zs, k, floats));
            }
            assert forall|k: int| is_pair(zs, k) implies #[trigger] covers_pair(xs, zs, k, floats) by {
                assert(covers_pair(ys, zs, k, floats));
                let j = choose|j: int| is_pair(ys, j) && #[trigger] same_pair(ys, j, zs, k, floats);
                assert(covers_pair(xs, ys, j, floats));
                let i = choose|i: int| is_pair(xs, i) && #[trigger] same_pair(xs, i, ys, j, floats);
                lemma_transitive(xs[2 * i], ys[2 * j], zs[2 * k], floats);
                lemma_transitive(xs[2 * i + 1], ys[2 * j + 1], zs[2 * k + 1], floats);
                assert(same_pair(xs, i, zs, k, floats));
            }
        },
        (Item::Tag(_, _, x), Item::Tag(_, _, y), Item::Tag(_, _, z)) => lemma_transitive(*x, *y, *z, floats),
        _ => {},
    }
}

/// `same_key` is reflexive, symmetric and transitive.
pub proof fn theorem_same_key(a: Item, b: Item, c: Item)
    ensures
        same_key(a, a),
        same_key(a, b) ==> same_key(b, a),
        same_key(a, b) && same_key(b, c) ==> same_key(a, c),
{
    let floats = |m: u64, n: u64| same_number(m, n);
    lemma_reflexive(a, floats);
    if same_key(a, b) {
        lemma_symmetric(a, b, floats);
        if same_key(b, c) {
            lemma_transitive(a, b, c, floats);
        }
    }
}

} // verus!
