//! The recursive predicates over lists of items, as statements about every item.
//!
//! A definition over a tree recurses on lists too, since Verus cannot refute a recursive call under a
//! quantifier. These lemmas say what each list predicate means, so a reviewer need not read the
//! recursion.

#[cfg(verus_only)]
use crate::deterministic::*;
#[cfg(verus_only)]
use crate::item::*;
#[cfg(verus_only)]
use crate::valid::*;
use vstd::prelude::*;

verus! {

pub proof fn lemma_all_ok_iff(ts: Seq<Item>)
    ensures
        all_ok(ts) <==> forall|i: int| 0 <= i < ts.len() ==> item_ok(#[trigger] ts[i]),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let us = ts.drop_first();
        lemma_all_ok_iff(us);
        if all_ok(ts) {
            assert forall|i: int| 0 <= i < ts.len() implies item_ok(#[trigger] ts[i]) by {
                if i > 0 {
                    assert(us[i - 1] == ts[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> item_ok(#[trigger] ts[i]) {
            assert forall|i: int| 0 <= i < us.len() implies item_ok(#[trigger] us[i]) by {
                assert(us[i] == ts[i + 1]);
            }
        }
    }
}

pub proof fn lemma_all_texts_valid_iff(ts: Seq<Item>)
    ensures
        all_texts_valid(ts) <==> forall|i: int| 0 <= i < ts.len() ==> texts_valid(#[trigger] ts[i]),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let us = ts.drop_first();
        lemma_all_texts_valid_iff(us);
        if all_texts_valid(ts) {
            assert forall|i: int| 0 <= i < ts.len() implies texts_valid(#[trigger] ts[i]) by {
                if i > 0 {
                    assert(us[i - 1] == ts[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> texts_valid(#[trigger] ts[i]) {
            assert forall|i: int| 0 <= i < us.len() implies texts_valid(#[trigger] us[i]) by {
                assert(us[i] == ts[i + 1]);
            }
        }
    }
}

pub proof fn lemma_all_maps_valid_iff(ts: Seq<Item>)
    ensures
        all_maps_valid(ts) <==> forall|i: int| 0 <= i < ts.len() ==> maps_valid(#[trigger] ts[i]),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let us = ts.drop_first();
        lemma_all_maps_valid_iff(us);
        if all_maps_valid(ts) {
            assert forall|i: int| 0 <= i < ts.len() implies maps_valid(#[trigger] ts[i]) by {
                if i > 0 {
                    assert(us[i - 1] == ts[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> maps_valid(#[trigger] ts[i]) {
            assert forall|i: int| 0 <= i < us.len() implies maps_valid(#[trigger] us[i]) by {
                assert(us[i] == ts[i + 1]);
            }
        }
    }
}

pub proof fn lemma_all_arguments_shortest_iff(ts: Seq<Item>)
    ensures
        all_arguments_shortest(ts) <==> forall|i: int| 0 <= i < ts.len() ==> arguments_shortest(#[trigger] ts[i]),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let us = ts.drop_first();
        lemma_all_arguments_shortest_iff(us);
        if all_arguments_shortest(ts) {
            assert forall|i: int| 0 <= i < ts.len() implies arguments_shortest(#[trigger] ts[i]) by {
                if i > 0 {
                    assert(us[i - 1] == ts[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> arguments_shortest(#[trigger] ts[i]) {
            assert forall|i: int| 0 <= i < us.len() implies arguments_shortest(#[trigger] us[i]) by {
                assert(us[i] == ts[i + 1]);
            }
        }
    }
}

pub proof fn lemma_all_floats_shortest_iff(ts: Seq<Item>)
    ensures
        all_floats_shortest(ts) <==> forall|i: int| 0 <= i < ts.len() ==> floats_shortest(#[trigger] ts[i]),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let us = ts.drop_first();
        lemma_all_floats_shortest_iff(us);
        if all_floats_shortest(ts) {
            assert forall|i: int| 0 <= i < ts.len() implies floats_shortest(#[trigger] ts[i]) by {
                if i > 0 {
                    assert(us[i - 1] == ts[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> floats_shortest(#[trigger] ts[i]) {
            assert forall|i: int| 0 <= i < us.len() implies floats_shortest(#[trigger] us[i]) by {
                assert(us[i] == ts[i + 1]);
            }
        }
    }
}

pub proof fn lemma_all_lengths_definite_iff(ts: Seq<Item>)
    ensures
        all_lengths_definite(ts) <==> forall|i: int| 0 <= i < ts.len() ==> lengths_definite(#[trigger] ts[i]),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let us = ts.drop_first();
        lemma_all_lengths_definite_iff(us);
        if all_lengths_definite(ts) {
            assert forall|i: int| 0 <= i < ts.len() implies lengths_definite(#[trigger] ts[i]) by {
                if i > 0 {
                    assert(us[i - 1] == ts[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> lengths_definite(#[trigger] ts[i]) {
            assert forall|i: int| 0 <= i < us.len() implies lengths_definite(#[trigger] us[i]) by {
                assert(us[i] == ts[i + 1]);
            }
        }
    }
}

pub proof fn lemma_all_maps_sorted_iff(ts: Seq<Item>)
    ensures
        all_maps_sorted(ts) <==> forall|i: int| 0 <= i < ts.len() ==> maps_sorted(#[trigger] ts[i]),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let us = ts.drop_first();
        lemma_all_maps_sorted_iff(us);
        if all_maps_sorted(ts) {
            assert forall|i: int| 0 <= i < ts.len() implies maps_sorted(#[trigger] ts[i]) by {
                if i > 0 {
                    assert(us[i - 1] == ts[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> maps_sorted(#[trigger] ts[i]) {
            assert forall|i: int| 0 <= i < us.len() implies maps_sorted(#[trigger] us[i]) by {
                assert(us[i] == ts[i + 1]);
            }
        }
    }
}

/// `depth_all` is the least number that no item's depth exceeds.
pub proof fn lemma_depth_all_iff(ts: Seq<Item>, d: nat)
    ensures
        depth_all(ts) <= d <==> forall|i: int| 0 <= i < ts.len() ==> depth(#[trigger] ts[i]) <= d,
    decreases ts.len(),
{
    if ts.len() > 0 {
        let us = ts.drop_first();
        lemma_depth_all_iff(us, d);
        if depth_all(ts) <= d {
            assert forall|i: int| 0 <= i < ts.len() implies depth(#[trigger] ts[i]) <= d by {
                if i > 0 {
                    assert(us[i - 1] == ts[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < ts.len() ==> depth(#[trigger] ts[i]) <= d {
            assert forall|i: int| 0 <= i < us.len() implies depth(#[trigger] us[i]) <= d by {
                assert(us[i] == ts[i + 1]);
            }
        }
    }
}

pub proof fn lemma_same_all_iff(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat)
    ensures
        same_all(xs, ys, floats) <==> xs.len() == ys.len() && forall|i: int|
            0 <= i < xs.len() ==> same(#[trigger] xs[i], ys[i], floats),
    decreases xs.len(),
{
    if xs.len() > 0 && ys.len() > 0 {
        let us = xs.drop_first();
        let vs = ys.drop_first();
        lemma_same_all_iff(us, vs, floats);
        if same_all(xs, ys, floats) {
            assert forall|i: int| 0 <= i < xs.len() implies same(#[trigger] xs[i], ys[i], floats) by {
                if i > 0 {
                    assert(us[i - 1] == xs[i] && vs[i - 1] == ys[i]);
                }
            }
        }
        if xs.len() == ys.len() && forall|i: int| 0 <= i < xs.len() ==> same(#[trigger] xs[i], ys[i], floats) {
            assert(same(xs[0], ys[0], floats));
            assert forall|i: int| 0 <= i < us.len() implies same(#[trigger] us[i], vs[i], floats) by {
                assert(us[i] == xs[i + 1] && vs[i] == ys[i + 1]);
            }
        }
    }
}

// --- Lists of pairs (§5.6.1) ------------------------------------------------------------------------

/// The list has a pair number `i`.
pub open spec fn is_pair(ts: Seq<Item>, i: int) -> bool {
    0 <= i && 2 * i + 1 < ts.len()
}

/// Pair `i` of `xs` equals pair `k` of `ys`.
pub open spec fn same_pair(xs: Seq<Item>, i: int, ys: Seq<Item>, k: int, floats: SameFloat) -> bool {
    same(xs[2 * i], ys[2 * k], floats) && same(xs[2 * i + 1], ys[2 * k + 1], floats)
}

/// Pair `i` of `xs` equals a pair of `ys`.
pub open spec fn has_pair(xs: Seq<Item>, i: int, ys: Seq<Item>, floats: SameFloat) -> bool {
    exists|k: int| is_pair(ys, k) && #[trigger] same_pair(xs, i, ys, k, floats)
}

/// Pair `k` of `ys` equals a pair of `xs`.
pub open spec fn covers_pair(xs: Seq<Item>, ys: Seq<Item>, k: int, floats: SameFloat) -> bool {
    exists|i: int| is_pair(xs, i) && #[trigger] same_pair(xs, i, ys, k, floats)
}

proof fn lemma_first_within(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat)
    requires
        xs.len() >= 2,
    ensures
        first_within(xs, ys, floats) <==> has_pair(xs, 0, ys, floats),
    decreases ys.len(),
{
    if ys.len() >= 2 {
        let us = next_pairs(ys);
        lemma_first_within(xs, us, floats);
        assert(same_first_pair(xs, ys, floats) == same_pair(xs, 0, ys, 0, floats));
        if has_pair(xs, 0, us, floats) {
            let k = choose|k: int| is_pair(us, k) && #[trigger] same_pair(xs, 0, us, k, floats);
            assert(us[2 * k] == ys[2 * (k + 1)] && us[2 * k + 1] == ys[2 * (k + 1) + 1]);
            assert(same_pair(xs, 0, ys, k + 1, floats));
        }
        if has_pair(xs, 0, ys, floats) {
            let k = choose|k: int| is_pair(ys, k) && #[trigger] same_pair(xs, 0, ys, k, floats);
            if k > 0 {
                assert(us[2 * (k - 1)] == ys[2 * k] && us[2 * (k - 1) + 1] == ys[2 * k + 1]);
                assert(same_pair(xs, 0, us, k - 1, floats));
            }
        }
    }
}

pub proof fn lemma_pairs_within_iff(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat)
    ensures
        pairs_within(xs, ys, floats) <==> forall|i: int|
            is_pair(xs, i) ==> #[trigger] has_pair(xs, i, ys, floats),
    decreases xs.len(),
{
    if xs.len() >= 2 {
        let us = next_pairs(xs);
        lemma_first_within(xs, ys, floats);
        lemma_pairs_within_iff(us, ys, floats);
        assert forall|i: int| is_pair(us, i) implies #[trigger] has_pair(us, i, ys, floats) == has_pair(
            xs,
            i + 1,
            ys,
            floats,
        ) by {
            assert(us[2 * i] == xs[2 * (i + 1)] && us[2 * i + 1] == xs[2 * (i + 1) + 1]);
            assert forall|k: int| same_pair(us, i, ys, k, floats) == #[trigger] same_pair(xs, i + 1, ys, k, floats) by {}
            assert forall|k: int| #[trigger] same_pair(us, i, ys, k, floats) == same_pair(xs, i + 1, ys, k, floats) by {}
        }
        if pairs_within(xs, ys, floats) {
            assert forall|i: int| is_pair(xs, i) implies #[trigger] has_pair(xs, i, ys, floats) by {
                if i > 0 {
                    assert(is_pair(us, i - 1));
                    assert(has_pair(us, i - 1, ys, floats));
                }
            }
        }
        if forall|i: int| is_pair(xs, i) ==> #[trigger] has_pair(xs, i, ys, floats) {
            assert(has_pair(xs, 0, ys, floats));
            assert forall|i: int| is_pair(us, i) implies #[trigger] has_pair(us, i, ys, floats) by {
                assert(has_pair(xs, i + 1, ys, floats));
            }
        }
    }
}

proof fn lemma_first_covered(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat)
    requires
        ys.len() >= 2,
    ensures
        first_covered(xs, ys, floats) <==> covers_pair(xs, ys, 0, floats),
    decreases xs.len(),
{
    if xs.len() >= 2 {
        let us = next_pairs(xs);
        lemma_first_covered(us, ys, floats);
        assert(same_first_pair(xs, ys, floats) == same_pair(xs, 0, ys, 0, floats));
        if covers_pair(us, ys, 0, floats) {
            let i = choose|i: int| is_pair(us, i) && #[trigger] same_pair(us, i, ys, 0, floats);
            assert(us[2 * i] == xs[2 * (i + 1)] && us[2 * i + 1] == xs[2 * (i + 1) + 1]);
            assert(same_pair(xs, i + 1, ys, 0, floats));
        }
        if covers_pair(xs, ys, 0, floats) {
            let i = choose|i: int| is_pair(xs, i) && #[trigger] same_pair(xs, i, ys, 0, floats);
            if i > 0 {
                assert(us[2 * (i - 1)] == xs[2 * i] && us[2 * (i - 1) + 1] == xs[2 * i + 1]);
                assert(same_pair(us, i - 1, ys, 0, floats));
            }
        }
    }
}

pub proof fn lemma_pairs_covered_iff(xs: Seq<Item>, ys: Seq<Item>, floats: SameFloat)
    ensures
        pairs_covered(xs, ys, floats) <==> forall|k: int|
            is_pair(ys, k) ==> #[trigger] covers_pair(xs, ys, k, floats),
    decreases ys.len(),
{
    if ys.len() >= 2 {
        let us = next_pairs(ys);
        lemma_first_covered(xs, ys, floats);
        lemma_pairs_covered_iff(xs, us, floats);
        assert forall|k: int| is_pair(us, k) implies #[trigger] covers_pair(xs, us, k, floats) == covers_pair(
            xs,
            ys,
            k + 1,
            floats,
        ) by {
            assert(us[2 * k] == ys[2 * (k + 1)] && us[2 * k + 1] == ys[2 * (k + 1) + 1]);
            assert forall|i: int| same_pair(xs, i, us, k, floats) == #[trigger] same_pair(xs, i, ys, k + 1, floats) by {}
            assert forall|i: int| #[trigger] same_pair(xs, i, us, k, floats) == same_pair(xs, i, ys, k + 1, floats) by {}
        }
        if pairs_covered(xs, ys, floats) {
            assert forall|k: int| is_pair(ys, k) implies #[trigger] covers_pair(xs, ys, k, floats) by {
                if k > 0 {
                    assert(is_pair(us, k - 1));
                    assert(covers_pair(xs, us, k - 1, floats));
                }
            }
        }
        if forall|k: int| is_pair(ys, k) ==> #[trigger] covers_pair(xs, ys, k, floats) {
            assert(covers_pair(xs, ys, 0, floats));
            assert forall|k: int| is_pair(us, k) implies #[trigger] covers_pair(xs, us, k, floats) by {
                assert(covers_pair(xs, ys, k + 1, floats));
            }
        }
    }
}

} // verus!
