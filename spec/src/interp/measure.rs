//! Lemmas about the expansion measures of `spec/src/expansion.rs` (decision 0006).

#[cfg(verus_only)]
use crate::expansion::{combine_measures, measures_of};
use vstd::prelude::*;

verus! {

/// The measures of no references.
pub proof fn lemma_measures_of_empty(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, ns: Seq<(bool, Seq<u32>)>, m: (nat, nat, nat))
    requires
        ns.len() == 0,
    ensures
        measures_of(inner, ns, m) <==> m == (0nat, 0nat, 0nat),
{
    let ms = Seq::<(nat, nat, nat)>::empty();
    assert(combine_measures(ms) == (0nat, 0nat, 0nat));
    if measures_of(inner, ns, m) {
        let ms2 = choose|ms2: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms2)]
            ms2.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> inner(ns[i].0, ns[i].1, #[trigger] ms2[i])) && m == combine_measures(ms2);
        assert(ms2 =~= ms);
    }
}

/// The measures of a non-empty list of references: a measure of the first, combined with one
/// of the rest. With `lemma_measures_of_empty`, this is the recursive definition `measures_of`
/// had before ledger 0012, so the two define the same relation.
pub proof fn lemma_measures_of_step(inner: spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool, ns: Seq<(bool, Seq<u32>)>, m: (nat, nat, nat))
    requires
        ns.len() > 0,
    ensures
        measures_of(inner, ns, m) <==> exists|m1: (nat, nat, nat), m2: (nat, nat, nat)|
            #![trigger inner(ns[0].0, ns[0].1, m1), measures_of(inner, ns.subrange(1, ns.len() as int), m2)]
            inner(ns[0].0, ns[0].1, m1) && measures_of(inner, ns.subrange(1, ns.len() as int), m2) && m == (
                if m1.0 >= m2.0 {
                    m1.0
                } else {
                    m2.0
                },
                m1.1 + m2.1,
                m1.2 + m2.2,
            ),
{
    let rest = ns.subrange(1, ns.len() as int);
    if measures_of(inner, ns, m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> inner(ns[i].0, ns[i].1, #[trigger] ms[i])) && m == combine_measures(ms);
        let ms2 = ms.subrange(1, ms.len() as int);
        assert(inner(ns[0].0, ns[0].1, ms[0]));
        assert forall|i: int| 0 <= i < rest.len() implies inner(rest[i].0, rest[i].1, #[trigger] ms2[i]) by {
            assert(ms2[i] == ms[i + 1]);
            assert(rest[i] == ns[i + 1]);
        }
        assert(measures_of(inner, rest, combine_measures(ms2)));
    }
    if exists|m1: (nat, nat, nat), m2: (nat, nat, nat)|
        #![trigger inner(ns[0].0, ns[0].1, m1), measures_of(inner, ns.subrange(1, ns.len() as int), m2)]
        inner(ns[0].0, ns[0].1, m1) && measures_of(inner, ns.subrange(1, ns.len() as int), m2) && m == (
            if m1.0 >= m2.0 {
                m1.0
            } else {
                m2.0
            },
            m1.1 + m2.1,
            m1.2 + m2.2,
        ) {
        let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)|
            #![trigger inner(ns[0].0, ns[0].1, m1), measures_of(inner, ns.subrange(1, ns.len() as int), m2)]
            inner(ns[0].0, ns[0].1, m1) && measures_of(inner, ns.subrange(1, ns.len() as int), m2) && m == (
                if m1.0 >= m2.0 {
                    m1.0
                } else {
                    m2.0
                },
                m1.1 + m2.1,
                m1.2 + m2.2,
            );
        let ms2 = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == rest.len() && (forall|i: int| 0 <= i < rest.len() ==> inner(rest[i].0, rest[i].1, #[trigger] ms[i])) && m2 == combine_measures(ms);
        let ms = seq![m1] + ms2;
        assert(ms.subrange(1, ms.len() as int) =~= ms2);
        assert forall|i: int| 0 <= i < ns.len() implies inner(ns[i].0, ns[i].1, #[trigger] ms[i]) by {
            if i > 0 {
                assert(ms[i] == ms2[i - 1]);
                assert(rest[i - 1] == ns[i]);
            }
        }
        assert(combine_measures(ms) == m);
    }
}

} // verus!
