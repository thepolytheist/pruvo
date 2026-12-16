//! WFC Legal Character (XML 1.0 (Fifth Edition) §4.1) on what the document itself writes (decision
//! 0018, step 5; decision 0010): the character references of the document element, read as
//! references in content and in attribute values (`expansion::element_char_refs`), and the default
//! values of an attribute-list declaration (`expansion::attlist_decl_legal`).

use crate::charref::char_ref;
#[cfg(verus_only)]
use crate::rtchecks::lemma_ssum_prefix;
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use pruvo_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_spec::expansion::attlist_decl_legal;
#[cfg(verus_only)]
use pruvo_spec::expansion::element_char_refs;
use pruvo_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_spec::interp::refscan::{RefT, lemma_char_refs_are_char_refs, lemma_char_refs_scan};
#[cfg(verus_only)]
use pruvo_spec::interp::refscan::{Sc, sc_view, scan};
#[cfg(verus_only)]
use pruvo_spec::references::{p_char_ref, wfc_legal_character};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Every character reference of the document element `t[i..j]` is to a legal character
/// (`element_char_refs`): its character references (`scan_p` with `cr`), then each one's value
/// (`charref::char_ref`). At most `5 * (j - i) + 2` steps.
#[verifier::spinoff_prover]
pub fn elem_legal(t: &[u32], i: usize, j: usize) -> (res: (bool, Ghost<nat>))
    requires
        i <= j <= t@.len(),
        p_element()(t@.subrange(i as int, j as int)),
    ensures
        res.0 == forall|cs: Seq<RefT>, k: int|
            #[trigger] element_char_refs()(t@.subrange(i as int, j as int), cs) && 0 <= k < cs.len() ==> wfc_legal_character(
                #[trigger] cs[k].1,
            ),
        res.1@ <= 8 * (j - i) + 2,
{
    let el = slice_subrange(t, i, j);
    let (sp, Ghost(c0)) = scan_p(el, ScX::Content, true);
    let ghost cs = spans_view(el@, sp@);
    proof {
        assert(el@ == t@.subrange(i as int, j as int));
        lemma_char_refs_scan();
        lemma_char_refs_are_char_refs();
        assert(element_char_refs()(el@, cs));
    }
    let mut k: usize = 0;
    let ghost mut cost: int = 0;
    while k < sp.len()
        invariant
            i <= j <= t@.len(),
            el@ == t@.subrange(i as int, j as int),
            el@.len() == j - i,
            cs == spans_view(el@, sp@),
            element_char_refs()(el@, cs),
            forall|q: int| 0 <= q < cs.len() ==> p_char_ref()(#[trigger] cs[q].1),
            forall|q: int| 0 <= q < sp@.len() ==> (#[trigger] sp@[q]).1 <= sp@[q].2 <= el@.len(),
            sp@.len() <= el@.len(),
            ssum(sp@) <= el@.len(),
            k <= sp@.len(),
            forall|q: int| 0 <= q < k ==> wfc_legal_character(#[trigger] cs[q].1),
            0 <= cost <= 2 * ssum(sp@.subrange(0, k as int)) + 3 * k,
            c0 <= 3 * el@.len() + 1,
        decreases sp@.len() - k,
    {
        let (_, s, e) = sp[k];
        let p = slice_subrange(el, s, e);
        let (_, v, Ghost(c1)) = char_ref(p);
        proof {
            assert(cs[k as int].1 == p@);
            let p0 = sp@.subrange(0, k as int);
            let p1 = sp@.subrange(0, k + 1);
            assert(p1.drop_last() =~= p0);
            assert(p1.last() == sp@[k as int]);
            assert(ssum(p1) == ssum(p0) + (e - s));
            cost = cost + c1 + 1;
        }
        if v.is_none() {
            proof {
                assert(!wfc_legal_character(cs[k as int].1));
                lemma_ssum_prefix(sp@, k + 1);
                assert(p@.len() == e - s);
                assert(c1 <= 2 * (e - s) + 2);
                assert(cost <= 2 * ssum(sp@.subrange(0, k + 1)) + 3 * (k + 1));
                assert(k + 1 <= el@.len());
                assert(ssum(sp@.subrange(0, k + 1)) <= el@.len());
                assert(cost <= 5 * el@.len());
                assert(element_char_refs()(t@.subrange(i as int, j as int), cs) && 0 <= k < cs.len() && !wfc_legal_character(cs[k as int].1));
            }
            return (false, Ghost((c0 + cost + 1) as nat));
        }
        k += 1;
    }
    proof {
        assert(sp@.subrange(0, sp@.len() as int) =~= sp@);
        assert(k <= el@.len());
        assert forall|cs2: Seq<RefT>, q: int| #[trigger] element_char_refs()(el@, cs2) && 0 <= q < cs2.len() implies wfc_legal_character(
            #[trigger] cs2[q].1,
        ) by {
            assert(cs2 == cs);
        }
    }
    (true, Ghost((c0 + cost + 1) as nat))
}


/// **The attribute-list declaration `t[i..j]` is in `attlist_decl_legal`**: every character
/// reference it reads (`scan_p` in a tag, with `cr`) is to a legal character
/// (`interp::dfltlegal::lemma_decl_legal_back` and `lemma_decl_chars_legal`). At most
/// `8 * (j - i) + 2` steps.
#[verifier::spinoff_prover]
pub fn attlist_legal(t: &[u32], i: usize, j: usize) -> (res: (bool, Ghost<nat>))
    requires
        i <= j <= t@.len(),
        p_attlist_decl()(t@.subrange(i as int, j as int)),
    ensures
        res.0 == attlist_decl_legal()(t@.subrange(i as int, j as int)),
        res.1@ <= 8 * (j - i) + 2,
{
    let d = slice_subrange(t, i, j);
    let (sp, Ghost(c0)) = scan_p(d, ScX::Tag, true);
    let ghost cs = spans_view(d@, sp@);
    proof {
        assert(d@ == t@.subrange(i as int, j as int));
        assert(sc_view(ScX::Tag, d@, 0) == Sc::Tag);
        assert(cs == scan(true, Sc::Tag, d@).1);
        if attlist_decl_legal()(d@) {
            pruvo_spec::interp::dfltlegal::lemma_decl_chars_legal(d@);
        }
        pruvo_spec::interp::dfltlegal::lemma_attlist_char_refs(d@);
    }
    let mut k: usize = 0;
    let ghost mut cost: int = 0;
    while k < sp.len()
        invariant
            i <= j <= t@.len(),
            d@ == t@.subrange(i as int, j as int),
            d@.len() == j - i,
            p_attlist_decl()(d@),
            cs == spans_view(d@, sp@),
            cs == scan(true, Sc::Tag, d@).1,
            forall|q: int| 0 <= q < cs.len() ==> p_char_ref()(#[trigger] cs[q].1),
            attlist_decl_legal()(d@) ==> forall|q: int| 0 <= q < cs.len() ==> wfc_legal_character(#[trigger] cs[q].1),
            forall|q: int| 0 <= q < sp@.len() ==> (#[trigger] sp@[q]).1 <= sp@[q].2 <= d@.len(),
            sp@.len() <= d@.len(),
            ssum(sp@) <= d@.len(),
            k <= sp@.len(),
            forall|q: int| 0 <= q < k ==> wfc_legal_character(#[trigger] cs[q].1),
            0 <= cost <= 2 * ssum(sp@.subrange(0, k as int)) + 3 * k,
            c0 <= 3 * d@.len() + 1,
        decreases sp@.len() - k,
    {
        let (_, s, e) = sp[k];
        let p = slice_subrange(d, s, e);
        let (_, v, Ghost(c1)) = char_ref(p);
        proof {
            assert(cs[k as int].1 == p@);
            let p0 = sp@.subrange(0, k as int);
            let p1 = sp@.subrange(0, k + 1);
            assert(p1.drop_last() =~= p0);
            assert(p1.last() == sp@[k as int]);
            assert(ssum(p1) == ssum(p0) + (e - s));
            cost = cost + c1 + 1;
        }
        if v.is_none() {
            proof {
                assert(!wfc_legal_character(cs[k as int].1));
                assert(!attlist_decl_legal()(d@));
                lemma_ssum_prefix(sp@, k + 1);
                assert(p@.len() == e - s);
                assert(c1 <= 2 * (e - s) + 2);
                assert(k + 1 <= d@.len());
                assert(ssum(sp@.subrange(0, k + 1)) <= d@.len());
                assert(cost <= 5 * d@.len());
            }
            return (false, Ghost((c0 + cost + 1) as nat));
        }
        k += 1;
    }
    proof {
        assert(sp@.subrange(0, sp@.len() as int) =~= sp@);
        assert(k <= d@.len());
        pruvo_spec::interp::dfltlegal::lemma_decl_legal_back(d@);
    }
    (true, Ghost((c0 + cost + 1) as nat))
}

} // verus!
