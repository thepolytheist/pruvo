//! WFC Legal Character (XML 1.0 (Fifth Edition) §4.1) on what the document itself writes (decision
//! 0018, step 5; decision 0010): the character references of the document element, read as
//! references in content and in attribute values (`expansion::element_char_refs`), and the default
//! values of an attribute-list declaration (`expansion::attlist_decl_legal`).

use crate::charref::char_ref;
use crate::element::{Event, Kind};
#[cfg(verus_only)]
use crate::element::{event_ok, tiles};
#[cfg(verus_only)]
use crate::rtchecks::lemma_ssum_prefix;
use crate::rtrefs::scan_p;
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::not_lt_amp;
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::attlist_decl_legal;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::element_char_refs;
use pruvo_xml_spec::interp::refscan::ScX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{RefT, lemma_char_refs_are_char_refs, lemma_char_refs_scan};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{Sc, sc_view, scan};
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_char_ref, wfc_legal_character};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// No `&` in `s` is followed by `#`: `s` has no character reference.
pub open spec fn no_amp_hash(s: Seq<u32>) -> bool {
    forall|k: int| 0 <= k && k + 1 < s.len() ==> !(#[trigger] s[k] == 0x26 && s[k + 1] == 0x23)
}

/// What the scan for character references keeps while reading a reference over a text with no
/// `&#`: the reference so far is empty right after its `&`, else does not start with `#`.
pub open spec fn rf_inv(s: Seq<u32>, q: Sc) -> bool {
    match q {
        Sc::Rf(_, b) => (b.len() == 0 ==> s.len() > 0 && s.last() == 0x26) && (b.len() > 0 ==> b[0] != 0x23),
        _ => true,
    }
}

/// **Over a text with no `&#`, the scan for character references finds none.**
pub proof fn lemma_scan_no_cr(s: Seq<u32>)
    requires
        no_amp_hash(s),
    ensures
        scan(true, Sc::Content, s).1 == Seq::<RefT>::empty(),
        rf_inv(s, scan(true, Sc::Content, s).0),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|k: int| 0 <= k && k + 1 < p.len() implies !(#[trigger] p[k] == 0x26 && p[k + 1] == 0x23) by {
            assert(p[k] == s[k] && p[k + 1] == s[k + 1]);
        }
        lemma_scan_no_cr(p);
        let q = scan(true, Sc::Content, p).0;
        let c = s.last();
        let st = pruvo_xml_spec::interp::refscan::step(true, q, c);
        assert(scan(true, Sc::Content, s) == (st.0, Seq::<RefT>::empty() + st.1));
        match q {
            Sc::Rf(r, b) => {
                if c != 0x3B && b.len() == 0 {
                    assert(p.last() == 0x26);
                    assert(s[p.len() - 1] == 0x26 && s[p.len() as int] == c);
                    assert(c != 0x23);
                    assert(b.push(c)[0] == c);
                } else if c != 0x3B {
                    assert(b.push(c)[0] == b[0]);
                }
            },
            _ => {},
        }
        assert(st.1 =~= Seq::<RefT>::empty());
        assert(Seq::<RefT>::empty() + st.1 =~= Seq::<RefT>::empty());
    }
}

/// Whether some `&` in `s` is followed by `#`, in at most `s.len() + 1` steps. It
/// reads the whole text whatever it finds, so the compiler can compare several characters at a
/// time.
fn amp_hash(s: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == !no_amp_hash(s@),
        r.1@ <= s@.len() + 1,
{
    if s.is_empty() {
        return (false, Ghost(1));
    }
    let mut found = false;
    let mut i: usize = 0;
    while i < s.len() - 1
        invariant
            s@.len() > 0,
            i <= s@.len() - 1,
            found == exists|k: int| 0 <= k < i && k + 1 < s@.len() && #[trigger] s@[k] == 0x26 && s@[k + 1] == 0x23,
        decreases s@.len() - i,
    {
        let hit = (s[i] == 0x26) & (s[i + 1] == 0x23);
        let ghost f0 = found;
        found |= hit;
        proof {
            if f0 {
                let k = choose|k: int| 0 <= k < i && k + 1 < s@.len() && #[trigger] s@[k] == 0x26 && s@[k + 1] == 0x23;
                assert(0 <= k < i + 1 && s@[k] == 0x26 && s@[k + 1] == 0x23);
            }
            if hit {
                assert(s@[i as int] == 0x26 && s@[i + 1] == 0x23);
            }
        }
        i += 1;
    }
    (found, Ghost((i + 1) as nat))
}

/// Whether some `&` in `t[i..j]` may be followed by `#`: `amp_hash` of the text between its longer
/// runs of character data, which have no `&` (`evs` are its events), with the character after it.
/// The shorter runs are read with what surrounds them, which is faster than stopping at each. At
/// most `4 * (j - i) + 1` steps, as each event has a character.
#[verifier::spinoff_prover]
fn ev_amp_hash(t: &[u32], evs: &[Event], i: usize, j: usize) -> (r: (bool, Ghost<nat>))
    requires
        i <= j <= t@.len(),
        tiles(t@, evs@, i as int, j as int),
    ensures
        !r.0 ==> no_amp_hash(t@.subrange(i as int, j as int)),
        r.1@ <= 4 * (j - i) + 1,
{
    let ghost el = t@.subrange(i as int, j as int);
    let mut q: usize = 0;
    // Everything before `a` is read or is character data.
    let mut a: usize = i;
    let ghost mut cost: nat = 0;
    proof {
        crate::rtrefs::lemma_ev_places(t@, evs@, i as int, j as int, 0);
    }
    while q < evs.len()
        invariant
            i <= a <= j <= t@.len(),
            tiles(t@, evs@, i as int, j as int),
            q <= evs@.len() <= j - i,
            q < evs@.len() ==> a <= evs@[q as int].start,
            clean_to(t@, i as int, a as int, j as int),
            cost <= q + 2 * (a - i),
        decreases evs@.len() - q,
    {
        let e = evs[q];
        proof {
            crate::rtrefs::lemma_ev_places(t@, evs@, i as int, j as int, q as int);
            assert(event_ok(t@, evs@[q as int]));
            if q + 1 < evs@.len() {
                assert(evs@[q as int].end == evs@[q + 1].start);
            }
            cost = cost + 1;
        }
        if matches!(e.kind, Kind::CharData) && e.end - e.start >= 64 {
            let x = slice_subrange(t, a, e.start + 1);
            let (h, Ghost(c)) = amp_hash(x);
            proof {
                cost = cost + c;
            }
            if h {
                return (true, Ghost(cost));
            }
            proof {
                lemma_clean_step(t@, i as int, a as int, e.start as int, e.end as int, j as int);
            }
            a = e.end;
        }
        q += 1;
    }
    let x = slice_subrange(t, a, j);
    let (h, Ghost(c)) = amp_hash(x);
    proof {
        cost = cost + c;
        if !h {
            assert forall|k: int| 0 <= k && k + 1 < el.len() implies !(#[trigger] el[k] == 0x26 && el[k + 1] == 0x23) by {
                assert(el[k] == t@[i + k]);
                assert(el[k + 1] == t@[i + k + 1]);
                if i + k >= a {
                    assert(x@[i + k - a] == t@[i + k]);
                    assert(x@[i + k - a + 1] == t@[i + k + 1]);
                }
            }
        }
    }
    (h, Ghost(cost))
}

/// No `&` of `t[i..j]` before `a` is followed by `#`.
spec fn clean_to(t: Seq<u32>, i: int, a: int, j: int) -> bool {
    forall|k: int| i <= k < a && k + 1 < j ==> !(#[trigger] t[k] == 0x26 && t[k + 1] == 0x23)
}

/// `clean_to` past a run of character data `[p, e)`, from the text before it.
proof fn lemma_clean_step(t: Seq<u32>, i: int, a: int, p: int, e: int, j: int)
    requires
        0 <= i <= a <= p < e <= j <= t.len(),
        clean_to(t, i, a, j),
        no_amp_hash(t.subrange(a, p + 1)),
        forall|k: int| p <= k < e ==> not_lt_amp()(#[trigger] t[k]),
    ensures
        clean_to(t, i, e, j),
{
    let x = t.subrange(a, p + 1);
    assert forall|k: int| i <= k < e && k + 1 < j implies !(#[trigger] t[k] == 0x26 && t[k + 1] == 0x23) by {
        if k >= p {
            assert(not_lt_amp()(t[k]));
        } else if k >= a {
            assert(x[k - a] == t[k]);
            assert(x[k - a + 1] == t[k + 1]);
        }
    }
}

/// Every character reference of the document element `t[i..j]` is to a legal character
/// (`element_char_refs`): its character references (`scan_p` with `cr`), then each one's value
/// (`charref::char_ref`). At most `12 * (j - i) + 3` steps. `evs` are the element's events. The
/// element is not read when the scan for its entity references saw no character reference (`chr`).
#[verifier::spinoff_prover]
pub fn elem_legal(t: &[u32], i: usize, j: usize, evs: &[Event], chr: bool) -> (res: (bool, Ghost<nat>))
    requires
        i <= j <= t@.len(),
        p_element()(t@.subrange(i as int, j as int)),
        tiles(t@, evs@, i as int, j as int),
        !chr ==> scan(true, Sc::Content, t@.subrange(i as int, j as int)).1 == Seq::<RefT>::empty(),
    ensures
        res.0 == forall|cs: Seq<RefT>, k: int|
            #[trigger] element_char_refs()(t@.subrange(i as int, j as int), cs) && 0 <= k < cs.len() ==> wfc_legal_character(
                #[trigger] cs[k].1,
            ),
        res.1@ <= 12 * (j - i) + 3,
{
    let el = slice_subrange(t, i, j);
    if !chr {
        proof {
            assert(el@ == t@.subrange(i as int, j as int));
            lemma_char_refs_scan();
        }
        return (true, Ghost(1));
    }
    // A text with no `&#` has no character reference to check (the usual case).
    let (h, Ghost(ch)) = ev_amp_hash(t, evs, i, j);
    if !h {
        proof {
            assert(el@ == t@.subrange(i as int, j as int));
            lemma_scan_no_cr(el@);
            lemma_char_refs_scan();
        }
        return (true, Ghost(ch + 1));
    }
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
            ch <= 4 * el@.len() + 1,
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
            return (false, Ghost((ch + c0 + cost + 1) as nat));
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
    (true, Ghost((ch + c0 + cost + 1) as nat))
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
            pruvo_xml_spec::interp::dfltlegal::lemma_decl_chars_legal(d@);
        }
        pruvo_xml_spec::interp::dfltlegal::lemma_attlist_char_refs(d@);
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
        pruvo_xml_spec::interp::dfltlegal::lemma_decl_legal_back(d@);
    }
    (true, Ghost((c0 + cost + 1) as nat))
}

} // verus!
