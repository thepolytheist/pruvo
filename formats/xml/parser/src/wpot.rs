//! The tree walk's work (T4b): the references a text's events hold, as the scanner of
//! `interp::refscan` emits them from content, event by event.
//!
//! A text tiled by events (`element::tiles`) scans from content back to content at every event
//! boundary, so its references are those of its events in turn (`lemma_tiles_scan`): an entity
//! reference's own, a start tag's attribute values', and none for the rest. A replacement text
//! wrapped in `<a>` and `</a>` (`rtrefs::wrap`) has the references of the text.

#[cfg(verus_only)]
use crate::element::{Event, Kind, event_ok, kind_lang, tiles};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{
    RefT, Ret, Sc, lemma_scan_concat, lemma_scan_one, scan, step,
};
use vstd::prelude::*;

verus! {

/// A string with no `;` emits nothing, from any state.
pub proof fn lemma_scan_nosemi(q: Sc, s: Seq<u32>)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != 0x3B,
    ensures
        scan(false, q, s).1 == Seq::<RefT>::empty(),
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] != 0x3B by {
            assert(p[i] == s[i]);
        }
        lemma_scan_nosemi(q, p);
        assert(s.last() == s[s.len() - 1]);
        let st = step(false, scan(false, q, p).0, s.last());
        assert(st.1 =~= Seq::<RefT>::empty());
        assert(Seq::<RefT>::empty() + st.1 =~= Seq::<RefT>::empty());
    }
}

/// **A wrapped replacement text has the references of the text.**
pub proof fn lemma_wrap_refs(r: Seq<u32>)
    ensures
        scan(false, Sc::Content, crate::rtrefs::wrap(r)).1 == scan(false, Sc::Content, r).1,
{
    let o = crate::rtrefs::open_a();
    let c = crate::rtrefs::close_a();
    assert(crate::rtrefs::wrap(r) =~= (o + r) + c);
    assert(o =~= seq![0x3Cu32] + (seq![0x61u32] + seq![0x3Eu32]));
    lemma_scan_concat(false, Sc::Content, seq![0x3Cu32], seq![0x61u32] + seq![0x3Eu32]);
    lemma_scan_concat(false, Sc::Lt, seq![0x61u32], seq![0x3Eu32]);
    lemma_scan_one(false, Sc::Content, 0x3C);
    lemma_scan_one(false, Sc::Lt, 0x61);
    lemma_scan_one(false, Sc::Tag, 0x3E);
    assert(scan(false, Sc::Content, o) == (Sc::Content, Seq::<RefT>::empty())) by {
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
    lemma_scan_concat(false, Sc::Content, o, r);
    assert(Seq::<RefT>::empty() + scan(false, Sc::Content, r).1 =~= scan(false, Sc::Content, r).1);
    lemma_scan_concat(false, Sc::Content, o + r, c);
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] != 0x3B by {}
    lemma_scan_nosemi(scan(false, Sc::Content, o + r).0, c);
    assert(scan(false, Sc::Content, r).1 + Seq::<RefT>::empty() =~= scan(false, Sc::Content, r).1);
}

/// The references of event `e` of the text `t`, scanned from content.
pub open spec fn erefs(t: Seq<u32>, e: Event) -> Seq<RefT> {
    scan(false, Sc::Content, t.subrange(e.start as int, e.end as int)).1
}

/// **An event scans from content back to content**: a reference emits its own, a start tag its
/// attribute values', and the others nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_event_scan(t: Seq<u32>, e: Event)
    requires
        event_ok(t, e),
    ensures
        scan(false, Sc::Content, t.subrange(e.start as int, e.end as int)).0 == Sc::Content,
        !(e.kind == Kind::Ref || e.kind == Kind::STag || e.kind == Kind::EmptyTag) ==> erefs(t, e) == Seq::<RefT>::empty(),
        e.kind == Kind::Ref ==> erefs(t, e) == pruvo_xml_spec::interp::refscan::ref_emits(
            false,
            Ret::Content,
            t.subrange(e.start as int, e.end as int),
        ),
{
    let s = t.subrange(e.start as int, e.end as int);
    assert(kind_lang(e.kind)(s));
    pruvo_xml_spec::interp::refscan::lemma_lcons_text(false);
    pruvo_xml_spec::interp::refscan::lemma_lcons_comment(false);
    pruvo_xml_spec::interp::refscan::lemma_lcons_pi(false);
    pruvo_xml_spec::interp::refscan::lemma_lcons_cd_sect(false);
    match e.kind {
        Kind::Ref => {
            pruvo_xml_spec::interp::refscan::lemma_scan_reference(false, Ret::Content, s);
        },
        Kind::STag => {
            pruvo_xml_spec::interp::refscan::lemma_tcons_tags(false);
            pruvo_xml_spec::interp::refscan::lemma_tagree_tags(false);
            assert(pruvo_xml_spec::element::p_stag()(s));
        },
        Kind::EmptyTag => {
            pruvo_xml_spec::interp::refscan::lemma_tcons_tags(false);
            pruvo_xml_spec::interp::refscan::lemma_tagree_tags(false);
            assert(pruvo_xml_spec::element::p_empty_elem_tag()(s));
        },
        _ => {},
    }
}

/// The references of events `evs[q..]` of `t`, in turn.
pub open spec fn ersum(t: Seq<u32>, evs: Seq<Event>, q: int) -> Seq<RefT>
    decreases evs.len() - q,
{
    if q < 0 || q >= evs.len() {
        Seq::empty()
    } else {
        erefs(t, evs[q]) + ersum(t, evs, q + 1)
    }
}

/// **A tiled text's references from event `q` are its events'**, and it scans back to content.
#[verifier::spinoff_prover]
pub proof fn lemma_tiles_scan(t: Seq<u32>, evs: Seq<Event>, b: int, e: int, q: int)
    requires
        tiles(t, evs, b, e),
        0 <= b <= e <= t.len(),
        0 <= q <= evs.len(),
    ensures
        scan(false, Sc::Content, t.subrange(crate::pframe::ps(evs, q, e), e)) == (Sc::Content, ersum(t, evs, q)),
    decreases evs.len() - q,
{
    if q == evs.len() {
        assert(t.subrange(e, e) =~= Seq::<u32>::empty());
    } else {
        crate::pframe::lemma_ps_next(t, evs, b, e, q);
        lemma_tiles_scan(t, evs, b, e, q + 1);
        crate::pframe::lemma_ps_mono(t, evs, b, e, q + 1, evs.len() as int);
        assert(event_ok(t, evs[q]));
        lemma_event_scan(t, evs[q]);
        let p0 = evs[q].start as int;
        let p1 = evs[q].end as int;
        assert(t.subrange(p0, e) =~= t.subrange(p0, p1) + t.subrange(p1, e));
        lemma_scan_concat(false, Sc::Content, t.subrange(p0, p1), t.subrange(p1, e));
    }
}


/// Scanning `t[a..c]` in two pieces, from `q` through `q1` to `q2`, emits the second's.
proof fn lemma_two(t: Seq<u32>, a: int, b: int, c: int, q: Sc, q1: Sc, q2: Sc, o: Seq<RefT>)
    requires
        0 <= a <= b <= c <= t.len(),
        scan(false, q, t.subrange(a, b)) == (q1, Seq::<RefT>::empty()),
        scan(false, q1, t.subrange(b, c)) == (q2, o),
    ensures
        scan(false, q, t.subrange(a, c)) == (q2, o),
{
    assert(t.subrange(a, c) =~= t.subrange(a, b) + t.subrange(b, c));
    lemma_scan_concat(false, q, t.subrange(a, b), t.subrange(b, c));
    assert(Seq::<RefT>::empty() + o =~= o);
}

/// An [10] `AttValue` scans from a tag back to one.
proof fn lemma_value_tag(s: Seq<u32>)
    requires
        pruvo_xml_spec::common::p_att_value()(s),
    ensures
        scan(false, Sc::Tag, s).0 == Sc::Tag,
{
    pruvo_xml_spec::interp::refscan::lemma_att_value_refs_scan();
    pruvo_xml_spec::interp::refscan::lemma_tcons_att_value(false);
    let np = pruvo_xml_spec::interp::refscan::np();
    assert(pruvo_xml_spec::interp::refscan::cleaf(false) == np);
    assert(pruvo_xml_spec::interp::refscan::eleaf(false, true) == pruvo_xml_spec::expansion::name_leaf(true));
    assert(pruvo_xml_spec::expansion::att_value_t(np, np, pruvo_xml_spec::expansion::name_leaf(true))(s, scan(false, Sc::Tag, s).1));
}

/// **An attribute, with the white space before it, scans from a tag back to one**, emitting its
/// value's references.
#[verifier::spinoff_prover]
pub proof fn lemma_att_scan(t: Seq<u32>, b: int, a: crate::atts::Att)
    requires
        crate::atts::att_ok(t, b, a),
    ensures
        scan(false, Sc::Tag, t.subrange(b, a.end as int)) == (Sc::Tag, scan(false, Sc::Tag, crate::tagparts::aval(t, a)).1),
{
    crate::tagparts::lemma_att_parts(t, b, a);
    let vs = crate::tagparts::vstart(t, a);
    pruvo_xml_spec::interp::refscan::lemma_lcons_s(false);
    pruvo_xml_spec::interp::refscan::lemma_lcons_names(false);
    pruvo_xml_spec::interp::refscan::lemma_lcons_eq(false);
    lemma_value_tag(crate::tagparts::aval(t, a));
    let st = a.start as int;
    let ne = a.name_end as int;
    let e = a.end as int;
    assert(scan(false, Sc::Tag, t.subrange(b, st)) == (Sc::Tag, Seq::<RefT>::empty()));
    assert(scan(false, Sc::Tag, t.subrange(st, ne)) == (Sc::Tag, Seq::<RefT>::empty()));
    assert(scan(false, Sc::Tag, t.subrange(ne, vs)) == (Sc::Tag, Seq::<RefT>::empty()));
    lemma_two(t, ne, vs, e, Sc::Tag, Sc::Tag, Sc::Tag, scan(false, Sc::Tag, crate::tagparts::aval(t, a)).1);
    lemma_two(t, st, ne, e, Sc::Tag, Sc::Tag, Sc::Tag, scan(false, Sc::Tag, crate::tagparts::aval(t, a)).1);
    lemma_two(t, b, st, e, Sc::Tag, Sc::Tag, Sc::Tag, scan(false, Sc::Tag, crate::tagparts::aval(t, a)).1);
}

/// The references of the values of the attributes `v[lo..x]`, in turn.
pub open spec fn avals(t: Seq<u32>, v: Seq<crate::atts::Att>, lo: int, x: int) -> Seq<RefT>
    decreases x - lo,
{
    if x <= lo {
        Seq::empty()
    } else {
        avals(t, v, lo, x - 1) + scan(false, Sc::Tag, crate::tagparts::aval(t, v[x - 1])).1
    }
}

/// The attributes `v[lo..x]` after a tag's name scan as a tag, emitting their values' references.
proof fn lemma_atts_scan(t: Seq<u32>, v: Seq<crate::atts::Att>, lo: int, hi: int, m: int, x: int)
    requires
        crate::atts::atts_tile(t, v, lo, hi, m),
        lo <= x <= hi,
    ensures
        m <= crate::atts::bd(v, lo, m, x) <= t.len(),
        scan(false, Sc::Tag, t.subrange(m, crate::atts::bd(v, lo, m, x))) == (Sc::Tag, avals(t, v, lo, x)),
    decreases x - lo,
{
    if x == lo {
        assert(t.subrange(m, m) =~= Seq::<u32>::empty());
    } else {
        lemma_atts_scan(t, v, lo, hi, m, x - 1);
        let b = crate::atts::bd(v, lo, m, x - 1);
        assert(crate::atts::att_ok(t, b, v[x - 1]));
        lemma_att_scan(t, b, v[x - 1]);
        let e = v[x - 1].end as int;
        assert(t.subrange(m, e) =~= t.subrange(m, b) + t.subrange(b, e));
        lemma_scan_concat(false, Sc::Tag, t.subrange(m, b), t.subrange(b, e));
    }
}

/// A tag's closing `S? >` or `S? />` scans from a tag to content, emitting nothing.
#[verifier::spinoff_prover]
proof fn lemma_close_scan(t: Seq<u32>, bh: int, j: int, cl: Seq<u32>)
    requires
        0 <= bh <= j <= t.len(),
        crate::tags::closer(cl),
        crate::tags::close_of(cl)(t.subrange(bh, j)),
    ensures
        scan(false, Sc::Tag, t.subrange(bh, j)) == (Sc::Content, Seq::<RefT>::empty()),
{
    pruvo_xml_spec::interp::refscan::lemma_lcons_s(false);
    pruvo_xml_spec::interp::refscan::lemma_lcons_tag_lits(false);
    let c = t.subrange(bh, j);
    let k = choose|k: int| 0 <= k <= c.len() && opt(pruvo_xml_spec::common::p_s())(c.subrange(0, k)) && lit(cl)(c.subrange(k, c.len() as int));
    assert(c.subrange(0, k) =~= t.subrange(bh, bh + k));
    assert(c.subrange(k, c.len() as int) =~= t.subrange(bh + k, j));
    assert(scan(false, Sc::Tag, t.subrange(bh, bh + k)) == (Sc::Tag, Seq::<RefT>::empty()));
    reveal_strlit(">");
    reveal_strlit("/>");
    if cl == seq![0x3Eu32] {
        assert(str(">") =~= cl);
    } else {
        assert(str("/>") =~= cl);
    }
    assert(scan(false, Sc::Tag, t.subrange(bh + k, j)) == (Sc::Content, Seq::<RefT>::empty()));
    lemma_two(t, bh, bh + k, j, Sc::Tag, Sc::Tag, Sc::Content, Seq::<RefT>::empty());
}

/// A tag's `<` and name scan from content to a tag, emitting nothing.
#[verifier::spinoff_prover]
proof fn lemma_open_scan(t: Seq<u32>, i: int, m: int)
    requires
        0 <= i,
        i + 1 < m <= t.len(),
        t[i] == 0x3C,
        pruvo_xml_spec::names::p_name_grammar()(t.subrange(i + 1, m)),
    ensures
        scan(false, Sc::Content, t.subrange(i, m)) == (Sc::Tag, Seq::<RefT>::empty()),
{
    pruvo_xml_spec::interp::refscan::lemma_lcons_names(false);
    lemma_scan_one(false, Sc::Content, 0x3C);
    assert(t.subrange(i, i + 1) =~= seq![t[i]]);
    assert(scan(false, Sc::Lt, t.subrange(i + 1, m)) == (Sc::Tag, Seq::<RefT>::empty()));
    lemma_two(t, i, i + 1, m, Sc::Content, Sc::Lt, Sc::Tag, Seq::<RefT>::empty());
}

/// **A start or empty-element tag's references are its attribute values'**, in turn.
#[verifier::spinoff_prover]
pub proof fn lemma_tag_scan(t: Seq<u32>, i: int, m: int, v: Seq<crate::atts::Att>, lo: int, hi: int, cl: Seq<u32>, j: int)
    requires
        crate::tags::tag_parts(t, i, m, v, lo, hi, cl, j),
    ensures
        scan(false, Sc::Content, t.subrange(i, j)) == (Sc::Content, avals(t, v, lo, hi)),
{
    hide(avals);
    reveal(crate::tags::tag_parts);
    lemma_atts_scan(t, v, lo, hi, m, hi);
    let bh = crate::atts::bd(v, lo, m, hi);
    lemma_open_scan(t, i, m);
    lemma_close_scan(t, bh, j, cl);
    let a = avals(t, v, lo, hi);
    assert(t.subrange(i, j) =~= t.subrange(i, m) + (t.subrange(m, bh) + t.subrange(bh, j)));
    lemma_scan_concat(false, Sc::Tag, t.subrange(m, bh), t.subrange(bh, j));
    lemma_scan_concat(false, Sc::Content, t.subrange(i, m), t.subrange(m, bh) + t.subrange(bh, j));
    assert(Seq::<RefT>::empty() + (a + Seq::<RefT>::empty()) =~= a);
}


/// **A tag's reads add up within its values' measures**: reads `szs` of the values of the
/// attributes `v[lo..hi]`, each within its value's references' measures, are together within the
/// tag's (`avals`).
pub proof fn lemma_avals_le(x: Seq<u32>, t: Seq<u32>, v: Seq<crate::atts::Att>, lo: int, hi: int, szs: Seq<nat>)
    requires
        lo <= hi,
        szs.len() == hi - lo,
        forall|i: int|
            0 <= i < hi - lo ==> crate::readle::le_meas(
                x,
                scan(false, Sc::Tag, crate::tagparts::aval(t, v[lo + i])).1,
                #[trigger] szs[i],
            ),
    ensures
        crate::readle::le_meas(x, avals(t, v, lo, hi), crate::firstdef::frange(szs, hi - lo)),
    decreases hi - lo,
{
    if hi == lo {
        crate::readle::lemma_le_meas_zero(x, avals(t, v, lo, hi));
    } else {
        let s1 = szs.subrange(0, hi - 1 - lo);
        assert forall|i: int|
            0 <= i < hi - 1 - lo implies crate::readle::le_meas(
                x,
                scan(false, Sc::Tag, crate::tagparts::aval(t, v[lo + i])).1,
                #[trigger] s1[i],
            ) by {
            assert(s1[i] == szs[i]);
        }
        lemma_avals_le(x, t, v, lo, hi - 1, s1);
        crate::oosbtab::lemma_frange_same(s1, szs, hi - 1 - lo);
        assert(szs[hi - 1 - lo] == szs[hi - 1 - lo]);
        assert(lo + (hi - 1 - lo) == hi - 1);
        crate::readle::lemma_le_meas_cat(
            x,
            avals(t, v, lo, hi - 1),
            scan(false, Sc::Tag, crate::tagparts::aval(t, v[hi - 1])).1,
            crate::firstdef::frange(s1, hi - 1 - lo),
            szs[hi - 1 - lo],
        );
    }
}

} // verus!
