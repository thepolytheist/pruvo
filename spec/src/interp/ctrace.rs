//! A trace of content that keeps start tags, character references and entity references
//! (decision 0012, point 8, the existence half, step 3).
//!
//! To show that content has a tree, its trace must say, for each start tag, that the tag has its
//! attributes; for each character reference, that it is legal; and for each entity reference, that
//! it is read. The start-tag reading (`defaults::tag_element_t`) has the tags but not the
//! references; the reference traces (`expansion::element_refs`, `element_char_refs`) have the
//! references but not the tags. This trace, `c_element`, has all three as items (`CItem`). A
//! simulation builds it from a start-tag reading, each tag and each reference's reading among
//! those of the reading (`lemma_tags_c`); two more check it against the reference traces, each
//! tag's references and each reference among theirs (`lemma_c_refs`).

#[cfg(verus_only)]
use crate::defaults::{
    ref_tags, tag_content_t, tag_element_t, tag_element_t_at, tag_element_t_with, whole,
};
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{
    char_leaf, content_t, content_t_with, element_char_refs, element_refs, element_t, element_t_at,
    empty_elem_tag_t, entity_ref_quiet, name_leaf, nothing, ref_name, rt_char_refs, rt_refs,
    stag_t,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::refscan::{
    RefT, Sc, cleaf, eleaf, lemma_leaves, lemma_tagree_tags, lemma_tcons_tags, np, scan,
};
#[cfg(verus_only)]
use crate::interp::simtrace::{
    Rel, emit_ok, lemma_sim_alt, lemma_sim_cat, lemma_sim_content_with, lemma_sim_lang, rel_ok, sim,
};
#[cfg(verus_only)]
use crate::references::p_entity_ref;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

// --- The trace --------------------------------------------------------------------------------------

/// An item of `c_element`: a start tag, a [66] `CharRef`, or the name of a [68] `EntityRef`.
pub enum CItem {
    Tag(Seq<u32>),
    Chr(Seq<u32>),
    Ref(Seq<u32>),
}

/// Emits a start tag.
pub open spec fn c_tag() -> spec_fn(Seq<u32>) -> Seq<CItem> {
    |s: Seq<u32>| seq![CItem::Tag(s)]
}

/// Emits a character reference.
pub open spec fn c_chr() -> spec_fn(Seq<u32>) -> Seq<CItem> {
    |s: Seq<u32>| seq![CItem::Chr(s)]
}

/// An entity reference in content, as its name.
pub open spec fn c_ref() -> Traced<CItem> {
    |s: Seq<u32>, o: Seq<CItem>| p_entity_ref()(s) && o == seq![CItem::Ref(ref_name(s))]
}

/// Production [39] `element`, traced with `CItem`s, with the inner `element` as a parameter.
pub open spec fn c_element_with(element: Traced<CItem>) -> Traced<CItem> {
    t_alt(
        t_lang(p_empty_elem_tag(), c_tag()),
        t_cat(t_lang(p_stag(), c_tag()), t_cat(content_t_with(nothing(), c_chr(), c_ref(), element), t_lang(p_etag(), nothing()))),
    )
}

/// Production [39], traced with `CItem`s, nested at most `d` deep.
pub open spec fn c_element_at(d: nat) -> Traced<CItem>
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>, o: Seq<CItem>| false
    } else {
        c_element_with(c_element_at((d - 1) as nat))
    }
}

/// Production [43] `content`, traced with `CItem`s, nested at most `d` deep.
pub open spec fn c_content_at(d: nat) -> Traced<CItem> {
    content_t_with(nothing(), c_chr(), c_ref(), c_element_at(d))
}

/// Production [39], traced with `CItem`s.
pub open spec fn c_element(s: Seq<u32>, o: Seq<CItem>) -> bool {
    exists|d: nat| #[trigger] c_element_at(d)(s, o)
}

/// Production [43], traced with `CItem`s.
pub open spec fn c_content(s: Seq<u32>, o: Seq<CItem>) -> bool {
    exists|d: nat| #[trigger] c_content_at(d)(s, o)
}

// --- From a start-tag reading -----------------------------------------------------------------------

/// Every item of `a` is in `b`.
pub open spec fn within<A>(a: Seq<A>, b: Seq<A>) -> bool {
    forall|q: int| 0 <= q < a.len() ==> b.contains(#[trigger] a[q])
}

/// The item `it` is in the start-tag reading `ts`: a tag is one of its tags, and a reference
/// has a reading by `inner` within it.
pub open spec fn item_in(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, ts: Seq<Seq<u32>>, it: CItem) -> bool {
    if it is Tag {
        ts.contains(it->Tag_0) && (p_stag()(it->Tag_0) || p_empty_elem_tag()(it->Tag_0))
    } else if it is Ref {
        exists|tm: Seq<Seq<u32>>| #[trigger] inner(it->Ref_0, tm) && within(tm, ts)
    } else {
        true
    }
}

/// Every item of `co` is in `ts`.
pub open spec fn tr(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> Rel<Seq<u32>, CItem> {
    |s: Seq<u32>, ts: Seq<Seq<u32>>, co: Seq<CItem>| forall|k: int| 0 <= k < co.len() ==> item_in(inner, ts, #[trigger] co[k])
}

/// Any trace.
pub open spec fn any_g<A>() -> spec_fn(Seq<A>) -> bool {
    |o: Seq<A>| true
}

/// A reference with a reading within `ts` is in it.
proof fn lemma_item_in_ref(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, ts: Seq<Seq<u32>>, m: Seq<u32>, tm: Seq<Seq<u32>>)
    requires
        inner(m, tm),
        within(tm, ts),
    ensures
        item_in(inner, ts, CItem::Ref(m)),
{
    let it = CItem::Ref(m);
    assert(it->Ref_0 == m);
    assert(inner(it->Ref_0, tm) && within(tm, ts));
}

/// `item_in` over a longer reading.
proof fn lemma_item_in_more(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, ts1: Seq<Seq<u32>>, ts2: Seq<Seq<u32>>, it: CItem)
    requires
        item_in(inner, ts1, it),
    ensures
        item_in(inner, ts1 + ts2, it),
        item_in(inner, ts2 + ts1, it),
{
    match it {
        CItem::Tag(w) => {
            let i = choose|i: int| 0 <= i < ts1.len() && ts1[i] == w;
            assert((ts1 + ts2)[i] == w);
            assert((ts2 + ts1)[ts2.len() + i] == w);
        },
        CItem::Ref(m) => {
            let tm = choose|tm: Seq<Seq<u32>>| #[trigger] inner(m, tm) && within(tm, ts1);
            assert forall|q: int| 0 <= q < tm.len() implies (ts1 + ts2).contains(#[trigger] tm[q]) && (ts2 + ts1).contains(tm[q]) by {
                let i = choose|i: int| 0 <= i < ts1.len() && ts1[i] == tm[q];
                assert((ts1 + ts2)[i] == tm[q]);
                assert((ts2 + ts1)[ts2.len() + i] == tm[q]);
            }
        },
        CItem::Chr(_) => {},
    }
}

proof fn lemma_tr_ok(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool)
    ensures
        rel_ok(tr(inner), any_g::<Seq<u32>>()),
{
    reveal(rel_ok);
    let r = tr(inner);
    assert forall|s1: Seq<u32>, o1: Seq<Seq<u32>>, p1: Seq<CItem>, s2: Seq<u32>, o2: Seq<Seq<u32>>, p2: Seq<CItem>|
        #![trigger r(s1 + s2, o1 + o2, p1 + p2)]
        r(s1, o1, p1) && r(s2, o2, p2) implies r(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (p1 + p2).len() implies item_in(inner, o1 + o2, #[trigger] (p1 + p2)[k]) by {
            if k < p1.len() {
                assert((p1 + p2)[k] == p1[k]);
                lemma_item_in_more(inner, o1, o2, p1[k]);
            } else {
                assert((p1 + p2)[k] == p2[k - p1.len()]);
                lemma_item_in_more(inner, o2, o1, p2[k - p1.len()]);
            }
        }
    }
}

/// The leaves of a start-tag reading and of `c_element`.
proof fn lemma_tr_leaves(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool)
    ensures
        emit_ok(nothing::<Seq<u32>>(), nothing::<Seq<u32>>(), nothing::<CItem>(), c_chr(), tr(inner)),
        sim(ref_tags(inner), c_ref(), tr(inner), any_g::<Seq<u32>>()),
        sim(t_lang(p_empty_elem_tag(), whole()), t_lang(p_empty_elem_tag(), c_tag()), tr(inner), any_g::<Seq<u32>>()),
        sim(t_lang(p_stag(), whole()), t_lang(p_stag(), c_tag()), tr(inner), any_g::<Seq<u32>>()),
        sim(t_lang(p_etag(), nothing::<Seq<u32>>()), t_lang(p_etag(), nothing::<CItem>()), tr(inner), any_g::<Seq<u32>>()),
{
    let r = tr(inner);
    let g = any_g::<Seq<u32>>();
    assert forall|s: Seq<u32>| #[trigger] r(s, nothing::<Seq<u32>>()(s), nothing::<CItem>()(s)) by {}
    assert forall|s: Seq<u32>| crate::references::p_char_ref()(s) implies #[trigger] r(s, nothing::<Seq<u32>>()(s), c_chr()(s)) by {
        assert(item_in(inner, nothing::<Seq<u32>>()(s), c_chr()(s)[0]));
    }
    assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] ref_tags(inner)(s, o) && g(o) implies exists|o2: Seq<CItem>| #[trigger] c_ref()(s, o2) && r(s, o, o2) by {
        let o2 = seq![CItem::Ref(ref_name(s))];
        assert(c_ref()(s, o2));
        assert forall|q: int| 0 <= q < o.len() implies o.contains(#[trigger] o[q]) by {}
        assert(within(o, o));
        assert(o2[0] == CItem::Ref(ref_name(s)));
        assert(inner(ref_name(s), o));
        lemma_item_in_ref(inner, o, ref_name(s), o);
        assert(item_in(inner, o, o2[0]));
        assert(r(s, o, o2));
    }
    lemma_tr_tag(inner, p_empty_elem_tag());
    lemma_tr_tag(inner, p_stag());
    lemma_sim_lang(p_etag(), nothing::<Seq<u32>>(), nothing::<CItem>(), r, g);
}

/// A tag leaf of a start-tag reading and of `c_element`.
proof fn lemma_tr_tag(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, l: Lang)
    requires
        forall|s: Seq<u32>| #[trigger] l(s) ==> p_stag()(s) || p_empty_elem_tag()(s),
    ensures
        sim(t_lang(l, whole()), t_lang(l, c_tag()), tr(inner), any_g::<Seq<u32>>()),
{
    let r = tr(inner);
    assert forall|s: Seq<u32>| l(s) implies #[trigger] r(s, whole()(s), c_tag()(s)) by {
        assert(whole()(s)[0] == s);
        assert(item_in(inner, whole()(s), c_tag()(s)[0]));
    }
    lemma_sim_lang(l, whole(), c_tag(), r, any_g::<Seq<u32>>());
}

/// **A start-tag reading gives a `c_element` trace** at the same depth, each item in the reading.
proof fn lemma_tags_c_at(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, d: nat)
    ensures
        sim(tag_element_t_at(ref_tags(inner), d), c_element_at(d), tr(inner), any_g::<Seq<u32>>()),
        sim(
            content_t_with(nothing::<Seq<u32>>(), nothing::<Seq<u32>>(), ref_tags(inner), tag_element_t_at(ref_tags(inner), d)),
            c_content_at(d),
            tr(inner),
            any_g::<Seq<u32>>(),
        ),
    decreases d,
{
    let r = tr(inner);
    let g = any_g::<Seq<u32>>();
    let ec = ref_tags(inner);
    lemma_tr_ok(inner);
    lemma_tr_leaves(inner);
    if d == 0 {
        assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ec, 0)(s, o) && g(o) implies exists|o2: Seq<CItem>|
            #[trigger] c_element_at(0)(s, o2) && r(s, o, o2) by {}
    } else {
        let dm = (d - 1) as nat;
        lemma_tags_c_at(inner, dm);
        let in1 = tag_element_t_at(ec, dm);
        let in2 = c_element_at(dm);
        let ct1 = content_t_with(nothing::<Seq<u32>>(), nothing::<Seq<u32>>(), ec, in1);
        let ct2 = content_t_with(nothing::<CItem>(), c_chr(), c_ref(), in2);
        let et1 = t_lang(p_etag(), nothing::<Seq<u32>>());
        let et2 = t_lang(p_etag(), nothing::<CItem>());
        lemma_sim_cat(ct1, et1, ct2, et2, r, g);
        lemma_sim_cat(t_lang(p_stag(), whole()), t_cat(ct1, et1), t_lang(p_stag(), c_tag()), t_cat(ct2, et2), r, g);
        lemma_sim_alt(
            t_lang(p_empty_elem_tag(), whole()),
            t_cat(t_lang(p_stag(), whole()), t_cat(ct1, et1)),
            t_lang(p_empty_elem_tag(), c_tag()),
            t_cat(t_lang(p_stag(), c_tag()), t_cat(ct2, et2)),
            r,
            g,
        );
        assert(tag_element_t_at(ec, d) == tag_element_t_with(ec, in1));
        assert(c_element_at(d) == c_element_with(in2));
    }
    lemma_sim_content_with(
        nothing::<Seq<u32>>(),
        nothing::<Seq<u32>>(),
        ec,
        tag_element_t_at(ec, d),
        nothing::<CItem>(),
        c_chr(),
        c_ref(),
        c_element_at(d),
        r,
        g,
    );
}

/// **The start tags of an element, read, give its `c_element` trace**, each tag and each
/// reference's reading among those of the reading.
pub proof fn lemma_tags_c(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, u: Seq<u32>, ts: Seq<Seq<u32>>) -> (co: Seq<CItem>)
    requires
        tag_element_t(ref_tags(inner))(u, ts),
    ensures
        c_element(u, co),
        tr(inner)(u, ts, co),
{
    let d = choose|d: nat| #[trigger] tag_element_t_at(ref_tags(inner), d)(u, ts);
    lemma_tags_c_at(inner, d);
    let co = choose|co: Seq<CItem>| #[trigger] c_element_at(d)(u, co) && tr(inner)(u, ts, co);
    assert(c_element(u, co));
    co
}

/// **The start tags of content, read, give its `c_content` trace**, likewise.
pub proof fn lemma_tags_c_content(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool, r: Seq<u32>, ts: Seq<Seq<u32>>) -> (co: Seq<CItem>)
    requires
        tag_content_t(ref_tags(inner))(r, ts),
    ensures
        c_content(r, co),
        tr(inner)(r, ts, co),
{
    let d = choose|d: nat|
        #[trigger] content_t_with(nothing::<Seq<u32>>(), nothing::<Seq<u32>>(), ref_tags(inner), tag_element_t_at(ref_tags(inner), d))(r, ts);
    lemma_tags_c_at(inner, d);
    let co = choose|co: Seq<CItem>| #[trigger] c_content_at(d)(r, co) && tr(inner)(r, ts, co);
    assert(c_content(r, co));
    co
}

// --- Against the reference traces ------------------------------------------------------------------

/// The references the machine with flag `cr` emits over a tag.
pub open spec fn tag_out(cr: bool, w: Seq<u32>) -> Seq<RefT> {
    scan(cr, Sc::Content, w).1
}

/// The item `it` is in the reference trace `o2` with flag `cr`: a tag's references are, a
/// character reference is (with `cr`), and an entity reference is, in content (without it).
pub open spec fn item_out(cr: bool, it: CItem, o2: Seq<RefT>) -> bool {
    match it {
        CItem::Tag(w) => within(tag_out(cr, w), o2),
        CItem::Chr(c) => cr ==> o2.contains((false, c)),
        CItem::Ref(m) => !cr ==> o2.contains((false, m)),
    }
}

/// Every item of `co` is in `o2`.
pub open spec fn pr(cr: bool) -> Rel<CItem, RefT> {
    |s: Seq<u32>, co: Seq<CItem>, o2: Seq<RefT>| forall|k: int| 0 <= k < co.len() ==> item_out(cr, #[trigger] co[k], o2)
}

/// `item_out` over a longer trace.
proof fn lemma_item_out_more(cr: bool, it: CItem, o1: Seq<RefT>, o2: Seq<RefT>)
    requires
        item_out(cr, it, o1),
    ensures
        item_out(cr, it, o1 + o2),
        item_out(cr, it, o2 + o1),
{
    assert forall|e: RefT| o1.contains(e) implies (o1 + o2).contains(e) && (o2 + o1).contains(e) by {
        let i = choose|i: int| 0 <= i < o1.len() && o1[i] == e;
        assert((o1 + o2)[i] == e);
        assert((o2 + o1)[o2.len() + i] == e);
    }
    match it {
        CItem::Tag(w) => {
            assert forall|q: int| 0 <= q < tag_out(cr, w).len() implies (o1 + o2).contains(#[trigger] tag_out(cr, w)[q]) && (o2 + o1).contains(
                tag_out(cr, w)[q],
            ) by {
                assert(o1.contains(tag_out(cr, w)[q]));
            }
        },
        _ => {},
    }
}

proof fn lemma_pr_ok(cr: bool)
    ensures
        rel_ok(pr(cr), any_g::<CItem>()),
{
    reveal(rel_ok);
    let r = pr(cr);
    assert forall|s1: Seq<u32>, o1: Seq<CItem>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<CItem>, p2: Seq<RefT>|
        #![trigger r(s1 + s2, o1 + o2, p1 + p2)]
        r(s1, o1, p1) && r(s2, o2, p2) implies r(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (o1 + o2).len() implies item_out(cr, #[trigger] (o1 + o2)[k], p1 + p2) by {
            if k < o1.len() {
                assert((o1 + o2)[k] == o1[k]);
                lemma_item_out_more(cr, o1[k], p1, p2);
            } else {
                assert((o1 + o2)[k] == o2[k - o1.len()]);
                lemma_item_out_more(cr, o2[k - o1.len()], p2, p1);
            }
        }
    }
}

/// A tag leaf of `c_element` and of the reference trace.
proof fn lemma_pr_tag(cr: bool, l: Lang, tr2: Traced<RefT>)
    requires
        forall|s: Seq<u32>| #[trigger] l(s) ==> exists|o: Seq<RefT>| #[trigger] tr2(s, o),
        forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] tr2(s, o) ==> scan(cr, Sc::Content, s).1 == o,
    ensures
        sim(t_lang(l, c_tag()), tr2, pr(cr), any_g::<CItem>()),
{
    assert forall|s: Seq<u32>, o: Seq<CItem>| #[trigger] t_lang(l, c_tag())(s, o) && any_g::<CItem>()(o) implies exists|o2: Seq<RefT>|
        #[trigger] tr2(s, o2) && pr(cr)(s, o, o2) by {
        let o2 = choose|o2: Seq<RefT>| #[trigger] tr2(s, o2);
        assert(o[0] == CItem::Tag(s));
        assert forall|q: int| 0 <= q < tag_out(cr, s).len() implies o2.contains(#[trigger] tag_out(cr, s)[q]) by {
            assert(o2[q] == tag_out(cr, s)[q]);
        }
        assert(item_out(cr, o[0], o2));
        assert(pr(cr)(s, o, o2));
    }
}

/// The leaves of `c_element` and of the reference trace with flag `cr`.
proof fn lemma_pr_leaves(cr: bool)
    ensures
        emit_ok(nothing::<CItem>(), c_chr(), np(), cleaf(cr), pr(cr)),
        sim(c_ref(), eleaf(cr, false), pr(cr), any_g::<CItem>()),
        sim(t_lang(p_empty_elem_tag(), c_tag()), empty_elem_tag_t(np(), cleaf(cr), eleaf(cr, true)), pr(cr), any_g::<CItem>()),
        sim(t_lang(p_stag(), c_tag()), stag_t(np(), cleaf(cr), eleaf(cr, true)), pr(cr), any_g::<CItem>()),
        sim(t_lang(p_etag(), nothing::<CItem>()), t_lang(p_etag(), np()), pr(cr), any_g::<CItem>()),
{
    let r = pr(cr);
    let g = any_g::<CItem>();
    assert forall|s: Seq<u32>| #[trigger] r(s, nothing::<CItem>()(s), np()(s)) by {}
    assert forall|s: Seq<u32>| crate::references::p_char_ref()(s) implies #[trigger] r(s, c_chr()(s), cleaf(cr)(s)) by {
        if cr {
            assert(cleaf(cr)(s)[0] == (false, s));
        }
        assert(item_out(cr, c_chr()(s)[0], cleaf(cr)(s)));
    }
    assert forall|s: Seq<u32>, o: Seq<CItem>| #[trigger] c_ref()(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] eleaf(cr, false)(s, o2) && r(s, o, o2) by {
        if cr {
            let o2 = Seq::<RefT>::empty();
            assert(eleaf(cr, false)(s, o2));
            assert(item_out(cr, o[0], o2));
            assert(r(s, o, o2));
        } else {
            let o2 = seq![(false, ref_name(s))];
            assert(eleaf(cr, false)(s, o2));
            assert(o2[0] == (false, ref_name(s)));
            assert(item_out(cr, o[0], o2));
            assert(r(s, o, o2));
        }
    }
    lemma_tagree_tags(cr);
    lemma_tcons_tags(cr);
    lemma_pr_tag(cr, p_empty_elem_tag(), empty_elem_tag_t(np(), cleaf(cr), eleaf(cr, true)));
    lemma_pr_tag(cr, p_stag(), stag_t(np(), cleaf(cr), eleaf(cr, true)));
    lemma_sim_lang(p_etag(), nothing::<CItem>(), np(), r, g);
}

/// **A `c_element` trace gives the reference trace with flag `cr`** at the same depth, each item
/// in it.
proof fn lemma_c_refs_at(cr: bool, d: nat)
    ensures
        sim(c_element_at(d), element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d), pr(cr), any_g::<CItem>()),
        sim(
            c_content_at(d),
            content_t_with(np(), cleaf(cr), eleaf(cr, false), element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d)),
            pr(cr),
            any_g::<CItem>(),
        ),
    decreases d,
{
    let r = pr(cr);
    let g = any_g::<CItem>();
    let c = cleaf(cr);
    let ec = eleaf(cr, false);
    let ea = eleaf(cr, true);
    lemma_pr_ok(cr);
    lemma_pr_leaves(cr);
    if d == 0 {
        assert forall|s: Seq<u32>, o: Seq<CItem>| #[trigger] c_element_at(0)(s, o) && g(o) implies exists|o2: Seq<RefT>|
            #[trigger] element_t_at(np(), c, ec, ea, 0)(s, o2) && r(s, o, o2) by {}
    } else {
        let dm = (d - 1) as nat;
        lemma_c_refs_at(cr, dm);
        let in1 = c_element_at(dm);
        let in2 = element_t_at(np(), c, ec, ea, dm);
        let ct1 = content_t_with(nothing::<CItem>(), c_chr(), c_ref(), in1);
        let ct2 = content_t_with(np(), c, ec, in2);
        let et1 = t_lang(p_etag(), nothing::<CItem>());
        let et2 = t_lang(p_etag(), np());
        lemma_sim_cat(ct1, et1, ct2, et2, r, g);
        lemma_sim_cat(t_lang(p_stag(), c_tag()), t_cat(ct1, et1), stag_t(np(), c, ea), t_cat(ct2, et2), r, g);
        lemma_sim_alt(
            t_lang(p_empty_elem_tag(), c_tag()),
            t_cat(t_lang(p_stag(), c_tag()), t_cat(ct1, et1)),
            empty_elem_tag_t(np(), c, ea),
            t_cat(stag_t(np(), c, ea), t_cat(ct2, et2)),
            r,
            g,
        );
        assert(c_element_at(d) == c_element_with(in1));
    }
    lemma_sim_content_with(
        nothing::<CItem>(),
        c_chr(),
        c_ref(),
        c_element_at(d),
        np(),
        c,
        ec,
        element_t_at(np(), c, ec, ea, d),
        r,
        g,
    );
}

/// **An element's `c_element` trace is within its references and its character references.**
pub proof fn lemma_c_refs(u: Seq<u32>, co: Seq<CItem>) -> (r: (Seq<RefT>, Seq<RefT>))
    requires
        c_element(u, co),
    ensures
        element_refs()(u, r.0),
        pr(false)(u, co, r.0),
        element_char_refs()(u, r.1),
        pr(true)(u, co, r.1),
{
    let d = choose|d: nat| #[trigger] c_element_at(d)(u, co);
    lemma_c_refs_at(false, d);
    lemma_c_refs_at(true, d);
    lemma_leaves();
    let ns = choose|o2: Seq<RefT>| #[trigger] element_t_at(np(), cleaf(false), eleaf(false, false), eleaf(false, true), d)(u, o2) && pr(false)(u, co, o2);
    let cs = choose|o2: Seq<RefT>| #[trigger] element_t_at(np(), cleaf(true), eleaf(true, false), eleaf(true, true), d)(u, o2) && pr(true)(u, co, o2);
    assert(cleaf(false) == nothing::<RefT>());
    assert(eleaf(false, false) == name_leaf(false));
    assert(eleaf(false, true) == name_leaf(true));
    assert(cleaf(true) == char_leaf());
    assert(eleaf(true, false) == entity_ref_quiet());
    assert(eleaf(true, true) == entity_ref_quiet());
    assert(element_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(false), name_leaf(true))(u, ns));
    assert(element_t(nothing::<RefT>(), char_leaf(), entity_ref_quiet(), entity_ref_quiet())(u, cs));
    (ns, cs)
}

/// **Content's `c_content` trace is within its references and its character references.**
pub proof fn lemma_c_content_refs(t: Seq<u32>, co: Seq<CItem>) -> (r: (Seq<RefT>, Seq<RefT>))
    requires
        c_content(t, co),
    ensures
        rt_refs(false, t, r.0),
        pr(false)(t, co, r.0),
        rt_char_refs(false, t, r.1),
        pr(true)(t, co, r.1),
{
    let d = choose|d: nat| #[trigger] c_content_at(d)(t, co);
    lemma_c_refs_at(false, d);
    lemma_c_refs_at(true, d);
    lemma_leaves();
    let ns = choose|o2: Seq<RefT>|
        #[trigger] content_t_with(np(), cleaf(false), eleaf(false, false), element_t_at(np(), cleaf(false), eleaf(false, false), eleaf(false, true), d))(
            t,
            o2,
        ) && pr(false)(t, co, o2);
    let cs = choose|o2: Seq<RefT>|
        #[trigger] content_t_with(np(), cleaf(true), eleaf(true, false), element_t_at(np(), cleaf(true), eleaf(true, false), eleaf(true, true), d))(
            t,
            o2,
        ) && pr(true)(t, co, o2);
    assert(cleaf(false) == nothing::<RefT>());
    assert(eleaf(false, false) == name_leaf(false));
    assert(eleaf(false, true) == name_leaf(true));
    assert(cleaf(true) == char_leaf());
    assert(eleaf(true, false) == entity_ref_quiet());
    assert(eleaf(true, true) == entity_ref_quiet());
    assert(content_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(false), name_leaf(true))(t, ns));
    assert(content_t(nothing::<RefT>(), char_leaf(), entity_ref_quiet(), entity_ref_quiet())(t, cs));
    (ns, cs)
}

} // verus!
