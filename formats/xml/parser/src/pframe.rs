//! The tree walk's state (decision 0018, step 6: the tree): the texts it reads (the document
//! element's and each replacement text's, wrapped as an element), and a stack of frames, one for
//! each element whose content is being read and each reference whose replacement text is. A frame
//! holds, as ghost state, the content read so far as a trace of `tree::tree_content_with`; the
//! buffer holds the events of the nodes read so far (`ptree::run_ok`). Elements nest on the stack,
//! not in exec recursion (decision 0018, section 2).

use crate::atts::Att;
use crate::element::Event;
#[cfg(verus_only)]
use crate::element::{Kind, event_ok, kind_lang, tags_atts, tiles};
#[cfg(verus_only)]
use crate::ptree::run_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::p_char_data;
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_stag;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{ref_name, rt_of};
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::{evs, ser_list};
use pruvo_xml_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treel::{content_l, item_l, tree_item_l};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_entity_ref;
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::*;
use pruvo_xml_spec::tree::{RawAttribute, RawNode, TreeCtx};
use vstd::prelude::*;

verus! {

// --- The texts -----------------------------------------------------------------------------------

/// A replacement text wrapped as an element, `<a>r</a>`, and its events, when it reads as one
/// whose first event is `<a>` and last an end tag (`ok`).
pub struct RtW {
    pub w: Vec<u32>,
    pub evs: Vec<Event>,
    pub atts: Vec<Att>,
    pub ok: bool,
}

/// `r` holds the replacement text `rt` wrapped.
pub open spec fn rt_text_ok(r: RtW, rt: Seq<u32>) -> bool {
    &&& r.w@ == crate::rtrefs::wrap(rt)
    &&& pruvo_xml_spec::element::p_element()(r.w@)
    &&& tiles(r.w@, r.evs@, 0, r.w@.len() as int)
    &&& tags_atts(r.w@, r.evs@, r.atts@)
    &&& r.evs@.len() >= 2
    &&& r.evs@[0].end == 3
}

/// The wrapped replacement texts.
pub open spec fn rtw_ok(rw: Seq<RtW>, rts: Seq<Option<Vec<u32>>>) -> bool {
    &&& rw.len() == rts.len()
    &&& forall|j: int| 0 <= j < rw.len() && (#[trigger] rw[j]).ok ==> rts[j] is Some && rt_text_ok(rw[j], rts[j]->Some_0@)
    &&& forall|j: int|
        0 <= j < rw.len() && rts[j] is Some && pruvo_xml_spec::element::p_element()(crate::rtrefs::wrap(rts[j]->Some_0@)) ==> (#[trigger] rw[j]).ok
}

/// `x` is the replacement text `r` wrapped, read as an element exactly when `r` is [43] `content`.
pub open spec fn rtw_at(x: RtW, r: Seq<u32>) -> bool {
    &&& x.ok ==> rt_text_ok(x, r)
    &&& x.ok == pruvo_xml_spec::element::p_element()(crate::rtrefs::wrap(r))
}

/// `rtw_ok`, for the contracts of the stages that read the texts one at a time (`lemma_rtx`).
#[verifier::opaque]
pub open spec fn rtx_ok(rw: Seq<RtW>, rts: Seq<Option<Vec<u32>>>) -> bool {
    rtw_ok(rw, rts)
}

/// The wrapped text of entry `j`.
pub proof fn lemma_rtx(rw: Seq<RtW>, rts: Seq<Option<Vec<u32>>>, j: int)
    requires
        rtx_ok(rw, rts),
        0 <= j < rts.len(),
        rts[j] is Some,
    ensures
        rw.len() == rts.len(),
        rtw_at(rw[j], rts[j]->Some_0@),
{
    reveal(rtx_ok);
    assert(rw[j].ok ==> rt_text_ok(rw[j], rts[j]->Some_0@));
}

/// One more entry's wrapped text.
pub proof fn lemma_rtx_push(rw: Seq<RtW>, x: RtW, rts: Seq<Option<Vec<u32>>>, j: int)
    requires
        0 <= j < rts.len(),
        rtx_ok(rw, rts.subrange(0, j)),
        match rts[j] {
            Some(r) => rtw_at(x, r@),
            None => !x.ok,
        },
    ensures
        rtx_ok(rw.push(x), rts.subrange(0, j + 1)),
{
    reveal(rtx_ok);
    let a = rts.subrange(0, j);
    let b = rts.subrange(0, j + 1);
    let v = rw.push(x);
    assert forall|i: int| 0 <= i < v.len() && (#[trigger] v[i]).ok implies b[i] is Some && rt_text_ok(v[i], b[i]->Some_0@) by {
        if i < j {
            assert(v[i] == rw[i] && a[i] == b[i]);
        }
    }
    assert forall|i: int|
        0 <= i < v.len() && b[i] is Some && pruvo_xml_spec::element::p_element()(crate::rtrefs::wrap(b[i]->Some_0@)) implies (#[trigger] v[i]).ok by {
        if i < j {
            assert(v[i] == rw[i] && a[i] == b[i]);
        }
    }
}

/// What the walk reads: the tree's context, the document text `t` with the document element's
/// events `evs0` over `[i0, e0)`, the wrapped replacement texts, the depth of references `f0`
/// the document element is read with, and, for completeness, the depth of references in
/// attribute values `fa` a trace of it is read with (`interp::build`).
pub struct G {
    pub ctx: TreeCtx,
    pub t: Seq<u32>,
    pub evs0: Seq<Event>,
    pub atts0: Seq<Att>,
    pub i0: int,
    pub e0: int,
    pub rw: Seq<RtW>,
    pub rts: Seq<Option<Vec<u32>>>,
    pub f0: nat,
    pub fa: nat,
}

/// Text `ti`: the document's (0), or entity `ti - 1`'s wrapped.
pub open spec fn tx(g: G, ti: int) -> Seq<u32> {
    if ti == 0 {
        g.t
    } else {
        g.rw[ti - 1].w@
    }
}

/// The events of text `ti`.
pub open spec fn tev(g: G, ti: int) -> Seq<Event> {
    if ti == 0 {
        g.evs0
    } else {
        g.rw[ti - 1].evs@
    }
}

/// The attributes of text `ti`'s tags.
pub open spec fn tat(g: G, ti: int) -> Seq<Att> {
    if ti == 0 {
        g.atts0
    } else {
        g.rw[ti - 1].atts@
    }
}

/// Where text `ti`'s events begin.
pub open spec fn tbeg(g: G, ti: int) -> int {
    if ti == 0 {
        g.i0
    } else {
        0
    }
}

/// Where text `ti`'s events end.
pub open spec fn te(g: G, ti: int) -> int {
    if ti == 0 {
        g.e0
    } else {
        g.rw[ti - 1].w@.len() as int
    }
}

/// Text `ti` is one the walk reads.
pub open spec fn tv(g: G, ti: int) -> bool {
    ti == 0 || (1 <= ti <= g.rw.len() && g.rw[ti - 1].ok)
}

/// Where event `q` of `evs` starts, or the end `e` after the last.
pub open spec fn ps(evs: Seq<Event>, q: int, e: int) -> int {
    if q < evs.len() {
        evs[q].start as int
    } else {
        e
    }
}

/// Where event `q` of text `ti` starts.
pub open spec fn pos(g: G, ti: int, q: int) -> int {
    ps(tev(g, ti), q, te(g, ti))
}

/// The texts are as read.
pub open spec fn g_ok(g: G) -> bool {
    &&& tiles(g.t, g.evs0, g.i0, g.e0)
    &&& tags_atts(g.t, g.evs0, g.atts0)
    &&& 0 <= g.i0 <= g.e0 <= g.t.len()
    &&& g.evs0.len() >= 1
    &&& rtw_ok(g.rw, g.rts)
}

/// The exec texts are `g`'s.
pub open spec fn g_is(g: G, t: Seq<u32>, evs0: Seq<Event>, atts0: Seq<Att>, rw: Seq<RtW>) -> bool {
    g.t == t && g.evs0 == evs0 && g.atts0 == atts0 && g.rw == rw
}

/// A text the walk reads is tiled by its events.
pub proof fn lemma_text(g: G, ti: int)
    requires
        g_ok(g),
        tv(g, ti),
    ensures
        tiles(tx(g, ti), tev(g, ti), tbeg(g, ti), te(g, ti)),
        tags_atts(tx(g, ti), tev(g, ti), tat(g, ti)),
        0 <= tbeg(g, ti) <= te(g, ti) <= tx(g, ti).len(),
        tev(g, ti).len() >= 1,
{
    if ti != 0 {
        assert(g.rw[ti - 1].ok);
        assert(rt_text_ok(g.rw[ti - 1], g.rts[ti - 1]->Some_0@));
    }
}

/// Text `ti`, its events and its attributes.
pub fn text_at<'a>(t: &'a [u32], evs0: &'a [Event], atts0: &'a [Att], rw: &'a [RtW], ti: usize, Ghost(g): Ghost<G>) -> (r: (
    &'a [u32],
    &'a [Event],
    &'a [Att],
))
    requires
        g_is(g, t@, evs0@, atts0@, rw@),
        ti == 0 || 1 <= ti <= rw@.len(),
    ensures
        r.0@ == tx(g, ti as int),
        r.1@ == tev(g, ti as int),
        r.2@ == tat(g, ti as int),
{
    if ti == 0 {
        (t, evs0, atts0)
    } else {
        let e = &rw[ti - 1];
        (e.w.as_slice(), e.evs.as_slice(), e.atts.as_slice())
    }
}

/// Successive events: the next starts where one ends.
pub proof fn lemma_ps_next(t: Seq<u32>, evs: Seq<Event>, b: int, e: int, q: int)
    requires
        tiles(t, evs, b, e),
        0 <= q < evs.len(),
    ensures
        ps(evs, q + 1, e) == evs[q].end,
        evs[q].start < evs[q].end <= t.len(),
        ps(evs, q, e) == evs[q].start,
{
    assert(crate::element::event_ok(t, evs[q]));
}

/// Event positions are in order, step by step.
proof fn lemma_ps_le(t: Seq<u32>, evs: Seq<Event>, b: int, e: int, q1: int, q2: int)
    requires
        tiles(t, evs, b, e),
        0 <= q1 <= q2 <= evs.len(),
    ensures
        ps(evs, q1, e) <= ps(evs, q2, e),
    decreases q2 - q1,
{
    if q1 < q2 {
        lemma_ps_next(t, evs, b, e, q1);
        lemma_ps_le(t, evs, b, e, q1 + 1, q2);
    }
}

/// Event positions are in order, from `b` to `e`.
pub proof fn lemma_ps_mono(t: Seq<u32>, evs: Seq<Event>, b: int, e: int, q1: int, q2: int)
    requires
        tiles(t, evs, b, e),
        0 <= q1 <= q2 <= evs.len(),
    ensures
        ps(evs, q1, e) <= ps(evs, q2, e),
        b <= ps(evs, q1, e),
        ps(evs, q2, e) <= e,
{
    lemma_ps_le(t, evs, b, e, 0, q1);
    lemma_ps_le(t, evs, b, e, q1, q2);
    lemma_ps_le(t, evs, b, e, q2, evs.len() as int);
    if evs.len() > 0 {
        assert(evs[0].start == b);
    }
}

// --- The frames ----------------------------------------------------------------------------------

/// A frame as the exec stack keeps it: its text, the event of the item it waits on, whether it
/// reads a reference, the length of its run's `pre`, and its depth of references.
#[derive(Clone, Copy)]
pub struct XF {
    pub ti: usize,
    pub q: usize,
    pub rf: bool,
    pub pl: usize,
    pub f: usize,
}

/// A frame as the proof keeps it: its text `ti`; whether it reads a reference (`rf`); its depth
/// of references `f` and of elements `dd`; its content from `lo`, first text to `j0` with trace
/// `o0`, items to `i` with trace `os`; for an element, its start tag from `a`, type `n` and
/// attributes `ats`; for a reference, the name `nm` and replacement text `r`; the run its
/// nodes go to, `rpre` and then the nodes `racc` before its own; and, for completeness, where a
/// trace's content ends (`hi`) and its end tag (`ke`).
pub struct Fr {
    pub ti: int,
    pub rf: bool,
    pub f: nat,
    pub dd: nat,
    pub lo: int,
    pub j0: int,
    pub i: int,
    pub o0: Seq<RawNode>,
    pub os: Seq<RawNode>,
    pub a: int,
    pub n: Seq<u32>,
    pub ats: Seq<RawAttribute>,
    pub nm: Seq<u32>,
    pub r: Seq<u32>,
    pub rpre: Seq<TEvent>,
    pub racc: Seq<RawNode>,
    pub hi: int,
    pub ke: int,
}

/// References in content at depth `f`.
pub open spec fn ecf(ctx: TreeCtx, f: nat) -> Traced<RawNode> {
    ref_nodes(nodes_at(ctx, f))
}

/// Elements at depth `d`, references at `f`.
pub open spec fn elf(ctx: TreeCtx, f: nat, d: nat) -> Traced<RawNode> {
    tree_element_at(ctx, ecf(ctx, f), d)
}

/// `CharData?`, traced.
pub open spec fn cdo() -> Traced<RawNode> {
    t_opt(t_lang(p_char_data(), text_leaf()))
}

/// The nodes of the frame's run: those before it, then its own.
pub open spec fn run(fr: Fr) -> Seq<RawNode> {
    fr.racc + fr.o0 + fr.os
}

/// The frame's content so far.
pub open spec fn fr_content(ctx: TreeCtx, w: Seq<u32>, fr: Fr) -> bool {
    &&& 0 <= fr.lo <= fr.j0 <= fr.i <= w.len()
    &&& cdo()(w.subrange(fr.lo, fr.j0), fr.o0)
    &&& in_t_star(tree_item_l(ecf(ctx, fr.f), elf(ctx, fr.f, fr.dd)), w.subrange(fr.j0, fr.i), fr.os)
}

/// What a frame is, on its own.
pub open spec fn fr_self(g: G, fr: Fr, x: XF) -> bool {
    &&& x.ti == fr.ti && x.rf == fr.rf && x.f == fr.f && x.pl == fr.rpre.len()
    &&& tv(g, fr.ti)
    &&& fr_content(g.ctx, tx(g, fr.ti), fr)
    &&& fr.rf ==> fr.ti >= 1 && g.rts[fr.ti - 1] is Some && fr.r == g.rts[fr.ti - 1]->Some_0@ && rt_of(g.ctx.x, fr.nm, fr.r)
        && fr.lo == 3
    &&& !fr.rf ==> 0 <= fr.a <= fr.lo && p_stag()(tx(g, fr.ti).subrange(fr.a, fr.lo)) && tag_attributes(
        g.ctx,
        tx(g, fr.ti).subrange(fr.a, fr.lo),
        fr.n,
        fr.ats,
    )
}

/// A frame `up` reads the item that `lo` waits on.
pub open spec fn fr_link(g: G, lo: Fr, xl: XF, up: Fr) -> bool {
    if up.rf {
        let ev = tev(g, lo.ti)[xl.q as int];
        &&& up.rpre == lo.rpre && up.racc == run(lo)
        &&& lo.f == up.f + 1
        &&& xl.q < tev(g, lo.ti).len()
        &&& ev.start == lo.i
        &&& lo.i <= ev.end <= tx(g, lo.ti).len()
        &&& p_entity_ref()(tx(g, lo.ti).subrange(lo.i, ev.end as int))
        &&& ref_name(tx(g, lo.ti).subrange(lo.i, ev.end as int)) == up.nm
        &&& lo.dd >= tev(g, lo.ti).len() - xl.q
    } else {
        &&& up.rpre == lo.rpre + ser_list(merge_text(run(lo))) + seq![TEvent::Start(up.n, up.ats)]
        &&& up.racc == Seq::<RawNode>::empty()
        &&& up.ti == lo.ti && up.f == lo.f && up.a == lo.i && lo.dd == up.dd + 1
    }
}

/// The bottom frame: the document element.
pub open spec fn bottom(g: G, b: Fr) -> bool {
    &&& !b.rf && b.ti == 0 && b.a == g.i0 && b.f == g.f0
    &&& b.rpre == seq![TEvent::Start(b.n, b.ats)]
    &&& b.racc == Seq::<RawNode>::empty()
}

/// The frames, apart from where the top one is.
pub open spec fn wbase(g: G, st: Seq<XF>, fr: Seq<Fr>) -> bool {
    &&& g_ok(g)
    &&& st.len() == fr.len()
    &&& fr.len() >= 1
    &&& forall|k: int| 0 <= k < fr.len() ==> fr_self(g, #[trigger] fr[k], st[k])
    &&& forall|k: int| 0 <= k < fr.len() - 1 ==> fr_link(g, #[trigger] fr[k], st[k], fr[k + 1])
    &&& bottom(g, fr[0])
}

/// **The walk's state**: the frames, the top one read up to event `q`, and the buffer.
pub open spec fn winv(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int) -> bool {
    let top = fr.last();
    &&& wbase(g, st, fr)
    &&& 0 <= q <= tev(g, top.ti).len()
    &&& top.i == pos(g, top.ti, q)
    &&& top.dd >= tev(g, top.ti).len() - q
    &&& run_ok(out, top.rpre, run(top))
}

/// The walk's state in the middle of an item: the top frame has read the item to event `q`,
/// tracing it to `oi`.
pub open spec fn wmid(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int, oi: Seq<RawNode>) -> bool {
    let top = fr.last();
    let w = tx(g, top.ti);
    &&& wbase(g, st, fr)
    &&& 0 <= q <= tev(g, top.ti).len()
    &&& top.i < pos(g, top.ti, q) <= w.len()
    &&& item_l(ecf(g.ctx, top.f), elf(g.ctx, top.f, top.dd))(w.subrange(top.i, pos(g, top.ti, q)), oi)
    &&& top.dd >= tev(g, top.ti).len() - q
    &&& run_ok(out, top.rpre, run(top) + oi)
}

/// The top frame, on its own.
pub proof fn lemma_top_self(g: G, st: Seq<XF>, fr: Seq<Fr>)
    requires
        wbase(g, st, fr),
    ensures
        fr_self(g, fr.last(), st.last()),
        g_ok(g),
        st.len() == fr.len(),
        fr.len() >= 1,
{
    assert(fr_self(g, fr[fr.len() - 1], st[st.len() - 1]));
}

/// The top frame's exec fields.
pub proof fn lemma_top_x(g: G, st: Seq<XF>, fr: Seq<Fr>)
    requires
        wbase(g, st, fr),
    ensures
        st.len() == fr.len() && fr.len() >= 1,
        tv(g, fr.last().ti),
        fr.last().ti == 0 || 1 <= fr.last().ti <= g.rw.len(),
        st.last().ti == fr.last().ti,
        st.last().rf == fr.last().rf,
        st.last().f == fr.last().f,
        st.last().pl == fr.last().rpre.len(),
{
    lemma_top_self(g, st, fr);
}

/// What the walk's state says of the frames.
pub proof fn lemma_winv(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        winv(g, out, st, fr, q),
    ensures
        wbase(g, st, fr),
        0 <= q <= tev(g, fr.last().ti).len(),
        fr.last().i == pos(g, fr.last().ti, q),
        fr.last().dd >= tev(g, fr.last().ti).len() - q,
        run_ok(out, fr.last().rpre, run(fr.last())),
{
}

/// A frame with new content of its own is still a frame.
pub proof fn lemma_self_content(g: G, a: Fr, b: Fr, x: XF)
    requires
        fr_self(g, a, x),
        same_but_content(a, b),
        fr_content(g.ctx, tx(g, b.ti), b),
    ensures
        fr_self(g, b, x),
{
}

/// The top frame changes only in its content.
pub open spec fn same_but_content(a: Fr, b: Fr) -> bool {
    &&& a.ti == b.ti && a.rf == b.rf && a.f == b.f && a.dd == b.dd
    &&& a.a == b.a && a.n == b.n && a.ats == b.ats && a.nm == b.nm && a.r == b.r
    &&& a.rpre == b.rpre && a.racc == b.racc && a.lo == b.lo
    &&& a.hi == b.hi && a.ke == b.ke
}

/// A new top frame of the same kind and place keeps the frames.
pub proof fn lemma_top_update(g: G, st: Seq<XF>, fr: Seq<Fr>, nt: Fr)
    requires
        wbase(g, st, fr),
        same_but_content(fr.last(), nt),
        fr_self(g, nt, st.last()),
    ensures
        wbase(g, st, fr.update(fr.len() - 1, nt)),
{
    let f2 = fr.update(fr.len() - 1, nt);
    let l = fr.len() - 1;
    assert forall|k: int| 0 <= k < f2.len() implies fr_self(g, #[trigger] f2[k], st[k]) by {
        if k < l {
            assert(f2[k] == fr[k]);
        }
    }
    assert forall|k: int| 0 <= k < f2.len() - 1 implies fr_link(g, #[trigger] f2[k], st[k], f2[k + 1]) by {
        assert(f2[k] == fr[k]);
        if k + 1 < l {
            assert(f2[k + 1] == fr[k + 1]);
        } else {
            assert(fr_link(g, fr[k], st[k], fr[k + 1]));
            assert(f2[k + 1] == nt);
            assert(fr[k + 1] == fr.last());
        }
    }
    if l == 0 {
        assert(f2[0] == nt);
    } else {
        assert(f2[0] == fr[0]);
    }
}

/// One more frame, the top's exec `q` set to the item it waits on.
pub proof fn lemma_push(g: G, st: Seq<XF>, fr: Seq<Fr>, q: usize, x: XF, nf: Fr)
    requires
        wbase(g, st, fr),
        fr_link(g, fr.last(), XF { q, ..st.last() }, nf),
        fr_self(g, nf, x),
    ensures
        wbase(g, st.update(st.len() - 1, XF { q, ..st.last() }).push(x), fr.push(nf)),
{
    let l = fr.len() - 1;
    let s1 = st.update(st.len() - 1, XF { q, ..st.last() });
    let s2 = s1.push(x);
    let f2 = fr.push(nf);
    assert forall|k: int| 0 <= k < f2.len() implies fr_self(g, #[trigger] f2[k], s2[k]) by {
        if k < l {
            assert(f2[k] == fr[k] && s2[k] == st[k]);
        } else if k == l {
            assert(f2[k] == fr[k]);
            assert(fr_self(g, fr[k], st[k]));
            assert(s2[k] == XF { q, ..st.last() });
        } else {
            assert(f2[k] == nf && s2[k] == x);
        }
    }
    assert forall|k: int| 0 <= k < f2.len() - 1 implies fr_link(g, #[trigger] f2[k], s2[k], f2[k + 1]) by {
        if k < l {
            assert(f2[k] == fr[k] && s2[k] == st[k] && f2[k + 1] == fr[k + 1]);
        } else {
            assert(f2[k] == fr.last() && s2[k] == XF { q, ..st.last() } && f2[k + 1] == nf);
        }
    }
    assert(f2[0] == fr[0]);
}

/// One frame less.
pub proof fn lemma_pop(g: G, st: Seq<XF>, fr: Seq<Fr>)
    requires
        wbase(g, st, fr),
        fr.len() >= 2,
    ensures
        wbase(g, st.drop_last(), fr.drop_last()),
        fr_link(g, fr[fr.len() - 2], st[st.len() - 2], fr.last()),
        fr_self(g, fr.last(), st.last()),
        fr_self(g, fr[fr.len() - 2], st[st.len() - 2]),
{
    let s2 = st.drop_last();
    let f2 = fr.drop_last();
    assert forall|k: int| 0 <= k < f2.len() implies fr_self(g, #[trigger] f2[k], s2[k]) by {
        assert(f2[k] == fr[k] && s2[k] == st[k]);
    }
    assert forall|k: int| 0 <= k < f2.len() - 1 implies fr_link(g, #[trigger] f2[k], s2[k], f2[k + 1]) by {
        assert(f2[k] == fr[k] && s2[k] == st[k] && f2[k + 1] == fr[k + 1]);
    }
    assert(f2[0] == fr[0]);
    assert(fr_link(g, fr[fr.len() - 2], st[st.len() - 2], fr[fr.len() - 2 + 1]));
}

// --- The first text after an item ----------------------------------------------------------------

/// **The character data at event `q`, if any**, appended to the run: `CharData?` from where event
/// `q` starts. At most twice the data's length plus 37 steps, `emit_text`'s 32 spare places
/// included.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
#[allow(unused_variables)]
pub fn take_cd(
    out: &mut Vec<EventX>,
    w: &[u32],
    evs: &[Event],
    q: usize,
    pl: usize,
    Ghost(pre): Ghost<Seq<TEvent>>,
    Ghost(acc): Ghost<Seq<RawNode>>,
    Ghost(b): Ghost<int>,
    Ghost(e): Ghost<int>,
) -> (r: (usize, Ghost<Seq<RawNode>>, Ghost<nat>))
    requires
        tiles(w@, evs@, b, e),
        0 <= b <= e <= w@.len(),
        q <= evs@.len(),
        run_ok(old(out)@, pre, acc),
        pl == pre.len(),
    ensures
        q <= r.0 <= q + 1,
        r.0 <= evs@.len(),
        ps(evs@, q as int, e) <= ps(evs@, r.0 as int, e) <= w@.len(),
        cdo()(w@.subrange(ps(evs@, q as int, e), ps(evs@, r.0 as int, e)), r.1@),
        run_ok(final(out)@, pre, acc + r.1@),
        r.2@ <= 2 * (ps(evs@, r.0 as int, e) - ps(evs@, q as int, e)) + 37,
        r.0 == q + 1 ==> evs@[q as int].kind == crate::element::Kind::CharData,
        r.0 == q && q < evs@.len() ==> evs@[q as int].kind != crate::element::Kind::CharData,
        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    hide(tiles);
    proof {
        lemma_ps_mono(w@, evs@, b, e, q as int, q as int);
        if q < evs@.len() {
            lemma_ps_next(w@, evs@, b, e, q as int);
        }
    }
    if q < evs.len() && matches!(evs[q].kind, crate::element::Kind::CharData) {
        let s = evs[q].start;
        let en = evs[q].end;
        let ghost x = RawNode::Text(w@.subrange(s as int, en as int));
        let c = crate::ptree::emit_text(out, w, s, en, pl, Ghost(pre), Ghost(acc));
        proof {
            assert(crate::element::event_ok(w@, evs@[q as int])) by {
                reveal(tiles);
            }
            assert(acc.push(x) =~= acc + seq![x]);
        }
        let ghost ox = seq![x];
        (q + 1, Ghost(ox), Ghost(c@ + 1))
    } else {
        proof {
            assert(w@.subrange(ps(evs@, q as int, e), ps(evs@, q as int, e)).len() == 0);
            assert(acc + Seq::<RawNode>::empty() =~= acc);
        }
        (q, Ghost(Seq::empty()), Ghost(1))
    }
}

// --- A replacement text, wrapped -----------------------------------------------------------------

/// The sum of the lengths of the replacement texts `rts[..n]`.
pub open spec fn rsum(rts: Seq<Option<Vec<u32>>>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        rsum(rts, n - 1) + match rts[n - 1] {
            Some(r) => r@.len(),
            None => 0,
        }
    }
}

/// **The replacement text `r`, wrapped and read as an element**, kept when it reads as one
/// whose first event ends after `<a>`; always when `<a>r</a>` is an element. At most
/// `42 * |r| + 360` steps.
pub fn rt_one(r: &[u32]) -> (res: (RtW, Ghost<nat>))
    ensures
        rtw_at(res.0, r@),
        res.1@ <= 42 * r@.len() + 360,
{
    let (w, Ghost(c1)) = crate::rtrefs::wrap_x(r);
    let (e, evs, atts, Ghost(c2)) = crate::element::rec_element(w.as_slice(), 0);
    let len = w.len();
    let ok = match e {
        Some(k) => k == len && evs.len() >= 2 && evs[0].end == 3,
        None => false,
    };
    proof {
        assert(w@.len() == r@.len() + 7);
        if let Some(k) = e {
            assert(k <= len);
            if k == len {
                assert(w@.subrange(0, len as int) =~= w@);
                assert(pruvo_xml_spec::element::p_element()(w@));
            }
        }
        assert(c2 <= 40 * len + 56);
        if pruvo_xml_spec::element::p_element()(w@) {
            assert(w@.subrange(0, len as int) =~= w@);
            assert(e == Some(len));
            crate::typematch::lemma_tiles_nonempty(w@, evs@, 0, len as int);
            let e0 = evs@[0];
            assert(event_ok(w@, e0) && e0.start == 0);
            crate::typematch::lemma_first_tag(w@, e0, len as int);
            crate::rtrefs::lemma_open_a();
            assert(w@.subrange(0, 3) =~= crate::rtrefs::open_a());
            if e0.kind == Kind::EmptyTag {
                assert(!p_stag()(w@.subrange(0, 3)));
            }
            assert(kind_lang(e0.kind) == p_stag());
            assert(e0.end == 3);
            if evs@.len() == 1 {
                assert(evs@.last() == e0);
            }
        }
    }
    (RtW { w, evs, atts, ok }, Ghost(c1 + c2 + 1))
}

} // verus!
