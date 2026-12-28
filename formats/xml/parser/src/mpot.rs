//! The tree walk's measure potential (T4b): what the walk may still take, in the shape of
//! `pwalk::pot` but with each reference's weight (`readle::mw`, its measure's count and size) in
//! place of `pwalk::ew`'s depth-exponential factor.
//!
//! A frame's text from event `q` weighs twice its characters left, ten per event left, and
//! `KW` times the weight of the references left (`wpot::ersum`). Each event read gives up its
//! characters, its ten, and its references' weight; entering a replacement text gives up the
//! reference's weight, `KW` times one, the text and the weights of its references, more than the
//! text weighs (`lemma_mrem_enter`).

#[cfg(verus_only)]
use crate::pframe::*;
#[cfg(verus_only)]
use crate::pwalk::tl;
#[cfg(verus_only)]
use crate::readle::msum;
use vstd::prelude::*;

verus! {

/// The weight of a reference's measure, in the potential.
pub const KW: u64 = 100;

/// What frame `x`'s text may still take from event `q`.
pub open spec fn mrem(g: G, x: XF, q: int) -> int {
    let ti = x.ti as int;
    if 0 <= q <= tl(g, ti) {
        2 * (te(g, ti) - pos(g, ti, q)) + 10 * (tl(g, ti) - q) + (KW as int) * msum(g.ctx.x, crate::wpot::ersum(tx(g, ti), tev(g, ti), q))
    } else {
        0
    }
}

/// What the texts below the references on the stack `st` may still take, each from after its
/// reference.
pub open spec fn maccs(g: G, st: Seq<XF>) -> int
    decreases st.len(),
{
    if st.len() <= 1 {
        0
    } else {
        maccs(g, st.drop_last()) + if st.last().rf {
            mrem(g, st[st.len() - 2], st[st.len() - 2].q + 1)
        } else {
            0
        }
    }
}

/// **What the walk may still take**, by measures, with the stack `st`, its top read to event `q`.
pub open spec fn mpot(g: G, st: Seq<XF>, q: int) -> int {
    mrem(g, st.last(), q) + maccs(g, st)
}

/// **One event read**: it gives up its characters twice, ten, and its references' weight.
#[verifier::spinoff_prover]
pub proof fn lemma_mrem_step(g: G, x: XF, q: int)
    requires
        g_ok(g),
        tv(g, x.ti as int),
        0 <= q < tl(g, x.ti as int),
    ensures
        mrem(g, x, q) == mrem(g, x, q + 1) + 2 * (pos(g, x.ti as int, q + 1) - pos(g, x.ti as int, q)) + 10 + (KW as int) * msum(
            g.ctx.x,
            crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q]),
        ),
        pos(g, x.ti as int, q + 1) - pos(g, x.ti as int, q) == tev(g, x.ti as int)[q].end - tev(g, x.ti as int)[q].start,
{
    let ti = x.ti as int;
    lemma_text(g, ti);
    lemma_ps_next(tx(g, ti), tev(g, ti), tbeg(g, ti), te(g, ti), q);
    crate::readle::lemma_msum_cat(
        g.ctx.x,
        crate::wpot::erefs(tx(g, ti), tev(g, ti)[q]),
        crate::wpot::ersum(tx(g, ti), tev(g, ti), q + 1),
    );
    assert((KW as int) * (msum(g.ctx.x, crate::wpot::erefs(tx(g, ti), tev(g, ti)[q])) + msum(g.ctx.x, crate::wpot::ersum(tx(g, ti), tev(g, ti), q + 1)))
        == (KW as int) * msum(g.ctx.x, crate::wpot::erefs(tx(g, ti), tev(g, ti)[q])) + (KW as int) * msum(g.ctx.x, crate::wpot::ersum(tx(g, ti), tev(g, ti), q + 1)))
        by (nonlinear_arith);
}

/// What a frame may still take is no less than nothing, and no more after reading on.
#[verifier::spinoff_prover]
pub proof fn lemma_mrem_mono(g: G, x: XF, q: int, q2: int)
    requires
        g_ok(g),
        tv(g, x.ti as int),
        0 <= q <= q2,
    ensures
        0 <= mrem(g, x, q2) <= mrem(g, x, q),
    decreases q2 - q,
{
    let ti = x.ti as int;
    lemma_text(g, ti);
    if q2 <= tl(g, ti) {
        lemma_ps_mono(tx(g, ti), tev(g, ti), tbeg(g, ti), te(g, ti), q2, tl(g, ti) as int);
        assert((KW as int) * msum(g.ctx.x, crate::wpot::ersum(tx(g, ti), tev(g, ti), q2)) >= 0) by (nonlinear_arith);
    }
    if q < q2 && q < tl(g, ti) {
        lemma_mrem_step(g, x, q);
        lemma_mrem_mono(g, x, q + 1, q2);
        lemma_ps_mono(tx(g, ti), tev(g, ti), tbeg(g, ti), te(g, ti), q, q + 1);
        assert((KW as int) * msum(g.ctx.x, crate::wpot::erefs(tx(g, ti), tev(g, ti)[q])) >= 0) by (nonlinear_arith);
    }
}


/// A tiled text has no more events from `q` than characters.
pub proof fn lemma_ev_le_len(t: Seq<u32>, evs: Seq<crate::element::Event>, b: int, e: int, q: int)
    requires
        crate::element::tiles(t, evs, b, e),
        0 <= q <= evs.len(),
    ensures
        evs.len() - q <= e - ps(evs, q, e),
    decreases evs.len() - q,
{
    if q < evs.len() {
        lemma_ps_next(t, evs, b, e, q);
        lemma_ev_le_len(t, evs, b, e, q + 1);
    }
}

/// **A replacement text entered weighs at most twelve times its length, 84, and its references'
/// weight.**
#[verifier::spinoff_prover]
pub proof fn lemma_mrem_enter(g: G, x2: XF, rt: Seq<u32>)
    requires
        g_ok(g),
        1 <= x2.ti <= g.rw.len(),
        g.rw[x2.ti - 1].ok,
        g.rts[x2.ti - 1] matches Some(r) && r@ == rt,
    ensures
        mrem(g, x2, 0) <= 12 * rt.len() + 84 + (KW as int) * msum(
            g.ctx.x,
            pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Content, rt).1,
        ),
{
    hide(msum);
    hide(crate::wpot::ersum);
    hide(pruvo_xml_spec::interp::refscan::scan);
    hide(crate::element::tiles);
    hide(crate::element::tags_atts);
    let ti = x2.ti as int;
    assert(tv(g, ti));
    lemma_text(g, ti);
    assert(rt_text_ok(g.rw[ti - 1], g.rts[ti - 1]->Some_0@)) by {
        assert(rtw_ok(g.rw, g.rts));
    }
    let w = tx(g, ti);
    let ev = tev(g, ti);
    assert(w == crate::rtrefs::wrap(rt));
    assert(w.len() == rt.len() + 7);
    assert(tbeg(g, ti) == 0 && te(g, ti) == w.len());
    assert(pos(g, ti, 0) == 0) by {
        reveal(crate::element::tiles);
        assert(ev[0].start == 0);
    }
    lemma_ev_le_len(w, ev, 0, w.len() as int, 0);
    crate::wpot::lemma_tiles_scan(w, ev, 0, w.len() as int, 0);
    assert(w.subrange(0, w.len() as int) =~= w);
    crate::wpot::lemma_wrap_refs(rt);
}


/// Reading from `a` to `b` in one frame gives up the characters twice and ten per event.
#[verifier::spinoff_prover]
pub proof fn lemma_mrem_dec(g: G, x: XF, a: int, b: int)
    requires
        g_ok(g),
        tv(g, x.ti as int),
        0 <= a <= b <= tl(g, x.ti as int),
    ensures
        mrem(g, x, a) >= mrem(g, x, b) + 2 * (pos(g, x.ti as int, b) - pos(g, x.ti as int, a)) + 10 * (b - a),
    decreases b - a,
{
    if a < b {
        lemma_mrem_step(g, x, a);
        lemma_mrem_dec(g, x, a + 1, b);
        assert((KW as int) * msum(g.ctx.x, crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[a])) >= 0) by (nonlinear_arith);
    }
}

/// Reading the event `q` and on to `b` gives up its references' weight too.
#[verifier::spinoff_prover]
pub proof fn lemma_mrem_ev(g: G, x: XF, q: int, b: int)
    requires
        g_ok(g),
        tv(g, x.ti as int),
        0 <= q < b <= tl(g, x.ti as int),
    ensures
        mrem(g, x, q) >= mrem(g, x, b) + 2 * (pos(g, x.ti as int, b) - pos(g, x.ti as int, q)) + 10 + (KW as int) * msum(
            g.ctx.x,
            crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q]),
        ),
{
    lemma_mrem_step(g, x, q);
    lemma_mrem_dec(g, x, q + 1, b);
}

/// The references of frame `x`'s text from event `q` all have measures.
pub open spec fn hrefs(g: G, x: XF, q: int) -> bool {
    let ns = crate::wpot::ersum(tx(g, x.ti as int), tev(g, x.ti as int), q);
    forall|i: int| 0 <= i < ns.len() ==> #[trigger] crate::readle::has_meas(g.ctx.x, ns[i].0, ns[i].1)
}

/// The texts below the references on the stack all have measured references, each from after
/// its reference.
pub open spec fn hacc(g: G, st: Seq<XF>) -> bool
    decreases st.len(),
{
    if st.len() <= 1 {
        true
    } else {
        hacc(g, st.drop_last()) && (st.last().rf ==> hrefs(g, st[st.len() - 2], st[st.len() - 2].q + 1))
    }
}

/// **Every reference the walk may still read has a measure.**
pub open spec fn hpot(g: G, st: Seq<XF>, q: int) -> bool {
    hrefs(g, st.last(), q) && hacc(g, st)
}

/// The event `q`'s references, then those from `q + 1`, are those from `q`.
pub proof fn lemma_hrefs_step(g: G, x: XF, q: int)
    requires
        hrefs(g, x, q),
        0 <= q < tl(g, x.ti as int),
    ensures
        hrefs(g, x, q + 1),
        forall|i: int|
            0 <= i < crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q]).len() ==> #[trigger] crate::readle::has_meas(
                g.ctx.x,
                crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q])[i].0,
                crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q])[i].1,
            ),
{
    let ti = x.ti as int;
    let a = crate::wpot::erefs(tx(g, ti), tev(g, ti)[q]);
    let b = crate::wpot::ersum(tx(g, ti), tev(g, ti), q + 1);
    assert(crate::wpot::ersum(tx(g, ti), tev(g, ti), q) == a + b);
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] crate::readle::has_meas(g.ctx.x, b[i].0, b[i].1) by {
        assert((a + b)[i + a.len()] == b[i]);
    }
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] crate::readle::has_meas(g.ctx.x, a[i].0, a[i].1) by {
        assert((a + b)[i] == a[i]);
    }
}

/// Reading on keeps the references measured.
pub proof fn lemma_hrefs_mono(g: G, x: XF, q: int, q2: int)
    requires
        hrefs(g, x, q),
        0 <= q <= q2,
    ensures
        hrefs(g, x, q2),
    decreases q2 - q,
{
    if q < q2 {
        if q < tl(g, x.ti as int) {
            lemma_hrefs_step(g, x, q);
            lemma_hrefs_mono(g, x, q + 1, q2);
        } else {
            assert(crate::wpot::ersum(tx(g, x.ti as int), tev(g, x.ti as int), q2).len() == 0);
        }
    }
}

/// The parts below the top read only the frames below and the top's flag.
pub proof fn lemma_macc_top(g: G, st: Seq<XF>, st2: Seq<XF>)
    requires
        st.len() >= 1,
        st2.len() == st.len(),
        st2.drop_last() == st.drop_last(),
        st2.last().rf == st.last().rf,
    ensures
        maccs(g, st2) == maccs(g, st),
        hacc(g, st2) == hacc(g, st),
{
    if st.len() > 1 {
        assert(st2[st.len() - 2] == st2.drop_last()[st.len() - 2]);
        assert(st[st.len() - 2] == st.drop_last()[st.len() - 2]);
    }
}

/// **Entering an element**: the new top reads on in the same text, nothing below changes.
pub proof fn lemma_mpot_push_elem(g: G, st0: Seq<XF>, q0: int, st1: Seq<XF>, q: int)
    requires
        st0.len() >= 1,
        st1.len() == st0.len() + 1,
        st1.drop_last() == st0.update(st0.len() - 1, XF { q: q0 as usize, ..st0.last() }),
        !st1.last().rf,
        st1.last().ti == st0.last().ti,
    ensures
        mpot(g, st1, q) == mrem(g, st0.last(), q) + maccs(g, st0),
        hpot(g, st1, q) == (hrefs(g, st0.last(), q) && hacc(g, st0)),
{
    assert(st1.drop_last().drop_last() =~= st0.drop_last());
    lemma_macc_top(g, st0, st1.drop_last());
}

/// **Leaving an element**: the frame below reads on in the same text.
pub proof fn lemma_mpot_pop_elem(g: G, st0: Seq<XF>, st1: Seq<XF>, q: int)
    requires
        st0.len() >= 2,
        st1 == st0.drop_last(),
        !st0.last().rf,
        st0[st0.len() - 2].ti == st0.last().ti,
    ensures
        mpot(g, st1, q) == mrem(g, st0.last(), q) + maccs(g, st0),
        hpot(g, st1, q) == (hrefs(g, st0.last(), q) && hacc(g, st0)),
{
    assert(st1.last() == st0[st0.len() - 2]);
}

/// **Entering a replacement text**: the frame below waits after its reference.
pub proof fn lemma_mpot_push_ref(g: G, st0: Seq<XF>, q0: int, st1: Seq<XF>, q: int)
    requires
        st0.len() >= 1,
        st1.len() == st0.len() + 1,
        st1.drop_last() == st0.update(st0.len() - 1, XF { q: q0 as usize, ..st0.last() }),
        st1.last().rf,
        0 <= q0 <= usize::MAX,
    ensures
        mpot(g, st1, q) == mrem(g, st1.last(), q) + maccs(g, st0) + mrem(g, st0.last(), q0 + 1),
        hpot(g, st1, q) == (hrefs(g, st1.last(), q) && hacc(g, st0) && hrefs(g, st0.last(), q0 + 1)),
{
    let x1 = st1[st1.len() - 2];
    assert(st1.drop_last().drop_last() =~= st0.drop_last());
    lemma_macc_top(g, st0, st1.drop_last());
    assert(x1 == st1.drop_last().last());
    assert(x1.q == q0);
    assert(mrem(g, x1, q0 + 1) == mrem(g, st0.last(), q0 + 1));
    assert(hrefs(g, x1, q0 + 1) == hrefs(g, st0.last(), q0 + 1));
}

/// **Leaving a replacement text**: the frame below reads on after its reference.
pub proof fn lemma_mpot_pop_ref(g: G, st0: Seq<XF>, st1: Seq<XF>, q: int)
    requires
        st0.len() >= 2,
        st1 == st0.drop_last(),
        st0.last().rf,
    ensures
        mpot(g, st0, q) == mrem(g, st0.last(), q) + maccs(g, st1) + mrem(g, st1.last(), st1.last().q + 1),
        hpot(g, st0, q) ==> hacc(g, st1) && hrefs(g, st1.last(), st1.last().q + 1),
{
    assert(st0[st0.len() - 2] == st1.last());
}


/// A replacement text frame `x2` holds the references of its text, all of them from its start,
/// and weighs at most twelve times the text, 84 and their weight.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_rt_frame(g: G, x2: XF, rt: Seq<u32>)
    requires
        g_ok(g),
        1 <= x2.ti <= g.rw.len(),
        g.rw[x2.ti - 1].ok,
        g.rts[x2.ti - 1] matches Some(r) && r@ == rt,
    ensures
        crate::wpot::ersum(tx(g, x2.ti as int), tev(g, x2.ti as int), 0) == pruvo_xml_spec::interp::refscan::scan(
            false,
            pruvo_xml_spec::interp::refscan::Sc::Content,
            rt,
        ).1,
        pos(g, x2.ti as int, 0) == 0,
        mrem(g, x2, 0) <= 12 * rt.len() + 84 + (KW as int) * msum(
            g.ctx.x,
            pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Content, rt).1,
        ),
{
    hide(msum);
    hide(crate::wpot::ersum);
    hide(pruvo_xml_spec::interp::refscan::scan);
    lemma_mrem_enter(g, x2, rt);
    let ti2 = x2.ti as int;
    assert(tv(g, ti2));
    lemma_text(g, ti2);
    assert(rt_text_ok(g.rw[ti2 - 1], g.rts[ti2 - 1]->Some_0@)) by {
        assert(rtw_ok(g.rw, g.rts));
    }
    assert(tbeg(g, ti2) == 0 && te(g, ti2) == tx(g, ti2).len());
    assert(pos(g, ti2, 0) == 0) by {
        reveal(crate::element::tiles);
    }
    crate::wpot::lemma_tiles_scan(tx(g, ti2), tev(g, ti2), 0, tx(g, ti2).len() as int, 0);
    assert(tx(g, ti2).subrange(0, tx(g, ti2).len() as int) =~= tx(g, ti2));
    crate::wpot::lemma_wrap_refs(rt);
}

/// A reference's event `q0` of frame `x`: its references are the one to its name, which has a
/// measure.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_ref_event(g: G, x: XF, q0: int)
    requires
        g_ok(g),
        tv(g, x.ti as int),
        0 <= q0 < tl(g, x.ti as int),
        hrefs(g, x, q0),
        tev(g, x.ti as int)[q0].kind == crate::element::Kind::Ref,
        pruvo_xml_spec::references::p_entity_ref()(
            tx(g, x.ti as int).subrange(tev(g, x.ti as int)[q0].start as int, tev(g, x.ti as int)[q0].end as int),
        ),
    ensures
        ({
            let name = pruvo_xml_spec::expansion::ref_name(
                tx(g, x.ti as int).subrange(tev(g, x.ti as int)[q0].start as int, tev(g, x.ti as int)[q0].end as int),
            );
            &&& crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q0]) == seq![(false, name)]
            &&& crate::readle::has_meas(g.ctx.x, false, name)
        }),
{
    hide(crate::wpot::ersum);
    hide(crate::readle::has_meas);
    hide(pruvo_xml_spec::references::p_entity_ref);
    hide(crate::element::event_ok);
    hide(crate::element::tags_atts);
    hide(crate::wpot::erefs);
    let ti = x.ti as int;
    let ev = tev(g, ti)[q0];
    let w = tx(g, ti);
    let name = pruvo_xml_spec::expansion::ref_name(w.subrange(ev.start as int, ev.end as int));
    lemma_text(g, ti);
    assert(crate::element::event_ok(w, ev)) by {
        reveal(crate::element::tiles);
    }
    crate::wpot::lemma_event_scan(w, ev);
    assert(crate::wpot::erefs(w, ev) == seq![(false, name)]) by {
        reveal(crate::wpot::erefs);
    }
    lemma_hrefs_step(g, x, q0);
    assert(crate::wpot::erefs(w, ev)[0] == (false, name));
    assert(crate::readle::has_meas(g.ctx.x, crate::wpot::erefs(w, ev)[0].0, crate::wpot::erefs(w, ev)[0].1));
}

/// A reference's event to an entity with replacement text `rt` weighs, with its measure, one, the
/// text and the weight of the text's references, which all have measures.
proof fn lemma_ref_weight(g: G, x: XF, q0: int, rt: Seq<u32>)
    requires
        g_ok(g),
        tv(g, x.ti as int),
        0 <= q0 < tl(g, x.ti as int),
        hrefs(g, x, q0),
        tev(g, x.ti as int)[q0].kind == crate::element::Kind::Ref,
        pruvo_xml_spec::references::p_entity_ref()(
            tx(g, x.ti as int).subrange(tev(g, x.ti as int)[q0].start as int, tev(g, x.ti as int)[q0].end as int),
        ),
        pruvo_xml_spec::expansion::rt_of(
            g.ctx.x,
            pruvo_xml_spec::expansion::ref_name(
                tx(g, x.ti as int).subrange(tev(g, x.ti as int)[q0].start as int, tev(g, x.ti as int)[q0].end as int),
            ),
            rt,
        ),
    ensures
        ({
            let ns = pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Content, rt).1;
            &&& msum(g.ctx.x, crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q0])) == 1 + rt.len() + msum(g.ctx.x, ns)
            &&& forall|i: int| 0 <= i < ns.len() ==> #[trigger] crate::readle::has_meas(g.ctx.x, ns[i].0, ns[i].1)
        }),
{
    let name = pruvo_xml_spec::expansion::ref_name(
        tx(g, x.ti as int).subrange(tev(g, x.ti as int)[q0].start as int, tev(g, x.ti as int)[q0].end as int),
    );
    lemma_ref_event(g, x, q0);
    crate::readle::lemma_mw_rt(g.ctx.x, name, rt);
    crate::readle::lemma_msum_one(g.ctx.x, false, name);
}

/// **Entering a replacement text is paid for**: the reference's event `q0` of frame `x`, to the
/// entity whose replacement text frame `x2` reads, gives up more than that text weighs, with
/// eleven and its characters twice to spare; the text's references have measures.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_mrem_pay(g: G, x: XF, q0: int, x2: XF)
    requires
        g_ok(g),
        tv(g, x.ti as int),
        0 <= q0 < tl(g, x.ti as int),
        hrefs(g, x, q0),
        1 <= x2.ti <= g.rw.len(),
        g.rw[x2.ti - 1].ok,
        g.rts[x2.ti - 1] is Some,
        tev(g, x.ti as int)[q0].kind == crate::element::Kind::Ref,
        pruvo_xml_spec::references::p_entity_ref()(
            tx(g, x.ti as int).subrange(tev(g, x.ti as int)[q0].start as int, tev(g, x.ti as int)[q0].end as int),
        ),
        pruvo_xml_spec::expansion::rt_of(
            g.ctx.x,
            pruvo_xml_spec::expansion::ref_name(
                tx(g, x.ti as int).subrange(tev(g, x.ti as int)[q0].start as int, tev(g, x.ti as int)[q0].end as int),
            ),
            g.rts[x2.ti - 1]->Some_0@,
        ),
    ensures
        mrem(g, x, q0) >= mrem(g, x, q0 + 1) + 2 * (tev(g, x.ti as int)[q0].end - tev(g, x.ti as int)[q0].start) + 11 + mrem(g, x2, 0),
        hrefs(g, x2, 0),
        pos(g, x2.ti as int, 0) == 0,
{
    hide(msum);
    hide(crate::wpot::ersum);
    hide(crate::wpot::erefs);
    hide(pruvo_xml_spec::interp::refscan::scan);
    hide(mrem);
    let rt = g.rts[x2.ti - 1]->Some_0@;
    let ns = pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Content, rt).1;
    lemma_ref_weight(g, x, q0, rt);
    lemma_mrem_step(g, x, q0);
    lemma_rt_frame(g, x2, rt);
    let k = KW as int;
    let r = rt.len() as int;
    let ms = msum(g.ctx.x, ns) as int;
    assert(k * (1 + r + ms) >= 12 * r + 84 + k * ms + 11) by (nonlinear_arith)
        requires
            k == 100,
            r >= 0,
            ms >= 0,
    ;
}


/// Every frame on the stack reads a text.
pub open spec fn tvs(g: G, st: Seq<XF>) -> bool {
    forall|k: int| 0 <= k < st.len() ==> tv(g, #[trigger] st[k].ti as int)
}

/// What the texts below may still take is no less than nothing.
pub proof fn lemma_maccs_nonneg(g: G, st: Seq<XF>)
    requires
        g_ok(g),
        tvs(g, st),
    ensures
        maccs(g, st) >= 0,
    decreases st.len(),
{
    if st.len() > 1 {
        let p = st.drop_last();
        assert forall|k: int| 0 <= k < p.len() implies tv(g, #[trigger] p[k].ti as int) by {
            assert(p[k] == st[k]);
        }
        lemma_maccs_nonneg(g, p);
        let x = st[st.len() - 2];
        assert(tv(g, x.ti as int));
        lemma_mrem_mono(g, x, x.q + 1, x.q + 1);
    }
}

/// What the walk may still take is no less than nothing.
pub proof fn lemma_mpot_nonneg(g: G, st: Seq<XF>, q: int)
    requires
        g_ok(g),
        tvs(g, st),
        st.len() >= 1,
        0 <= q,
    ensures
        mpot(g, st, q) >= 0,
{
    lemma_maccs_nonneg(g, st);
    assert(tv(g, st[st.len() - 1].ti as int));
    lemma_mrem_mono(g, st.last(), q, q);
}

/// **Reading on in one frame** from event `q0` to `q2` gives up the characters read, ten, and the
/// first event's length and its references' weight, which all have measures.
#[verifier::spinoff_prover]
pub proof fn lemma_mrem_adv(g: G, x: XF, q0: int, q2: int)
    requires
        g_ok(g),
        tv(g, x.ti as int),
        0 <= q0 < q2 <= tl(g, x.ti as int),
        hrefs(g, x, q0),
    ensures
        mrem(g, x, q2) + (pos(g, x.ti as int, q2) - pos(g, x.ti as int, q0)) + 10 + (tev(g, x.ti as int)[q0].end - tev(
            g,
            x.ti as int,
        )[q0].start) + msum(g.ctx.x, crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q0])) <= mrem(g, x, q0),
        hrefs(g, x, q2),
        pos(g, x.ti as int, q0 + 1) - pos(g, x.ti as int, q0) == tev(g, x.ti as int)[q0].end - tev(g, x.ti as int)[q0].start,
        pos(g, x.ti as int, q0 + 1) <= pos(g, x.ti as int, q2),
        forall|i: int|
            0 <= i < crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q0]).len() ==> #[trigger] crate::readle::has_meas(
                g.ctx.x,
                crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q0])[i].0,
                crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q0])[i].1,
            ),
{
    let ti = x.ti as int;
    lemma_text(g, ti);
    lemma_mrem_ev(g, x, q0, q2);
    lemma_mrem_step(g, x, q0);
    lemma_ps_mono(tx(g, ti), tev(g, ti), tbeg(g, ti), te(g, ti), q0 + 1, q2);
    lemma_hrefs_step(g, x, q0);
    lemma_hrefs_mono(g, x, q0 + 1, q2);
    let m = msum(g.ctx.x, crate::wpot::erefs(tx(g, ti), tev(g, ti)[q0])) as int;
    assert((KW as int) * m >= m) by (nonlinear_arith)
        requires
            m >= 0,
    ;
}

/// **Leaving a replacement text** at its last event `q0`, then reading on below from after the
/// reference, `q1`, to `q2`, gives up the event's length, the characters read below, and ten.
#[verifier::spinoff_prover]
pub proof fn lemma_mstep_pop_ref(g: G, st0: Seq<XF>, q0: int, st1: Seq<XF>, q1: int, q2: int)
    requires
        g_ok(g),
        st0.len() >= 2,
        st1 == st0.drop_last(),
        st0.last().rf,
        tv(g, st0.last().ti as int),
        tv(g, st1.last().ti as int),
        0 <= q0 < tl(g, st0.last().ti as int),
        q1 == st1.last().q + 1,
        q1 <= q2 <= tl(g, st1.last().ti as int),
        hpot(g, st0, q0),
    ensures
        mpot(g, st1, q2) + (tev(g, st0.last().ti as int)[q0].end - tev(g, st0.last().ti as int)[q0].start) + (pos(
            g,
            st1.last().ti as int,
            q2,
        ) - pos(g, st1.last().ti as int, q1)) + 10 <= mpot(g, st0, q0),
        hpot(g, st1, q2),
{
    hide(mrem);
    hide(maccs);
    hide(hrefs);
    hide(hacc);
    hide(msum);
    hide(crate::wpot::erefs);
    hide(g_ok);
    hide(tv);
    let x = st0.last();
    let y = st1.last();
    let el = tev(g, x.ti as int)[q0].end - tev(g, x.ti as int)[q0].start;
    let m = msum(g.ctx.x, crate::wpot::erefs(tx(g, x.ti as int), tev(g, x.ti as int)[q0])) as int;
    lemma_mpot_pop_ref(g, st0, st1, q0);
    assert(mpot(g, st0, q0) == mrem(g, x, q0) + maccs(g, st1) + mrem(g, y, q1));
    lemma_mrem_step(g, x, q0);
    assert(mrem(g, x, q0) == mrem(g, x, q0 + 1) + 2 * el + 10 + (KW as int) * m);
    lemma_mrem_mono(g, x, q0 + 1, q0 + 1);
    lemma_mrem_dec(g, y, q1, q2);
    assert(mrem(g, y, q1) >= mrem(g, y, q2) + 2 * (pos(g, y.ti as int, q2) - pos(g, y.ti as int, q1)));
    lemma_hrefs_mono(g, y, q1, q2);
    assert(mpot(g, st1, q2) == mrem(g, y, q2) + maccs(g, st1));
    assert(pos(g, y.ti as int, q1) <= pos(g, y.ti as int, q2) && pos(g, x.ti as int, q0) <= pos(g, x.ti as int, q0 + 1)) by {
        reveal(g_ok);
        reveal(tv);
        lemma_text(g, y.ti as int);
        lemma_text(g, x.ti as int);
        lemma_ps_mono(tx(g, y.ti as int), tev(g, y.ti as int), tbeg(g, y.ti as int), te(g, y.ti as int), q1, q2);
        lemma_ps_mono(tx(g, x.ti as int), tev(g, x.ti as int), tbeg(g, x.ti as int), te(g, x.ti as int), q0, q0 + 1);
    }
    assert((KW as int) * m >= 0) by (nonlinear_arith)
        requires
            m >= 0,
    ;
}

/// **Entering a replacement text** at the reference's event `q0`, then reading it to `q2`, gives
/// up the event's length, the characters read in the text after its first three, and fourteen.
#[verifier::spinoff_prover]
pub proof fn lemma_mstep_push_ref(g: G, st0: Seq<XF>, q0: int, st1: Seq<XF>, q2: int)
    requires
        g_ok(g),
        st0.len() >= 1,
        st1.len() == st0.len() + 1,
        st1.drop_last() == st0.update(st0.len() - 1, XF { q: q0 as usize, ..st0.last() }),
        st1.last().rf,
        tv(g, st0.last().ti as int),
        1 <= st1.last().ti <= g.rw.len(),
        g.rw[st1.last().ti - 1].ok,
        g.rts[st1.last().ti - 1] is Some,
        0 <= q0 < tl(g, st0.last().ti as int),
        q0 <= usize::MAX,
        0 <= q2 <= tl(g, st1.last().ti as int),
        hpot(g, st0, q0),
        tev(g, st0.last().ti as int)[q0].kind == crate::element::Kind::Ref,
        pruvo_xml_spec::references::p_entity_ref()(
            tx(g, st0.last().ti as int).subrange(
                tev(g, st0.last().ti as int)[q0].start as int,
                tev(g, st0.last().ti as int)[q0].end as int,
            ),
        ),
        pruvo_xml_spec::expansion::rt_of(
            g.ctx.x,
            pruvo_xml_spec::expansion::ref_name(
                tx(g, st0.last().ti as int).subrange(
                    tev(g, st0.last().ti as int)[q0].start as int,
                    tev(g, st0.last().ti as int)[q0].end as int,
                ),
            ),
            g.rts[st1.last().ti - 1]->Some_0@,
        ),
    ensures
        mpot(g, st1, q2) + (tev(g, st0.last().ti as int)[q0].end - tev(g, st0.last().ti as int)[q0].start) + (pos(
            g,
            st1.last().ti as int,
            q2,
        ) - 3) + 14 <= mpot(g, st0, q0),
        hpot(g, st1, q2),
{
    let x = st0.last();
    let x2 = st1.last();
    lemma_mpot_push_ref(g, st0, q0, st1, q2);
    lemma_mrem_pay(g, x, q0, x2);
    assert(tv(g, x2.ti as int));
    lemma_mrem_dec(g, x2, 0, q2);
    lemma_hrefs_mono(g, x2, 0, q2);
    lemma_hrefs_step(g, x, q0);
}


/// The document element's frame, as far as the potential reads it.
pub open spec fn x00() -> XF {
    XF { ti: 0, q: 0, rf: false, pl: 0, f: 0 }
}

/// The document element's references all have measures.
pub open spec fn hroot(g: G) -> bool {
    hrefs(g, x00(), 0)
}

/// What the walk of the document element may take, by measures.
pub open spec fn mroot(g: G) -> int {
    mrem(g, x00(), 0)
}

/// **The walk's bound**: `pwalk::rate` per unit of work and twice `ptag::tag_rate` per unit of a
/// tag's characters and references' weight, within the potential at the start, and 39 per unit of
/// the output's attribute weight `s`.
pub open spec fn walk_bound(g: G, k: nat, kn: nat, s: int) -> int {
    (crate::pwalk::rate(kn) + 2 * crate::ptag::tag_rate(k, kn)) * (mroot(g) + 7) + 39 * s
}

/// The potential reads a frame's text only.
pub proof fn lemma_same_ti(g: G, x: XF, y: XF, q: int)
    requires
        x.ti == y.ti,
    ensures
        mrem(g, x, q) == mrem(g, y, q),
        hrefs(g, x, q) == hrefs(g, y, q),
{
}

/// Every frame of the walk reads a text.
pub proof fn lemma_tvs(g: G, st: Seq<XF>, fr: Seq<Fr>)
    requires
        wbase(g, st, fr),
    ensures
        tvs(g, st),
{
    assert forall|k: int| 0 <= k < st.len() implies tv(g, #[trigger] st[k].ti as int) by {
        assert(fr_self(g, fr[k], st[k]));
    }
}

/// **Within the walk's bound**: a cost within `rt` per unit of work `w` and a tag cost `tw`
/// within twice `r` per unit of `tn` and 39 per unit of `s`, `w + tn` within the potential.
pub proof fn lemma_within_bound(rt: int, r: int, cost: int, w: int, tw: int, tn: int, m0: int, s: int)
    requires
        rt >= 0,
        r >= 0,
        w >= 0,
        tn >= 0,
        cost <= rt * w + tw,
        tw <= 2 * r * tn + 39 * s,
        w + tn <= m0 + 7,
    ensures
        cost <= (rt + 2 * r) * (m0 + 7) + 39 * s,
{
    assert(rt * w + 2 * r * tn <= (rt + 2 * r) * (m0 + 7)) by (nonlinear_arith)
        requires
            rt >= 0,
            r >= 0,
            w >= 0,
            tn >= 0,
            w + tn <= m0 + 7,
    ;
}

/// **The step accounting**: a step's work `wi` and tag work `tni`, paid by the potential, and its
/// tag cost `tci` within `r` per unit of `tni` and 39 per unit `dw` of output weight, keep the
/// walk within the potential.
pub proof fn lemma_acc(r: int, work: int, twn: int, tw: int, p0: int, m0: int, s0: int, wi: int, tni: int, tci: int, p1: int, s1: int)
    requires
        r >= 0,
        work + twn + p0 <= m0 + 6,
        tw <= 2 * r * twn + 39 * s0,
        wi + tni + p1 <= p0,
        tci <= 2 * r * tni + 39 * (s1 - s0),
    ensures
        (work + wi) + (twn + tni) + p1 <= m0 + 6,
        tw + tci <= 2 * r * (twn + tni) + 39 * s1,
{
    assert(2 * r * twn + 2 * r * tni == 2 * r * (twn + tni)) by (nonlinear_arith);
}


/// **What the walk of the document element may take** is at most twelve per character of the
/// document and `KW` per unit of the weight of the element's references.
#[verifier::spinoff_prover]
pub proof fn lemma_mroot_le(g: G)
    requires
        g_ok(g),
    ensures
        crate::wpot::ersum(g.t, g.evs0, 0) == pruvo_xml_spec::interp::refscan::scan(
            false,
            pruvo_xml_spec::interp::refscan::Sc::Content,
            g.t.subrange(g.i0, g.e0),
        ).1,
        mroot(g) <= 12 * g.t.len() + (KW as int) * msum(g.ctx.x, crate::wpot::ersum(g.t, g.evs0, 0)),
{
    hide(msum);
    hide(crate::wpot::ersum);
    hide(pruvo_xml_spec::interp::refscan::scan);
    assert(tv(g, 0));
    lemma_text(g, 0);
    assert(tx(g, 0) == g.t && tev(g, 0) == g.evs0 && tbeg(g, 0) == g.i0 && te(g, 0) == g.e0);
    crate::wpot::lemma_tiles_scan(g.t, g.evs0, g.i0, g.e0, 0);
    assert(ps(g.evs0, 0, g.e0) == g.i0) by {
        reveal(crate::element::tiles);
    }
    lemma_ev_le_len(g.t, g.evs0, g.i0, g.e0, 0);
    assert(pos(g, 0, 0) == g.i0);
}

} // verus!
