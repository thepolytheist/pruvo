//! **The tree walk** (decision 0018, step 6: the tree; `tree::doc_tree`): the document element's
//! events, and those of the replacement texts its references read, walked once each time they
//! are read, into the events of one element node (`interp::content::ser_node`), proven to be a
//! trace of `tree::tree_element_at` at the depth of references the walk is given. Elements and
//! references nest on an explicit stack (`pframe`), each step one of `pstep`, `ptag` or `pref`.

use crate::atts::Att;
use crate::element::{Event, Kind};
#[cfg(verus_only)]
use crate::element::{event_ok, kind_lang, tags_atts, tiles};
use crate::pframe::*;
use crate::pref::RefR;
use crate::pstep::*;
#[cfg(verus_only)]
use crate::ptree::run_ok;
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::ref_name;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::attxs;
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::{evs as evv, ser_list};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::ser_node;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treel::tree_item_l;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_char_ref, p_entity_ref};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use pruvo_xml_spec::tree::RawElement;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::*;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawAttribute, RawNode, TreeCtx};
use vstd::prelude::*;

verus! {

/// The walk's rate: what a step may cost per unit of work, with `kn` names bound.
pub open spec fn rate(kn: nat) -> nat {
    clog(kn) + 60
}

/// The document element's frame, from its start tag.
pub open spec fn root_frame(g: G, ev: Event, n: Seq<u32>, ats: Seq<RawAttribute>, hi: int) -> Fr {
    Fr {
        ti: 0,
        rf: false,
        f: g.f0,
        dd: (g.evs0.len() - 1) as nat,
        lo: ev.end as int,
        j0: ev.end as int,
        i: ev.end as int,
        o0: Seq::empty(),
        os: Seq::empty(),
        a: g.i0,
        n,
        ats,
        nm: Seq::empty(),
        r: Seq::empty(),
        rpre: seq![TEvent::Start(n, ats)],
        racc: Seq::empty(),
        hi,
        ke: g.e0,
    }
}

/// The walk begins with the document element's frame.
#[verifier::spinoff_prover]
proof fn lemma_root(g: G, out: Seq<EventX>, n: Seq<u32>, ats: Seq<RawAttribute>, x: XF, hi: int)
    requires
        g_ok(g),
        g.evs0[0].kind == Kind::STag,
        tag_attributes(g.ctx, g.t.subrange(g.i0, g.evs0[0].end as int), n, ats),
        x == (XF { ti: 0, q: 0, rf: false, pl: 1, f: x.f }),
        x.f == g.f0,
        run_ok(out, seq![TEvent::Start(n, ats)], Seq::empty()),
    ensures
        ({
            let b = root_frame(g, g.evs0[0], n, ats, hi);
            &&& wbase(g, seq![x], seq![b])
            &&& b.i == pos(g, 0, 1)
            &&& b.dd >= g.evs0.len() - 1
            &&& run_ok(out, b.rpre, run(b))
            &&& 1 <= tev(g, 0).len()
        }),
{
    hide(tags_atts);
    hide(tag_attributes);
    hide(in_t_star);
    hide(run_ok);
    let ev = g.evs0[0];
    let b = root_frame(g, ev, n, ats, hi);
    lemma_text(g, 0);
    lemma_ps_next(g.t, g.evs0, g.i0, g.e0, 0);
    assert(event_ok(g.t, ev)) by {
        reveal(tiles);
    }
    assert(kind_lang(ev.kind) == p_stag());
    assert(ev.start == g.i0) by {
        reveal(tiles);
    }
    assert(g.t.subrange(b.lo, b.j0).len() == 0);
    assert(in_t_star(tree_item_l(ecf(g.ctx, b.f), elf(g.ctx, b.f, b.dd)), g.t.subrange(b.j0, b.i), b.os)) by {
        reveal(in_t_star);
    }
    assert(fr_self(g, b, x));
    let s1 = seq![x];
    let f1 = seq![b];
    assert(f1[0] == b && s1[0] == x);
    assert(run(b) =~= Seq::<RawNode>::empty());
}

/// The walk's end: the document element closed, its one node in the buffer.
#[verifier::spinoff_prover]
proof fn lemma_finish(g: G, out0: Seq<EventX>, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        winv(g, out0, st, fr, q),
        fr.len() == 1,
        q + 1 == g.evs0.len(),
        g.evs0[q].kind == Kind::ETag,
        run_ok(
            out,
            Seq::empty(),
            seq![RawNode::Element(RawElement { name: fr[0].n, attributes: fr[0].ats, children: merge_text(fr[0].o0 + fr[0].os) })],
        ),
    ensures
        elf(g.ctx, g.f0, fr[0].dd + 1)(
            g.t.subrange(g.i0, g.e0),
            seq![RawNode::Element(RawElement { name: fr[0].n, attributes: fr[0].ats, children: merge_text(fr[0].o0 + fr[0].os) })],
        ),
        evv(out) == ser_node(RawNode::Element(RawElement { name: fr[0].n, attributes: fr[0].ats, children: merge_text(fr[0].o0 + fr[0].os) })),
{
    hide(wbase);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(tag_attributes);
    let b = fr[0];
    assert(fr.last() == b);
    lemma_winv(g, out0, st, fr, q);
    assert(bottom(g, b)) by {
        reveal(wbase);
    }
    lemma_cur(g, out0, st, fr, q);
    let ev = g.evs0[q];
    assert(ev.end == g.e0) by {
        reveal(tiles);
        assert(g.evs0.last() == ev);
    }
    assert(kind_lang(ev.kind) == p_etag());
    let ec = ecf(g.ctx, b.f);
    crate::ptrace::lemma_cs_done(ec, elf(g.ctx, b.f, b.dd), g.t, b.lo, b.j0, b.i, b.o0, b.os);
    assert(elf(g.ctx, b.f, b.dd) == tree_element_at(g.ctx, ec, ((b.dd + 1) - 1) as nat));
    crate::ptrace::lemma_el_full(g.ctx, ec, b.dd + 1, g.t, b.a, b.lo, b.i, ev.end as int, b.n, b.ats, b.o0 + b.os);
    let x = RawNode::Element(RawElement { name: b.n, attributes: b.ats, children: merge_text(b.o0 + b.os) });
    pruvo_xml_spec::interp::build::lemma_mt_one(x);
    pruvo_xml_spec::interp::build::lemma_ser_one(x);
    assert(Seq::<TEvent>::empty() + ser_list(merge_text(seq![x])) =~= ser_list(seq![x])) by {
        reveal(run_ok);
    }
    reveal(run_ok);
}

/// Before the document element closes: the buffer as `close_element` needs it.
proof fn lemma_finish_pre(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        winv(g, out, st, fr, q),
        fr.len() == 1,
    ensures
        run_ok(
            out,
            Seq::<TEvent>::empty() + ser_list(merge_text(Seq::<RawNode>::empty())) + seq![TEvent::Start(fr[0].n, fr[0].ats)],
            fr[0].o0 + fr[0].os,
        ),
        fr[0].ti == 0,
        !fr[0].rf,
{
    hide(g_ok);
    hide(run_ok);
    lemma_winv(g, out, st, fr, q);
    let b = fr[0];
    assert(fr.last() == b);
    assert(bottom(g, b)) by {
        reveal(wbase);
    }
    assert(merge_text(Seq::<RawNode>::empty()) =~= Seq::<RawNode>::empty());
    assert(ser_list(Seq::<RawNode>::empty()) =~= Seq::<TEvent>::empty());
    assert(Seq::<TEvent>::empty() + ser_list(merge_text(Seq::<RawNode>::empty())) + seq![TEvent::Start(b.n, b.ats)] =~= b.rpre);
    assert(run(b) =~= b.o0 + b.os);
}

/// Costs add up: `c <= rt * w + t` and `c2 <= rt * w2 + t2` give the sum's.
proof fn lemma_add(rt: nat, c: nat, w: nat, t: nat, c2: nat, w2: nat, t2: nat)
    requires
        c <= rt * w + t,
        c2 <= rt * w2 + t2,
    ensures
        c + c2 <= rt * (w + w2) + (t + t2),
{
    assert(rt * (w + w2) == rt * w + rt * w2) by (nonlinear_arith);
}

/// A step's cost within the rate: `c <= a * u + b` for `a <= rt` and `b <= rt * (u + 1)`... in
/// the simple form the steps need: `c <= m * u + t` with `m <= rt`.
proof fn lemma_within(rt: nat, m: nat, c: nat, u: nat, t: nat)
    requires
        c <= m * u + t,
        m <= rt,
    ensures
        c <= rt * u + t,
{
    assert(m * u <= rt * u) by (nonlinear_arith)
        requires
            m <= rt,
    ;
}

// --- The walk ends ----------------------------------------------------------------------------------

/// The number of events of text `ti`.
pub open spec fn tl(g: G, ti: int) -> nat {
    tev(g, ti).len()
}

/// The events of the first `n` replacement texts, in all.
pub open spec fn lsum(g: G, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        lsum(g, n - 1) + tl(g, n)
    }
}

/// What an event at depth of references `f` may still take: one step, and, for a reference, the
/// steps of any replacement text at depth `f - 1`.
pub open spec fn ew(g: G, f: nat) -> nat
    decreases f,
{
    if f == 0 {
        1
    } else {
        3 + lsum(g, g.rw.len() as int) * ew(g, (f - 1) as nat)
    }
}

/// What the frame `x`'s text may still take from event `q`.
pub open spec fn rem(g: G, x: XF, q: int) -> nat {
    if q < tl(g, x.ti as int) {
        ((tl(g, x.ti as int) - q) * ew(g, x.f as nat)) as nat
    } else {
        0
    }
}

/// What the texts below the references on the stack `st` may still take, each from after its
/// reference.
pub open spec fn accs(g: G, st: Seq<XF>) -> nat
    decreases st.len(),
{
    if st.len() <= 1 {
        0
    } else {
        accs(g, st.drop_last()) + if st.last().rf {
            rem(g, st[st.len() - 2], st[st.len() - 2].q + 1)
        } else {
            0
        }
    }
}

/// **What the walk may still take** with the stack `st`, its top read to event `q`: it falls with
/// every step, so the walk ends.
pub open spec fn pot(g: G, st: Seq<XF>, q: int) -> nat {
    rem(g, st.last(), q) + accs(g, st)
}

/// Reading on in the same frame takes less.
proof fn lemma_rem_less(g: G, x: XF, q: int, q2: int)
    requires
        0 <= q < q2,
        q < tl(g, x.ti as int),
    ensures
        rem(g, x, q2) < rem(g, x, q),
        rem(g, x, q) == ew(g, x.f as nat) + rem(g, x, q + 1),
{
    let e = ew(g, x.f as nat);
    let l = tl(g, x.ti as int) as int;
    assert(e >= 1) by {
        reveal_with_fuel(ew, 1);
    }
    assert((l - q) * e == e + (l - q - 1) * e) by (nonlinear_arith);
    assert(rem(g, x, q) == (l - q) * e);
    if q + 1 < l {
        assert((l - q - 1) * e >= 0) by (nonlinear_arith)
            requires
                q + 1 < l,
                e >= 1,
        ;
        assert(rem(g, x, q + 1) == (l - q - 1) * e);
    } else {
        assert(rem(g, x, q + 1) == 0);
        assert(l - q == 1);
        assert((l - q) * e == e) by (nonlinear_arith)
            requires
                l - q == 1,
        ;
    }
    if q2 < l {
        assert((l - q2) * e < (l - q) * e) by (nonlinear_arith)
            requires
                q < q2,
                e >= 1,
        ;
    }
}

/// `accs` reads the top frame's flag only.
proof fn lemma_accs_top(g: G, st: Seq<XF>, st2: Seq<XF>)
    requires
        st.len() >= 1,
        st2.len() == st.len(),
        st2.drop_last() == st.drop_last(),
        st2.last().rf == st.last().rf,
    ensures
        accs(g, st2) == accs(g, st),
{
    if st.len() > 1 {
        assert(st2[st.len() - 2] == st2.drop_last()[st.len() - 2]);
        assert(st[st.len() - 2] == st.drop_last()[st.len() - 2]);
    }
}

/// Reading on takes no more.
proof fn lemma_rem_mono(g: G, x: XF, q: int, q2: int)
    requires
        0 <= q <= q2,
    ensures
        rem(g, x, q2) <= rem(g, x, q),
{
    if q < q2 && q < tl(g, x.ti as int) {
        lemma_rem_less(g, x, q, q2);
    }
}

/// An element's frame reads the text of the frame below at the same depth.
proof fn lemma_elem_below(g: G, st: Seq<XF>, fr: Seq<Fr>)
    requires
        wbase(g, st, fr),
        fr.len() >= 2,
        !fr.last().rf,
    ensures
        st[st.len() - 2].ti == st.last().ti,
        st[st.len() - 2].f == st.last().f,
        !st.last().rf,
{
    reveal(wbase);
    let k = fr.len() - 2;
    assert(fr_link(g, fr[k], st[k], fr[k + 1]));
    assert(fr_self(g, fr[k], st[k]));
    assert(fr_self(g, fr[k + 1], st[k + 1]));
    assert(fr[k + 1] == fr.last());
}

/// A text has no more events than all of them.
proof fn lemma_lsum(g: G, j: int, n: int)
    requires
        1 <= j <= n,
    ensures
        tl(g, j) <= lsum(g, n),
    decreases n,
{
    if j < n {
        lemma_lsum(g, j, n - 1);
    }
}

/// Entering a replacement text takes less than the reference's event.
proof fn lemma_rem_enter(g: G, x: XF, x2: XF, q2: int)
    requires
        0 <= q2,
        x.f >= 1,
        x2.f + 1 == x.f,
        1 <= x2.ti <= g.rw.len(),
    ensures
        rem(g, x2, q2) < ew(g, x.f as nat),
{
    let e1 = ew(g, x2.f as nat);
    let ll = lsum(g, g.rw.len() as int);
    let l2 = tl(g, x2.ti as int);
    lemma_lsum(g, x2.ti as int, g.rw.len() as int);
    assert(ew(g, x.f as nat) == 3 + ll * e1);
    if q2 < l2 {
        assert((l2 - q2) * e1 <= ll * e1) by (nonlinear_arith)
            requires
                0 <= l2 - q2 <= l2 <= ll,
                e1 >= 0,
        ;
    }
}

/// A step in the same frame takes less.
proof fn lemma_pot_same(g: G, st: Seq<XF>, q0: int, q: int)
    requires
        0 <= q0 < q,
        q0 < tl(g, st.last().ti as int),
    ensures
        pot(g, st, q) < pot(g, st, q0),
{
    lemma_rem_less(g, st.last(), q0, q);
}

/// Leaving a replacement text takes less.
proof fn lemma_pot_pop_ref(g: G, st0: Seq<XF>, q0: int, st1: Seq<XF>, q: int)
    requires
        st0.len() >= 2,
        st1 == st0.drop_last(),
        st0.last().rf,
        0 <= q0 < tl(g, st0.last().ti as int),
        q >= st1.last().q + 1,
    ensures
        pot(g, st1, q) < pot(g, st0, q0),
{
    assert(st0[st0.len() - 2] == st1.last());
    assert(accs(g, st0) == accs(g, st1) + rem(g, st1.last(), st1.last().q + 1));
    lemma_rem_mono(g, st1.last(), st1.last().q + 1, q);
    lemma_rem_less(g, st0.last(), q0, q0 + 1);
}

/// Leaving an element takes less.
proof fn lemma_pot_pop_elem(g: G, st0: Seq<XF>, q0: int, st1: Seq<XF>, q: int)
    requires
        st0.len() >= 2,
        st1 == st0.drop_last(),
        !st0.last().rf,
        st0[st0.len() - 2].ti == st0.last().ti,
        st0[st0.len() - 2].f == st0.last().f,
        0 <= q0 < q,
        q0 < tl(g, st0.last().ti as int),
    ensures
        pot(g, st1, q) < pot(g, st0, q0),
{
    assert(st1.last() == st0[st0.len() - 2]);
    assert(accs(g, st0) == accs(g, st1));
    lemma_rem_less(g, st0.last(), q0, q);
    assert(rem(g, st1.last(), q) == rem(g, st0.last(), q));
}

/// Entering an element takes less.
proof fn lemma_pot_push_elem(g: G, st0: Seq<XF>, q0: int, st1: Seq<XF>, q: int)
    requires
        st0.len() >= 1,
        st1.len() == st0.len() + 1,
        st1.drop_last() == st0.update(st0.len() - 1, XF { q: q0 as usize, ..st0.last() }),
        !st1.last().rf,
        st1.last().ti == st0.last().ti,
        st1.last().f == st0.last().f,
        0 <= q0 < q,
        q0 < tl(g, st0.last().ti as int),
    ensures
        pot(g, st1, q) < pot(g, st0, q0),
{
    assert(st1.drop_last().drop_last() =~= st0.drop_last());
    lemma_accs_top(g, st0, st1.drop_last());
    assert(accs(g, st1) == accs(g, st1.drop_last()));
    lemma_rem_less(g, st0.last(), q0, q);
    assert(rem(g, st1.last(), q) == rem(g, st0.last(), q));
}

/// Entering a replacement text takes less.
proof fn lemma_pot_push_ref(g: G, st0: Seq<XF>, q0: int, st1: Seq<XF>, q: int)
    requires
        st0.len() >= 1,
        st1.len() == st0.len() + 1,
        st1.drop_last() == st0.update(st0.len() - 1, XF { q: q0 as usize, ..st0.last() }),
        st1.last().rf,
        1 <= st1.last().ti <= g.rw.len(),
        st1.last().f + 1 == st0.last().f,
        0 <= q0 < tl(g, st0.last().ti as int),
        q0 <= usize::MAX,
        0 <= q,
    ensures
        pot(g, st1, q) < pot(g, st0, q0),
{
    let x1 = st1[st1.len() - 2];
    assert(st1.drop_last().drop_last() =~= st0.drop_last());
    lemma_accs_top(g, st0, st1.drop_last());
    assert(x1 == st1.drop_last().last());
    assert(accs(g, st1) == accs(g, st1.drop_last()) + rem(g, x1, x1.q + 1));
    assert(x1.q == q0);
    assert(rem(g, x1, q0 + 1) == rem(g, st0.last(), q0 + 1));
    lemma_rem_less(g, st0.last(), q0, q0 + 1);
    lemma_rem_enter(g, st0.last(), st1.last(), q);
}

/// The result of the walk: an element node and its events.
pub struct Walked {
    pub out: Option<(Vec<EventX>, Ghost<RawElement>)>,
}

/// **The tree walk** of the document element, references read at most `f0` deep. `Some` holds the events of the element node `e` that the document element reads
/// as (`tree::tree_element_at`, at some depth of elements). Its cost is at most `rate` per unit of
/// `work` (the events it reads, each time it reads them, with their lengths) plus what the start
/// tags' attributes cost (`tw`, `ptag::tag_cost`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
#[allow(unused_variables)]
pub fn tree_walk(
    t: &[u32],
    evs0: &[Event],
    atts0: &[Att],
    rw: &[RtW],
    tb: &Tabs,
    f0: usize,
    Ghost(g): Ghost<G>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(kp): Ghost<Seq<(int, int)>>,
    Ghost(k): Ghost<nat>,
) -> (r: (Walked, Ghost<nat>, Ghost<nat>, Ghost<nat>))
    requires
        wctx(g, t@, evs0@, atts0@, rw@, tb, bs, kp, k),
        g_ok(g),
        g.f0 == f0,
    ensures
        r.0.out matches Some(p) ==> evv(p.0@) == ser_node(RawNode::Element(p.1@)) && exists|d: nat|
            #[trigger] elf(g.ctx, g.f0, d)(g.t.subrange(g.i0, g.e0), seq![RawNode::Element(p.1@)]),
        r.1@ <= rate(tb.nl.v@.len() as nat) * r.2@ + r.3@,
        crate::pcomp::tree_hyp(g) ==> r.0.out is Some,
        r.0.out is Some && crate::mpot::hroot(g) ==> r.1@ <= crate::mpot::walk_bound(
            g,
            k,
            tb.nl.v@.len() as nat,
            crate::ptree::svw(evv(r.0.out->Some_0.0@)) as int,
        ),
{
    hide(winv);
    hide(wbase);
    hide(wmid);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(tag_attributes);
    hide(run_ok);
    hide(tabs_ok);
    hide(pot);
    hide(rem);
    hide(accs);
    hide(ew);
    hide(crate::mpot::mrem);
    hide(crate::mpot::hrefs);
    hide(crate::readle::msum);
    hide(crate::wpot::erefs);
    let ghost kn = tb.nl.v@.len() as nat;
    let ghost rt = rate(kn);
    let ghost hyp = crate::pcomp::tree_hyp(g);
    let ghost hr = crate::mpot::hroot(g);
    let ghost rr: int = crate::ptag::tag_rate(k, kn);
    let ghost m0: int = crate::mpot::mroot(g);
    let ghost x0g = crate::mpot::x00();
    let ghost mut hre: int = 0;
    proof {
        if hyp {
            hre = crate::pcomp::lemma_root_ok(g);
        }
        lemma_text(g, 0);
        assert(event_ok(g.t, g.evs0[0])) by {
            reveal(tiles);
        }
        assert(g.evs0[0].start == g.i0) by {
            reveal(tiles);
        }
        assert(rt >= 60);
    }
    let ev0 = evs0[0];
    let mut out: Vec<EventX> = Vec::new();
    match ev0.kind {
        Kind::STag | Kind::EmptyTag => {},
        _ => {
            proof {
                assert(1 <= rt * 1 + 0) by (nonlinear_arith)
                    requires
                        rt >= 60,
                ;
            }
            return (Walked { out: None }, Ghost(1), Ghost(1), Ghost(0));
        },
    }
    let (tn, Ghost(c1), Ghost(tc1)) = crate::ptag::tag_node(t, evs0, atts0, 0, tb, Ghost(g.ctx), Ghost(bs), Ghost(kp), Ghost(k));
    let ghost l0: nat = (ev0.end - ev0.start) as nat;
    let ghost w0: nat = l0 + 5;
    let ghost em: int = crate::readle::msum(g.ctx.x, crate::wpot::erefs(g.t, g.evs0[0])) as int;
    let ghost adw: int = if tn is Some {
        crate::tagdflt::alen(tn->Some_0.1@) + tn->Some_0.1@.len()
    } else {
        0
    };
    proof {
        assert(c1 + 3 <= 60 * w0 + tc1);
        lemma_within(rt, 60, c1 + 3, w0, tc1);
        if hr {
            assert(tx(g, 0) == g.t && tev(g, 0) == g.evs0);
            assert(g.evs0[0] == ev0);
            crate::mpot::lemma_mrem_adv(g, x0g, 0, 1);
            crate::mpot::lemma_mrem_mono(g, x0g, 1, 1);
            if tn is Some {
                crate::ptag::lemma_tag_paid_le(g.ctx.x, t@, evs0@[0], k, kn, tc1, tn);
            }
        }
    }
    let (n, a) = match tn {
        None => {
            proof {
                if hyp {
                    let tg = g.t.subrange(g.i0, ev0.end as int);
                    assert(exists|n: Seq<u32>, a: Seq<RawAttribute>| #[trigger] pruvo_xml_spec::interp::attrs::tag_attributes_l(g.ctx, g.fa, tg, n, a)) by {
                        if ev0.kind == Kind::EmptyTag {
                            assert(ev0.end == g.e0) by {
                                reveal(tiles);
                                assert(g.evs0.last() == ev0);
                            }
                        }
                    }
                    let (n, a) = choose|n: Seq<u32>, a: Seq<RawAttribute>| #[trigger] pruvo_xml_spec::interp::attrs::tag_attributes_l(g.ctx, g.fa, tg, n, a);
                    pruvo_xml_spec::interp::treel::lemma_ta_l_sub(g.ctx, g.fa, tg, n, a);
                }
            }
            return (Walked { out: None }, Ghost(c1 + 1), Ghost(w0), Ghost(tc1));
        },
        Some(p) => p,
    };
    let ghost nn = n@;
    let ghost ats = attxs(a@);
    proof {
        assert(merge_text(Seq::<RawNode>::empty()) =~= Seq::<RawNode>::empty());
        assert(ser_list(Seq::<RawNode>::empty()) =~= Seq::<TEvent>::empty());
        assert(run_ok(out@, Seq::empty(), Seq::empty())) by {
            reveal(run_ok);
            assert(evv(out@) =~= Seq::<TEvent>::empty() + ser_list(merge_text(Seq::<RawNode>::empty())));
        }
    }
    crate::ptree::open_element(&mut out, n, a, Ghost(Seq::empty()), Ghost(Seq::empty()));
    proof {
        assert(Seq::<TEvent>::empty() + ser_list(merge_text(Seq::<RawNode>::empty())) + seq![TEvent::Start(nn, ats)] =~= seq![
            TEvent::Start(nn, ats),
        ]);
    }
    if matches!(ev0.kind, Kind::EmptyTag) {
        if evs0.len() != 1 {
            return (Walked { out: None }, Ghost(c1 + 2), Ghost(w0), Ghost(tc1));
        }
        crate::ptree::close_element(&mut out, Ghost(Seq::empty()), Ghost(Seq::empty()), Ghost(nn), Ghost(ats), Ghost(Seq::empty()));
        let ghost e = RawElement { name: nn, attributes: ats, children: merge_text(Seq::<RawNode>::empty()) };
        let ghost x = RawNode::Element(e);
        proof {
            assert(kind_lang(ev0.kind) == p_empty_elem_tag());
            assert(ev0.end == g.e0) by {
                reveal(tiles);
                assert(g.evs0.last() == ev0);
            }
            crate::ptrace::lemma_el_empty(g.ctx, ecf(g.ctx, g.f0), 1, g.t, g.i0, g.e0, nn, ats);
            assert(elf(g.ctx, g.f0, 1)(g.t.subrange(g.i0, g.e0), seq![x]));
            pruvo_xml_spec::interp::build::lemma_mt_one(x);
            pruvo_xml_spec::interp::build::lemma_ser_one(x);
            assert(evv(out@) == ser_node(x)) by {
                reveal(run_ok);
                assert(Seq::<RawNode>::empty().push(x) =~= seq![x]);
                assert(Seq::<TEvent>::empty() + ser_list(seq![x]) =~= ser_list(seq![x]));
            }
        }
        proof {
            assert(evv(out@) == ser_node(RawNode::Element(e)));
            assert(exists|d: nat| #[trigger] elf(g.ctx, g.f0, d)(g.t.subrange(g.i0, g.e0), seq![RawNode::Element(e)]));
            if hr {
                crate::ptag::lemma_avsz_attxs(a@);
                assert(adw == crate::tagdflt::alen(a@) + a@.len());
                assert(crate::ptree::svw(evv(out@)) == adw);
                crate::mpot::lemma_within_bound(rt as int, rr, (c1 + 3) as int, w0 as int, tc1 as int, l0 + em, m0, adw);
            }
        }
        let res = Walked { out: Some((out, Ghost(e))) };
        proof {
            let p = res.out->Some_0;
            assert(p.1@ == e);
            assert(evv(p.0@) == ser_node(RawNode::Element(p.1@)));
        }
        return (res, Ghost(c1 + 3), Ghost(w0), Ghost(tc1));
    }
    let x0 = XF { ti: 0, q: 0, rf: false, pl: 1, f: f0 };
    let mut st: Vec<XF> = Vec::new();
    st.push(x0);
    let ghost hroot: int = hre;
    let ghost b = root_frame(g, ev0, nn, ats, hroot);
    proof {
        assert(out@.len() == 1) by {
            reveal(run_ok);
            assert(evv(out@) =~= seq![TEvent::Start(nn, ats)]);
            assert(evv(out@).len() == out@.len());
        }
        assert(run_ok(out@, seq![TEvent::Start(nn, ats)], Seq::empty())) by {
            reveal(run_ok);
        }
        lemma_root(g, out@, nn, ats, x0, hroot);
        assert(st@ == seq![x0]);
        if hyp {
            crate::pcomp::lemma_h_root(g, st@, b);
        }
    }
    let ghost fb = seq![b];
    let (mut q, Ghost(fr1), Ghost(c2)) = begin(&mut out, st.as_slice(), 1, t, evs0, atts0, rw, Ghost(g), Ghost(fb));
    let ghost mut fr = fr1;
    let ghost d0: nat = (pos(g, 0, q as int) - pos(g, 0, 1)) as nat;
    let ghost mut cost: nat = c1 + c2 + 4;
    let ghost mut work: nat = w0 + d0 + 6;
    let ghost mut tw: nat = tc1;
    let ghost mut twn: int = l0 + em;
    proof {
        if hr {
            crate::ptag::lemma_avsz_attxs(a@);
            assert(adw == crate::tagdflt::alen(a@) + a@.len());
            assert(crate::ptree::svw(evv(out@)) == adw);
            lemma_winv(g, out@, st@, fr, q as int);
            lemma_top_x(g, st@, fr);
            crate::mpot::lemma_mrem_adv(g, x0g, 0, q as int);
            crate::mpot::lemma_same_ti(g, x0, x0g, q as int);
            assert(st@.last() == x0);
            assert(crate::mpot::maccs(g, st@) == 0);
            assert(crate::mpot::hacc(g, st@));
        }
        assert(c2 + 1 <= 60 * (d0 + 6));
        lemma_within(rt, 60, c2 + 1, d0 + 6, 0);
        lemma_add(rt, c1 + 3, w0, tc1, c2 + 1, d0 + 6, 0);
    }
    loop
        invariant
            wctx(g, t@, evs0@, atts0@, rw@, tb, bs, kp, k),
            g.f0 == f0,
            winv(g, out@, st@, fr, q as int),
            cost <= rt * work + tw,
            hyp == crate::pcomp::tree_hyp(g),
            hyp ==> crate::pcomp::hinv(g, st@, fr, q as int),
            kn == tb.nl.v@.len(),
            rt == rate(kn),
            rt >= 60,
            g_ok(g),
            hr == crate::mpot::hroot(g),
            rr == crate::ptag::tag_rate(k, kn),
            rr >= 0,
            m0 == crate::mpot::mroot(g),
            twn >= 0,
            hr ==> crate::mpot::hpot(g, st@, q as int),
            hr ==> work + twn + crate::mpot::mpot(g, st@, q as int) <= m0 + 6,
            hr ==> tw <= 2 * rr * twn + 39 * crate::ptree::svw(evv(out@)),
        decreases pot(g, st@, q as int),
    {
        proof {
            lemma_add(rt, cost, work, tw, 2, 1, 0);
        }
        let ghost st0 = st@;
        let ghost q0 = q as int;
        let ghost fr0 = fr;
        let ghost ob = out@;
        let ghost mut tni: int = 0;
        proof {
            lemma_winv(g, out@, st@, fr, q as int);
            lemma_top_x(g, st@, fr);
            crate::mpot::lemma_tvs(g, st@, fr);
        }
        let x = st[st.len() - 1];
        let (w, evs, _a) = text_at(t, evs0, atts0, rw, x.ti, Ghost(g));
        // What the trace says of the next event, when there is a trace.
        let ghost mut hk2: int = 0;
        let ghost mut hd: nat = 0;
        let ghost mut ho: Seq<RawNode> = Seq::empty();
        let ghost mut he: int = 0;
        proof {
            if hyp {
                if fr.last().i == fr.last().hi {
                    crate::pcomp::lemma_at_end(g, out@, st@, fr, q as int);
                } else {
                    let (k2, d, o, e) = crate::pcomp::lemma_next_item(g, out@, st@, fr, q as int);
                    hk2 = k2;
                    hd = d;
                    ho = o;
                    he = e;
                }
            }
        }
        if q >= evs.len() {
            return (Walked { out: None }, Ghost(cost + 2), Ghost(work + 1), Ghost(tw));
        }
        proof {
            lemma_cur(g, out@, st@, fr, q as int);
        }
        let ghost el = elen(g, fr, q as int);
        let ghost ti = fr.last().ti;
        // A step costs `ci <= rt * wi + ti_c`, and adds `wi` to the work.
        let ghost mut ci: nat = 0;
        let ghost mut wi: nat = 0;
        let ghost mut tci: nat = 0;
        match evs[q].kind {
            Kind::ETag => {
                if x.rf {
                    proof {
                        if hyp {
                            assert(crate::pcomp::rest_ok(g, fr.last(), pos(g, ti, q as int)));
                            assert(fr.last().ke == te(g, ti));
                            crate::pcomp::lemma_last_ev(tx(g, ti), tev(g, ti), tbeg(g, ti), te(g, ti), q as int);
                        }
                    }
                    if q + 1 != evs.len() {
                        return (Walked { out: None }, Ghost(cost + 2), Ghost(work + 1), Ghost(tw));
                    }
                    let ghost f1 = fr.drop_last();
                    let (q1, Ghost(oi)) = crate::pref::pop_ref(&mut st, q, t, evs0, atts0, rw, Ghost(out@), Ghost(g), Ghost(fr));
                    let (q2, Ghost(f2), Ghost(c)) = item_done(&mut out, st.as_slice(), q1, t, evs0, atts0, rw, Ghost(g), Ghost(f1), Ghost(oi));
                    proof {
                        let d: nat = (pos(g, f1.last().ti, q2 as int) - pos(g, f1.last().ti, q1 as int)) as nat;
                        assert(c + 3 <= 60 * (el + d + 5));
                        lemma_within(rt, 60, c + 3, el + d + 5, 0);
                        ci = c + 3;
                        wi = el + d + 5;
                        fr = f2;
                    }
                    q = q2;
proof {
 lemma_pot_pop_ref(g, st0, q0, st@, q as int);
 if hr {
     lemma_winv(g, out@, st@, fr, q as int);
     lemma_top_x(g, st@, fr);
     crate::mpot::lemma_tvs(g, st@, fr);
     assert(st@.last() == st0[st0.len() - 2]);
     crate::mpot::lemma_mstep_pop_ref(g, st0, q0, st@, q1 as int, q as int);
 }
}
                } else if st.len() == 1 {
                    proof {
                        if hyp {
                            assert(fr.len() == 1);
                            assert(fr.last() == fr[0]);
                            assert(crate::pcomp::hframes(g, st@, fr));
                            assert(fr[0].ke == g.e0);
                            assert(ti == 0) by {
                                reveal(wbase);
                            }
                            crate::pcomp::lemma_last_ev(tx(g, ti), tev(g, ti), tbeg(g, ti), te(g, ti), q as int);
                        }
                    }
                    if q + 1 != evs.len() {
                        return (Walked { out: None }, Ghost(cost + 2), Ghost(work + 1), Ghost(tw));
                    }
                    let ghost b0 = fr[0];
                    let ghost out0 = out@;
                    proof {
                        assert(fr.len() == 1);
                        lemma_finish_pre(g, out@, st@, fr, q as int);
                        assert(fr.last() == b0);
                        assert(evs@ == g.evs0);
                    }
                    crate::ptree::close_element(
                        &mut out,
                        Ghost(Seq::empty()),
                        Ghost(Seq::empty()),
                        Ghost(b0.n),
                        Ghost(b0.ats),
                        Ghost(b0.o0 + b0.os),
                    );
                    let ghost e = RawElement { name: b0.n, attributes: b0.ats, children: merge_text(b0.o0 + b0.os) };
                    proof {
                        assert(Seq::<RawNode>::empty().push(RawNode::Element(e)) =~= seq![RawNode::Element(e)]);
                        lemma_finish(g, out0, out@, st@, fr, q as int);
                        assert(elf(g.ctx, g.f0, b0.dd + 1)(g.t.subrange(g.i0, g.e0), seq![RawNode::Element(e)]));
                        assert(evv(out@) == ser_node(RawNode::Element(e)));
                        assert(exists|d: nat| #[trigger] elf(g.ctx, g.f0, d)(g.t.subrange(g.i0, g.e0), seq![RawNode::Element(e)]));
                    }
                    proof {
                        if hr {
                            crate::mpot::lemma_mpot_nonneg(g, st@, q as int);
                            crate::mpot::lemma_within_bound(rt as int, rr, (cost + 2) as int, (work + 1) as int, tw as int, twn, m0, crate::ptree::svw(evv(out@)) as int);
                        }
                    }
                    let res = Walked { out: Some((out, Ghost(e))) };
                    proof {
                        let p = res.out->Some_0;
                        assert(p.1@ == e);
                        assert(evv(p.0@) == ser_node(RawNode::Element(p.1@)));
                    }
                    return (res, Ghost(cost + 2), Ghost(work + 1), Ghost(tw));
                } else {
                    let ghost f1 = fr.drop_last();
                    proof {
                        assert(fr.len() >= 2);
                        assert(f1.last().ti == ti) by {
                            reveal(wbase);
                            assert(fr_link(g, fr[fr.len() - 2], st@[st@.len() - 2], fr[fr.len() - 2 + 1]));
                            assert(f1.last() == fr[fr.len() - 2]);
                        }
                    }
                    let Ghost(oi) = crate::ptag::pop_elem(&mut out, &mut st, q, Ghost(g), Ghost(fr));
                    let (q2, Ghost(f2), Ghost(c)) = item_done(&mut out, st.as_slice(), q + 1, t, evs0, atts0, rw, Ghost(g), Ghost(f1), Ghost(oi));
                    proof {
                        let d: nat = (pos(g, ti, q2 as int) - pos(g, ti, q + 1)) as nat;
                        assert(c + 3 <= 60 * (el + d + 5));
                        lemma_within(rt, 60, c + 3, el + d + 5, 0);
                        ci = c + 3;
                        wi = el + d + 5;
                        fr = f2;
                    }
                    q = q2;
proof {
 lemma_elem_below(g, st0, fr0);
 lemma_pot_pop_elem(g, st0, q0, st@, q as int);
 if hr {
     lemma_winv(g, out@, st@, fr, q as int);
     lemma_top_x(g, st@, fr);
     crate::mpot::lemma_mpot_pop_elem(g, st0, st@, q as int);
     crate::mpot::lemma_mrem_adv(g, st0.last(), q0, q as int);
 }
}
                }
            },
            Kind::STag => {
                let ghost hk: (int, int) = (he, hk2);
                let (r, Ghost(c), Ghost(tc)) = crate::ptag::push_elem(
                    &mut out,
                    &mut st,
                    q,
                    t,
                    evs0,
                    atts0,
                    rw,
                    tb,
                    Ghost(g),
                    Ghost(fr),
                    Ghost(bs),
                    Ghost(kp),
                    Ghost(k),
                    Ghost(hk),
                );
                match r {
                    None => {
                        proof {
                            assert(c + 2 <= 60 * (el + 5) + tc);
                            lemma_within(rt, 60, c + 2, el + 5, tc);
                            lemma_add(rt, cost, work, tw, c + 2, el + 5, tc);
                        }
                        return (Walked { out: None }, Ghost(cost + c + 2), Ghost(work + el + 5), Ghost(tw + tc));
                    },
                    Some((q2, gf2)) => {
                        proof {
                            let d: nat = (pos(g, ti, q2 as int) - (pos(g, ti, q as int) + el)) as nat;
                            assert(c + 2 <= 60 * (el + d + 5) + tc);
                            lemma_within(rt, 60, c + 2, el + d + 5, tc);
                            ci = c + 2;
                            wi = el + d + 5;
                            tci = tc;
                            fr = gf2@;
                        }
                        q = q2;
proof {
 lemma_pot_push_elem(g, st0, q0, st@, q as int);
 tni = (elen(g, fr0, q0) + crate::readle::msum(g.ctx.x, crate::wpot::erefs(tx(g, ti), tev(g, ti)[q0]))) as int;
 if hr {
     lemma_winv(g, out@, st@, fr, q as int);
     lemma_top_x(g, st@, fr);
     crate::mpot::lemma_mpot_push_elem(g, st0, q0, st@, q as int);
     crate::mpot::lemma_mrem_adv(g, st0.last(), q0, q as int);
     crate::ptag::lemma_step_paid_le(g.ctx.x, tx(g, ti), cur(g, fr0, q0), k, kn, tc, crate::ptree::svw(evv(out@)) - crate::ptree::svw(evv(ob)), true);
 }
}
                    },
                }
            },
            Kind::EmptyTag => {
                let (r, Ghost(c), Ghost(tc)) = crate::ptag::empty_elem(
                    &mut out,
                    &st,
                    q,
                    t,
                    evs0,
                    atts0,
                    rw,
                    tb,
                    Ghost(g),
                    Ghost(fr),
                    Ghost(bs),
                    Ghost(kp),
                    Ghost(k),
                );
                match r {
                    None => {
                        proof {
                            assert(c + 2 <= 60 * (el + 5) + tc);
                            lemma_within(rt, 60, c + 2, el + 5, tc);
                            lemma_add(rt, cost, work, tw, c + 2, el + 5, tc);
                        }
                        return (Walked { out: None }, Ghost(cost + c + 2), Ghost(work + el + 5), Ghost(tw + tc));
                    },
                    Some(goi) => {
                        let (q2, Ghost(f2), Ghost(c2)) = item_done(&mut out, st.as_slice(), q + 1, t, evs0, atts0, rw, Ghost(g), Ghost(fr), Ghost(goi@));
                        proof {
                            let d: nat = (pos(g, ti, q2 as int) - pos(g, ti, q + 1)) as nat;
                            assert(c + c2 + 2 <= 60 * (el + d + 5) + tc);
                            lemma_within(rt, 60, c + c2 + 2, el + d + 5, tc);
                            ci = c + c2 + 2;
                            wi = el + d + 5;
                            tci = tc;
                            fr = f2;
                        }
                        q = q2;
proof {
    lemma_pot_same(g, st0, q0, q as int);
    tni = (elen(g, fr0, q0) + crate::readle::msum(g.ctx.x, crate::wpot::erefs(tx(g, ti), tev(g, ti)[q0]))) as int;
    if hr {
        lemma_winv(g, out@, st@, fr, q as int);
        lemma_top_x(g, st@, fr);
        crate::mpot::lemma_mrem_adv(g, st0.last(), q0, q as int);
        crate::ptag::lemma_step_paid_le(g.ctx.x, tx(g, ti), cur(g, fr0, q0), k, kn, tc, crate::ptree::svw(evv(out@)) - crate::ptree::svw(evv(ob)), true);
    }
}
                    },
                }
            },
            Kind::Ref => {
                let (r, Ghost(c)) = crate::pref::step_ref(&mut out, st.as_slice(), q, t, evs0, atts0, rw, tb, Ghost(g), Ghost(fr), Ghost(bs), Ghost(kp), Ghost(k));
                proof {
                    assert((clog(kn) + 6) * (el + 4) + 36 <= rt * (el + 5)) by (nonlinear_arith)
                        requires
                            rt == clog(kn) + 60,
                    ;
                    assert(rt * (el + 6) == rt * (el + 5) + rt) by (nonlinear_arith);
                    lemma_add(rt, cost, work, tw, c + 2, el + 6, 0);
                }
                match r {
                    RefR::Fail => {
                        return (Walked { out: None }, Ghost(cost + c + 2), Ghost(work + el + 6), Ghost(tw));
                    },
                    RefR::Mid(goi) => {
                        let (q2, Ghost(f2), Ghost(c2)) = item_done(&mut out, st.as_slice(), q + 1, t, evs0, atts0, rw, Ghost(g), Ghost(fr), Ghost(goi@));
                        proof {
                            let d: nat = (pos(g, ti, q2 as int) - pos(g, ti, q + 1)) as nat;
                            assert(c2 + 2 <= 60 * (d + 5));
                            lemma_within(rt, 60, c2 + 2, d + 5, 0);
                            lemma_add(rt, c, el + 5, 0, c2 + 2, d + 5, 0);
                            ci = c + c2 + 2;
                            wi = el + 5 + (d + 5);
                            fr = f2;
                        }
                        q = q2;
proof {
    lemma_pot_same(g, st0, q0, q as int);
    if hr {
        lemma_winv(g, out@, st@, fr, q as int);
        lemma_top_x(g, st@, fr);
        crate::mpot::lemma_mrem_adv(g, st0.last(), q0, q as int);
    }
}
                    },
                    RefR::Push(j) => {
                        proof {
                            if hyp {
                                let ct = crate::pref::cur_text(g, fr, q as int);
                                if p_char_ref()(ct) {
                                    pruvo_xml_spec::interp::content::lemma_refs_excl();
                                    assert(ct.subrange(0, ct.len() as int) =~= ct);
                                    pruvo_xml_spec::interp::unique::lemma_excl_use(p_entity_ref(), p_char_ref(), ct, 0, ct.len() as int, ct.len() as int);
                                }
                                crate::pcomp::lemma_nodes_rt(g.ctx, g.fa, fr.last().f, ref_name(ct), ho, g.rts[j as int]->Some_0@);
                            }
                        }
                        let (r2, Ghost(c2)) = crate::pref::push_ref(&mut out, &mut st, q, j, t, evs0, atts0, rw, Ghost(g), Ghost(fr));
                        match r2 {
                            None => {
                                proof {
                                    lemma_add(rt, cost, work, tw, c + c2 + 2, el + 6, 0);
                                }
                                return (Walked { out: None }, Ghost(cost + c + c2 + 2), Ghost(work + el + 6), Ghost(tw));
                            },
                            Some((q2, gf2)) => {
                                proof {
                                    let d: nat = (pos(g, j + 1, q2 as int) - 3) as nat;
                                    assert(c2 + 2 <= 60 * (d + 9));
                                    lemma_within(rt, 60, c2 + 2, d + 9, 0);
                                    lemma_add(rt, c, el + 5, 0, c2 + 2, d + 9, 0);
                                    ci = c + c2 + 2;
                                    wi = el + 5 + (d + 9);
                                    fr = gf2@;
                                }
                                q = q2;
proof {
 lemma_winv(g, out@, st@, fr, q as int);
 lemma_top_x(g, st@, fr);
 lemma_pot_push_ref(g, st0, q0, st@, q as int);
 if hr {
     crate::mpot::lemma_tvs(g, st@, fr);
     assert(tv(g, st@[st@.len() - 1].ti as int));
     crate::mpot::lemma_mstep_push_ref(g, st0, q0, st@, q as int);
 }
}
                            },
                        }
                    },
                }
            },
            Kind::CharData => {
                return (Walked { out: None }, Ghost(cost + 2), Ghost(work + 1), Ghost(tw));
            },
            _ => {
                let (Ghost(oi), Ghost(c)) = step_leaf(&mut out, st.as_slice(), q, t, evs0, atts0, rw, Ghost(g), Ghost(fr));
                let (q2, Ghost(f2), Ghost(c2)) = item_done(&mut out, st.as_slice(), q + 1, t, evs0, atts0, rw, Ghost(g), Ghost(fr), Ghost(oi));
                proof {
                    let d: nat = (pos(g, ti, q2 as int) - pos(g, ti, q + 1)) as nat;
                    assert(c + c2 + 2 <= 60 * (el + d + 5));
                    lemma_within(rt, 60, c + c2 + 2, el + d + 5, 0);
                    ci = c + c2 + 2;
                    wi = el + d + 5;
                    fr = f2;
                }
                q = q2;
proof {
    lemma_pot_same(g, st0, q0, q as int);
    if hr {
        lemma_winv(g, out@, st@, fr, q as int);
        lemma_top_x(g, st@, fr);
        crate::mpot::lemma_mrem_adv(g, st0.last(), q0, q as int);
    }
}
            },
        }
        proof {
            if hr {
                crate::mpot::lemma_acc(
                    rr,
                    work as int,
                    twn,
                    tw as int,
                    crate::mpot::mpot(g, st0, q0),
                    m0,
                    crate::ptree::svw(evv(ob)) as int,
                    wi as int,
                    tni,
                    tci as int,
                    crate::mpot::mpot(g, st@, q as int),
                    crate::ptree::svw(evv(out@)) as int,
                );
            }
            lemma_add(rt, cost, work, tw, ci, wi, tci);
            cost = cost + ci;
            work = work + wi;
            tw = tw + tci;
            twn = twn + tni;
        }
    }
}

} // verus!
