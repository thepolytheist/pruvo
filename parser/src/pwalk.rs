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
use pruvo_spec::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use pruvo_spec::expansion::ref_name;
#[cfg(verus_only)]
use pruvo_spec::references::{p_char_ref, p_entity_ref};
#[cfg(verus_only)]
use pruvo_spec::interp::attrs::attxs;
use pruvo_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_spec::interp::build::{evs as evv, ser_list};
#[cfg(verus_only)]
use pruvo_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_spec::interp::content::ser_node;
#[cfg(verus_only)]
use pruvo_spec::interp::treel::tree_item_l;
#[cfg(verus_only)]
use pruvo_spec::traced::*;
use pruvo_spec::tree::RawElement;
#[cfg(verus_only)]
use pruvo_spec::tree::*;
#[cfg(verus_only)]
use pruvo_spec::tree::{RawAttribute, RawNode, TreeCtx};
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
    pruvo_spec::interp::build::lemma_mt_one(x);
    pruvo_spec::interp::build::lemma_ser_one(x);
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

/// The result of the walk: an element node and its events, and whether it ran out of steps.
pub struct Walked {
    pub out: Option<(Vec<EventX>, Ghost<RawElement>)>,
    pub ran_out: bool,
}

/// **The tree walk** of the document element, references read at most `f0` deep, in at most
/// `lim` steps. `Some` holds the events of the element node `e` that the document element reads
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
    lim: usize,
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
        crate::pcomp::tree_hyp(g) ==> r.0.out is Some || r.0.ran_out,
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
    let ghost kn = tb.nl.v@.len() as nat;
    let ghost rt = rate(kn);
    let ghost hyp = crate::pcomp::tree_hyp(g);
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
            return (Walked { out: None, ran_out: false }, Ghost(1), Ghost(1), Ghost(0));
        },
    }
    let (tn, Ghost(c1), Ghost(tc1)) = crate::ptag::tag_node(t, evs0, atts0, 0, tb, Ghost(g.ctx), Ghost(bs), Ghost(kp), Ghost(k));
    let ghost l0: nat = (ev0.end - ev0.start) as nat;
    let ghost w0: nat = l0 + 5;
    proof {
        assert(c1 + 3 <= 60 * w0 + tc1);
        lemma_within(rt, 60, c1 + 3, w0, tc1);
    }
    let (n, a) = match tn {
        None => {
            proof {
                if hyp {
                    let tg = g.t.subrange(g.i0, ev0.end as int);
                    assert(exists|n: Seq<u32>, a: Seq<RawAttribute>| #[trigger] pruvo_spec::interp::attrs::tag_attributes_l(g.ctx, g.fa, tg, n, a)) by {
                        if ev0.kind == Kind::EmptyTag {
                            assert(ev0.end == g.e0) by {
                                reveal(tiles);
                                assert(g.evs0.last() == ev0);
                            }
                        }
                    }
                    let (n, a) = choose|n: Seq<u32>, a: Seq<RawAttribute>| #[trigger] pruvo_spec::interp::attrs::tag_attributes_l(g.ctx, g.fa, tg, n, a);
                    pruvo_spec::interp::treel::lemma_ta_l_sub(g.ctx, g.fa, tg, n, a);
                }
            }
            return (Walked { out: None, ran_out: false }, Ghost(c1 + 1), Ghost(w0), Ghost(tc1));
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
            return (Walked { out: None, ran_out: false }, Ghost(c1 + 2), Ghost(w0), Ghost(tc1));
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
            pruvo_spec::interp::build::lemma_mt_one(x);
            pruvo_spec::interp::build::lemma_ser_one(x);
            assert(evv(out@) == ser_node(x)) by {
                reveal(run_ok);
                assert(Seq::<RawNode>::empty().push(x) =~= seq![x]);
                assert(Seq::<TEvent>::empty() + ser_list(seq![x]) =~= ser_list(seq![x]));
            }
        }
        proof {
            assert(evv(out@) == ser_node(RawNode::Element(e)));
            assert(exists|d: nat| #[trigger] elf(g.ctx, g.f0, d)(g.t.subrange(g.i0, g.e0), seq![RawNode::Element(e)]));
        }
        let res = Walked { out: Some((out, Ghost(e))), ran_out: false };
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
    proof {
        assert(c2 + 1 <= 60 * (d0 + 6));
        lemma_within(rt, 60, c2 + 1, d0 + 6, 0);
        lemma_add(rt, c1 + 3, w0, tc1, c2 + 1, d0 + 6, 0);
    }
    let mut lim = lim;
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
        decreases lim,
    {
        proof {
            lemma_add(rt, cost, work, tw, 1, 1, 0);
        }
        if lim == 0 {
            return (Walked { out: None, ran_out: true }, Ghost(cost + 1), Ghost(work + 1), Ghost(tw));
        }
        lim -= 1;
        proof {
            lemma_winv(g, out@, st@, fr, q as int);
            lemma_top_x(g, st@, fr);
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
            return (Walked { out: None, ran_out: false }, Ghost(cost + 1), Ghost(work + 1), Ghost(tw));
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
                        return (Walked { out: None, ran_out: false }, Ghost(cost + 1), Ghost(work + 1), Ghost(tw));
                    }
                    let ghost f1 = fr.drop_last();
                    let (q1, Ghost(oi)) = crate::pref::pop_ref(&mut st, q, t, evs0, atts0, rw, Ghost(out@), Ghost(g), Ghost(fr));
                    let (q2, Ghost(f2), Ghost(c)) = item_done(&mut out, st.as_slice(), q1, t, evs0, atts0, rw, Ghost(g), Ghost(f1), Ghost(oi));
                    proof {
                        let d: nat = (pos(g, f1.last().ti, q2 as int) - pos(g, f1.last().ti, q1 as int)) as nat;
                        assert(c + 2 <= 60 * (el + d + 5));
                        lemma_within(rt, 60, c + 2, el + d + 5, 0);
                        ci = c + 2;
                        wi = el + d + 5;
                        fr = f2;
                    }
                    q = q2;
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
                        return (Walked { out: None, ran_out: false }, Ghost(cost + 1), Ghost(work + 1), Ghost(tw));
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
                    let res = Walked { out: Some((out, Ghost(e))), ran_out: false };
                    proof {
                        let p = res.out->Some_0;
                        assert(p.1@ == e);
                        assert(evv(p.0@) == ser_node(RawNode::Element(p.1@)));
                    }
                    return (res, Ghost(cost + 1), Ghost(work + 1), Ghost(tw));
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
                        assert(c + 2 <= 60 * (el + d + 5));
                        lemma_within(rt, 60, c + 2, el + d + 5, 0);
                        ci = c + 2;
                        wi = el + d + 5;
                        fr = f2;
                    }
                    q = q2;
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
                            assert(c + 1 <= 60 * (el + 5) + tc);
                            lemma_within(rt, 60, c + 1, el + 5, tc);
                            lemma_add(rt, cost, work, tw, c + 1, el + 5, tc);
                        }
                        return (Walked { out: None, ran_out: false }, Ghost(cost + c + 1), Ghost(work + el + 5), Ghost(tw + tc));
                    },
                    Some((q2, gf2)) => {
                        proof {
                            let d: nat = (pos(g, ti, q2 as int) - (pos(g, ti, q as int) + el)) as nat;
                            assert(c + 1 <= 60 * (el + d + 5) + tc);
                            lemma_within(rt, 60, c + 1, el + d + 5, tc);
                            ci = c + 1;
                            wi = el + d + 5;
                            tci = tc;
                            fr = gf2@;
                        }
                        q = q2;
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
                            assert(c + 1 <= 60 * (el + 5) + tc);
                            lemma_within(rt, 60, c + 1, el + 5, tc);
                            lemma_add(rt, cost, work, tw, c + 1, el + 5, tc);
                        }
                        return (Walked { out: None, ran_out: false }, Ghost(cost + c + 1), Ghost(work + el + 5), Ghost(tw + tc));
                    },
                    Some(goi) => {
                        let (q2, Ghost(f2), Ghost(c2)) = item_done(&mut out, st.as_slice(), q + 1, t, evs0, atts0, rw, Ghost(g), Ghost(fr), Ghost(goi@));
                        proof {
                            let d: nat = (pos(g, ti, q2 as int) - pos(g, ti, q + 1)) as nat;
                            assert(c + c2 + 1 <= 60 * (el + d + 5) + tc);
                            lemma_within(rt, 60, c + c2 + 1, el + d + 5, tc);
                            ci = c + c2 + 1;
                            wi = el + d + 5;
                            tci = tc;
                            fr = f2;
                        }
                        q = q2;
                    },
                }
            },
            Kind::Ref => {
                let (r, Ghost(c)) = crate::pref::step_ref(&mut out, st.as_slice(), q, t, evs0, atts0, rw, tb, Ghost(g), Ghost(fr), Ghost(bs), Ghost(kp), Ghost(k));
                proof {
                    assert((clog(kn) + 6) * (el + 4) + 20 <= rt * (el + 5)) by (nonlinear_arith)
                        requires
                            rt == clog(kn) + 60,
                    ;
                    assert(rt * (el + 6) == rt * (el + 5) + rt) by (nonlinear_arith);
                    lemma_add(rt, cost, work, tw, c + 1, el + 6, 0);
                }
                match r {
                    RefR::Fail => {
                        return (Walked { out: None, ran_out: false }, Ghost(cost + c + 1), Ghost(work + el + 6), Ghost(tw));
                    },
                    RefR::Mid(goi) => {
                        let (q2, Ghost(f2), Ghost(c2)) = item_done(&mut out, st.as_slice(), q + 1, t, evs0, atts0, rw, Ghost(g), Ghost(fr), Ghost(goi@));
                        proof {
                            let d: nat = (pos(g, ti, q2 as int) - pos(g, ti, q + 1)) as nat;
                            assert(c2 + 1 <= 60 * (d + 5));
                            lemma_within(rt, 60, c2 + 1, d + 5, 0);
                            lemma_add(rt, c, el + 5, 0, c2 + 1, d + 5, 0);
                            ci = c + c2 + 1;
                            wi = el + 5 + (d + 5);
                            fr = f2;
                        }
                        q = q2;
                    },
                    RefR::Push(j) => {
                        proof {
                            if hyp {
                                let ct = crate::pref::cur_text(g, fr, q as int);
                                if p_char_ref()(ct) {
                                    pruvo_spec::interp::content::lemma_refs_excl();
                                    assert(ct.subrange(0, ct.len() as int) =~= ct);
                                    pruvo_spec::interp::unique::lemma_excl_use(p_entity_ref(), p_char_ref(), ct, 0, ct.len() as int, ct.len() as int);
                                }
                                crate::pcomp::lemma_nodes_rt(g.ctx, g.fa, fr.last().f, ref_name(ct), ho, g.rts[j as int]->Some_0@);
                            }
                        }
                        let (r2, Ghost(c2)) = crate::pref::push_ref(&mut out, &mut st, q, j, t, evs0, atts0, rw, Ghost(g), Ghost(fr));
                        match r2 {
                            None => {
                                proof {
                                    lemma_add(rt, cost, work, tw, c + c2 + 1, el + 6, 0);
                                }
                                return (Walked { out: None, ran_out: false }, Ghost(cost + c + c2 + 1), Ghost(work + el + 6), Ghost(tw));
                            },
                            Some((q2, gf2)) => {
                                proof {
                                    let d: nat = (pos(g, j + 1, q2 as int) - 3) as nat;
                                    assert(c2 + 1 <= 60 * (d + 9));
                                    lemma_within(rt, 60, c2 + 1, d + 9, 0);
                                    lemma_add(rt, c, el + 5, 0, c2 + 1, d + 9, 0);
                                    ci = c + c2 + 1;
                                    wi = el + 5 + (d + 9);
                                    fr = gf2@;
                                }
                                q = q2;
                            },
                        }
                    },
                }
            },
            Kind::CharData => {
                return (Walked { out: None, ran_out: false }, Ghost(cost + 1), Ghost(work + 1), Ghost(tw));
            },
            _ => {
                let (Ghost(oi), Ghost(c)) = step_leaf(&mut out, st.as_slice(), q, t, evs0, atts0, rw, Ghost(g), Ghost(fr));
                let (q2, Ghost(f2), Ghost(c2)) = item_done(&mut out, st.as_slice(), q + 1, t, evs0, atts0, rw, Ghost(g), Ghost(fr), Ghost(oi));
                proof {
                    let d: nat = (pos(g, ti, q2 as int) - pos(g, ti, q + 1)) as nat;
                    assert(c + c2 + 1 <= 60 * (el + d + 5));
                    lemma_within(rt, 60, c + c2 + 1, el + d + 5, 0);
                    ci = c + c2 + 1;
                    wi = el + d + 5;
                    fr = f2;
                }
                q = q2;
            },
        }
        proof {
            lemma_add(rt, cost, work, tw, ci, wi, tci);
            cost = cost + ci;
            work = work + wi;
            tw = tw + tci;
        }
    }
}

} // verus!
