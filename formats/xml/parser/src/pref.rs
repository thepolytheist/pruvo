//! The tree walk's references (decision 0018, step 6: the tree; `tree::nodes_with`): a character
//! reference is a text node, a predefined entity the DTD does not declare its character, and an
//! internal entity's replacement text is read in a frame of its own, its nodes going to the run
//! of the frame below.

use crate::atts::Att;
use crate::element::Event;
#[cfg(verus_only)]
use crate::element::Kind;
#[cfg(verus_only)]
use crate::element::{event_ok, kind_lang, tags_atts, tiles};
use crate::pframe::*;
use crate::pres::Look;
use crate::pstep::*;
#[cfg(verus_only)]
use crate::ptree::run_ok;
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_etag;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{legal_char_ref, predefined_char, ref_name, rt_of};
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treel::{char_leaf_l, content_l, item_l, tree_item_l};
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use pruvo_xml_spec::tree::RawNode;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::*;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawAttribute, RawElement, TreeCtx};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// What a reference's step leaves: the top frame in the middle of an item, an entity whose
/// replacement text to read, or nothing.
pub enum RefR {
    Mid(Ghost<Seq<RawNode>>),
    Push(usize),
    Fail,
}

/// The text of the event at `q` of the top frame's text.
pub open spec fn cur_text(g: G, fr: Seq<Fr>, q: int) -> Seq<u32> {
    tx(g, fr.last().ti).subrange(cur(g, fr, q).start as int, cur(g, fr, q).end as int)
}

/// A character reference's or a predefined entity's text node, as the top frame's item.
#[verifier::spinoff_prover]
proof fn lemma_ref_leaf(g: G, out0: Seq<EventX>, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int, x: RawNode)
    requires
        winv(g, out0, st, fr, q),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q).kind == Kind::Ref,
        t_alt(ecf(g.ctx, fr.last().f), char_leaf_l())(cur_text(g, fr, q), seq![x]),
        run_ok(out, fr.last().rpre, run(fr.last()).push(x)),
    ensures
        wmid(g, out, st, fr, q + 1, seq![x]),
{
    hide(wbase);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(run_ok);
    lemma_cur(g, out0, st, fr, q);
    lemma_winv(g, out0, st, fr, q);
    assert(run(fr.last()).push(x) =~= run(fr.last()) + seq![x]);
}

/// The nodes of a predefined entity the DTD does not declare.
proof fn lemma_predef(ctx: TreeCtx, f: nat, s: Seq<u32>, c: u32)
    requires
        f >= 1,
        p_entity_ref()(s),
        forall|r: Seq<u32>| !rt_of(ctx.x, ref_name(s), r),
        predefined_entity(ref_name(s)),
        !ge_declared_in(ctx.x, ref_name(s)),
        c == predefined_char(ref_name(s)),
    ensures
        ecf(ctx, f)(s, seq![RawNode::Text(seq![c])]),
{
    assert(nodes_at(ctx, f) == nodes_with(ctx, nodes_at(ctx, (f - 1) as nat)));
}

/// **A reference in content**: a character reference's character, a predefined entity's, or the
/// entity whose replacement text the walk reads next (`Push`), with the reference as the top
/// frame's item; `Fail` when it reads nothing.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
#[allow(unused_variables)]
pub fn step_ref(
    out: &mut Vec<EventX>,
    st: &[XF],
    q: usize,
    t: &[u32],
    evs0: &[Event],
    atts0: &[Att],
    rw: &[RtW],
    tb: &Tabs,
    Ghost(g): Ghost<G>,
    Ghost(fr): Ghost<Seq<Fr>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(kp): Ghost<Seq<(int, int)>>,
    Ghost(k): Ghost<nat>,
) -> (r: (RefR, Ghost<nat>))
    requires
        wctx(g, t@, evs0@, atts0@, rw@, tb, bs, kp, k),
        winv(g, old(out)@, st@, fr, q as int),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q as int).kind == Kind::Ref,
    ensures
        r.0 matches RefR::Mid(oi) ==> wmid(g, final(out)@, st@, fr, q + 1, oi@),
        r.0 matches RefR::Push(j) ==> final(out)@ == old(out)@ && j < g.rts.len() && g.rts[j as int] is Some && p_entity_ref()(
            cur_text(g, fr, q as int),
        ) && rt_of(g.ctx.x, ref_name(cur_text(g, fr, q as int)), g.rts[j as int]->Some_0@),
        r.1@ <= (clog(tb.nl.v@.len() as nat) + 6) * (elen(g, fr, q as int) + 4) + 36,
        (p_char_ref()(cur_text(g, fr, q as int)) && pruvo_xml_spec::references::wfc_legal_character(cur_text(g, fr, q as int))) || (
        p_entity_ref()(cur_text(g, fr, q as int)) && exists|o: Seq<RawNode>|
            #[trigger] pruvo_xml_spec::interp::treel::nodes_at_l(g.ctx, g.fa, fr.last().f)(ref_name(cur_text(g, fr, q as int)), o))
            ==> !(r.0 is Fail),
        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    hide(winv);
    hide(wbase);
    hide(tabs_ok);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(run_ok);
    let ghost lg = clog(tb.nl.v@.len() as nat);
    proof {
        lemma_cur(g, out@, st@, fr, q as int);
        lemma_winv(g, out@, st@, fr, q as int);
        lemma_top_x(g, st@, fr);
    }
    let x = st[st.len() - 1];
    let ghost top = fr.last();
    let (w, evs, _a) = text_at(t, evs0, atts0, rw, x.ti, Ghost(g));
    let s = evs[q].start;
    let e = evs[q].end;
    let ghost len = (e - s) as nat;
    let p = slice_subrange(w, s, e);
    proof {
        assert(p@ == cur_text(g, fr, q as int));
        assert(lg * (len + 4) >= 0) by (nonlinear_arith);
        assert((lg + 6) * (len + 4) == lg * (len + 4) + 6 * (len + 4)) by (nonlinear_arith);
        assert((lg + 6) * (len + 4) == (lg + 2) * (len + 4) + 4 * (len + 4)) by (nonlinear_arith);
        assert(p@.len() == len);
        assert(elen(g, fr, q as int) == len);
    }
    let ghost hc = p_char_ref()(p@) && pruvo_xml_spec::references::wfc_legal_character(p@);
    let ghost he = p_entity_ref()(p@) && exists|o: Seq<RawNode>|
        #[trigger] pruvo_xml_spec::interp::treel::nodes_at_l(g.ctx, g.fa, top.f)(ref_name(p@), o);
    proof {
        if p_entity_ref()(p@) && p_char_ref()(p@) {
            pruvo_xml_spec::interp::content::lemma_refs_excl();
            assert(p@.subrange(0, p@.len() as int) =~= p@);
            pruvo_xml_spec::interp::unique::lemma_excl_use(p_entity_ref(), p_char_ref(), p@, 0, p@.len() as int, p@.len() as int);
        }
        if hc || he {
            assert(pruvo_xml_spec::references::p_reference()(p@));
            pruvo_xml_spec::interp::references::lemma_reference_shape(p@);
        }
    }
    if !(p.len() >= 2 && p[0] == 0x26 && p[p.len() - 1] == 0x3B) {
        return (RefR::Fail, Ghost(1));
    }
    let (er, Ghost(c0)) = crate::anorm::entity_ref_x(p);
    if !er {
        let ghost acc = run(top);
        let (ch, Ghost(c1)) = crate::pleaf::emit_charref(out, w, s, e, x.pl, Ghost(top.rpre), Ghost(acc));
        match ch {
            Some(gn) => {
                let ghost nd = gn@;
                proof {
                    assert(char_leaf_l()(p@, seq![nd]));
                    lemma_ref_leaf(g, old(out)@, out@, st@, fr, q as int, nd);
                }
                let ghost o1 = seq![nd];
                return (RefR::Mid(Ghost(o1)), Ghost(c0 + c1 + 2));
            },
            None => {
                proof {
                    assert(p@ == w@.subrange(s as int, e as int));
                }
                return (RefR::Fail, Ghost(c0 + c1 + 2));
            },
        }
    }
    proof {
        assert(crate::anorm::nctx(&tb.nl, tb.ids@, &tb.g, tb.rts@, g.ctx.x, bs)) by {
            reveal(tabs_ok);
        }
    }
    // The lookup made for this event when the walk's tables were built (`pstep::lks_ok`).
    proof {
        assert(crate::pstep::lks_ok(g, tb));
        assert(x.ti == top.ti);
        assert(0 <= top.ti < tb.lks@.len());
        assert(crate::evlk::lks_of(&tb.nl, tx(g, top.ti), tev(g, top.ti), tb.lks@[top.ti as int]@));
    }
    let row = &tb.lks[x.ti];
    let pre = if q < row.len() {
        row[q]
    } else {
        None
    };
    proof {
        if pre is Some {
            assert(p@.subrange(1, p@.len() - 1) =~= w@.subrange(s + 1, e - 1));
        }
    }
    let (lk, Ghost(c1)) = crate::pres::look(p, pre, &tb.nl, tb.ids.as_slice(), &tb.g, tb.rts.as_slice(), Ghost(g.ctx.x), Ghost(bs));
    match lk {
        Look::Rt(j) => (RefR::Push(j), Ghost(c0 + c1 + 2)),
        Look::Pre(c) => {
            if x.f == 0 {
                proof {
                    if he {
                        let o = choose|o: Seq<RawNode>| #[trigger] pruvo_xml_spec::interp::treel::nodes_at_l(g.ctx, g.fa, top.f)(ref_name(p@), o);
                        assert(top.f == 0);
                        assert(!pruvo_xml_spec::interp::treel::nodes_at_l(g.ctx, g.fa, 0)(ref_name(p@), o));
                    }
                }
                return (RefR::Fail, Ghost(c0 + c1 + 2));
            }
            let v: [u32; 1] = [c];
            let ghost acc = run(top);
            let c2 = crate::ptree::emit_text(out, &v, 0, 1, x.pl, Ghost(top.rpre), Ghost(acc));
            let ghost nd = RawNode::Text(seq![c]);
            proof {
                assert(v@.subrange(0, 1) =~= seq![c]);
                lemma_predef(g.ctx, top.f, p@, c);
                lemma_ref_leaf(g, old(out)@, out@, st@, fr, q as int, nd);
            }
            let ghost o1 = seq![nd];
            (RefR::Mid(Ghost(o1)), Ghost(c0 + c1 + c2@ + 4))
        },
        Look::Bad => {
            proof {
                if he {
                    let o = choose|o: Seq<RawNode>| #[trigger] pruvo_xml_spec::interp::treel::nodes_at_l(g.ctx, g.fa, top.f)(ref_name(p@), o);
                    assert(top.f >= 1);
                    assert(pruvo_xml_spec::interp::treel::nodes_at_l(g.ctx, g.fa, top.f) == pruvo_xml_spec::interp::treel::nodes_with_l(
                        g.ctx,
                        g.fa,
                        pruvo_xml_spec::interp::treel::nodes_at_l(g.ctx, g.fa, (top.f - 1) as nat),
                    ));
                }
            }
            (RefR::Fail, Ghost(c0 + c1 + 2))
        },
    }
}

/// The frame a reference to entity `j` opens: its replacement text, read from after `<a>`.
pub open spec fn ref_frame(g: G, top: Fr, j: int, nm: Seq<u32>) -> Fr {
    Fr {
        ti: j + 1,
        rf: true,
        f: (top.f - 1) as nat,
        dd: g.rw[j].evs@.len(),
        lo: 3,
        j0: 3,
        i: 3,
        o0: Seq::empty(),
        os: Seq::empty(),
        a: 0,
        n: top.n,
        ats: top.ats,
        nm,
        r: g.rts[j]->Some_0@,
        rpre: top.rpre,
        racc: run(top),
        hi: g.rw[j].w@.len() - 4,
        ke: g.rw[j].w@.len() as int,
    }
}

/// The frames with the one a reference opens.
#[verifier::spinoff_prover]
proof fn lemma_enter(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: usize, j: usize, x: XF)
    requires
        winv(g, out, st, fr, q as int),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q as int).kind == Kind::Ref,
        j < g.rts.len(),
        j + 1 <= usize::MAX,
        g.rts[j as int] is Some,
        g.rw[j as int].ok,
        fr.last().f >= 1,
        p_entity_ref()(cur_text(g, fr, q as int)),
        rt_of(g.ctx.x, ref_name(cur_text(g, fr, q as int)), g.rts[j as int]->Some_0@),
        x == (XF { ti: (j + 1) as usize, q: 1, rf: true, pl: st.last().pl, f: (st.last().f - 1) as usize }),
    ensures
        ({
            let nf = ref_frame(g, fr.last(), j as int, ref_name(cur_text(g, fr, q as int)));
            &&& wbase(g, st.update(st.len() - 1, XF { q, ..st.last() }).push(x), fr.push(nf))
            &&& nf.dd >= tev(g, nf.ti).len() - 1
            &&& nf.i == pos(g, nf.ti, 1)
            &&& 1 <= tev(g, nf.ti).len()
            &&& run_ok(out, nf.rpre, run(nf))
        }),
{
    hide(wbase);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(tag_attributes);
    hide(in_t_star);
    hide(tree_item_l);
    hide(run_ok);
    let top = fr.last();
    let nm = ref_name(cur_text(g, fr, q as int));
    let nf = ref_frame(g, top, j as int, nm);
    lemma_cur(g, out, st, fr, q as int);
    lemma_winv(g, out, st, fr, q as int);
    lemma_top_self(g, st, fr);
    assert(g.rw.len() == g.rts.len() && rt_text_ok(g.rw[j as int], g.rts[j as int]->Some_0@)) by {
        reveal(g_ok);
    }
    let w = tx(g, nf.ti);
    assert(w.len() == g.rts[j as int]->Some_0@.len() + 7);
    assert(tv(g, nf.ti));
    assert(w.subrange(3, 3).len() == 0);
    assert(in_t_star(tree_item_l(ecf(g.ctx, nf.f), elf(g.ctx, nf.f, nf.dd)), w.subrange(3, 3), nf.os)) by {
        reveal(in_t_star);
    }
    assert(fr_content(g.ctx, w, nf));
    assert(fr_self(g, nf, x));
    assert(fr_link(g, top, XF { q, ..st.last() }, nf));
    lemma_push(g, st, fr, q, x, nf);
    let evs = g.rw[j as int].evs@;
    assert(evs[0].end == evs[1].start) by {
        reveal(tiles);
    }
    assert(run(nf) =~= run(top));
}

/// **A reference to entity `j`**: its replacement text's frame on top, its first text read;
/// `None` when it cannot be read (it reads as no content, or references nest too deep).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[allow(clippy::too_many_arguments)]
#[allow(clippy::type_complexity)]
pub fn push_ref(
    out: &mut Vec<EventX>,
    st: &mut Vec<XF>,
    q: usize,
    j: usize,
    t: &[u32],
    evs0: &[Event],
    atts0: &[Att],
    rw: &[RtW],
    Ghost(g): Ghost<G>,
    Ghost(fr): Ghost<Seq<Fr>>,
) -> (r: (Option<(usize, Ghost<Seq<Fr>>)>, Ghost<nat>))
    requires
        g_is(g, t@, evs0@, atts0@, rw@),
        winv(g, old(out)@, old(st)@, fr, q as int),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q as int).kind == Kind::Ref,
        j < g.rts.len(),
        g.rts[j as int] is Some,
        p_entity_ref()(cur_text(g, fr, q as int)),
        rt_of(g.ctx.x, ref_name(cur_text(g, fr, q as int)), g.rts[j as int]->Some_0@),
    ensures
        r.0 matches Some(p) ==> winv(g, final(out)@, final(st)@, p.1@, p.0 as int) && p.1@.len() == fr.len() + 1 && p.0 >= 1
            && p.0 <= 2 && p.1@.last().ti == j + 1 && p.1@.last().rf && pos(g, j + 1, p.0 as int) >= 3,
        r.0 is Some ==> final(st)@.len() == old(st)@.len() + 1 && final(st)@.drop_last() == old(st)@.update(
            old(st)@.len() - 1,
            XF { q: q as usize, ..old(st)@.last() },
        ) && final(st)@.last().rf && final(st)@.last().ti == j + 1 && final(st)@.last().f + 1 == old(st)@.last().f,
        r.0 matches Some(p) ==> r.1@ <= 2 * (pos(g, j + 1, p.0 as int) - 3) + 41,
        r.0 is None ==> r.1@ <= 1,
        crate::pcomp::hinv(g, old(st)@, fr, q as int) && crate::pcomp::after_ok(g, fr.last(), cur(g, fr, q as int).end as int)
            && fr.last().f >= 1 && (exists|d: nat, o: Seq<RawNode>|
            #[trigger] content_l(
                pruvo_xml_spec::interp::build::ecf(g.ctx, g.fa, (fr.last().f - 1) as nat),
                pruvo_xml_spec::interp::build::elf(g.ctx, g.fa, (fr.last().f - 1) as nat, d),
            )(g.rts[j as int]->Some_0@, o)) ==> r.0 is Some && (r.0 matches Some(p) ==> crate::pcomp::hinv(
            g,
            final(st)@,
            p.1@,
            p.0 as int,
        )),
        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    hide(winv);
    hide(wbase);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(run_ok);
    proof {
        lemma_winv(g, out@, st@, fr, q as int);
        lemma_top_x(g, st@, fr);
        lemma_top_self(g, st@, fr);
        assert(g.rw.len() == g.rts.len()) by {
            reveal(g_ok);
        }
    }
    let x = st[st.len() - 1];
    let ghost hyp = crate::pcomp::hinv(g, old(st)@, fr, q as int) && crate::pcomp::after_ok(g, fr.last(), cur(g, fr, q as int).end as int)
        && fr.last().f >= 1 && (exists|d: nat, o: Seq<RawNode>|
        #[trigger] content_l(
            pruvo_xml_spec::interp::build::ecf(g.ctx, g.fa, (fr.last().f - 1) as nat),
            pruvo_xml_spec::interp::build::elf(g.ctx, g.fa, (fr.last().f - 1) as nat, d),
        )(g.rts[j as int]->Some_0@, o));
    let ghost mut hd: nat = 0;
    let ghost mut ho: Seq<RawNode> = Seq::empty();
    proof {
        if hyp {
            let (d, o) = choose|d: nat, o: Seq<RawNode>|
                #[trigger] content_l(
                    pruvo_xml_spec::interp::build::ecf(g.ctx, g.fa, (fr.last().f - 1) as nat),
                    pruvo_xml_spec::interp::build::elf(g.ctx, g.fa, (fr.last().f - 1) as nat, d),
                )(g.rts[j as int]->Some_0@, o);
            hd = d;
            ho = o;
            crate::pcomp::lemma_rt_elem(g.ctx, g.fa, (fr.last().f - 1) as nat, d, g.rts[j as int]->Some_0@, o);
            assert(g.rw[j as int].ok) by {
                reveal(g_ok);
            }
        }
    }
    if j >= rw.len() || !rw[j].ok || x.f == 0 {
        return (None, Ghost(1));
    }
    let x2 = XF { ti: j + 1, q: 1, rf: true, pl: x.pl, f: x.f - 1 };
    let ghost nf = ref_frame(g, fr.last(), j as int, ref_name(cur_text(g, fr, q as int)));
    proof {
        lemma_enter(g, out@, st@, fr, q, j, x2);
    }
    st.set(st.len() - 1, XF { q, ..x });
    st.push(x2);
    let ghost f2 = fr.push(nf);
    proof {
        assert(st@ == old(st)@.update(old(st)@.len() - 1, XF { q: q as usize, ..old(st)@.last() }).push(x2));
        assert(f2.last() == nf);
        if hyp {
            assert(rt_text_ok(g.rw[j as int], g.rts[j as int]->Some_0@)) by {
                reveal(g_ok);
            }
            lemma_winv(g, old(out)@, old(st)@, fr, q as int);
            assert(tv(g, nf.ti));
            crate::pcomp::lemma_h_push_ref(g, old(st)@, fr, q, x2, nf, hd, ho);
        }
    }
    let (q2, Ghost(f3), Ghost(c2)) = crate::pstep::begin(out, st.as_slice(), 1, t, evs0, atts0, rw, Ghost(g), Ghost(f2));
    (Some((q2, Ghost(f3))), Ghost(c2 + 3))
}

/// The replacement text's content read: its nodes, an item of the frame below.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_leave(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        winv(g, out, st, fr, q),
        q + 1 == tev(g, fr.last().ti).len(),
        cur(g, fr, q).kind == Kind::ETag,
        fr.last().rf,
    ensures
        fr.len() >= 2,
        st[st.len() - 2].q + 1 <= tev(g, fr[fr.len() - 2].ti).len(),
        st[st.len() - 2].ti == fr[fr.len() - 2].ti,
        wmid(g, out, st.drop_last(), fr.drop_last(), st[st.len() - 2].q + 1, fr.last().o0 + fr.last().os),
{
    hide(wbase);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(tag_attributes);
    hide(run_ok);
    hide(in_t_star);
    let top = fr.last();
    lemma_cur(g, out, st, fr, q);
    lemma_winv(g, out, st, fr, q);
    lemma_top_self(g, st, fr);
    assert(fr.len() >= 2) by {
        reveal(wbase);
        if fr.len() == 1 {
            assert(bottom(g, fr[0]));
        }
    }
    lemma_pop(g, st, fr);
    let lo = fr[fr.len() - 2];
    let xl = st[st.len() - 2];
    let ev = cur(g, fr, q);
    let w = tx(g, top.ti);
    let r = top.r;
    let f = top.f;
    let o = top.o0 + top.os;
    assert(rt_text_ok(g.rw[top.ti - 1], g.rts[top.ti - 1]->Some_0@)) by {
        reveal(g_ok);
    }
    assert(w == crate::rtrefs::wrap(r));
    // The end tag is the wrapper's `</a>`.
    assert(ev.end == w.len()) by {
        reveal(tiles);
        assert(tev(g, top.ti).last() == ev);
    }
    assert(kind_lang(ev.kind) == p_etag());
    assert(w.subrange(w.len() - 4, w.len() as int) =~= crate::rtrefs::close_a());
    crate::nametrace::lemma_etag_suffix(w, ev.start as int);
    assert(w.subrange(3, w.len() - 4) =~= r);
    // Its content is the replacement text's nodes.
    let ec = ecf(g.ctx, f);
    let el = elf(g.ctx, f, top.dd);
    crate::ptrace::lemma_cs_done(ec, el, w, 3, top.j0, top.i, top.o0, top.os);
    crate::ptrace::lemma_content_is(ec, el);
    assert(tree_content_t(g.ctx, ec)(r, o));
    assert(nodes_at(g.ctx, f + 1) == nodes_with(g.ctx, nodes_at(g.ctx, f)));
    assert(nodes_at(g.ctx, f + 1)(top.nm, o));
    // The reference below reads them.
    assert(fr_link(g, lo, xl, top));
    let wl = tx(g, lo.ti);
    let evl = tev(g, lo.ti)[xl.q as int];
    assert(ecf(g.ctx, lo.f)(wl.subrange(lo.i, evl.end as int), o));
    assert(item_l(ecf(g.ctx, lo.f), elf(g.ctx, lo.f, lo.dd))(wl.subrange(lo.i, evl.end as int), o));
    assert(fr_self(g, lo, xl));
    lemma_text(g, lo.ti);
    lemma_ps_next(wl, tev(g, lo.ti), tbeg(g, lo.ti), te(g, lo.ti), xl.q as int);
    assert(fr.drop_last().last() == lo);
    assert(run(top) =~= run(lo) + o);
}

/// **The end of a replacement text**: its nodes, an item of the frame below, read on from the
/// reference. `r.0` is where.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
#[allow(unused_variables)]
pub fn pop_ref(
    st: &mut Vec<XF>,
    q: usize,
    t: &[u32],
    evs0: &[Event],
    atts0: &[Att],
    rw: &[RtW],
    Ghost(out): Ghost<Seq<EventX>>,
    Ghost(g): Ghost<G>,
    Ghost(fr): Ghost<Seq<Fr>>,
) -> (r: (usize, Ghost<Seq<RawNode>>))
    requires
        g_is(g, t@, evs0@, atts0@, rw@),
        winv(g, out, old(st)@, fr, q as int),
        q + 1 == tev(g, fr.last().ti).len(),
        cur(g, fr, q as int).kind == Kind::ETag,
        fr.last().rf,
    ensures
        fr.len() >= 2,
        wmid(g, out, final(st)@, fr.drop_last(), r.0 as int, r.1@),
        final(st)@ == old(st)@.drop_last(),
        final(st)@.len() >= 1 && r.0 == final(st)@.last().q + 1,
        crate::pcomp::hframes(g, old(st)@, fr) ==> crate::pcomp::hmid(g, final(st)@, fr.drop_last(), r.0 as int),
{
    hide(winv);
    hide(wbase);
    hide(wmid);
    hide(g_ok);
    hide(tiles);
    hide(tags_atts);
    proof {
        lemma_leave(g, out, st@, fr, q as int);
        lemma_winv(g, out, st@, fr, q as int);
        lemma_top_x(g, st@, fr);
        lemma_pop(g, st@, fr);
        lemma_top_x(g, st@.drop_last(), fr.drop_last());
        assert(st@.drop_last().last() == st@[st@.len() - 2]);
        if crate::pcomp::hframes(g, st@, fr) {
            crate::pcomp::lemma_h_pop_ref(g, st@, fr);
        }
    }
    let _ = st.pop();
    let xl = st[st.len() - 1];
    let (_w, evs, _a) = text_at(t, evs0, atts0, rw, xl.ti, Ghost(g));
    let ne = evs.len();
    proof {
        assert(xl.q < ne);
    }
    let ghost o = fr.last().o0 + fr.last().os;
    (xl.q + 1, Ghost(o))
}

} // verus!
