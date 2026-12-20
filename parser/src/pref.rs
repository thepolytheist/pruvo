//! The tree walk's references (decision 0018, step 6: the tree; `tree::nodes_with`): a character
//! reference is a text node, a predefined entity the DTD does not declare its character, and an
//! internal entity's replacement text is read in a frame of its own, its nodes going to the run
//! of the frame below.

use crate::atts::Att;
use crate::element::{Event, Kind};
#[cfg(verus_only)]
use crate::element::{event_ok, kind_lang, tags_atts, tiles};
use crate::pframe::*;
use crate::pres::Look;
use crate::pstep::*;
#[cfg(verus_only)]
use crate::ptree::run_ok;
#[cfg(verus_only)]
use crate::sortnames::clog;
use pruvo_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_spec::element::p_etag;
#[cfg(verus_only)]
use pruvo_spec::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use pruvo_spec::expansion::{legal_char_ref, predefined_char, ref_name, rt_of};
#[cfg(verus_only)]
use pruvo_spec::interp::treel::{char_leaf_l, content_l, item_l, tree_item_l};
#[cfg(verus_only)]
use pruvo_spec::references::{p_entity_ref, p_reference};
#[cfg(verus_only)]
use pruvo_spec::traced::*;
#[cfg(verus_only)]
use pruvo_spec::tree::*;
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
pub fn step_ref(
    out: &mut Vec<EventX>,
    st: &Vec<XF>,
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
        r.1@ <= (clog(tb.nl.v@.len() as nat) + 6) * (elen(g, fr, q as int) + 4) + 20,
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
                return (RefR::Fail, Ghost(c0 + c1 + 2));
            },
        }
    }
    proof {
        assert(crate::anorm::nctx(&tb.nl, tb.ids@, &tb.g, tb.rts@, g.ctx.x, bs)) by {
            reveal(tabs_ok);
        }
    }
    let (lk, Ghost(c1)) = crate::pres::look(p, &tb.nl, tb.ids.as_slice(), &tb.g, tb.rts.as_slice(), Ghost(g.ctx.x), Ghost(bs));
    match lk {
        Look::Rt(j) => (RefR::Push(j), Ghost(c0 + c1 + 2)),
        Look::Pre(c) => {
            if x.f == 0 {
                return (RefR::Fail, Ghost(c0 + c1 + 2));
            }
            let v = vec![c];
            let ghost acc = run(top);
            let c2 = crate::ptree::emit_text(out, v.as_slice(), 0, 1, x.pl, Ghost(top.rpre), Ghost(acc));
            let ghost nd = RawNode::Text(seq![c]);
            proof {
                assert(v@.subrange(0, 1) =~= seq![c]);
                lemma_predef(g.ctx, top.f, p@, c);
                lemma_ref_leaf(g, old(out)@, out@, st@, fr, q as int, nd);
            }
            let ghost o1 = seq![nd];
            (RefR::Mid(Ghost(o1)), Ghost(c0 + c1 + c2@ + 4))
        },
        Look::Bad => (RefR::Fail, Ghost(c0 + c1 + 2)),
    }
}

} // verus!
