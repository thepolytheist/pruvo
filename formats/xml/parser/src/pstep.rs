//! The tree walk's steps (decision 0018, step 6: the tree): each reads one event of the top
//! frame's text, or closes the top frame, keeping the walk's state (`pframe::winv`).

use crate::atts::Att;
use crate::badnames::Names;
use crate::element::{Event, Kind};
#[cfg(verus_only)]
use crate::element::{event_ok, kind_lang, tags_atts, tiles};
use crate::firstdef::BGroup;
use crate::getab::GeTab;
use crate::pframe::*;
#[cfg(verus_only)]
use crate::ptree::run_ok;
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_xml_spec::cdata::p_cd_sect;
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{legal_char_ref, ref_name, rt_of};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::attxs;
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::{evs as evv, ser_list};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::ser_node;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treel::{char_leaf_l, content_l, item_l, tree_item_l};
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_entity_ref, p_reference};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use pruvo_xml_spec::tree::RawNode;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::*;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawAttribute, RawElement, TreeCtx};
use vstd::prelude::*;

verus! {

// --- The tables ----------------------------------------------------------------------------------

/// The tables a start tag's attributes are read with (`tagall::tag_atts`), and the entities.
pub struct Tabs {
    pub o: Vec<u32>,
    pub tg: Vec<BGroup>,
    pub tge: Vec<Att>,
    pub dg: Vec<BGroup>,
    pub dge: Vec<Att>,
    pub vals: Vec<Option<Vec<u32>>>,
    pub ord: Vec<Vec<usize>>,
    pub nl: Names,
    pub ids: Vec<usize>,
    pub g: GeTab,
    pub rts: Vec<Option<Vec<u32>>>,
    /// Each text's lookups of its references (`evlk::ev_lks`): the document's, then each
    /// replacement text's (`lks_ok`).
    pub lks: Vec<Vec<Option<Option<usize>>>>,
}

/// The tables are as `tag_atts` needs them.
pub open spec fn tabs_ok(tb: &Tabs, ctx: TreeCtx, bs: Seq<int>, kp: Seq<(int, int)>, k: nat) -> bool {
    &&& crate::tagatts::types_ok(tb.o@, ctx, tb.tg@)
    &&& crate::tagatts::ge_of(tb.tge@, tb.tg@)
    &&& crate::dntab::dtab_ok(tb.o@, ctx, tb.dg@, tb.vals@, kp)
    &&& crate::tagatts::ge_of(tb.dge@, tb.dg@)
    &&& tb.ord@.len() == tb.dg@.len()
    &&& forall|q: int| 0 <= q < tb.dg@.len() ==> crate::dorder::by_place(tb.dg@[q].atts@, (#[trigger] tb.ord@[q])@)
    &&& tb.tg@.len() <= k
    &&& tb.dg@.len() <= k
    &&& forall|q: int| 0 <= q < tb.tg@.len() ==> (#[trigger] tb.tg@[q]).atts@.len() <= k
    &&& forall|q: int| 0 <= q < tb.dg@.len() ==> (#[trigger] tb.dg@[q]).atts@.len() <= k
    &&& crate::anorm::nctx(&tb.nl, tb.ids@, &tb.g, tb.rts@, ctx.x, bs)
}

/// `tb.lks` holds the lookups of each text's references (`evlk::lks_of`) in `tb.nl`: the
/// document's, then each replacement text the walk can read (`tv`).
pub open spec fn lks_ok(g: G, tb: &Tabs) -> bool {
    &&& tb.lks@.len() == g.rw.len() + 1
    &&& forall|ti: int| 0 <= ti < tb.lks@.len() && tv(g, ti) ==> crate::evlk::lks_of(&tb.nl, tx(g, ti), tev(g, ti), (#[trigger] tb.lks@[ti])@)
}

/// What every step reads.
pub open spec fn wctx(g: G, t: Seq<u32>, evs0: Seq<Event>, atts0: Seq<Att>, rw: Seq<RtW>, tb: &Tabs, bs: Seq<int>, kp: Seq<(int, int)>, k: nat) -> bool {
    &&& g_is(g, t, evs0, atts0, rw)
    &&& tabs_ok(tb, g.ctx, bs, kp, k)
    &&& g.rts == tb.rts@
    &&& lks_ok(g, tb)
}

/// The rate of a step, per character of the events it reads, with `kn` names bound.
pub open spec fn wr(kn: nat) -> nat {
    5 * clog(kn) + 70
}

/// The event at `q` of the top frame's text.
pub open spec fn cur(g: G, fr: Seq<Fr>, q: int) -> Event {
    tev(g, fr.last().ti)[q]
}

/// The length of event `q` of the top frame's text.
pub open spec fn elen(g: G, fr: Seq<Fr>, q: int) -> nat {
    (cur(g, fr, q).end - cur(g, fr, q).start) as nat
}

/// The facts of the event at `q` of the top frame's text.
pub proof fn lemma_cur(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        winv(g, out, st, fr, q),
        q < tev(g, fr.last().ti).len(),
    ensures
        event_ok(tx(g, fr.last().ti), cur(g, fr, q)),
        tags_atts(tx(g, fr.last().ti), tev(g, fr.last().ti), tat(g, fr.last().ti)),
        tiles(tx(g, fr.last().ti), tev(g, fr.last().ti), tbeg(g, fr.last().ti), te(g, fr.last().ti)),
        0 <= tbeg(g, fr.last().ti) <= te(g, fr.last().ti) <= tx(g, fr.last().ti).len(),
        fr.last().i == cur(g, fr, q).start,
        pos(g, fr.last().ti, q + 1) == cur(g, fr, q).end,
        fr_self(g, fr.last(), st.last()),
        fr.last().dd >= 1,
{
    let top = fr.last();
    assert(fr_self(g, fr[fr.len() - 1], st[st.len() - 1]));
    lemma_text(g, top.ti);
    lemma_ps_next(tx(g, top.ti), tev(g, top.ti), tbeg(g, top.ti), te(g, top.ti), q);
}

// --- After an item -------------------------------------------------------------------------------

/// The top frame takes an item and the character data after it.
#[verifier::spinoff_prover]
proof fn lemma_item_done(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int, oi: Seq<RawNode>, q2: int, oc: Seq<RawNode>) -> (nt: Fr)
    requires
        wbase(g, st, fr),
        0 <= q <= q2 <= tev(g, fr.last().ti).len(),
        fr.last().i < pos(g, fr.last().ti, q) <= pos(g, fr.last().ti, q2) <= tx(g, fr.last().ti).len(),
        item_l(ecf(g.ctx, fr.last().f), elf(g.ctx, fr.last().f, fr.last().dd))(
            tx(g, fr.last().ti).subrange(fr.last().i, pos(g, fr.last().ti, q)),
            oi,
        ),
        cdo()(tx(g, fr.last().ti).subrange(pos(g, fr.last().ti, q), pos(g, fr.last().ti, q2)), oc),
        fr.last().dd >= tev(g, fr.last().ti).len() - q,
        run_ok(out, fr.last().rpre, run(fr.last()) + oi + oc),
    ensures
        nt == (Fr { os: fr.last().os + (oi + oc), i: pos(g, fr.last().ti, q2), ..fr.last() }),
        winv(g, out, st, fr.update(fr.len() - 1, nt), q2),
{
    hide(wbase);
    hide(item_l);
    hide(tree_item_l);
    hide(in_t_star);
    hide(cdo);
    hide(run_ok);
    hide(ecf);
    hide(elf);
    hide(tag_attributes);
    hide(p_stag);
    hide(rt_of);
    hide(winv);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    let top = fr.last();
    let nt = Fr { os: top.os + (oi + oc), i: pos(g, top.ti, q2), ..top };
    let ws = tx(g, top.ti);
    lemma_top_self(g, st, fr);
    lemma_cs_step_l(
        ecf(g.ctx, top.f),
        elf(g.ctx, top.f, top.dd),
        ws,
        top.j0,
        top.i,
        pos(g, top.ti, q),
        pos(g, top.ti, q2),
        top.os,
        oi,
        oc,
    );
    assert(fr_content(g.ctx, ws, nt));
    lemma_self_content(g, top, nt, st.last());
    lemma_top_update(g, st, fr, nt);
    let f2 = fr.update(fr.len() - 1, nt);
    assert(f2.last() == nt);
    assert(run(top) + oi + oc =~= run(nt));
    assert(winv(g, out, st, f2, q2)) by {
        reveal(winv);
    }
    nt
}

/// **An item read**: the character data after it, if any, and the top frame takes both.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
pub fn item_done(
    out: &mut Vec<EventX>,
    st: &[XF],
    q: usize,
    t: &[u32],
    evs0: &[Event],
    atts0: &[Att],
    rw: &[RtW],
    Ghost(g): Ghost<G>,
    Ghost(fr): Ghost<Seq<Fr>>,
    Ghost(oi): Ghost<Seq<RawNode>>,
) -> (r: (usize, Ghost<Seq<Fr>>, Ghost<nat>))
    requires
        g_is(g, t@, evs0@, atts0@, rw@),
        wmid(g, old(out)@, st@, fr, q as int, oi),
    ensures
        winv(g, final(out)@, st@, r.1@, r.0 as int),
        r.1@.len() == fr.len(),
        same_but_content(fr.last(), r.1@.last()),
        forall|i: int| 0 <= i < fr.len() - 1 ==> r.1@[i] == fr[i],
        q <= r.0 <= q + 1,
        pos(g, fr.last().ti, q as int) <= pos(g, fr.last().ti, r.0 as int),
        r.2@ <= 2 * (pos(g, fr.last().ti, r.0 as int) - pos(g, fr.last().ti, q as int)) + 38,
        crate::pcomp::hmid(g, st@, fr, q as int) ==> crate::pcomp::hinv(g, st@, r.1@, r.0 as int),
        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    hide(wbase);
    hide(item_l);
    hide(run_ok);
    let ghost top = fr.last();
    proof {
        lemma_top_self(g, st@, fr);
        lemma_text(g, top.ti);
    }
    let x = st[st.len() - 1];
    let (w, evs, _a) = text_at(t, evs0, atts0, rw, x.ti, Ghost(g));
    let (q2, Ghost(oc), Ghost(c)) = take_cd(
        out,
        w,
        evs,
        q,
        x.pl,
        Ghost(top.rpre),
        Ghost(run(top) + oi),
        Ghost(tbeg(g, top.ti)),
        Ghost(te(g, top.ti)),
    );
    let ghost nt = lemma_item_done(g, out@, st@, fr, q as int, oi, q2 as int, oc);
    proof {
        if crate::pcomp::hmid(g, st@, fr, q as int) {
            crate::pcomp::lemma_h_take(g, st@, fr, q as int, q2 as int, nt);
        }
    }
    (q2, Ghost(fr.update(fr.len() - 1, nt)), Ghost(c + 1))
}

/// `ptrace::lemma_cs_step`, restated over `item_l`.
proof fn lemma_cs_step_l(
    ec: Traced<RawNode>,
    el: Traced<RawNode>,
    s: Seq<u32>,
    j0: int,
    i: int,
    k: int,
    j: int,
    os: Seq<RawNode>,
    oi: Seq<RawNode>,
    oc: Seq<RawNode>,
)
    requires
        0 <= j0 <= i < k <= j <= s.len(),
        in_t_star(tree_item_l(ec, el), s.subrange(j0, i), os),
        item_l(ec, el)(s.subrange(i, k), oi),
        cdo()(s.subrange(k, j), oc),
    ensures
        in_t_star(tree_item_l(ec, el), s.subrange(j0, j), os + (oi + oc)),
{
    crate::ptrace::lemma_cs_step(ec, el, s, j0, i, k, j, os, oi, oc);
}

/// **A frame's first text**: the character data from where its content begins, if any.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[allow(clippy::too_many_arguments)]
pub fn begin(
    out: &mut Vec<EventX>,
    st: &[XF],
    q: usize,
    t: &[u32],
    evs0: &[Event],
    atts0: &[Att],
    rw: &[RtW],
    Ghost(g): Ghost<G>,
    Ghost(fr): Ghost<Seq<Fr>>,
) -> (r: (usize, Ghost<Seq<Fr>>, Ghost<nat>))
    requires
        g_is(g, t@, evs0@, atts0@, rw@),
        wbase(g, st@, fr),
        fr.last().lo == fr.last().j0 == fr.last().i,
        fr.last().o0 == Seq::<RawNode>::empty(),
        fr.last().os == Seq::<RawNode>::empty(),
        q <= tev(g, fr.last().ti).len(),
        fr.last().i == pos(g, fr.last().ti, q as int),
        fr.last().dd >= tev(g, fr.last().ti).len() - q,
        run_ok(old(out)@, fr.last().rpre, run(fr.last())),
    ensures
        winv(g, final(out)@, st@, r.1@, r.0 as int),
        r.1@.len() == fr.len(),
        same_but_content(fr.last(), r.1@.last()),
        forall|i: int| 0 <= i < fr.len() - 1 ==> r.1@[i] == fr[i],
        q <= r.0 <= q + 1,
        pos(g, fr.last().ti, q as int) <= pos(g, fr.last().ti, r.0 as int),
        r.2@ <= 2 * (pos(g, fr.last().ti, r.0 as int) - pos(g, fr.last().ti, q as int)) + 38,
        crate::pcomp::hbeg(g, st@, fr) ==> crate::pcomp::hinv(g, st@, r.1@, r.0 as int),
        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    let ghost top = fr.last();
    let x = st[st.len() - 1];
    proof {
        assert(fr_self(g, fr[fr.len() - 1], st@[st@.len() - 1]));
        lemma_text(g, top.ti);
    }
    let (w, evs, _a) = text_at(t, evs0, atts0, rw, x.ti, Ghost(g));
    let (q2, Ghost(oc), Ghost(c)) = take_cd(
        out,
        w,
        evs,
        q,
        x.pl,
        Ghost(top.rpre),
        Ghost(run(top)),
        Ghost(tbeg(g, top.ti)),
        Ghost(te(g, top.ti)),
    );
    let ghost j = pos(g, top.ti, q2 as int);
    let ghost nt = Fr { o0: oc, j0: j, i: j, ..top };
    proof {
        let ws = tx(g, top.ti);
        assert(ws.subrange(j, j).len() == 0);
        assert(in_t_star(tree_item_l(ecf(g.ctx, nt.f), elf(g.ctx, nt.f, nt.dd)), ws.subrange(j, j), Seq::<RawNode>::empty()));
        assert(fr_content(g.ctx, ws, nt));
        assert(fr_self(g, nt, st@.last()));
        lemma_top_update(g, st@, fr, nt);
        let f2 = fr.update(fr.len() - 1, nt);
        assert(f2.last() == nt);
        assert(run(top) + oc =~= run(nt));
        if crate::pcomp::hbeg(g, st@, fr) {
            crate::pcomp::lemma_h_begin(g, st@, fr, q as int);
            crate::pcomp::lemma_h_take(g, st@, fr, q as int, q2 as int, nt);
        }
    }
    (q2, Ghost(fr.update(fr.len() - 1, nt)), Ghost(c + 1))
}

// --- Leaves --------------------------------------------------------------------------------------

/// **A CDATA section, comment or PI**: its node, an item of the top frame's content.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[allow(clippy::too_many_arguments)]
pub fn step_leaf(
    out: &mut Vec<EventX>,
    st: &[XF],
    q: usize,
    t: &[u32],
    evs0: &[Event],
    atts0: &[Att],
    rw: &[RtW],
    Ghost(g): Ghost<G>,
    Ghost(fr): Ghost<Seq<Fr>>,
) -> (r: (Ghost<Seq<RawNode>>, Ghost<nat>))
    requires
        g_is(g, t@, evs0@, atts0@, rw@),
        winv(g, old(out)@, st@, fr, q as int),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q as int).kind == Kind::CData || cur(g, fr, q as int).kind == Kind::Comment || cur(g, fr, q as int).kind
            == Kind::PI,
    ensures
        wmid(g, final(out)@, st@, fr, q + 1, r.0@),
        r.1@ <= 6 * elen(g, fr, q as int) + 41,
        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
{
    let ghost top = fr.last();
    let ghost ec = ecf(g.ctx, top.f);
    let ghost el = elf(g.ctx, top.f, top.dd);
    let x = st[st.len() - 1];
    proof {
        lemma_cur(g, out@, st@, fr, q as int);
    }
    let (w, evs, _a) = text_at(t, evs0, atts0, rw, x.ti, Ghost(g));
    let ev = evs[q];
    let ghost s = w@.subrange(ev.start as int, ev.end as int);
    let ghost acc = run(top);
    match ev.kind {
        Kind::CData => {
            let (Ghost(nd), Ghost(c)) = crate::pleaf::emit_cdata(out, w, ev.start, ev.end, x.pl, Ghost(top.rpre), Ghost(acc));
            proof {
                assert(kind_lang(ev.kind) == p_cd_sect());
                assert(item_l(ec, el)(s, seq![nd]));
                assert(acc.push(nd) =~= acc + seq![nd]);
            }
            let ghost o1 = seq![nd];
            (Ghost(o1), Ghost(c + 1))
        },
        Kind::Comment => {
            let (Ghost(nd), Ghost(c)) = crate::pleaf::emit_comment(out, w, ev.start, ev.end, Ghost(top.rpre), Ghost(acc));
            proof {
                assert(kind_lang(ev.kind) == p_comment());
                assert(item_l(ec, el)(s, seq![nd]));
                assert(acc.push(nd) =~= acc + seq![nd]);
            }
            let ghost o1 = seq![nd];
            (Ghost(o1), Ghost(c + 1))
        },
        _ => {
            let (Ghost(nd), Ghost(c)) = crate::pleaf::emit_pi(out, w, ev.start, ev.end, Ghost(top.rpre), Ghost(acc));
            proof {
                assert(ev.kind == Kind::PI);
                assert(kind_lang(ev.kind) == p_pi());
                assert(item_l(ec, el)(s, seq![nd]));
                assert(acc.push(nd) =~= acc + seq![nd]);
            }
            let ghost o1 = seq![nd];
            (Ghost(o1), Ghost(c + 1))
        },
    }
}

} // verus!
