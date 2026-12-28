//! The tree walk's tags (decision 0018, step 6: the tree): a start tag opens an element and its
//! frame, an empty-element tag is an element, and an end tag closes the top frame's element.

use crate::atts::Att;
use crate::element::Event;
#[cfg(verus_only)]
use crate::element::Kind;
#[cfg(verus_only)]
use crate::element::{event_ok, kind_lang, tags_atts, tiles};
use crate::pframe::*;
use crate::pstep::*;
#[cfg(verus_only)]
use crate::ptree::run_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::rt_of;
use pruvo_xml_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::attxs;
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::{evs as evv, ser_list};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treel::{content_l, item_l, tree_item_l};
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::*;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawAttribute, RawElement};
use pruvo_xml_spec::tree::{RawNode, TreeCtx};
use vstd::prelude::*;

verus! {

/// What a tag's attributes may cost: `tagall::ta_cost` of what it read.
pub open spec fn tag_cost(k: nat, kn: nat, l: int, sz: nat, nsp: int, part: Seq<AttX>) -> nat {
    let c = crate::tagall::ta_cost(k, kn, l, sz as int, nsp, crate::tagdflt::alen(part), part.len() as int);
    if c >= 0 {
        c as nat
    } else {
        0
    }
}

/// What a tag's attributes cost, `tc`, is paid for: `tag_cost` of a read `sz` within the measures
/// of the tag's references, and of defaults `part` within the attributes it gives.
pub open spec fn tag_paid(x: Seq<u32>, w: Seq<u32>, ev: Event, k: nat, kn: nat, tc: nat, out: Option<(Vec<u32>, Vec<AttX>)>) -> bool {
    &&& 1 <= ev.end - ev.start
    &&& 0 <= ev.att_hi - ev.att_lo <= ev.end - ev.start
    &&& exists|sz: nat, part: Seq<AttX>|
        #![trigger tag_cost(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)]
        #![trigger tag_cost_ok(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)]
        (out is None ==> tc == tag_cost(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)) && crate::readle::le_meas(
            x,
            crate::wpot::erefs(w, ev),
            sz,
        ) && (out matches Some(p) ==> tc == tag_cost_ok(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part) && crate::tagdflt::alen(part)
            + part.len() <= crate::tagdflt::alen(p.1@) + p.1@.len())
}

/// A step's tag cost `tc` is paid for: `tag_cost` of a read within the measures of the tag's
/// references, and, when the step opened its element (`ok`), of defaults within `dw`, what the
/// step added to the output's attribute weight (`ptree::svw`).
pub open spec fn step_paid(x: Seq<u32>, w: Seq<u32>, ev: Event, k: nat, kn: nat, tc: nat, dw: int, ok: bool) -> bool {
    &&& 1 <= ev.end - ev.start
    &&& 0 <= ev.att_hi - ev.att_lo <= ev.end - ev.start
    &&& exists|sz: nat, part: Seq<AttX>|
        #![trigger tag_cost(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)]
        #![trigger tag_cost_ok(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)]
        (!ok ==> tc == tag_cost(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)) && crate::readle::le_meas(
            x,
            crate::wpot::erefs(w, ev),
            sz,
        ) && (ok ==> tc == tag_cost_ok(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part) && crate::tagdflt::alen(part) + part.len()
            <= dw)
}

/// Attributes weigh their names, values and one each (`nsptab::avsz`).
pub proof fn lemma_avsz_attxs(a: Seq<AttX>)
    ensures
        crate::nsptab::avsz(attxs(a), a.len() as int) == crate::tagdflt::alen(a) + a.len(),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_avsz_attxs(b);
        assert forall|i: int| 0 <= i < b.len() implies attxs(a)[i] == attxs(b)[i] by {}
        lemma_avsz_prefix(attxs(a), attxs(b), b.len() as int);
    }
}

/// The weight of a prefix the two lists share.
proof fn lemma_avsz_prefix(a: Seq<RawAttribute>, b: Seq<RawAttribute>, k: int)
    requires
        0 <= k <= a.len(),
        k <= b.len(),
        forall|i: int| 0 <= i < k ==> a[i] == b[i],
    ensures
        crate::nsptab::avsz(a, k) == crate::nsptab::avsz(b, k),
    decreases k,
{
    if k > 0 {
        lemma_avsz_prefix(a, b, k - 1);
    }
}

/// The attributes `v[lo..x]` from `m` start at least one character apart.
proof fn lemma_bd_count(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        crate::atts::atts_tile(t, v, lo, hi, m),
        lo <= x <= hi,
    ensures
        crate::atts::bd(v, lo, m, x) >= m + (x - lo),
    decreases x - lo,
{
    if x > lo {
        lemma_bd_count(t, v, lo, hi, m, x - 1);
        assert(crate::atts::att_ok(t, crate::atts::bd(v, lo, m, x - 1), v[x - 1]));
    }
}

/// A tag has no more attributes than characters.
pub proof fn lemma_nsp_le(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int)
    requires
        crate::tags::tag_parts(t, i, m, v, lo, hi, cl, j),
    ensures
        0 <= hi - lo <= j - i,
{
    reveal(crate::tags::tag_parts);
    assert(lo <= hi) by {
        reveal(crate::atts::atts_tile);
    }
    lemma_bd_count(t, v, lo, hi, m, hi);
}

/// A rate per character of a tag and of what it reads.
pub open spec fn tag_rate(k: nat, kn: nat) -> int {
    (10 * (crate::sortnames::clog(k) + 1) + crate::anorm::nrate(kn) + 50) as int
}

/// **A tag's cost when it has its attributes**: within twice `tag_rate` per character of the tag
/// and of what it reads, and 39 per unit of the defaults it receives.
pub proof fn lemma_tag_cost_le(k: nat, kn: nat, l: int, sz: nat, nsp: int, part: Seq<AttX>)
    requires
        1 <= l,
        0 <= nsp <= l,
    ensures
        tag_cost_ok(k, kn, l, sz, nsp, part) <= 2 * tag_rate(k, kn) * (l + sz) + 39 * (crate::tagdflt::alen(part) + part.len()),
{
    let ck = crate::sortnames::clog(k) as int + 1;
    let nr = crate::anorm::nrate(kn) as int;
    let al = crate::tagdflt::alen(part);
    let nd = part.len() as int;
    let z = sz as int;
    crate::tagall::lemma_alen_nonneg_pub(part);
    let c = crate::tagall::ta_cost_ok(k, kn, l, z, nsp, al, nd);
    assert(c == 2 * (ck * (l + 3) + 1) + (ck * (l + 3 * nsp) + (nr + 4) * (l + z) + 5 * l + 27 * nsp + 1) + 4 * (k as int) + 3 + nsp * (1 + (
        ck * (0 + 3) + 1)) + ck * l + 4 * al + 35 * nd + 4 - 4 * (k as int) + 4 * (nd + nsp)) by {
        reveal(crate::tagatts::find_cost);
        reveal(crate::tagatts::spa_cost);
    }
    assert(c <= 2 * (10 * ck + nr + 50) * (l + z) + 39 * (al + nd)) by (nonlinear_arith)
        requires
            c == 2 * (ck * (l + 3) + 1) + (ck * (l + 3 * nsp) + (nr + 4) * (l + z) + 5 * l + 27 * nsp + 1) + 4 * (k as int) + 3 + nsp * (1
                + (ck * (0 + 3) + 1)) + ck * l + 4 * al + 35 * nd + 4 - 4 * (k as int) + 4 * (nd + nsp),
            1 <= l,
            0 <= nsp <= l,
            ck >= 1,
            nr >= 0,
            z >= 0,
            al >= 0,
            nd >= 0,
    ;
}

/// **A step that opened its element paid within `tag_rate`** per character of the tag and per unit
/// of its references' weight, twice, and 39 per unit it added to the output's attribute weight.
pub proof fn lemma_step_paid_le(x: Seq<u32>, w: Seq<u32>, ev: Event, k: nat, kn: nat, tc: nat, dw: int, ok: bool)
    requires
        step_paid(x, w, ev, k, kn, tc, dw, ok),
        ok,
        forall|i: int|
            0 <= i < crate::wpot::erefs(w, ev).len() ==> #[trigger] crate::readle::has_meas(
                x,
                crate::wpot::erefs(w, ev)[i].0,
                crate::wpot::erefs(w, ev)[i].1,
            ),
    ensures
        tc <= 2 * tag_rate(k, kn) * ((ev.end - ev.start) + crate::readle::msum(x, crate::wpot::erefs(w, ev))) + 39 * dw,
{
    let (sz, part) = choose|sz: nat, part: Seq<AttX>|
        #![trigger tag_cost(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)]
        #![trigger tag_cost_ok(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)]
        (!ok ==> tc == tag_cost(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)) && crate::readle::le_meas(
            x,
            crate::wpot::erefs(w, ev),
            sz,
        ) && (ok ==> tc == tag_cost_ok(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part) && crate::tagdflt::alen(part) + part.len()
            <= dw);
    crate::readle::lemma_le_msum(x, crate::wpot::erefs(w, ev), sz);
    lemma_tag_cost_le(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part);
    let r = tag_rate(k, kn);
    let l = ev.end - ev.start;
    let m = crate::readle::msum(x, crate::wpot::erefs(w, ev)) as int;
    assert(r >= 0);
    assert(2 * r * (l + sz) <= 2 * r * (l + m)) by (nonlinear_arith)
        requires
            r >= 0,
            sz <= m,
    ;
}

/// **The document element's start tag paid within `tag_rate`**, as a step that opened its element
/// does (`lemma_step_paid_le`), with the attributes it gives.
pub proof fn lemma_tag_paid_le(x: Seq<u32>, w: Seq<u32>, ev: Event, k: nat, kn: nat, tc: nat, out: Option<(Vec<u32>, Vec<AttX>)>)
    requires
        tag_paid(x, w, ev, k, kn, tc, out),
        out is Some,
        forall|i: int|
            0 <= i < crate::wpot::erefs(w, ev).len() ==> #[trigger] crate::readle::has_meas(
                x,
                crate::wpot::erefs(w, ev)[i].0,
                crate::wpot::erefs(w, ev)[i].1,
            ),
    ensures
        tc <= 2 * tag_rate(k, kn) * ((ev.end - ev.start) + crate::readle::msum(x, crate::wpot::erefs(w, ev))) + 39 * (
        crate::tagdflt::alen(out->Some_0.1@) + out->Some_0.1@.len()),
{
    let (sz, part) = choose|sz: nat, part: Seq<AttX>|
        #![trigger tag_cost(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)]
        #![trigger tag_cost_ok(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)]
        (out is None ==> tc == tag_cost(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)) && crate::readle::le_meas(
            x,
            crate::wpot::erefs(w, ev),
            sz,
        ) && (out matches Some(p) ==> tc == tag_cost_ok(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part) && crate::tagdflt::alen(part)
            + part.len() <= crate::tagdflt::alen(p.1@) + p.1@.len());
    let dw = crate::tagdflt::alen(out->Some_0.1@) + out->Some_0.1@.len();
    assert(step_paid(x, w, ev, k, kn, tc, dw, true)) by {
        assert(tc == tag_cost_ok(k, kn, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part));
    }
    lemma_step_paid_le(x, w, ev, k, kn, tc, dw, true);
}

/// A tag's cost when it has its attributes (`tagall::ta_cost_ok`), as a natural number.
pub open spec fn tag_cost_ok(k: nat, kn: nat, l: int, sz: nat, nsp: int, part: Seq<AttX>) -> nat {
    let c = crate::tagall::ta_cost_ok(k, kn, l, sz as int, nsp, crate::tagdflt::alen(part), part.len() as int);
    if c >= 0 {
        c as nat
    } else {
        0
    }
}

/// The element type a start tag's attributes are read for is the tag's name.
pub proof fn lemma_ta_name(ctx: TreeCtx, t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int, n: Seq<u32>, ats: Seq<RawAttribute>)
    requires
        crate::tags::tag_parts(t, i, m, v, lo, hi, cl, j),
        tag_attributes(ctx, t.subrange(i, j), n, ats),
    ensures
        n == t.subrange(i + 1, m),
{
    crate::tagparts::lemma_tag_parts(t, i, m, v, lo, hi, cl, j);
    let (ps, _ks, _pos) = pruvo_xml_spec::interp::attrs::lemma_ta_witness(ctx, t.subrange(i, j), n, ats);
    pruvo_xml_spec::interp::tags::lemma_tag_parts_unique(t.subrange(i, j), ps, crate::tagparts::tps(t, i, m, v, lo, hi));
    assert(crate::tagparts::tps(t, i, m, v, lo, hi)[0] == t.subrange(i + 1, m));
}

/// **A start or empty-element tag's element type and attributes** (`tree::tag_attributes`), or
/// `None` when it has none. `r.2` is what its attributes may cost.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
#[allow(clippy::type_complexity)]
pub fn tag_node(
    w: &[u32],
    evs: &[Event],
    atts: &[Att],
    q: usize,
    tb: &Tabs,
    Ghost(ctx): Ghost<TreeCtx>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(kp): Ghost<Seq<(int, int)>>,
    Ghost(k): Ghost<nat>,
) -> (r: (Option<(Vec<u32>, Vec<AttX>)>, Ghost<nat>, Ghost<nat>))
    requires
        tabs_ok(tb, ctx, bs, kp, k),
        tags_atts(w@, evs@, atts@),
        q < evs@.len(),
        event_ok(w@, evs@[q as int]),
        evs@[q as int].kind == Kind::STag || evs@[q as int].kind == Kind::EmptyTag,
    ensures
        r.0 matches Some(p) ==> p.0@ == w@.subrange(evs@[q as int].start + 1, evs@[q as int].name_end as int) && tag_attributes(
            ctx,
            w@.subrange(evs@[q as int].start as int, evs@[q as int].end as int),
            p.0@,
            attxs(p.1@),
        ),
        r.1@ <= 4 * (evs@[q as int].end - evs@[q as int].start) + 20 + r.2@,
        r.0 is None ==> forall|n: Seq<u32>, a: Seq<RawAttribute>|
            !#[trigger] tag_attributes(ctx, w@.subrange(evs@[q as int].start as int, evs@[q as int].end as int), n, a),
        tag_paid(ctx.x, w@, evs@[q as int], k, tb.nl.v@.len() as nat, r.2@, r.0),
{
    hide(tags_atts);
    hide(tabs_ok);
    let ev = evs[q];
    proof {
        assert(crate::tags::tag_parts(
            w@,
            ev.start as int,
            ev.name_end as int,
            atts@,
            ev.att_lo as int,
            ev.att_hi as int,
            crate::tags::cl_of(ev.kind is EmptyTag),
            ev.end as int,
        )) by {
            reveal(tags_atts);
        }
        assert(crate::tagatts::types_ok(tb.o@, ctx, tb.tg@) && crate::tagatts::ge_of(tb.tge@, tb.tg@) && crate::dntab::dtab_ok(
            tb.o@,
            ctx,
            tb.dg@,
            tb.vals@,
            kp,
        ) && crate::tagatts::ge_of(tb.dge@, tb.dg@) && tb.ord@.len() == tb.dg@.len() && (forall|q: int|
            0 <= q < tb.dg@.len() ==> crate::dorder::by_place(tb.dg@[q].atts@, (#[trigger] tb.ord@[q])@)) && tb.tg@.len() <= k
            && tb.dg@.len() <= k && (forall|q: int| 0 <= q < tb.tg@.len() ==> (#[trigger] tb.tg@[q]).atts@.len() <= k) && (forall|q: int|
            0 <= q < tb.dg@.len() ==> (#[trigger] tb.dg@[q]).atts@.len() <= k) && crate::anorm::nctx(
            &tb.nl,
            tb.ids@,
            &tb.g,
            tb.rts@,
            ctx.x,
            bs,
        )) by {
            reveal(tabs_ok);
        }
        reveal(crate::tags::tag_parts);
    }
    let (ra, Ghost(sz), Ghost(part), Ghost(c1)) = crate::tagall::tag_atts(
        w,
        atts,
        ev.att_lo,
        ev.att_hi,
        ev.start,
        ev.name_end,
        tb.o.as_slice(),
        tb.tg.as_slice(),
        tb.tge.as_slice(),
        tb.dg.as_slice(),
        tb.dge.as_slice(),
        tb.vals.as_slice(),
        tb.ord.as_slice(),
        &tb.nl,
        tb.ids.as_slice(),
        &tb.g,
        tb.rts.as_slice(),
        Ghost(crate::tags::cl_of(ev.kind is EmptyTag)),
        Ghost(ev.end as int),
        Ghost(ctx),
        Ghost(bs),
        Ghost(kp),
        Ghost(k),
    );
    let ghost tc = if ra is Some {
        tag_cost_ok(k, tb.nl.v@.len() as nat, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)
    } else {
        tag_cost(k, tb.nl.v@.len() as nat, ev.end - ev.start, sz, ev.att_hi - ev.att_lo, part)
    };
    proof {
        crate::wpot::lemma_tag_scan(
            w@,
            ev.start as int,
            ev.name_end as int,
            atts@,
            ev.att_lo as int,
            ev.att_hi as int,
            crate::tags::cl_of(ev.kind is EmptyTag),
            ev.end as int,
        );
        assert(crate::wpot::erefs(w@, ev) == crate::wpot::avals(w@, atts@, ev.att_lo as int, ev.att_hi as int));
        lemma_nsp_le(
            w@,
            ev.start as int,
            ev.name_end as int,
            atts@,
            ev.att_lo as int,
            ev.att_hi as int,
            crate::tags::cl_of(ev.kind is EmptyTag),
            ev.end as int,
        );
    }
    match ra {
        Some(a) => {
            let (n, Ghost(c2)) = crate::rtext::copy_span(w, ev.start + 1, ev.name_end);
            proof {
                assert(c2 <= 4 * (ev.end - ev.start) + 12);
            }
            (Some((n, a)), Ghost(c1 + c2 + 1), Ghost(tc))
        },
        None => {
            proof {
                assert forall|n: Seq<u32>, a: Seq<RawAttribute>|
                    !#[trigger] tag_attributes(ctx, w@.subrange(ev.start as int, ev.end as int), n, a) by {
                    if tag_attributes(ctx, w@.subrange(ev.start as int, ev.end as int), n, a) {
                        lemma_ta_name(
                            ctx,
                            w@,
                            ev.start as int,
                            ev.name_end as int,
                            atts@,
                            ev.att_lo as int,
                            ev.att_hi as int,
                            crate::tags::cl_of(ev.kind is EmptyTag),
                            ev.end as int,
                            n,
                            a,
                        );
                    }
                }
            }
            (None, Ghost(c1 + 1), Ghost(tc))
        },
    }
}

/// The frame a start tag opens, read from where the tag ends.
pub open spec fn elem_frame(top: Fr, ev: Event, n: Seq<u32>, ats: Seq<RawAttribute>, hk: (int, int)) -> Fr {
    Fr {
        ti: top.ti,
        rf: false,
        f: top.f,
        dd: (top.dd - 1) as nat,
        lo: ev.end as int,
        j0: ev.end as int,
        i: ev.end as int,
        o0: Seq::empty(),
        os: Seq::empty(),
        a: ev.start as int,
        n,
        ats,
        nm: top.nm,
        r: top.r,
        rpre: top.rpre + ser_list(merge_text(run(top))) + seq![TEvent::Start(n, ats)],
        racc: Seq::empty(),
        hi: hk.0,
        ke: hk.1,
    }
}

/// The frames with the one a start tag opens.
#[verifier::spinoff_prover]
proof fn lemma_open(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int, n: Seq<u32>, ats: Seq<RawAttribute>, x: XF, hk: (int, int))
    requires
        winv(g, out, st, fr, q),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q).kind == Kind::STag,
        tag_attributes(g.ctx, tx(g, fr.last().ti).subrange(cur(g, fr, q).start as int, cur(g, fr, q).end as int), n, ats),
        x == (XF { ti: st.last().ti, q: (q + 1) as usize, rf: false, pl: x.pl, f: st.last().f }),
        x.pl == elem_frame(fr.last(), cur(g, fr, q), n, ats, hk).rpre.len(),
    ensures
        ({
            let nf = elem_frame(fr.last(), cur(g, fr, q), n, ats, hk);
            &&& wbase(g, st.update(st.len() - 1, XF { q: q as usize, ..st.last() }).push(x), fr.push(nf))
            &&& nf.dd >= tev(g, nf.ti).len() - (q + 1)
            &&& nf.i == pos(g, nf.ti, q + 1)
            &&& q + 1 <= tev(g, nf.ti).len()
        }),
{
    hide(wbase);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(tag_attributes);
    hide(in_t_star);
    hide(tree_item_l);
    let top = fr.last();
    let ev = cur(g, fr, q);
    let nf = elem_frame(top, ev, n, ats, hk);
    let w = tx(g, top.ti);
    lemma_cur(g, out, st, fr, q);
    lemma_top_self(g, st, fr);
    assert(kind_lang(ev.kind) == p_stag());
    assert(w.subrange(nf.lo, nf.j0).len() == 0);
    assert(in_t_star(tree_item_l(ecf(g.ctx, nf.f), elf(g.ctx, nf.f, nf.dd)), w.subrange(nf.j0, nf.i), nf.os)) by {
        reveal(in_t_star);
    }
    assert(fr_content(g.ctx, w, nf));
    assert(fr_self(g, nf, x));
    assert(fr_link(g, top, XF { q: q as usize, ..st.last() }, nf));
    lemma_push(g, st, fr, q as usize, x, nf);
}

/// **A start tag**: its element's frame on top, its content's first text read.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
#[allow(clippy::type_complexity)]
#[allow(unused_variables)]
pub fn push_elem(
    out: &mut Vec<EventX>,
    st: &mut Vec<XF>,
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
    Ghost(hk): Ghost<(int, int)>,
) -> (r: (Option<(usize, Ghost<Seq<Fr>>)>, Ghost<nat>, Ghost<nat>))
    requires
        wctx(g, t@, evs0@, atts0@, rw@, tb, bs, kp, k),
        winv(g, old(out)@, old(st)@, fr, q as int),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q as int).kind == Kind::STag,
    ensures
        r.0 matches Some(p) ==> winv(g, final(out)@, final(st)@, p.1@, p.0 as int) && p.1@.len() == fr.len() + 1 && p.0 > q
            && p.0 <= q + 2 && p.1@.last().ti == fr.last().ti && pos(g, fr.last().ti, p.0 as int) >= cur(g, fr, q as int).end,
        r.0 is Some ==> final(st)@.len() == old(st)@.len() + 1 && final(st)@.drop_last() == old(st)@.update(
            old(st)@.len() - 1,
            XF { q: q as usize, ..old(st)@.last() },
        ) && !final(st)@.last().rf && final(st)@.last().ti == old(st)@.last().ti && final(st)@.last().f == old(st)@.last().f,
        r.0 matches Some(p) ==> r.1@ <= 4 * elen(g, fr, q as int) + 2 * (pos(g, fr.last().ti, p.0 as int) - cur(g, fr, q as int).end) + 62 + r.2@,
        r.0 is None ==> r.1@ <= 4 * elen(g, fr, q as int) + 22 + r.2@,
        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) >= crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
        step_paid(g.ctx.x, tx(g, fr.last().ti), cur(g, fr, q as int), k, tb.nl.v@.len() as nat, r.2@, crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) - crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)), r.0 is Some),
        crate::pcomp::hinv(g, old(st)@, fr, q as int) && crate::pcomp::full_at(
            g.ctx,
            g.fa,
            fr.last().f,
            tx(g, fr.last().ti),
            fr.last().i,
            cur(g, fr, q as int).end as int,
            hk.0,
            hk.1,
        ) && hk.1 <= fr.last().hi && crate::pcomp::after_ok(g, fr.last(), hk.1) ==> r.0 is Some && (r.0 matches Some(p)
            ==> crate::pcomp::hinv(g, final(st)@, p.1@, p.0 as int)),
{
    hide(winv);
    hide(wbase);
    hide(tabs_ok);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(tag_attributes);
    hide(in_t_star);
    hide(tree_item_l);
    hide(fr_self);
    hide(run_ok);
    proof {
        lemma_cur(g, out@, st@, fr, q as int);
        lemma_winv(g, out@, st@, fr, q as int);
        lemma_top_x(g, st@, fr);
    }
    let x = st[st.len() - 1];
    let (w, evs, atts) = text_at(t, evs0, atts0, rw, x.ti, Ghost(g));
    let (tn, Ghost(c1), Ghost(tc)) = tag_node(w, evs, atts, q, tb, Ghost(g.ctx), Ghost(bs), Ghost(kp), Ghost(k));
    let ghost hyp = crate::pcomp::hinv(g, old(st)@, fr, q as int) && crate::pcomp::full_at(
        g.ctx,
        g.fa,
        fr.last().f,
        tx(g, fr.last().ti),
        fr.last().i,
        cur(g, fr, q as int).end as int,
        hk.0,
        hk.1,
    ) && hk.1 <= fr.last().hi && crate::pcomp::after_ok(g, fr.last(), hk.1);
    match tn {
        None => {
            proof {
                if hyp {
                    let (n, a) = choose|n: Seq<u32>, a: Seq<RawAttribute>|
                        #[trigger] pruvo_xml_spec::interp::attrs::tag_attributes_l(
                            g.ctx,
                            g.fa,
                            tx(g, fr.last().ti).subrange(fr.last().i, cur(g, fr, q as int).end as int),
                            n,
                            a,
                        );
                    pruvo_xml_spec::interp::treel::lemma_ta_l_sub(
                        g.ctx,
                        g.fa,
                        tx(g, fr.last().ti).subrange(fr.last().i, cur(g, fr, q as int).end as int),
                        n,
                        a,
                    );
                    assert(fr.last().i == evs@[q as int].start);
                    assert(false);
                }
            }
            (None, Ghost(c1 + 1), Ghost(tc))
        },
        Some((n, a)) => {
            let ghost top = fr.last();
            let ghost nf = elem_frame(top, evs@[q as int], n@, attxs(a@), hk);
            proof {
                lemma_avsz_attxs(a@);
            }
            crate::ptree::open_element(out, n, a, Ghost(top.rpre), Ghost(run(top)));
            let pl = out.len();
            proof {
                assert(merge_text(Seq::<RawNode>::empty()) =~= Seq::<RawNode>::empty());
                assert(ser_list(Seq::<RawNode>::empty()) =~= Seq::<TEvent>::empty());
                assert(evv(out@).len() == out@.len());
                assert(evv(out@) =~= nf.rpre) by {
                    reveal(run_ok);
                }
            }
            let ne = evs.len();
            proof {
                assert(q < ne);
            }
            let x2 = XF { ti: x.ti, q: q + 1, rf: false, pl, f: x.f };
            proof {
                lemma_open(g, old(out)@, st@, fr, q as int, n@, attxs(a@), x2, hk);
            }
            st.set(st.len() - 1, XF { q, ..x });
            st.push(x2);
            let ghost f2 = fr.push(nf);
            proof {
                assert(st@ == old(st)@.update(old(st)@.len() - 1, XF { q: q as usize, ..old(st)@.last() }).push(x2));
                assert(f2.last() == nf);
                assert(run(nf) =~= Seq::<RawNode>::empty());
                assert(run_ok(out@, nf.rpre, run(nf))) by {
                    reveal(run_ok);
                }
                if hyp {
                    crate::pcomp::lemma_h_push_elem(g, old(st)@, fr, q, x2, nf);
                }
            }
            let (q2, Ghost(f3), Ghost(c2)) = begin(out, st.as_slice(), q + 1, t, evs0, atts0, rw, Ghost(g), Ghost(f2));
            (Some((q2, Ghost(f3))), Ghost(c1 + c2 + 3), Ghost(tc))
        },
    }
}

/// The element of an empty-element tag, as the top frame's item.
#[verifier::spinoff_prover]
proof fn lemma_empty(g: G, out0: Seq<EventX>, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int, n: Seq<u32>, ats: Seq<RawAttribute>)
    requires
        winv(g, out0, st, fr, q),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q).kind == Kind::EmptyTag,
        tag_attributes(g.ctx, tx(g, fr.last().ti).subrange(cur(g, fr, q).start as int, cur(g, fr, q).end as int), n, ats),
        run_ok(
            out,
            fr.last().rpre,
            run(fr.last()).push(RawNode::Element(RawElement { name: n, attributes: ats, children: merge_text(Seq::<RawNode>::empty()) })),
        ),
    ensures
        wmid(
            g,
            out,
            st,
            fr,
            q + 1,
            seq![RawNode::Element(RawElement { name: n, attributes: ats, children: merge_text(Seq::<RawNode>::empty()) })],
        ),
{
    hide(wbase);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(tag_attributes);
    let top = fr.last();
    let ev = cur(g, fr, q);
    let w = tx(g, top.ti);
    let x = RawNode::Element(RawElement { name: n, attributes: ats, children: merge_text(Seq::<RawNode>::empty()) });
    lemma_cur(g, out0, st, fr, q);
    lemma_winv(g, out0, st, fr, q);
    assert(kind_lang(ev.kind) == p_empty_elem_tag());
    crate::ptrace::lemma_el_empty(g.ctx, ecf(g.ctx, top.f), top.dd, w, ev.start as int, ev.end as int, n, ats);
    assert(item_l(ecf(g.ctx, top.f), elf(g.ctx, top.f, top.dd))(w.subrange(ev.start as int, ev.end as int), seq![x]));
    assert(run(top).push(x) =~= run(top) + seq![x]);
}

/// **An empty-element tag**: its element, an item of the top frame's content.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
#[allow(clippy::type_complexity)]
pub fn empty_elem(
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
) -> (r: (Option<Ghost<Seq<RawNode>>>, Ghost<nat>, Ghost<nat>))
    requires
        wctx(g, t@, evs0@, atts0@, rw@, tb, bs, kp, k),
        winv(g, old(out)@, st@, fr, q as int),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q as int).kind == Kind::EmptyTag,
    ensures
        r.0 matches Some(oi) ==> wmid(g, final(out)@, st@, fr, q + 1, oi@),
        r.1@ <= 4 * elen(g, fr, q as int) + 24 + r.2@,
        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) >= crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
        step_paid(g.ctx.x, tx(g, fr.last().ti), cur(g, fr, q as int), k, tb.nl.v@.len() as nat, r.2@, crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) - crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)), r.0 is Some),
        (exists|n: Seq<u32>, a: Seq<RawAttribute>|
            #[trigger] pruvo_xml_spec::interp::attrs::tag_attributes_l(
                g.ctx,
                g.fa,
                tx(g, fr.last().ti).subrange(cur(g, fr, q as int).start as int, cur(g, fr, q as int).end as int),
                n,
                a,
            )) ==> r.0 is Some,
{
    hide(winv);
    hide(wbase);
    hide(tabs_ok);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(tag_attributes);
    hide(fr_self);
    hide(run_ok);
    proof {
        lemma_cur(g, out@, st@, fr, q as int);
        lemma_winv(g, out@, st@, fr, q as int);
        lemma_top_x(g, st@, fr);
    }
    let x = st[st.len() - 1];
    let (w, evs, atts) = text_at(t, evs0, atts0, rw, x.ti, Ghost(g));
    let (tn, Ghost(c1), Ghost(tc)) = tag_node(w, evs, atts, q, tb, Ghost(g.ctx), Ghost(bs), Ghost(kp), Ghost(k));
    match tn {
        None => {
            proof {
                if exists|n: Seq<u32>, a: Seq<RawAttribute>|
                    #[trigger] pruvo_xml_spec::interp::attrs::tag_attributes_l(
                        g.ctx,
                        g.fa,
                        tx(g, fr.last().ti).subrange(cur(g, fr, q as int).start as int, cur(g, fr, q as int).end as int),
                        n,
                        a,
                    ) {
                    let (n, a) = choose|n: Seq<u32>, a: Seq<RawAttribute>|
                        #[trigger] pruvo_xml_spec::interp::attrs::tag_attributes_l(
                            g.ctx,
                            g.fa,
                            tx(g, fr.last().ti).subrange(cur(g, fr, q as int).start as int, cur(g, fr, q as int).end as int),
                            n,
                            a,
                        );
                    pruvo_xml_spec::interp::treel::lemma_ta_l_sub(
                        g.ctx,
                        g.fa,
                        tx(g, fr.last().ti).subrange(cur(g, fr, q as int).start as int, cur(g, fr, q as int).end as int),
                        n,
                        a,
                    );
                }
            }
            (None, Ghost(c1 + 1), Ghost(tc))
        },
        Some((n, a)) => {
            let ghost top = fr.last();
            let ghost nn = n@;
            let ghost ats = attxs(a@);
            let ghost out0 = out@;
            proof {
                lemma_avsz_attxs(a@);
            }
            crate::ptree::open_element(out, n, a, Ghost(top.rpre), Ghost(run(top)));
            crate::ptree::close_element(out, Ghost(top.rpre), Ghost(run(top)), Ghost(nn), Ghost(ats), Ghost(Seq::empty()));
            proof {
                lemma_empty(g, out0, out@, st@, fr, q as int, nn, ats);
            }
            let ghost oi = seq![RawNode::Element(RawElement { name: nn, attributes: ats, children: merge_text(Seq::<RawNode>::empty()) })];
            (Some(Ghost(oi)), Ghost(c1 + 3), Ghost(tc))
        },
    }
}

/// Before an end tag closes the top frame's element: the buffer as `close_element` needs it.
pub proof fn lemma_close_pre(g: G, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        winv(g, out, st, fr, q),
        fr.len() >= 2,
        !fr.last().rf,
    ensures
        run_ok(
            out,
            fr[fr.len() - 2].rpre + ser_list(merge_text(run(fr[fr.len() - 2]))) + seq![TEvent::Start(fr.last().n, fr.last().ats)],
            fr.last().o0 + fr.last().os,
        ),
{
    hide(g_ok);
    hide(fr_self);
    hide(run_ok);
    lemma_winv(g, out, st, fr, q);
    lemma_pop(g, st, fr);
    assert(run(fr.last()) =~= fr.last().o0 + fr.last().os);
}

/// After an end tag closes the top frame's element: the element, an item of the frame below.
#[verifier::spinoff_prover]
pub proof fn lemma_close_post(g: G, out0: Seq<EventX>, out: Seq<EventX>, st: Seq<XF>, fr: Seq<Fr>, q: int)
    requires
        winv(g, out0, st, fr, q),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q).kind == Kind::ETag,
        fr.len() >= 2,
        !fr.last().rf,
        run_ok(
            out,
            fr[fr.len() - 2].rpre,
            run(fr[fr.len() - 2]).push(
                RawNode::Element(
                    RawElement { name: fr.last().n, attributes: fr.last().ats, children: merge_text(fr.last().o0 + fr.last().os) },
                ),
            ),
        ),
    ensures
        wmid(
            g,
            out,
            st.drop_last(),
            fr.drop_last(),
            q + 1,
            seq![
                RawNode::Element(
                    RawElement { name: fr.last().n, attributes: fr.last().ats, children: merge_text(fr.last().o0 + fr.last().os) },
                ),
            ],
        ),
{
    hide(wbase);
    hide(g_ok);
    hide(tags_atts);
    hide(tiles);
    hide(tag_attributes);
    hide(run_ok);
    let top = fr.last();
    let lo = fr[fr.len() - 2];
    let ev = cur(g, fr, q);
    let w = tx(g, top.ti);
    let inner = top.o0 + top.os;
    let x = RawNode::Element(RawElement { name: top.n, attributes: top.ats, children: merge_text(inner) });
    lemma_cur(g, out0, st, fr, q);
    lemma_winv(g, out0, st, fr, q);
    lemma_pop(g, st, fr);
    assert(kind_lang(ev.kind) == p_etag());
    let ec = ecf(g.ctx, top.f);
    crate::ptrace::lemma_cs_done(ec, elf(g.ctx, top.f, top.dd), w, top.lo, top.j0, top.i, top.o0, top.os);
    assert(elf(g.ctx, top.f, top.dd) == tree_element_at(g.ctx, ec, ((top.dd + 1) - 1) as nat));
    crate::ptrace::lemma_el_full(g.ctx, ec, top.dd + 1, w, top.a, top.lo, top.i, ev.end as int, top.n, top.ats, inner);
    assert(lo.dd == top.dd + 1 && lo.f == top.f && lo.ti == top.ti && lo.i == top.a);
    assert(item_l(ecf(g.ctx, lo.f), elf(g.ctx, lo.f, lo.dd))(w.subrange(lo.i, ev.end as int), seq![x]));
    let f2 = fr.drop_last();
    let s2 = st.drop_last();
    assert(f2.last() == lo);
    assert(run(lo).push(x) =~= run(lo) + seq![x]);
}

/// **An end tag closing the top frame's element**: the element, an item of the frame below.
#[verifier::spinoff_prover]
#[allow(unused_variables)]
pub fn pop_elem(out: &mut Vec<EventX>, st: &mut Vec<XF>, q: usize, Ghost(g): Ghost<G>, Ghost(fr): Ghost<Seq<Fr>>) -> (r: Ghost<Seq<RawNode>>)
    requires
        winv(g, old(out)@, old(st)@, fr, q as int),
        q < tev(g, fr.last().ti).len(),
        cur(g, fr, q as int).kind == Kind::ETag,
        fr.len() >= 2,
        !fr.last().rf,
    ensures
        wmid(g, final(out)@, final(st)@, fr.drop_last(), q + 1, r@),
        final(st)@ == old(st)@.drop_last(),
        crate::ptree::svw(pruvo_xml_spec::interp::build::evs(final(out)@)) == crate::ptree::svw(pruvo_xml_spec::interp::build::evs(old(out)@)),
        crate::pcomp::hinv(g, old(st)@, fr, q as int) && cur(g, fr, q as int).end == fr.last().ke ==> crate::pcomp::hmid(
            g,
            final(st)@,
            fr.drop_last(),
            q + 1,
        ),
{
    hide(winv);
    hide(run_ok);
    let ghost top = fr.last();
    let ghost lo = fr[fr.len() - 2];
    let ghost out0 = out@;
    proof {
        lemma_close_pre(g, out@, st@, fr, q as int);
        lemma_winv(g, out@, st@, fr, q as int);
        lemma_top_x(g, st@, fr);
    }
    crate::ptree::close_element(out, Ghost(lo.rpre), Ghost(run(lo)), Ghost(top.n), Ghost(top.ats), Ghost(top.o0 + top.os));
    let _ = st.pop();
    proof {
        lemma_close_post(g, out0, out@, old(st)@, fr, q as int);
        if crate::pcomp::hinv(g, old(st)@, fr, q as int) && cur(g, fr, q as int).end == fr.last().ke {
            lemma_winv(g, old(out)@, old(st)@, fr, q as int);
            crate::pcomp::lemma_h_pop_elem(g, old(st)@, fr, q as int);
        }
    }
    let ghost oi = seq![RawNode::Element(RawElement { name: top.n, attributes: top.ats, children: merge_text(top.o0 + top.os) })];
    Ghost(oi)
}

} // verus!
