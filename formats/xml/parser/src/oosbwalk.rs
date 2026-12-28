//! Part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY` over the tree's start tags (decision 0018, step 6c):
//! whether some start tag receives a default value that reads an unread reference
//! (`interp::unread::unread_b`). The tree's start tags are the own ones of the document element and
//! of every replacement text it reaches in content (`interp::treeitems`, as `nstree` reads them for
//! the namespace name rules); each is checked once, from its events, against the groups of
//! `oosbtab::oosb_table` (`oosbtag::tag_bad_x`).

use crate::atts::Att;
use crate::element::{Event, Kind};
#[cfg(verus_only)]
use crate::element::{event_ok, tags_atts, tiles};
use crate::firstdef::BGroup;
#[cfg(verus_only)]
use crate::firstdef::{gname, in_groups};
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::nametrace::lemma_rt_names;
#[cfg(verus_only)]
use crate::nametrace::{ev_item, ev_seg};
#[cfg(verus_only)]
use crate::nstree::own_at;
#[cfg(verus_only)]
use crate::nstree::{has_nt, qs_eq};
#[cfg(verus_only)]
use crate::oosbtab::{bad_pair, groups_sorted};
use crate::oosbtag::tag_bad_x;
#[cfg(verus_only)]
use crate::oosbtag::{gnames, tag_bad_g, tb_cost, tnames};
#[cfg(verus_only)]
use crate::ownitems::{dflt_q, tag_qn_f, tag_qs_f};
use crate::pframe::RtW;
#[cfg(verus_only)]
use crate::pframe::{rtw_at, rtx_ok};
#[cfg(verus_only)]
use crate::rgraph::{lemma_rt_of, node, rw};
#[cfg(verus_only)]
use crate::sortnames::{clog, lemma_clog_mono, sort_bound, wrange};
#[cfg(verus_only)]
use crate::tagnames::{lemma_tag_nm_of, tag_names_of};
#[cfg(verus_only)]
use crate::tags::{cl_of, tag_parts};
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::{att_default_of, tag_names_t};
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::{ref_tags, tag_element_t, tag_element_t_at, tags_at};
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_content, p_element};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::rt_of;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{doc_split_raw, element_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::itemreach::{
    content_reach, cr, lemma_element_nref, lemma_reach_closed,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::t4a::p_doc_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::tracerel::{g_tags, lemma_g_tags_at};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::is_names_content;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::names_of_content;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::{all_of, gk, lemma_fam_tags, lemma_items_closed, rt_names};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::{is_nm, lemma_pi_item, lemma_tag_item, own_all};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unread::{bad_default, tag_bad};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unread::{lemma_unread_b, unread_b};
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_roots;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{doc_standalone, dtd_text};
use vstd::prelude::*;

verus! {

// --- The property of a start tag ----------------------------------------------------------------------

/// A start tag receives no default value that reads an unread reference: whatever its names, they
/// are not `tag_bad`.
pub open spec fn tag_ok_b(sa: bool, x0: Seq<u32>) -> spec_fn(Seq<u32>) -> bool {
    |u: Seq<u32>| forall|nm: Seq<Seq<u32>>| #[trigger] tag_names_t()(u, nm) ==> !tag_bad(sa, x0, nm)
}

/// The groups `gs` (names in `o`, element types `ge`, at most `k` of them and of the names in each)
/// hold the pairs of element type and attribute name whose first binding has a bad default value.
pub open spec fn gctx(o: Seq<u32>, gs: Seq<BGroup>, ge: Seq<Att>, k: nat, sa: bool, x0: Seq<u32>) -> bool {
    &&& groups_sorted(o, gs)
    &&& ge.len() == gs.len()
    &&& forall|i: int| 0 <= i < gs.len() ==> #[trigger] ge[i] == gs[i].e
    &&& gs.len() <= k
    &&& forall|i: int| 0 <= i < gs.len() ==> (#[trigger] gs[i]).atts@.len() <= k
    &&& forall|n: Seq<u32>, a: Seq<u32>| #[trigger] in_groups(o, gs, n, a) == bad_pair(sa, x0, n, a)
}

/// With the groups, `tag_bad` of a tag's names is a question about its element type's group.
pub proof fn lemma_tag_bad_link(o: Seq<u32>, gs: Seq<BGroup>, ge: Seq<Att>, k: nat, sa: bool, x0: Seq<u32>, e: Seq<u32>, tn: Seq<Seq<u32>>)
    requires
        gctx(o, gs, ge, k, sa, x0),
    ensures
        tag_bad(sa, x0, seq![e] + tn) == tag_bad_g(o, gs, e, tn),
{
    hide(att_default_of);
    hide(dtd_roots);
    hide(bad_default);
    hide(groups_sorted);
    let names = seq![e] + tn;
    assert(names[0] == e);
    assert(names.subrange(1, names.len() as int) =~= tn);
    if tag_bad(sa, x0, names) {
        let (att, kd, v) = choose|att: Seq<u32>, kd: int, v: Seq<u32>|
            #![trigger att_default_of(sa, x0, names[0], att, kd, v)]
            names.len() >= 1 && !names.subrange(1, names.len() as int).contains(att) && att_default_of(sa, x0, names[0], att, kd, v)
                && bad_default(dtd_roots(sa, x0)[kd].0, v);
        assert(bad_pair(sa, x0, e, att));
        assert(in_groups(o, gs, e, att));
        let (i, x) = choose|i: int, x: int|
            0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() && gname(o, gs[i]) == e && crate::atts::att_name(o, #[trigger] gs[i].atts@[x]) == att;
        assert(gnames(o, gs[i])[x] == att);
        assert(gnames(o, gs[i]).contains(att));
        assert(tag_bad_g(o, gs, e, tn));
    }
    if tag_bad_g(o, gs, e, tn) {
        let i = choose|i: int|
            0 <= i < gs.len() && gname(o, #[trigger] gs[i]) == e && exists|a: Seq<u32>| #[trigger] gnames(o, gs[i]).contains(a) && !tn.contains(a);
        let a = choose|a: Seq<u32>| #[trigger] gnames(o, gs[i]).contains(a) && !tn.contains(a);
        let x = choose|x: int| 0 <= x < gnames(o, gs[i]).len() && gnames(o, gs[i])[x] == a;
        assert(crate::atts::att_name(o, gs[i].atts@[x]) == a);
        assert(in_groups(o, gs, e, a));
        assert(bad_pair(sa, x0, e, a));
        let (kd, v) = choose|kd: int, v: Seq<u32>| #[trigger] att_default_of(sa, x0, e, a, kd, v) && bad_default(dtd_roots(sa, x0)[kd].0, v);
        assert(att_default_of(sa, x0, names[0], a, kd, v));
        assert(tag_bad(sa, x0, names));
    }
}

/// A start tag from its parts: `tag_ok_b` is that its element type's group holds no name it does
/// not specify.
pub proof fn lemma_tag_ok_b(
    o: Seq<u32>,
    gs: Seq<BGroup>,
    ge: Seq<Att>,
    k: nat,
    sa: bool,
    x0: Seq<u32>,
    t: Seq<u32>,
    i: int,
    m: int,
    v: Seq<Att>,
    lo: int,
    hi: int,
    empty: bool,
    j: int,
)
    requires
        gctx(o, gs, ge, k, sa, x0),
        tag_parts(t, i, m, v, lo, hi, cl_of(empty), j),
    ensures
        tag_ok_b(sa, x0)(t.subrange(i, j)) == !tag_bad_g(o, gs, t.subrange(i + 1, m), tnames(t, v, lo, hi)),
{
    let u = t.subrange(i, j);
    lemma_tag_nm_of(t, i, m, v, lo, hi, empty, j);
    let nm0 = tag_names_of(t, i, m, v, lo, hi);
    assert(nm0 =~= seq![t.subrange(i + 1, m)] + tnames(t, v, lo, hi));
    lemma_tag_bad_link(o, gs, ge, k, sa, x0, t.subrange(i + 1, m), tnames(t, v, lo, hi));
    if !tag_bad(sa, x0, nm0) {
        assert forall|nm: Seq<Seq<u32>>| #[trigger] tag_names_t()(u, nm) implies !tag_bad(sa, x0, nm) by {
            pruvo_xml_spec::interp::treetags::lemma_tag_names_unique(u, nm, nm0);
        }
    }
}

/// What one event asks of the own start tags, for any property `p` of them.
#[verifier::spinoff_prover]
pub proof fn lemma_own_event_p(t: Seq<u32>, ev: Event, p: spec_fn(Seq<u32>) -> bool)
    requires
        event_ok(t, ev),
    ensures
        own_all(true, p, ev_item(t, ev)) == ((ev.kind == Kind::STag || ev.kind == Kind::EmptyTag) ==> p(
            t.subrange(ev.start as int, ev.end as int),
        )),
{
    let u = t.subrange(ev.start as int, ev.end as int);
    match ev.kind {
        Kind::STag | Kind::EmptyTag => {
            lemma_tag_item(u);
            assert(ev_item(t, ev)[0] == u);
        },
        Kind::PI => {
            lemma_pi_item(u);
            assert(ev_item(t, ev)[0] == u);
        },
        Kind::Ref => {
            if t[ev.start + 1] != 0x23 {
                crate::nametrace::lemma_ref_kind(u);
                assert(u[1] == t[ev.start + 1]);
                pruvo_xml_spec::interp::treeitems::lemma_ref_item(u);
                let n = t.subrange(ev.start + 1, ev.end - 1);
                assert(pruvo_xml_spec::expansion::ref_name(u) =~= n);
                assert(ev_item(t, ev)[0] == n);
            }
        },
        _ => {},
    }
}

// --- The walk ------------------------------------------------------------------------------------------

/// The walk's steps per character, over texts of at most `l` characters and groups of at most `k`.
pub open spec fn bw_rate(l: nat, k: nat) -> nat {
    60 * clog(l) + 9 * clog(k) + 100
}

/// A tag's check, and a step of the walk, fit the walk's rate per character of the tag.
pub proof fn lemma_tag_cost_b(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int, k: nat, l: nat, c: nat)
    requires
        tag_parts(t, i, m, v, lo, hi, cl, j),
        t.len() <= l,
        c <= tb_cost(k, m - (i + 1), wrange(v, lo, hi) as int, hi - lo),
    ensures
        c + 1 <= bw_rate(l, k) * (j - i),
{
    crate::uniqueatt::lemma_att_weight(t, v, lo, hi, m, hi);
    let w = wrange(v, lo, hi);
    let mm = (hi - lo) as nat;
    let len = j - i;
    let cm = clog(mm);
    let ck = clog(k);
    lemma_clog_mono(mm, l);
    let cl2 = clog(l);
    assert(w + mm <= 3 * len);
    assert(mm <= len);
    assert(m - (i + 1) <= len);
    assert(len >= 2);
    assert(sort_bound(w, mm) == 20 * (w + mm) * (cm + 1) + 24 * mm + 1);
    assert(20 * (w + mm) * (cm + 1) <= 60 * len * (cl2 + 1)) by (nonlinear_arith)
        requires
            w + mm <= 3 * len,
            cm <= cl2,
            0 <= cm,
    ;
    assert((ck + 1) * (m - (i + 1) + 3 + 2 * w + mm) <= (ck + 1) * (9 * len)) by (nonlinear_arith)
        requires
            m - (i + 1) + 3 + 2 * w + mm <= 9 * len,
            0 <= ck,
    ;
    assert(60 * len * (cl2 + 1) + (ck + 1) * (9 * len) + 28 * len + 6 <= (60 * cl2 + 9 * ck + 100) * len) by (nonlinear_arith)
        requires
            len >= 2,
            0 <= ck,
            0 <= cl2,
    ;
}

/// One event of the walk: whether its own start tag, if any, is `tag_ok_b`, with its cost plus one
/// within the rate per character of the event.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[allow(clippy::too_many_arguments)]
fn bad_event(
    t: &[u32],
    evs: &[Event],
    atts: &[Att],
    q: usize,
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    Ghost(i): Ghost<int>,
    Ghost(j): Ghost<int>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
) -> (r: (bool, Ghost<nat>))
    requires
        tiles(t@, evs@, i, j),
        tags_atts(t@, evs@, atts@),
        q < evs@.len(),
        t@.len() <= l,
        gctx(o@, gs@, ge@, k, sa, x0),
    ensures
        r.0 == own_all(true, tag_ok_b(sa, x0), ev_item(t@, evs@[q as int])),
        r.1@ + 1 <= bw_rate(l, k) * (evs@[q as int].end - evs@[q as int].start),
{
    hide(tiles);
    hide(own_all);
    hide(tag_ok_b);
    hide(tag_bad_g);
    hide(tnames);
    hide(tb_cost);
    let ghost p = tag_ok_b(sa, x0);
    proof {
        crate::typematch::lemma_ev_at(t@, evs@, i, j, q as int);
    }
    let ev = evs[q];
    proof {
        lemma_own_event_p(t@, ev, p);
    }
    match ev.kind {
        Kind::STag | Kind::EmptyTag => {
            proof {
                crate::uniqueatt::lemma_ev_parts(t@, evs@, atts@, q as int);
                crate::uniqueatt::lemma_spans(t@, atts@, ev.att_lo as int, ev.att_hi as int, ev.name_end as int);
                lemma_tag_ok_b(
                    o@,
                    gs@,
                    ge@,
                    k,
                    sa,
                    x0,
                    t@,
                    ev.start as int,
                    ev.name_end as int,
                    atts@,
                    ev.att_lo as int,
                    ev.att_hi as int,
                    ev.kind == Kind::EmptyTag,
                    ev.end as int,
                );
            }
            let (bad, Ghost(ct)) = tag_bad_x(o, gs, ge, t, atts, ev.att_lo, ev.att_hi, ev.start + 1, ev.name_end, Ghost(k));
            proof {
                lemma_tag_cost_b(
                    t@,
                    ev.start as int,
                    ev.name_end as int,
                    atts@,
                    ev.att_lo as int,
                    ev.att_hi as int,
                    cl_of(ev.kind == Kind::EmptyTag),
                    ev.end as int,
                    k,
                    l,
                    ct,
                );
            }
            (!bad, Ghost(ct))
        },
        _ => {
            proof {
                let rate = bw_rate(l, k);
                assert(rate >= 1);
                assert(1 <= rate * (ev.end - ev.start)) by (nonlinear_arith)
                    requires
                        rate >= 1,
                        ev.end - ev.start >= 1,
                ;
            }
            (true, Ghost(0))
        },
    }
}

/// **Whether the own start tags of `evs[q0..]` receive no default value that reads an unread
/// reference** (`tag_ok_b`, over the names trace the events give). At most `bw_rate(l, k) * (j - i)
/// + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[allow(clippy::too_many_arguments)]
pub fn bad_walk(
    t: &[u32],
    evs: &[Event],
    atts: &[Att],
    q0: usize,
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    Ghost(i): Ghost<int>,
    Ghost(j): Ghost<int>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
) -> (r: (bool, Ghost<nat>))
    requires
        tiles(t@, evs@, i, j),
        tags_atts(t@, evs@, atts@),
        q0 <= evs@.len(),
        0 <= i <= j <= t@.len(),
        t@.len() <= l,
        gctx(o@, gs@, ge@, k, sa, x0),
    ensures
        r.0 == own_all(true, tag_ok_b(sa, x0), ev_seg(t@, evs@, q0 as int, evs@.len() as int)),
        r.1@ <= bw_rate(l, k) * (j - i) + 1,
{
    hide(tiles);
    hide(gctx);
    hide(own_all);
    hide(tag_ok_b);
    let ghost p = tag_ok_b(sa, x0);
    let ghost rate = bw_rate(l, k);
    let n = evs.len();
    let mut q = q0;
    let mut ok = true;
    let ghost mut cost: nat = 0;
    let ghost mut pos: int = if q0 == 0 { i } else {
        crate::typematch::lemma_ev_at(t@, evs@, i, j, q0 as int - 1);
        evs@[q0 as int - 1].end as int
    };
    proof {
        assert(ev_seg(t@, evs@, q0 as int, q0 as int) =~= Seq::<Seq<u32>>::empty());
        reveal(own_all);
        if q0 < n {
            crate::typematch::lemma_ev_at(t@, evs@, i, j, q0 as int);
        }
    }
    while q < n
        invariant
            tiles(t@, evs@, i, j),
            tags_atts(t@, evs@, atts@),
            n == evs@.len(),
            q0 <= q <= n,
            0 <= i <= j <= t@.len(),
            t@.len() <= l,
            gctx(o@, gs@, ge@, k, sa, x0),
            p == tag_ok_b(sa, x0),
            rate == bw_rate(l, k),
            i <= pos <= j,
            q < n ==> evs@[q as int].start == pos,
            ok == own_all(true, p, ev_seg(t@, evs@, q0 as int, q as int)),
            cost <= rate * (pos - i),
        decreases n - q,
    {
        proof {
            crate::typematch::lemma_ev_at(t@, evs@, i, j, q as int);
            if q + 1 < n {
                crate::typematch::lemma_ev_at(t@, evs@, i, j, q as int + 1);
            }
        }
        let ghost a = ev_seg(t@, evs@, q0 as int, q as int);
        let ghost c = ev_item(t@, evs@[q as int]);
        let ghost e0 = evs@[q as int];
        proof {
            assert(ev_seg(t@, evs@, q0 as int, q as int + 1) == a + c);
            crate::ownitems::lemma_own_all_cat(true, p, a, c);
        }
        let (b, Ghost(c1)) = bad_event(t, evs, atts, q, o, gs, ge, Ghost(i), Ghost(j), Ghost(k), Ghost(l), Ghost(sa), Ghost(x0));
        ok = ok && b;
        proof {
            assert(rate * (pos - i) + rate * (e0.end - e0.start) == rate * (e0.end - i)) by (nonlinear_arith)
                requires
                    pos == e0.start,
            ;
            cost = cost + c1 + 1;
            pos = e0.end as int;
        }
        q += 1;
    }
    proof {
        assert(rate * (pos - i) <= rate * (j - i)) by (nonlinear_arith)
            requires
                pos <= j,
                i <= pos,
                rate >= 0,
        ;
    }
    (ok, Ghost(cost + 1))
}

// --- The replacement texts reached in content -----------------------------------------------------------

/// The steps per character of a replacement text's check: the walk's, and the wrapping and the
/// recognizer's.
pub open spec fn cb_rate(l: nat, k: nat) -> nat {
    bw_rate(l, k) + 42
}

/// **The own start tags of a replacement text read in content**: whether none receives a default
/// value that reads an unread reference, over its names trace. `x` is the text wrapped
/// in `<a>` and `</a>` with its events (`pframe::rt_one`): `bad_walk` after the first. At most `cb_rate(l, k) * (r.len() + 7) + 52`
/// steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[allow(clippy::too_many_arguments)]
pub fn content_bad(
    Ghost(r): Ghost<Seq<u32>>,
    x: &RtW,
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
) -> (res: (bool, Ghost<nat>))
    requires
        r.len() + 7 <= l,
        rtw_at(*x, r),
        gctx(o@, gs@, ge@, k, sa, x0),
    ensures
        p_content()(r) ==> res.0 == own_all(true, tag_ok_b(sa, x0), names_of_content(r)),
        p_content()(r) ==> is_names_content(r, names_of_content(r)) && qs_eq(r),
        res.1@ <= cb_rate(l, k) * (r.len() + 7) + 52,
{
    hide(gctx);
    hide(own_all);
    hide(tag_ok_b);
    let (w, evs, atts, ok) = (&x.w, &x.evs, &x.atts, x.ok);
    let ghost len = w@.len();
    proof {
        crate::rtrefs::lemma_wrap(r);
        let rate = cb_rate(l, k);
        assert(rate >= 42);
        assert(42 * (r.len() + 7) <= rate * (r.len() + 7)) by (nonlinear_arith)
            requires
                rate >= 42,
        ;
    }
    if !ok {
        return (false, Ghost(1));
    }
    proof {
        lemma_rt_names(r, evs@);
    }
    let (b, Ghost(c2)) = bad_walk(w.as_slice(), evs.as_slice(), atts.as_slice(), 1, o, gs, ge, Ghost(0), Ghost(len as int), Ghost(k), Ghost(l), Ghost(sa), Ghost(x0));
    proof {
        crate::nstree::lemma_names_of_wrap(r, evs@);
        assert forall|sa2: bool, x2: Seq<u32>| #[trigger] dflt_q(sa2, x2) implies own_all(true, tag_qs_f(sa2, x2), names_of_content(r)) == own_all(
            true,
            tag_qn_f(),
            names_of_content(r),
        ) by {
            crate::ownitems::lemma_qs_seg(sa2, x2, w@, evs@, atts@, 0, len as int, 1, evs@.len() as int);
        }
        assert(qs_eq(r));
        assert(bw_rate(l, k) * (r.len() + 7) + 42 * (r.len() + 7) == cb_rate(l, k) * (r.len() + 7)) by (nonlinear_arith)
            requires
                cb_rate(l, k) == bw_rate(l, k) + 42,
        ;
    }
    (b, Ghost(c2 + 1))
}

/// The cost of `bad_checks` over `n` entries whose texts total `w`, at the rate `r`.
pub open spec fn bc_cost(r: nat, w: int, n: int) -> int {
    r * w + (6 * r + 58) * n + 2
}

/// The own start tags at the entries marked in content (`marks`): per entry, its mark and, when
/// marked with a replacement text, that text's check (`content_bad`). At most
/// `bc_cost(cb_rate(l, k), rw(rts), |rts|)` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
// `g`, `o`, `bs`, `sa` and `x0` are read only by the proof; normal builds erase it.
#[allow(unused_variables, clippy::single_match, clippy::too_many_arguments)]
pub fn bad_checks(
    rts: &[Option<Vec<u32>>],
    tx: &[RtW],
    marks: &[bool],
    g: &GeTab,
    od: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    Ghost(o): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
) -> (res: (bool, Ghost<nat>))
    requires
        atoms_ok(o, bs),
        rts@.len() == g.gnm@.len(),
        rtx_ok(tx@, rts@),
        forall|i: int| 0 <= i < rts@.len() ==> #[trigger] rt_ok(rts@, g, o, i),
        marks@.len() == 2 * rts@.len(),
        forall|j: int|
            0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] && rts@[j] is Some ==> p_content()(rts@[j]->Some_0@),
        forall|j: int| 0 <= j < rts@.len() && #[trigger] rts@[j] is Some ==> rts@[j]->Some_0@.len() + 7 <= l,
        gctx(od@, gs@, ge@, k, sa, x0),
    ensures
        res.0 == forall|j: int|
            0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] ==> own_at(true, tag_ok_b(sa, x0), o, g.gnm@[j]),
        forall|j: int| 0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] ==> has_nt(o, g.gnm@[j]),
        res.1@ <= bc_cost(cb_rate(l, k), rw(rts@, rts@.len() as int), rts@.len() as int),
{
    hide(gctx);
    hide(own_all);
    hide(tag_ok_b);
    hide(cb_rate);
    let ghost p = tag_ok_b(sa, x0);
    let ghost rate = cb_rate(l, k);
    let n = rts.len();
    let ml = marks.len();
    let mut ok = true;
    let mut j: usize = 0;
    let ghost mut cost: int = 0;
    while j < n
        invariant
            ml == marks@.len(),
            marks@.len() == 2 * n,
            atoms_ok(o, bs),
            n == rts@.len() == g.gnm@.len(),
            rtx_ok(tx@, rts@),
            forall|i: int| 0 <= i < rts@.len() ==> #[trigger] rt_ok(rts@, g, o, i),
            forall|j2: int|
                0 <= j2 < rts@.len() && #[trigger] marks@[node(j2, false)] && rts@[j2] is Some ==> p_content()(rts@[j2]->Some_0@),
            forall|j2: int| 0 <= j2 < rts@.len() && #[trigger] rts@[j2] is Some ==> rts@[j2]->Some_0@.len() + 7 <= l,
            gctx(od@, gs@, ge@, k, sa, x0),
            p == tag_ok_b(sa, x0),
            rate == cb_rate(l, k),
            j <= n,
            ok == forall|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] ==> own_at(true, p, o, g.gnm@[j2]),
            forall|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] ==> has_nt(o, g.gnm@[j2]),
            0 <= cost <= rate * rw(rts@, j as int) + (6 * rate + 58) * j,
        decreases n - j,
    {
        proof {
            crate::rtchecks::lemma_rw_step(rts@, j as int);
            crate::dfltall::lemma_rw_nonneg(rts@, j as int);
            assert(node(j as int, false) == 2 * j);
        }
        let ghost ok0 = ok;
        let ghost nm = g.gnm@[j as int];
        if marks[j + j] {
            match &rts[j] {
                Some(r) => {
                    proof {
                        assert(rts@[j as int] is Some && rts@[j as int]->Some_0@ == r@);
                        assert(marks@[node(j as int, false)]);
                        assert(p_content()(r@));
                        crate::pframe::lemma_rtx(tx@, rts@, j as int);
                    }
                    let (a, Ghost(c)) = content_bad(Ghost(r@), &tx[j], od, gs, ge, Ghost(k), Ghost(l), Ghost(sa), Ghost(x0));
                    proof {
                        assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) == (r2 == r@) by {
                            lemma_rt_of(rts@, g, o, bs, j as int, r2);
                        }
                        assert(rt_of(o, nm, r@));
                        assert(a == own_at(true, p, o, nm)) by {
                            if a {
                                assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) implies own_all(true, p, names_of_content(r2)) by {
                                    assert(r2 == r@);
                                }
                            }
                        }
                        assert(has_nt(o, nm)) by {
                            assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) implies is_names_content(r2, names_of_content(r2)) && qs_eq(r2) by {
                                assert(r2 == r@);
                            }
                        }
                        assert(rate * (r@.len() + 7) + 55 <= rate * (r@.len() + 1) + 6 * rate + 58) by (nonlinear_arith);
                        cost = cost + c + 3;
                    }
                    ok = ok && a;
                },
                None => {
                    proof {
                        assert forall|r2: Seq<u32>| !#[trigger] rt_of(o, nm, r2) by {
                            lemma_rt_of(rts@, g, o, bs, j as int, r2);
                        }
                        cost = cost + 3;
                    }
                },
            }
        } else {
            proof {
                cost = cost + 3;
            }
        }
        proof {
            assert((6 * rate + 58) * (j + 1) == (6 * rate + 58) * j + 6 * rate + 58) by (nonlinear_arith);
            assert(rate * rw(rts@, j as int + 1) >= rate * rw(rts@, j as int)) by (nonlinear_arith)
                requires
                    rw(rts@, j as int + 1) >= rw(rts@, j as int),
            ;
            assert(rts@[j as int] is Some ==> rate * rw(rts@, j as int + 1) == rate * rw(rts@, j as int) + rate * (
            rts@[j as int]->Some_0@.len() + 1)) by (nonlinear_arith)
                requires
                    rts@[j as int] is Some ==> rw(rts@, j as int + 1) == rw(rts@, j as int) + rts@[j as int]->Some_0@.len() + 1,
            ;
            assert(ok == forall|j2: int| 0 <= j2 < j + 1 && #[trigger] marks@[node(j2, false)] ==> own_at(true, p, o, g.gnm@[j2])) by {
                if ok0 && !ok {
                    assert(marks@[node(j as int, false)]);
                }
                if !ok0 {
                    let j2 = choose|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] && !own_at(true, p, o, g.gnm@[j2]);
                }
            }
        }
        j += 1;
    }
    (ok, Ghost((cost + 2) as nat))
}

// --- The spec's part (B) -------------------------------------------------------------------------------

/// Part (B) is that some start tag of the reading `ts` is not `tag_ok_b`, given that the reading is
/// the one.
proof fn lemma_unread_b_all(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>)
    requires
        tag_element_t(ref_tags(tags_at(dtd_text(t, x0), f)))(t.subrange(i, j), ts),
    ensures
        unread_b(t, x0, i, j) == !all_of(tag_ok_b(doc_standalone(t), x0), ts),
{
    let x = dtd_text(t, x0);
    let sa = doc_standalone(t);
    let p = tag_ok_b(sa, x0);
    assert forall|f2: nat, ts2: Seq<Seq<u32>>| #[trigger] tag_element_t(ref_tags(tags_at(x, f2)))(t.subrange(i, j), ts2) implies ts2 == ts by {
        pruvo_xml_spec::interp::tagsuniq::lemma_tags_unique(x, f2, f, t.subrange(i, j), ts2, ts);
    }
    lemma_unread_b(t, x0, i, j, ts);
    if unread_b(t, x0, i, j) {
        let (q, names) = choose|q: int, names: Seq<Seq<u32>>| 0 <= q < ts.len() && #[trigger] tag_names_t()(ts[q], names) && tag_bad(sa, x0, names);
        assert(!p(ts[q]));
    }
    if !all_of(p, ts) {
        let q = choose|q: int| 0 <= q < ts.len() && !p(#[trigger] ts[q]);
        let names = choose|nm: Seq<Seq<u32>>| #[trigger] tag_names_t()(ts[q], nm) && tag_bad(sa, x0, nm);
        assert(tag_names_t()(ts[q], names) && tag_bad(sa, x0, names));
    }
}

/// **Part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY`, from its parts**: of a document that passes the XML
/// 1.0 rules (`t4a::p_doc_ok`), some start tag receives a default value that reads an unread
/// reference exactly when one of the document element's own start tags, from its events, or of a
/// replacement text it reaches in content does.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_unread_b_own(
    t: Seq<u32>,
    x0: Seq<u32>,
    i: int,
    j: int,
    evs: Seq<Event>,
    ns: Seq<RefT>,
)
    requires
        p_doc_ok(t),
        doc_split_raw(t, x0, i, j),
        p_element()(t.subrange(i, j)),
        0 <= i <= j <= t.len(),
        tiles(t, evs, i, j),
        element_refs()(t.subrange(i, j), ns),
        forall|n: Seq<u32>| #[trigger] content_reach(dtd_text(t, x0), ns, n) ==> has_nt(dtd_text(t, x0), n),
    ensures
        unread_b(t, x0, i, j) == !(own_all(true, tag_ok_b(doc_standalone(t), x0), ev_seg(t, evs, 0, evs.len() as int)) && forall|n: Seq<u32>|
            #[trigger] content_reach(dtd_text(t, x0), ns, n) ==> own_at(true, tag_ok_b(doc_standalone(t), x0), dtd_text(t, x0), n)),
{
    let o = dtd_text(t, x0);
    let sa = doc_standalone(t);
    let w = t.subrange(i, j);
    let p = tag_ok_b(sa, x0);
    let (f, ts) = pruvo_xml_spec::interp::tagsexist::lemma_doc_tags_exist(t, x0, i, j);
    lemma_unread_b_all(t, x0, i, j, f, ts);
    let ec = ref_tags(tags_at(o, f));
    let d1 = choose|d: nat| #[trigger] tag_element_t_at(ec, d)(w, ts);
    pruvo_xml_spec::interp::treetags::lemma_tl_tag_at(ec, d1);
    let fam = |f: nat| tags_at(o, f);
    lemma_fam_tags(o);
    assert(fam(f) == tags_at(o, f));
    lemma_g_tags_at(ec, d1);
    assert(gk(true, fam(f)) == g_tags(ec));
    crate::nametrace::lemma_events_names(t, i, j, evs);
    let u = ev_seg(t, evs, 0, evs.len() as int);
    let d2 = (evs.len() + 1) as nat;
    crate::nstree::lemma_nt(o, ns);
    lemma_element_nref(w, ns, d2, u);
    assert forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) implies cr(o, ns)(u[q]) by {
        let kk = choose|kk: int| 0 <= kk < ns.len() && #[trigger] ns[kk] == (false, u[q]);
        assert(content_reach(o, ns, u[q]));
    }
    lemma_items_closed(true, p, o, fam, rt_names(o), cr(o, ns), f, d1, d2, w, ts, u);
    lemma_reach_closed(true, p, o, rt_names(o), ns, u);
    assert forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) implies ((exists|r: Seq<u32>| rt_of(o, n, r)) ==> own_all(true, p, rt_names(o)(n)))
        == own_at(true, p, o, n) by {
        if exists|r: Seq<u32>| rt_of(o, n, r) {
            let r = choose|r: Seq<u32>| #[trigger] rt_of(o, n, r);
            assert(rt_names(o)(n) == names_of_content(r));
            assert forall|r2: Seq<u32>| #[trigger] rt_of(o, n, r2) implies r2 == r by {
                pruvo_xml_spec::interp::entities::lemma_rt_of_unique(o, n, r, r2);
            }
        }
    }
}

} // verus!
