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
use crate::nametrace::{ev_item, ev_seg};
#[cfg(verus_only)]
use crate::oosbtab::{bad_pair, groups_sorted};
use crate::oosbtag::tag_bad_x;
#[cfg(verus_only)]
use crate::oosbtag::{gnames, tag_bad_g, tb_cost, tnames};
#[cfg(verus_only)]
use crate::sortnames::{clog, lemma_clog_mono, sort_bound, wrange};
#[cfg(verus_only)]
use crate::tagnames::{lemma_tag_nm_of, tag_names_of};
#[cfg(verus_only)]
use crate::tags::{cl_of, tag_parts};
#[cfg(verus_only)]
use pruvo_spec::defaults::{att_default_of, tag_names_t};
#[cfg(verus_only)]
use pruvo_spec::interp::treeitems::{is_nm, lemma_pi_item, lemma_tag_item, own_all};
#[cfg(verus_only)]
use pruvo_spec::interp::unread::{bad_default, tag_bad};
#[cfg(verus_only)]
use pruvo_spec::params::dtd_roots;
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
            pruvo_spec::interp::treetags::lemma_tag_names_unique(u, nm, nm0);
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
                pruvo_spec::interp::treeitems::lemma_ref_item(u);
                let n = t.subrange(ev.start + 1, ev.end - 1);
                assert(pruvo_spec::expansion::ref_name(u) =~= n);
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
proof fn lemma_tag_cost_b(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int, k: nat, l: nat, c: nat)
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

} // verus!
