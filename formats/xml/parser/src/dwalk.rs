//! The defaults of the start tags of one element or replacement text, measured, with those its
//! references in content read (decision 0018, step 7: the budget over the tree).
//!
//! An element's start tags, every replacement text expanded in place, measure as its **names trace**
//! does (`treesum::lemma_tm_element`, `lemma_tm_rt`): each own start tag as the defaults it receives
//! (`dtag::tag_summ_x`), each PI as nothing, and each entity reference in content as what the
//! reference reads (`treesum::tm`), which a table of the entities' summaries gives. Depths are read
//! as flags (`dtag::tp`). The walk goes over the events once, each item's summary joined to the
//! summary so far.

use crate::atts::Att;
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::dtag::{tag_ctx, tcap, tp, tpi, tsum};
use crate::element::{Event, Kind};
use crate::entdecl::find_pos;
use crate::firstdef::BGroup;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::nametrace::{ev_item, ev_seg};
#[cfg(verus_only)]
use crate::treesum::{MRel, PItem, fold_ms, has_any, nqx, tm};
use pruvo_xml_spec::interp::measure::Sx;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{le_c, summ_ok, sv};
use vstd::prelude::*;

verus! {

/// The measures of the defaults the start tag `u` receives.
pub open spec fn ptag(sa: bool, x0: Seq<u32>) -> PItem {
    |u: Seq<u32>| |m: (nat, nat, nat)| pruvo_xml_spec::defaults::tag_default_measure(sa, x0, u, m)
}

/// The measures of an item of a names trace over the DTD as read `x`, depths as flags.
pub open spec fn qi(sa: bool, x0: Seq<u32>, x: Seq<u32>, c0: nat) -> PItem {
    tpi(nqx(x, ptag(sa, x0)), c0)
}

/// The entities' summaries `sm` (by node): the content node of every entry in `ok` whose name
/// reads something holds the summary of what it reads, depths as flags.
pub open spec fn sm_ok(g: &GeTab, x: Seq<u32>, sa: bool, x0: Seq<u32>, c: (u128, u128, u128), sm: Seq<Sx>, ok: spec_fn(Seq<u32>) -> bool) -> bool {
    &&& sm.len() == 2 * g.gnm@.len()
    &&& forall|j: int|
        0 <= j < g.gnm@.len() && #[trigger] has_any(x, g.gnm@[j]) && ok(g.gnm@[j]) ==> summ_ok(tp(tm(x, ptag(sa, x0))(g.gnm@[j]), c.0 as nat), sv(sm[2 * j]), tcap(c))
    &&& forall|v: int| 0 <= v < sm.len() ==> le_c(sv(#[trigger] sm[v]), tcap(c))
}

/// Reading the depths of the one measure `(0, 0, 0)` as flags leaves it as it is.
pub proof fn lemma_tp_zero(c0: nat, m: (nat, nat, nat))
    requires
        c0 >= 1,
    ensures
        tp(|y: (nat, nat, nat)| y == (0nat, 0nat, 0nat), c0)(m) == (m == (0nat, 0nat, 0nat)),
{
    let z = (0nat, 0nat, 0nat);
    if m == z {
        assert(crate::dtag::thm(z, c0) == z);
        assert((|y: (nat, nat, nat)| y == z)(z));
    }
}

/// The summary of the one measure `(0, 0, 0)`.
pub proof fn lemma_zero_summ(p: MRel, c: (u128, u128, u128))
    requires
        forall|m: (nat, nat, nat)| #[trigger] p(m) == (m == (0nat, 0nat, 0nat)),
    ensures
        summ_ok(p, Some((0nat, 0nat, 0nat)), tcap(c)),
        le_c(Some((0nat, 0nat, 0nat)), tcap(c)),
{
    let z = (0nat, 0nat, 0nat);
    pruvo_xml_spec::interp::entities::lemma_point_summ(z, tcap(c));
    pruvo_xml_spec::interp::entities::lemma_summ_same(pruvo_xml_spec::interp::entities::point_m(z), p, Some(z), tcap(c));
}

/// One more item: the summary so far joined with the item's.
proof fn lemma_walk_step(p: PItem, a: Seq<Seq<u32>>, b: Seq<Seq<u32>>, oa: Option<(nat, nat, nat)>, ob: Option<(nat, nat, nat)>, cc: (nat, nat, nat))
    requires
        summ_ok(fold_ms(p, a), oa, cc),
        b.len() == 0 ==> ob == Some((0nat, 0nat, 0nat)),
        b.len() == 1 ==> summ_ok(p(b[0]), ob, cc),
        b.len() <= 1,
    ensures
        summ_ok(fold_ms(p, a + b), pruvo_xml_spec::interp::measure::join_o(oa, ob, cc), cc),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        pruvo_xml_spec::interp::measure::lemma_summ_le_c(fold_ms(p, a), oa, cc);
        match oa {
            Some(x) => {
                assert(pruvo_xml_spec::interp::measure::join(x, (0nat, 0nat, 0nat), cc) == x);
            },
            None => {},
        }
    } else {
        assert(b == seq![b[0]]);
        assert forall|m: (nat, nat, nat)| #[trigger] fold_ms(p, a + b)(m) == pruvo_xml_spec::interp::measure::comb(fold_ms(p, a), p(b[0]))(m) by {
            crate::treesum::lemma_fold_cat(p, a, b, m);
            assert forall|y: (nat, nat, nat)| #[trigger] fold_ms(p, b)(y) == p(b[0])(y) by {
                crate::treesum::lemma_fold_one(p, b[0], y);
            }
            crate::treesum::lemma_comb_ext(fold_ms(p, a), fold_ms(p, b), fold_ms(p, a), p(b[0]), m);
        }
        pruvo_xml_spec::interp::measure::lemma_comb_summ(fold_ms(p, a), p(b[0]), oa, ob, cc);
        pruvo_xml_spec::interp::entities::lemma_summ_same(
            pruvo_xml_spec::interp::measure::comb(fold_ms(p, a), p(b[0])),
            fold_ms(p, a + b),
            pruvo_xml_spec::interp::measure::join_o(oa, ob, cc),
            cc,
        );
    }
}

/// What the walk reads: the groups of the DTD's defaults with their sums (`dtag::tag_ctx`), the
/// names of the entities bound, and the entities' summaries.
pub open spec fn walk_ctx(
    o: Seq<u32>,
    gs: Seq<BGroup>,
    ge: Seq<Att>,
    tots: Seq<(u128, u128, u128, u128)>,
    sums: Seq<Sx>,
    c: (u128, u128, u128),
    sa: bool,
    x0: Seq<u32>,
    k: nat,
    nl: &Names,
    ids: Seq<usize>,
    g: &GeTab,
    x: Seq<u32>,
    bs: Seq<int>,
    sm: Seq<Sx>,
    ok: spec_fn(Seq<u32>) -> bool,
) -> bool {
    &&& walk_base(o, gs, ge, tots, sums, c, sa, x0, k, nl, ids, g, x, bs)
    &&& sm_ok(g, x, sa, x0, c, sm, ok)
}

/// What the walk reads apart from the entities' summaries.
pub open spec fn walk_base(
    o: Seq<u32>,
    gs: Seq<BGroup>,
    ge: Seq<Att>,
    tots: Seq<(u128, u128, u128, u128)>,
    sums: Seq<Sx>,
    c: (u128, u128, u128),
    sa: bool,
    x0: Seq<u32>,
    k: nat,
    nl: &Names,
    ids: Seq<usize>,
    g: &GeTab,
    x: Seq<u32>,
    bs: Seq<int>,
) -> bool {
    &&& tag_ctx(o, gs, tots, sums, c, sa, x0)
    &&& crate::oosbtab::groups_sorted(o, gs)
    &&& ge.len() == gs.len()
    &&& forall|i: int| 0 <= i < gs.len() ==> #[trigger] ge[i] == gs[i].e
    &&& gs.len() <= k
    &&& forall|i: int| 0 <= i < gs.len() ==> (#[trigger] gs[i]).atts@.len() <= k
    &&& crate::rgraph::names_ok(nl, ids, g, x)
    &&& crate::rgraph::tab_ok(g, x)
    &&& g.gnm@.len() < usize::MAX / 2
    &&& pruvo_xml_spec::interp::unique::atoms_ok(x, bs)
}

/// The steps per character of the walk.
pub open spec fn dw_rate(l: nat, k: nat, kn: nat) -> nat {
    crate::oosbwalk::bw_rate(l, k) + 3 * crate::sortnames::clog(kn) + 20
}

/// The names of the event's items read something.
pub open spec fn names_read(x: Seq<u32>, ok: spec_fn(Seq<u32>) -> bool, it: Seq<Seq<u32>>) -> bool {
    forall|y: int| 0 <= y < it.len() && pruvo_xml_spec::interp::treeitems::is_nm(#[trigger] it[y]) ==> has_any(x, it[y]) && ok(it[y])
}

/// The lookup `v` of the name `n` in `nl`: the position of `n` there, or `None` when `nl` does not
/// hold it, as `entdecl::find_pos` gives it.
pub open spec fn lk_ok(nl: &Names, n: Seq<u32>, v: Option<usize>) -> bool {
    match v {
        Some(xi) => xi < nl.v@.len() && crate::atts::att_name(nl.u@, nl.v@[xi as int]) == n,
        None => !crate::entdecl::in_list(nl.u@, nl.v@, n),
    }
}

/// The document element's references `sp`, at `off` in `t`, with their lookups `rs` made once by
/// `docroots::doc_roots` (`rgraph::rs_ok`), as `ev_summ` reads them.
pub open spec fn dr_ok(nl: &Names, t: Seq<u32>, sp: Seq<(bool, usize, usize)>, rs: Seq<Option<usize>>, off: usize) -> bool {
    &&& rs.len() == sp.len()
    &&& forall|q: int| 0 <= q < sp.len() ==> (#[trigger] sp[q]).1 <= sp[q].2 && off + sp[q].2 <= t.len()
    &&& forall|q: int|
        0 <= q < sp.len() ==> lk_ok(nl, t.subrange(off + (#[trigger] sp[q]).1, off + sp[q].2), rs[q])
}

/// **The summary of what a reference to the name `t[a..b]` reads**, from the entities' summaries.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
// `g` and `c` are read only by the contract and the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, unused_variables)]
pub fn ref_summ(
    t: &[u32],
    a: usize,
    b: usize,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    sm: &[Sx],
    c: (u128, u128, u128),
    pre: Option<Option<usize>>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>,
) -> (r: (Sx, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        pre matches Some(v) ==> lk_ok(nl, t@.subrange(a as int, b as int), v),
        crate::rgraph::names_ok(nl, ids@, g, x),
        crate::rgraph::tab_ok(g, x),
        g.gnm@.len() < usize::MAX / 2,
        pruvo_xml_spec::interp::unique::atoms_ok(x, bs),
        sm_ok(g, x, sa, x0, c, sm@, ok),
        c.0 >= 1,
        pruvo_xml_spec::interp::treeitems::is_nm(t@.subrange(a as int, b as int)),
    ensures
        has_any(x, t@.subrange(a as int, b as int)) && ok(t@.subrange(a as int, b as int)) ==> summ_ok(
            qi(sa, x0, x, c.0 as nat)(t@.subrange(a as int, b as int)),
            sv(r.0),
            tcap(c),
        ),
        le_c(sv(r.0), tcap(c)),
        r.1@ <= (crate::sortnames::clog(nl.v@.len() as nat) + 1) * (b - a + 4) + 1,
{
    let ghost n = t@.subrange(a as int, b as int);
    let ghost c0 = c.0 as nat;
    proof {
        reveal(crate::rgraph::names_ok);
    }
    // The name's lookup, made once already when given (`pre`).
    let (fp, Ghost(cf)) = match pre {
        Some(v) => (v, Ghost(0nat)),
        None => find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), t, a, b),
    };
    proof {
        assert(lk_ok(nl, n, fp));
        assert(cf <= (crate::sortnames::clog(nl.v@.len() as nat) + 1) * (b - a + 4) + 1) by (nonlinear_arith)
            requires
                cf == 0 || cf <= (crate::sortnames::clog(nl.v@.len() as nat) + 1) * (b - a + 4) + 1,
                crate::sortnames::clog(nl.v@.len() as nat) >= 0,
                b >= a,
        ;
    }
    let r = match fp {
        Some(xi) => {
            proof {
                assert(crate::gerts::ids_ok(nl.u@, nl.v@, ids@, g));
            }
            let jj = ids[xi];
            proof {
                assert(jj < g.gnm@.len() && g.gnm@[jj as int] == n);
                assert(sm@.len() == 2 * g.gnm@.len());
                if has_any(x, n) && ok(n) {
                    assert(has_any(x, g.gnm@[jj as int]) && ok(g.gnm@[jj as int]));
                }
                reveal(sm_ok);
            }
            sm[2 * jj]
        },
        None => {
            proof {
                assert(!crate::gebinds::ge_declares(x, n));
                crate::measures::lemma_no_rt(x, bs, n);
                if has_any(x, n) {
                    assert forall|y: (nat, nat, nat)| #[trigger] tm(x, ptag(sa, x0))(n)(y) == (y == (0nat, 0nat, 0nat)) by {
                        crate::treesum::lemma_tm_none(x, ptag(sa, x0), n, y);
                    }
                    crate::dtag::lemma_tp_same_pub(tm(x, ptag(sa, x0))(n), |y: (nat, nat, nat)| y == (0nat, 0nat, 0nat), c0);
                    assert forall|m: (nat, nat, nat)| #[trigger] qi(sa, x0, x, c0)(n)(m) == (m == (0nat, 0nat, 0nat)) by {
                        lemma_tp_zero(c0, m);
                    }
                    lemma_zero_summ(qi(sa, x0, x, c0)(n), c);
                }
                assert(le_c(Some((0nat, 0nat, 0nat)), tcap(c)));
            }
            Some((0, 0, 0))
        },
    };
    (r, Ghost(cf))
}

/// A tag's item measures as the defaults it receives.
proof fn lemma_tag_qi(
    sa: bool,
    x0: Seq<u32>,
    x: Seq<u32>,
    c0: nat,
    u: Seq<u32>,
    e: Seq<u32>,
    tn: Seq<Seq<u32>>,
    nm0: Seq<Seq<u32>>,
    o: Option<(nat, nat, nat)>,
    cc: (nat, nat, nat),
)
    requires
        pruvo_xml_spec::defaults::tag_names_t()(u, nm0),
        nm0 == seq![e] + tn,
        !pruvo_xml_spec::interp::treeitems::is_nm(u),
        !pruvo_xml_spec::interp::treeitems::is_pi_item(u),
        summ_ok(crate::dtag::tag_tp(sa, x0, e, tn, c0), o, cc),
    ensures
        summ_ok(qi(sa, x0, x, c0)(u), o, cc),
{
    assert forall|m: (nat, nat, nat)| #[trigger] nqx(x, ptag(sa, x0))(u)(m) == (|y: (nat, nat, nat)| pruvo_xml_spec::interp::treetags::names_dm(sa, x0, seq![e] + tn, y))(m) by {
        pruvo_xml_spec::interp::treetags::lemma_tdm_names(sa, x0, u, nm0, m);
    }
    crate::dtag::lemma_tp_same_pub(
        nqx(x, ptag(sa, x0))(u),
        |y: (nat, nat, nat)| pruvo_xml_spec::interp::treetags::names_dm(sa, x0, seq![e] + tn, y),
        c0,
    );
    pruvo_xml_spec::interp::entities::lemma_summ_same(crate::dtag::tag_tp(sa, x0, e, tn, c0), qi(sa, x0, x, c0)(u), o, cc);
}

/// What a start tag's event gives: its parts, its attributes' spans, and its names.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_tag_ev_facts(t: Seq<u32>, evs: Seq<Event>, atts: Seq<Att>, q: int, i: int, j: int)
    requires
        crate::element::tiles(t, evs, i, j),
        crate::element::tags_atts(t, evs, atts),
        0 <= q < evs.len(),
        evs[q].kind == Kind::STag || evs[q].kind == Kind::EmptyTag,
    ensures
        ({
            let ev = evs[q];
            &&& crate::tags::tag_parts(t, ev.start as int, ev.name_end as int, atts, ev.att_lo as int, ev.att_hi as int, crate::tags::cl_of(ev.kind == Kind::EmptyTag), ev.end as int)
            &&& ev.start + 1 < ev.name_end <= ev.end <= t.len()
            &&& ev.att_lo <= ev.att_hi <= atts.len()
            &&& crate::sortnames::spans_ok(t, atts, ev.att_lo as int, ev.att_hi as int)
            &&& pruvo_xml_spec::defaults::tag_names_t()(t.subrange(ev.start as int, ev.end as int), crate::tagnames::tag_names_of(t, ev.start as int, ev.name_end as int, atts, ev.att_lo as int, ev.att_hi as int))
            &&& pruvo_xml_spec::element::p_stag()(t.subrange(ev.start as int, ev.end as int)) || pruvo_xml_spec::element::p_empty_elem_tag()(t.subrange(ev.start as int, ev.end as int))
        }),
{
    hide(crate::element::tiles);
    crate::typematch::lemma_ev_at(t, evs, i, j, q);
    assert(crate::element::event_ok(t, evs[q]));
    let ev = evs[q];
    crate::uniqueatt::lemma_ev_parts(t, evs, atts, q);
    crate::uniqueatt::lemma_spans(t, atts, ev.att_lo as int, ev.att_hi as int, ev.name_end as int);
    assert(ev.att_lo <= ev.att_hi <= atts.len()) by {
        reveal(crate::atts::atts_tile);
    }
    crate::tagnames::lemma_tag_nm_of(t, ev.start as int, ev.name_end as int, atts, ev.att_lo as int, ev.att_hi as int, ev.kind == Kind::EmptyTag, ev.end as int);
}

/// **The summary of the defaults the start tag `evs[q]` receives**, as the item it contributes.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::too_many_arguments)]
pub fn tag_ev_summ(
    t: &[u32],
    evs: &[Event],
    atts: &[Att],
    q: usize,
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    tots: &[(u128, u128, u128, u128)],
    sums: &[Sx],
    c: (u128, u128, u128),
    Ghost(i): Ghost<int>,
    Ghost(j): Ghost<int>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(x): Ghost<Seq<u32>>,
) -> (r: (Sx, Ghost<nat>))
    requires
        crate::element::tiles(t@, evs@, i, j),
        crate::element::tags_atts(t@, evs@, atts@),
        q < evs@.len(),
        evs@[q as int].kind == Kind::STag || evs@[q as int].kind == Kind::EmptyTag,
        t@.len() <= l,
        tag_ctx(o@, gs@, tots@, sums@, c, sa, x0),
        crate::oosbtab::groups_sorted(o@, gs@),
        ge@.len() == gs@.len(),
        forall|i2: int| 0 <= i2 < gs@.len() ==> #[trigger] ge@[i2] == gs@[i2].e,
        gs@.len() <= k,
        forall|i2: int| 0 <= i2 < gs@.len() ==> (#[trigger] gs@[i2]).atts@.len() <= k,
    ensures
        ev_item(t@, evs@[q as int]).len() == 1,
        summ_ok(qi(sa, x0, x, c.0 as nat)(ev_item(t@, evs@[q as int])[0]), sv(r.0), tcap(c)),
        le_c(sv(r.0), tcap(c)),
        r.1@ + 3 <= (crate::oosbwalk::bw_rate(l, k) + 8) * (evs@[q as int].end - evs@[q as int].start),
{
    hide(crate::element::tiles);
    hide(tag_ctx);
    hide(crate::oosbtag::tb_cost);
    hide(pruvo_xml_spec::interp::treetags::names_dm);
    hide(crate::tags::tag_parts);
    hide(crate::element::tags_atts);
    hide(crate::oosbtab::groups_sorted);
    hide(qi);
    hide(crate::element::event_ok);
    hide(crate::lex::longest_run);
    hide(crate::atts::atts_tile);
    proof {
        crate::typematch::lemma_ev_at(t@, evs@, i, j, q as int);
    }
    let ev = evs[q];
    let ghost u = t@.subrange(ev.start as int, ev.end as int);
    let ghost c0 = c.0 as nat;
    proof {
        lemma_tag_ev_facts(t@, evs@, atts@, q as int, i, j);
    }
    let ghost e = t@.subrange(ev.start + 1, ev.name_end as int);
    let ghost tn = crate::oosbtag::tnames(t@, atts@, ev.att_lo as int, ev.att_hi as int);
    let (r, Ghost(ct)) = crate::dtag::tag_summ_x(
        o,
        gs,
        ge,
        tots,
        sums,
        c,
        t,
        atts,
        ev.att_lo,
        ev.att_hi,
        ev.start + 1,
        ev.name_end,
        Ghost(k),
        Ghost(sa),
        Ghost(x0),
    );
    proof {
        reveal(tag_ctx);
        let nm0 = crate::tagnames::tag_names_of(t@, ev.start as int, ev.name_end as int, atts@, ev.att_lo as int, ev.att_hi as int);
        assert(nm0 =~= seq![e] + tn);
        pruvo_xml_spec::interp::treeitems::lemma_tag_item(u);
        assert(ev_item(t@, ev)[0] == u);
        lemma_tag_qi(sa, x0, x, c0, u, e, tn, nm0, sv(r), tcap(c));
        assert(ev_item(t@, evs@[q as int])[0] == u);
    }
    proof {
        let mm = ev.att_hi - ev.att_lo;
        let cb: nat = if ct >= 2 * mm + 4 { (ct - 2 * mm - 4) as nat } else { 0 };
        assert(t@.len() <= l);
        assert(ct <= crate::oosbtag::tb_cost(k, ev.name_end - (ev.start + 1), crate::sortnames::wrange(atts@, ev.att_lo as int, ev.att_hi as int) as int, ev.att_hi - ev.att_lo) + 2 * mm + 4);
        crate::oosbtag::lemma_tb_cost(k, ev.name_end - (ev.start + 1), crate::sortnames::wrange(atts@, ev.att_lo as int, ev.att_hi as int) as int, ev.att_hi - ev.att_lo);
        assert((crate::sortnames::clog(k) + 1) * (ev.name_end - (ev.start + 1) + 3) >= 0) by (nonlinear_arith)
            requires
                ev.name_end - (ev.start + 1) >= 0,
        ;
        assert(cb <= crate::oosbtag::tb_cost(k, ev.name_end - (ev.start + 1), crate::sortnames::wrange(atts@, ev.att_lo as int, ev.att_hi as int) as int, ev.att_hi - ev.att_lo));
        crate::oosbwalk::lemma_tag_cost_b(
            t@,
            ev.start as int,
            ev.name_end as int,
            atts@,
            ev.att_lo as int,
            ev.att_hi as int,
            crate::tags::cl_of(ev.kind == Kind::EmptyTag),
            ev.end as int,
            k,
            l,
            cb,
        );
        let len = ev.end - ev.start;
        assert(mm <= len && len >= 2) by {
            reveal(crate::tags::tag_parts);
            crate::uniqueatt::lemma_att_weight(t@, atts@, ev.att_lo as int, ev.att_hi as int, ev.name_end as int, ev.att_hi as int);
        }
        assert((crate::oosbwalk::bw_rate(l, k) + 8) * len == crate::oosbwalk::bw_rate(l, k) * len + 8 * len) by (nonlinear_arith);
    }
    (r, Ghost(ct))
}

/// **The summary of what the event `evs[q]` contributes to the names trace** (`qi`), or of nothing
/// when it contributes nothing.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub fn ev_summ(
    t: &[u32],
    evs: &[Event],
    atts: &[Att],
    q: usize,
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    tots: &[(u128, u128, u128, u128)],
    sums: &[Sx],
    c: (u128, u128, u128),
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    sm: &[Sx],
    dr: Option<(&[(bool, usize, usize)], &[Option<usize>], usize)>,
    kc: &mut usize,
    Ghost(i): Ghost<int>,
    Ghost(j): Ghost<int>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>,
) -> (r: (Sx, Ghost<nat>))
    requires
        dr matches Some(d) ==> dr_ok(nl, t@, d.0@, d.1@, d.2),
        crate::element::tiles(t@, evs@, i, j),
        crate::element::tags_atts(t@, evs@, atts@),
        q < evs@.len(),
        t@.len() <= l,
        walk_ctx(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs, sm@, ok),
    ensures
        ev_item(t@, evs@[q as int]).len() <= 1,
        ev_item(t@, evs@[q as int]).len() == 0 ==> sv(r.0) == Some((0nat, 0nat, 0nat)),
        ev_item(t@, evs@[q as int]).len() == 1 && names_read(x, ok, ev_item(t@, evs@[q as int])) ==> summ_ok(qi(sa, x0, x, c.0 as nat)(ev_item(t@, evs@[q as int])[0]), sv(r.0), tcap(c)),
        le_c(sv(r.0), tcap(c)),
        r.1@ + 3 <= dw_rate(l, k, nl.v@.len() as nat) * (evs@[q as int].end - evs@[q as int].start),
{
    hide(crate::element::tiles);
    hide(crate::element::event_ok);
    hide(tag_ctx);
    hide(sm_ok);
    hide(crate::oosbwalk::bw_rate);
    hide(crate::rgraph::names_ok);
    hide(crate::rgraph::tab_ok);
    hide(crate::oosbtab::groups_sorted);
    hide(crate::tags::tag_parts);
    hide(crate::element::tags_atts);
    hide(tm);
    let ghost cc = tcap(c);
    let ghost c0 = c.0 as nat;
    let ghost rate = dw_rate(l, k, nl.v@.len() as nat);
    proof {
        crate::typematch::lemma_ev_at(t@, evs@, i, j, q as int);
        reveal(crate::element::event_ok);
        reveal(tag_ctx);
        reveal(crate::oosbwalk::bw_rate);
        assert(rate >= 20);
    }
    let ev = evs[q];
    let ghost u = t@.subrange(ev.start as int, ev.end as int);
    let ghost it = ev_item(t@, ev);
    match ev.kind {
        Kind::STag | Kind::EmptyTag => {
            let (r, Ghost(ct)) = tag_ev_summ(t, evs, atts, q, o, gs, ge, tots, sums, c, Ghost(i), Ghost(j), Ghost(sa), Ghost(x0), Ghost(k), Ghost(l), Ghost(x));
            // The cursor past the document element's references in this tag's attribute values, so
            // that it stands at the next reference in content (`dr`): at most as many as the tag
            // has characters, two steps each.
            let mut n: usize = 0;
            if let Some((sp, _rs, off)) = dr {
                let tl = ev.end - ev.start;
                while n < tl && *kc < sp.len()
                    invariant
                        forall|q2: int| 0 <= q2 < sp@.len() ==> (#[trigger] sp@[q2]).1 <= sp@[q2].2 && off + sp@[q2].2 <= t@.len(),
                        n <= tl,
                    decreases tl - n,
                {
                    let (att, _, e0) = sp[*kc];
                    proof {
                        assert(off + sp@[*kc as int].2 <= t@.len());
                    }
                    if !att || ev.end < off || e0 > ev.end - off {
                        break;
                    }
                    *kc += 1;
                    n += 1;
                }
            }
            proof {
                let len = ev.end - ev.start;
                assert(n <= len);
                assert((crate::oosbwalk::bw_rate(l, k) + 8) * len + 2 * len + 1 <= rate * len) by (nonlinear_arith)
                    requires
                        rate >= crate::oosbwalk::bw_rate(l, k) + 20,
                        len >= 1,
                ;
            }
            (r, Ghost((ct + 2 * n + 1) as nat))
        },
        Kind::PI => {
            proof {
                pruvo_xml_spec::interp::treeitems::lemma_pi_item(u);
                assert(it[0] == u);
                assert forall|m: (nat, nat, nat)| #[trigger] qi(sa, x0, x, c0)(u)(m) == (m == (0nat, 0nat, 0nat)) by {
                    lemma_tp_zero(c0, m);
                }
                lemma_zero_summ(qi(sa, x0, x, c0)(u), c);
                assert(rate * (ev.end - ev.start) >= 20) by (nonlinear_arith)
                    requires
                        rate >= 20,
                        ev.end - ev.start >= 1,
                ;
            }
            (Some((0, 0, 0)), Ghost(0))
        },
        Kind::Ref => {
            proof {
                crate::nametrace::lemma_ref_kind(u);
                assert(u[1] == t@[ev.start + 1]);
            }
            if t[ev.start + 1] == 0x23 {
                proof {
                    assert(rate * (ev.end - ev.start) >= 20) by (nonlinear_arith)
                        requires
                            rate >= 20,
                            ev.end - ev.start >= 1,
                    ;
                }
                return (Some((0, 0, 0)), Ghost(0));
            }
            let ghost n = t@.subrange(ev.start + 1, ev.end - 1);
            proof {
                pruvo_xml_spec::interp::treeitems::lemma_ref_item(u);
                assert(pruvo_xml_spec::expansion::ref_name(u) =~= n);
                assert(it[0] == n);
                pruvo_xml_spec::interp::treeitems::lemma_ref_item(u);
            }
            // The document element's next reference, at the cursor `kc` past one in an attribute
            // value, when its span is this event's name: its lookup made once already. Otherwise
            // (`None`) the name is looked up here; either way the summary is the same.
            let mut pre: Option<Option<usize>> = None;
            if let Some((sp, rs, off)) = dr {
                {
                    if *kc < sp.len() && sp[*kc].0 {
                        *kc += 1;
                    }
                    if *kc < sp.len() {
                        let (_, s0, e0) = sp[*kc];
                        proof {
                            assert(sp@[*kc as int].1 <= sp@[*kc as int].2 && off + sp@[*kc as int].2 <= t@.len());
                        }
                        if off + s0 == ev.start + 1 && off + e0 == ev.end - 1 {
                            proof {
                                assert(lk_ok(nl, t@.subrange(off + sp@[*kc as int].1, off + sp@[*kc as int].2), rs@[*kc as int]));
                            }
                            pre = Some(rs[*kc]);
                            *kc += 1;
                        }
                    }
                }
            }
            let (r, Ghost(cf0)) = ref_summ(t, ev.start + 1, ev.end - 1, nl, ids, g, sm, c, pre, Ghost(sa), Ghost(x0), Ghost(x), Ghost(bs), Ghost(ok));
            // The cursor's tests and moves, leaves: two steps.
            let ghost cf = cf0 + 2;
            proof {
                let len = ev.end - ev.start;
                let lk = crate::sortnames::clog(nl.v@.len() as nat);
                assert(len >= 3);
                assert((lk + 1) * (len + 2) <= 3 * lk * len + 20 * len - 6) by (nonlinear_arith)
                    requires
                        lk >= 0,
                        len >= 3,
                ;
                assert(crate::oosbwalk::bw_rate(l, k) * len >= 0) by (nonlinear_arith)
                    requires
                        len >= 0,
                ;
                assert(crate::oosbwalk::bw_rate(l, k) * len + 3 * lk * len + 20 * len == rate * len) by (nonlinear_arith)
                    requires
                        rate == crate::oosbwalk::bw_rate(l, k) + 3 * lk + 20,
                ;
            }
            (r, Ghost(cf))
        },
        _ => {
            proof {
                assert(rate * (ev.end - ev.start) >= 20) by (nonlinear_arith)
                    requires
                        rate >= 20,
                        ev.end - ev.start >= 1,
                ;
            }
            (Some((0, 0, 0)), Ghost(0))
        },
    }
}

/// The names of the items of `o` read something.
pub open spec fn all_read(x: Seq<u32>, ok: spec_fn(Seq<u32>) -> bool, o: Seq<Seq<u32>>) -> bool {
    forall|y: int| 0 <= y < o.len() && pruvo_xml_spec::interp::treeitems::is_nm(#[trigger] o[y]) ==> has_any(x, o[y]) && ok(o[y])
}

/// **The summary of the names trace of the events `evs[q0..]`** (`ev_seg`), each item measured by
/// `qi`, when every name in it reads something. At most `dw_rate * (j - i) + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub fn meas_walk(
    t: &[u32],
    evs: &[Event],
    atts: &[Att],
    q0: usize,
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    tots: &[(u128, u128, u128, u128)],
    sums: &[Sx],
    c: (u128, u128, u128),
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    sm: &[Sx],
    dr: Option<(&[(bool, usize, usize)], &[Option<usize>], usize)>,
    Ghost(i): Ghost<int>,
    Ghost(j): Ghost<int>,
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>,
) -> (r: (Sx, Ghost<nat>))
    requires
        dr matches Some(d) ==> dr_ok(nl, t@, d.0@, d.1@, d.2),
        crate::element::tiles(t@, evs@, i, j),
        crate::element::tags_atts(t@, evs@, atts@),
        q0 <= evs@.len(),
        0 <= i <= j <= t@.len(),
        t@.len() <= l,
        walk_ctx(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs, sm@, ok),
    ensures
        all_read(x, ok, ev_seg(t@, evs@, q0 as int, evs@.len() as int)) ==> summ_ok(
            fold_ms(qi(sa, x0, x, c.0 as nat), ev_seg(t@, evs@, q0 as int, evs@.len() as int)),
            sv(r.0),
            tcap(c),
        ),
        le_c(sv(r.0), tcap(c)),
        r.1@ <= dw_rate(l, k, nl.v@.len() as nat) * (j - i) + 1,
{
    hide(crate::element::tiles);
    hide(walk_ctx);
    hide(qi);
    hide(dw_rate);
    hide(crate::element::tags_atts);
    hide(all_read);
    hide(fold_ms);
    hide(crate::element::event_ok);
    let ghost p = qi(sa, x0, x, c.0 as nat);
    let ghost cc = tcap(c);
    let ghost rate = dw_rate(l, k, nl.v@.len() as nat);
    let tc: (u128, u128, u128) = (1, c.1, c.2);
    let n = evs.len();
    let mut q = q0;
    let mut acc: Sx = Some((0, 0, 0));
    let ghost mut cost: nat = 0;
    // The cursor into the document element's references (`dr`).
    let mut kc: usize = 0;
    let ghost mut pos: int = if q0 == 0 { i } else {
        crate::typematch::lemma_ev_at(t@, evs@, i, j, q0 as int - 1);
        evs@[q0 as int - 1].end as int
    };
    proof {
        reveal(walk_ctx);
        reveal(crate::dtag::tag_ctx);
        assert(pruvo_xml_spec::interp::measure::cv(tc) == cc);
        assert(ev_seg(t@, evs@, q0 as int, q0 as int) =~= Seq::<Seq<u32>>::empty());
        assert forall|m: (nat, nat, nat)| #[trigger] fold_ms(p, Seq::empty())(m) == (m == (0nat, 0nat, 0nat)) by {
            crate::treesum::lemma_fold_empty(p, m);
        }
        lemma_zero_summ(fold_ms(p, Seq::empty()), c);
        assert(fold_ms(p, ev_seg(t@, evs@, q0 as int, q0 as int)) == fold_ms(p, Seq::empty()));
        if q0 < n {
            crate::typematch::lemma_ev_at(t@, evs@, i, j, q0 as int);
        }
    }
    while q < n
        invariant
            dr matches Some(d) ==> dr_ok(nl, t@, d.0@, d.1@, d.2),
            crate::element::tiles(t@, evs@, i, j),
            crate::element::tags_atts(t@, evs@, atts@),
            n == evs@.len(),
            q0 <= q <= n,
            0 <= i <= j <= t@.len(),
            t@.len() <= l,
            i <= pos <= j,
            q < n ==> evs@[q as int].start == pos,
            walk_ctx(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs, sm@, ok),
            p == qi(sa, x0, x, c.0 as nat),
            cc == tcap(c),
            pruvo_xml_spec::interp::measure::cv(tc) == cc,
            pruvo_xml_spec::interp::measure::caps_ok(tc),
            rate == dw_rate(l, k, nl.v@.len() as nat),
            all_read(x, ok, ev_seg(t@, evs@, q0 as int, evs@.len() as int)) ==> summ_ok(fold_ms(p, ev_seg(t@, evs@, q0 as int, q as int)), sv(acc), cc),
            le_c(sv(acc), cc),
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
        let ghost b = ev_item(t@, evs@[q as int]);
        proof {
            assert(ev_seg(t@, evs@, q0 as int, q as int + 1) == a + b);
            if all_read(x, ok, ev_seg(t@, evs@, q0 as int, evs@.len() as int)) {
                lemma_seg_read(t@, evs@, q0 as int, q as int, evs@.len() as int, x, ok);
            }
        }
        let (e, Ghost(ce)) = ev_summ(t, evs, atts, q, o, gs, ge, tots, sums, c, nl, ids, g, sm, dr, &mut kc, Ghost(i), Ghost(j), Ghost(sa), Ghost(x0), Ghost(k), Ghost(l), Ghost(x), Ghost(bs), Ghost(ok));
        let ghost acc0 = acc;
        acc = pruvo_xml_spec::interp::measure::join_sx(acc, e, tc);
        proof {
            if all_read(x, ok, ev_seg(t@, evs@, q0 as int, evs@.len() as int)) {
                lemma_walk_step(p, a, b, sv(acc0), sv(e), cc);
            }
            let len = evs@[q as int].end - evs@[q as int].start;
            let a1 = pos - i;
            let a2 = evs@[q as int].end - i;
            assert(a2 == a1 + len);
            assert(rate * a1 + rate * len == rate * a2) by (nonlinear_arith)
                requires
                    a2 == a1 + len,
            ;
            // The iteration, the event's summary and the join.
            cost = cost + ce + 2;
            pos = evs@[q as int].end as int;
        }
        q += 1;
    }
    proof {
        assert(rate * (pos - i) <= rate * (j - i)) by (nonlinear_arith)
            requires
                i <= pos <= j,
                rate >= 0,
        ;
    }
    (acc, Ghost(cost + 1))
}

/// A name in a part of the names trace is a name in the whole.
proof fn lemma_seg_read(t: Seq<u32>, evs: Seq<Event>, q0: int, q: int, n: int, x: Seq<u32>, ok: spec_fn(Seq<u32>) -> bool)
    requires
        q0 <= q < n,
        n <= evs.len(),
        all_read(x, ok, ev_seg(t, evs, q0, n)),
    ensures
        names_read(x, ok, ev_item(t, evs[q])),
    decreases n - q,
{
    let it = ev_item(t, evs[q]);
    if q + 1 == n {
        assert(ev_seg(t, evs, q0, n) == ev_seg(t, evs, q0, q) + it);
        assert forall|y: int| 0 <= y < it.len() && pruvo_xml_spec::interp::treeitems::is_nm(#[trigger] it[y]) implies has_any(x, it[y]) && ok(it[y]) by {
            let w = ev_seg(t, evs, q0, q);
            assert((w + it)[w.len() + y] == it[y]);
        }
    } else {
        let w = ev_seg(t, evs, q0, n - 1);
        assert(ev_seg(t, evs, q0, n) == w + ev_item(t, evs[n - 1]));
        assert forall|y: int| 0 <= y < w.len() && pruvo_xml_spec::interp::treeitems::is_nm(#[trigger] w[y]) implies has_any(x, w[y]) && ok(w[y]) by {
            assert((w + ev_item(t, evs[n - 1]))[y] == w[y]);
        }
        lemma_seg_read(t, evs, q0, q, n - 1, x, ok);
    }
}

} // verus!
