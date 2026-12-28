//! **The work of the cascade and of the tree's limits against T4b's shape** (decisions 0017, 0019,
//! 0020): `cascade::upto_cost` and `tlimits::tl_cost` within a constant times
//! `(n + B + R) · (lg n + 1)`, the shape of `xcost::xr_bound`, with `n = |t| + max_size +
//! max_count + 1`, `B` Bind's work and `R` the reference graph's.
//!
//! Every size those costs read is bounded by the facts `xcost` collects for expansion
//! (`yfacts`, `xcost::xfacts` without the raw graph's), each logarithm by `2 · lg n + 8`
//! (`lemma_clog_poly`), and each per-root search by `xcost::lemma_per_root`, so the products
//! over the default values' roots fall within `R`.

#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use crate::theorems::{lg, roots_with_refs, switch_bindings};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{ReadB, dtd_read_b, dtd_roots};
use vstd::prelude::*;

verus! {

// --- Logarithms -----------------------------------------------------------------------------------------

/// Doubling adds one to `lg`.
pub proof fn lemma_lg_double(m: nat)
    requires
        m >= 1,
    ensures
        lg(2 * m) == lg(m) + 1,
{
    reveal_with_fuel(lg, 2);
    assert((2 * m) / 2 == m);
}

/// **The logarithm of anything up to `64 · n²` is at most `2 · lg n + 8`.**
pub proof fn lemma_clog_poly(k: nat, n: nat)
    requires
        n >= 1,
        k <= 64 * n * n,
    ensures
        clog(k) <= 2 * lg(n) + 8,
{
    let m = 8 * n;
    assert(k <= m * m) by (nonlinear_arith)
        requires
            k <= 64 * n * n,
            m == 8 * n,
    ;
    crate::xcost::lemma_clog_square(k, m);
    lemma_lg_double(n);
    lemma_lg_double(2 * n);
    lemma_lg_double(4 * n);
    assert(8 * n == 2 * (4 * n) && 4 * n == 2 * (2 * n));
}

// --- The sizes ------------------------------------------------------------------------------------------

/// The sizes the costs of the cascade and of the tree's limits depend on (`xcost::xfacts`, without the
/// raw graph's).
pub open spec fn yfacts(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
) -> bool {
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true);
    let tv = d.tv@;
    let n = d.ge.gnm@.len();
    let rs = dtd_roots(d.sa, x);
    let dd = roots_with_refs(rs, rs.len() as int);
    let kk = switch_bindings(o, o.len() as int);
    &&& x.len() <= t.len()
    &&& 0 <= s.body.el_end - s.body.el_start <= t.len()
    &&& tv.len() > 0
    &&& crate::dtree::lens(tv) == tt
    &&& tv.len() <= tt + 1
    &&& n <= tt
    &&& xg.rts@.len() == n
    &&& 0 <= crate::rgraph::rw(xg.rts@, xg.rts@.len() as int) <= tt
    &&& xg.gn.names.v@.len() <= tt
    &&& rs.len() <= o.len()
    &&& dd <= rs.len()
    &&& kk <= o.len()
    &&& o.len() <= x.len() + 2 * b.max_count + b.max_size
    &&& tt <= x.len() * x.len()
    &&& crate::theorems::tree_sum(x, false) <= tt + 1
    &&& d.sa == pruvo_xml_spec::params::doc_standalone(t)
    &&& (dtd_read_b(d.sa, pruvo_xml_spec::expansion::budget_lim(b), x) matches ReadB::Ok(o2, _, _) && o2 == o)
}

/// The budgeted reading of the document's subset gave the DTD as read `o`, in the document's mode.
#[verifier::spinoff_prover]
proof fn lemma_rest_read(t: Seq<u32>, s: crate::skeleton::Skeleton, b: pruvo_xml_spec::expansion::Budget, o: Seq<u32>, d: &crate::dtdb::DtdRest)
    requires
        crate::dtdb::rest_ok(t, s, b, o, d),
    ensures
        d.sa == pruvo_xml_spec::params::doc_standalone(t),
        dtd_read_b(d.sa, pruvo_xml_spec::expansion::budget_lim(b), crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s))) matches ReadB::Ok(
            o2,
            _,
            _,
        ) && o2 == o,
{
    reveal(crate::dtdb::rest_ok);
}

/// The sizes of `yfacts` hold after a successful budgeted reading, with the graph the checks build.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_yfacts(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
    bs: Seq<int>,
)
    requires
        crate::skeleton::skeleton_ok(t, s),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s))),
        crate::dtdb::rest_ok(t, s, b, o, d),
        crate::xresult::xgraph_ok(d, o, xg, bs),
    ensures
        yfacts(t, s, b, o, d, xg),
{
    hide(dtd_read_b);
    hide(crate::gepos::gpos_ok);
    hide(crate::rgraph::path_ctx);
    hide(crate::dtdb::rest_ok);
    hide(crate::xresult::xgraph_ok);
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let rs = dtd_roots(d.sa, x);
    crate::xcost::lemma_skel_sizes(t, s);
    crate::dtree::lemma_count_le(x);
    crate::dtree::lemma_sum_square(x);
    reveal(crate::getab::names_within);
    crate::dfltall::lemma_rw_nonneg(xg.rts@, xg.rts@.len() as int);
    reveal(crate::dtdb::rest_ok);
    reveal(crate::xresult::xgraph_ok);
    crate::xresult::lemma_rest_root(t, s, b, o, d);
    crate::xcost::lemma_roots_le(d.sa, x);
    crate::xcost::lemma_rwr_le(rs, rs.len() as int);
    crate::xcost::lemma_sb_le(o, o.len() as int);
    crate::xcost::lemma_dtd_out(d.sa, pruvo_xml_spec::expansion::budget_lim(b), x);
    lemma_rest_read(t, s, b, o, d);
    reveal(dtd_read_b);
    pruvo_xml_spec::interp::params::lemma_dtd_read_b_within(d.sa, pruvo_xml_spec::expansion::budget_lim(b), x);
}


// --- Products --------------------------------------------------------------------------------------------

/// A size at most `S`, times a factor at most `G + 1`, is at most `S · (G + 1)`.
pub proof fn lemma_prod_le(a: int, c: int, sz: int, g: int)
    requires
        0 <= a <= sz,
        0 <= c <= g + 1,
    ensures
        a * c <= sz * (g + 1),
        a * c >= 0,
{
    assert(a * c <= sz * (g + 1) && a * c >= 0) by (nonlinear_arith)
        requires
            0 <= a <= sz,
            0 <= c <= g + 1,
    ;
}

// --- Check A ----------------------------------------------------------------------------------------------

/// **Check A's work** (`cascade::check_a_cost`): Bind's, and at most `8000 · S · (G + 1)` besides, for
/// `S = |t| + T + 1` and `G` a bound on the logarithms of `|t|` and of Bind's tree's size `T`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_check_a_le(t: Seq<u32>, s: crate::skeleton::Skeleton, g: nat)
    requires
        crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)).len() <= t.len(),
        0 <= s.body.el_end - s.body.el_start <= t.len(),
        clog(t.len() as nat) <= g,
        clog(crate::theorems::tree_sum(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)), true)) <= g,
    ensures
        ({
            let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
            let tt = crate::theorems::tree_sum(x, true);
            let bw = crate::theorems::bind_work_of(pruvo_xml_spec::params::doc_standalone(t), x);
            crate::cascade::check_a_cost(t, s) <= 4000 * bw + 8000 * ((t.len() + tt + 1) * (g + 1))
        }),
{
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true) as int;
    let m = crate::theorems::tree_sum(x, false) as int;
    let tl = t.len() as int;
    let el = s.body.el_end - s.body.el_start;
    let sz = tl + tt + 1;
    let gi = g as int;
    let p = sz * (gi + 1);
    crate::dtree::lemma_count_le(x);
    let c1 = clog(t.len() as nat) as int;
    let c2 = clog(tt as nat) as int;
    lemma_prod_le(tl, c1 + 1, sz, gi);
    lemma_prod_le(tt, c2 + 1, sz, gi);
    lemma_prod_le(el, c1 + 1, sz, gi);
    lemma_prod_le(el, c2 + 1, sz, gi);
    lemma_prod_le(sz, 1, sz, gi);
    lemma_prod_le(tl, c1, sz, gi);
    assert(crate::uniqueatt::ua_rate(t.len() as nat) * tl == 60 * (c1 * tl) + 110 * tl) by (nonlinear_arith)
        requires
            crate::uniqueatt::ua_rate(t.len() as nat) == 60 * c1 + 110,
    ;
    assert(c1 * tl == tl * c1) by (nonlinear_arith);
    assert(crate::sortnames::sort_bound(3 * t.len(), t.len() as nat) == 80 * (tl * (c1 + 1)) + 24 * tl + 1) by (nonlinear_arith)
        requires
            crate::sortnames::sort_bound(3 * t.len(), t.len() as nat) == 20 * (3 * tl + tl) * (c1 + 1) + 24 * tl + 1,
    ;
    assert(crate::sortnames::sort_bound(3 * (tt as nat), tt as nat) == 80 * (tt * (c2 + 1)) + 24 * tt + 1) by (nonlinear_arith)
        requires
            crate::sortnames::sort_bound(3 * (tt as nat), tt as nat) == 20 * (3 * tt + tt) * (c2 + 1) + 24 * tt + 1,
    ;
    assert(crate::uniqueatt::mulc(crate::entwalk::wrate(t.len() as nat), el) == 3 * (el * (c1 + 1)) + 15 * el) by (nonlinear_arith)
        requires
            crate::uniqueatt::mulc(crate::entwalk::wrate(t.len() as nat), el) == (3 * (c1 + 2) + 12) * el,
    ;
    assert(crate::uniqueatt::mulc(crate::entwalk::wrate(tt as nat), el) == 3 * (el * (c2 + 1)) + 15 * el) by (nonlinear_arith)
        requires
            crate::uniqueatt::mulc(crate::entwalk::wrate(tt as nat), el) == (3 * (c2 + 2) + 12) * el,
    ;
    let sa = pruvo_xml_spec::params::doc_standalone(t);
    let bw = crate::theorems::bind_work_of(sa, x) as int;
    let sbt = crate::sortnames::sort_bound(3 * (tt as nat), tt as nat) as int;
    assert(crate::peids::ids_bound(tt as nat, m as nat) == sbt + 160 * tt + 80 * m + 120);
    assert(crate::bind::bind_bound(sa, x) == 4000 * bw + 2 * (sbt + 160 * tt + 80 * m + 120) + 3 * tt + 5001);
    let k1 = crate::uniqueatt::mulc(crate::entwalk::wrate(tt as nat), el);
    assert(crate::kindwalk::kind_cost(t, s) == 20 * tl + 120 + (4000 * bw + 2 * (sbt + 160 * tt + 80 * m + 120) + 3 * tt + 5001) + 61
        * tt + 3 * sbt + m + 4 + 3 * (k1 + 21) + 4);
    assert(tl <= p && tt <= p && el <= p && m <= p + 1) by (nonlinear_arith)
        requires
            sz * 1 <= sz * (gi + 1),
            p == sz * (gi + 1),
            sz == tl + tt + 1,
            0 <= el <= tl,
            tt >= 0,
            m <= tt + 1,
    ;
}


/// A rate at most `c · (G + 1)` times a size `a` is at most `c · (a · (G + 1))`.
pub proof fn lemma_rate_le(r: int, a: int, c: int, g: int)
    requires
        0 <= r <= c * (g + 1),
        0 <= a,
        0 <= g,
        0 <= c,
    ensures
        r * a <= c * (a * (g + 1)),
        r * a >= 0,
{
    assert(r * a <= c * (a * (g + 1)) && r * a >= 0) by (nonlinear_arith)
        requires
            0 <= r <= c * (g + 1),
            0 <= a,
    ;
}

// --- Check B ----------------------------------------------------------------------------------------------

/// The logarithms Check B and the tree's limits take, all within `g`.
pub open spec fn logs_ok(t: Seq<u32>, s: crate::skeleton::Skeleton, o: Seq<u32>, d: &crate::dtdb::DtdRest, xg: &crate::xresult::XGraph, g: nat) -> bool {
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let rs = dtd_roots(d.sa, x);
    &&& clog(t.len() as nat) <= g
    &&& clog(crate::theorems::tree_sum(x, true)) <= g
    &&& clog(xg.gn.names.v@.len() as nat) <= g
    &&& clog(rs.len() as nat) <= g
    &&& clog(4 * o.len()) <= g
    &&& clog(crate::oosb::len_cap(t, d)) <= g
    &&& clog(crate::oosb::len_cap(t, d) + 2) <= g
    &&& clog(crate::oosb::grp_cap(t, s, o, d)) <= g
}

/// A default-value root's search (`dfltall::root_bound` and `oosbroot::mark_extra`) is within
/// `4000 · (T + |o| + 1) · (G + 1)`.
pub proof fn lemma_ub_le(nn: nat, tt: nat, tvl: nat, rr: int, ol: int, g: nat)
    requires
        nn <= tt,
        tvl <= tt + 1,
        0 <= rr <= tt,
        0 <= ol,
        clog(tt) <= g,
    ensures
        crate::dfltall::root_bound(nn, tt, tvl, rr, ol) + crate::oosbroot::mark_extra(tt, rr, nn, ol) <= 4000 * ((tt + ol + 1) * (g + 1)),
        crate::dfltmeas::dmeas_bound(nn, tt, tvl, rr, ol) <= 4000 * ((tt + ol + 1) * (g + 1)),
        crate::dfltall::root_bound(nn, tt, tvl, rr, ol) + crate::oosbroot::mark_extra(tt, rr, nn, ol) >= 0,
        crate::dfltmeas::dmeas_bound(nn, tt, tvl, rr, ol) >= 0,
{
    let l = clog(tt);
    crate::xcost::lemma_per_root(nn, tt, tvl, rr, ol, l);
    let c = l as int;
    let gi = g as int;
    let sz = tt + ol + 1;
    assert((tt + ol) * (c + 1) <= sz * (gi + 1)) by (nonlinear_arith)
        requires
            0 <= c <= gi,
            tt >= 0,
            ol >= 0,
            sz == tt + ol + 1,
    ;
    lemma_rate_le(10 * c + 811, rr, 821, gi);
    lemma_prod_le(ol, c + 1, sz, gi);
    lemma_prod_le(sz, 1, sz, gi);
    assert(crate::oosbroot::mark_extra(tt, rr, nn, ol) == (10 * c + 811) * rr + 23 * nn + 10 * (ol * (c + 1)) + 25 * ol + 11) by (nonlinear_arith)
        requires
            crate::oosbroot::mark_extra(tt, rr, nn, ol) == (10 * c + 811) * rr + 23 * nn + (c + 1) * (10 * ol) + 25 * ol + 11,
    ;
    assert(rr * (gi + 1) <= sz * (gi + 1) && nn <= sz * (gi + 1) && ol <= sz * (gi + 1)) by (nonlinear_arith)
        requires
            0 <= rr <= tt,
            sz == tt + ol + 1,
            nn <= tt,
            0 <= ol,
            sz * 1 <= sz * (gi + 1),
            gi >= 0,
    ;
    assert(crate::dfltall::root_bound(nn, tt, tvl, rr, ol) >= 0 && crate::dfltmeas::dmeas_bound(nn, tt, tvl, rr, ol) >= 0) by (nonlinear_arith)
        requires
            crate::dfltall::root_bound(nn, tt, tvl, rr, ol) == 42 * nn + 213 * tt + 3 * tvl + 4 * crate::sortnames::sort_bound(3 * tt, tt) + (10
                * c + 2004) * rr + (c + 1) * (5 * ol + 12 * tt) + 7 * ol + 32,
            crate::dfltmeas::dmeas_bound(nn, tt, tvl, rr, ol) == 846 * nn + 209 * tt + 3 * tvl + 4 * crate::sortnames::sort_bound(3 * tt, tt)
                + (20 * c + 1128) * rr + 2 * (c + 1) * (5 * ol) + 7 * ol + 22,
            c >= 0,
            rr >= 0,
            ol >= 0,
    ;
}

/// A table's grouping (`firstdef::bg_cost`) over `d` definitions and `rn ≤ d` roots.
pub proof fn lemma_bg_le(d: nat, rn: nat, g: nat)
    requires
        rn <= d,
        clog(rn) <= g,
        clog(4 * d) <= g,
    ensures
        crate::firstdef::bg_cost(d + 2 * rn, rn, 4 * d) <= 400 * ((d + 1) * (g + 1)),
{
    let gi = g as int;
    let di = d as int;
    let ri = rn as int;
    let c1 = clog(rn) as int;
    let c2 = clog(4 * d) as int;
    let sz = di + 1;
    let a = di + 3 * ri;
    let q = sz * (gi + 1);
    assert(a * (c1 + 1) <= 4 * q && (4 * di) * (c2 + 1) <= 4 * q && sz <= q) by (nonlinear_arith)
        requires
            0 <= ri <= di,
            0 <= c1 <= gi,
            0 <= c2 <= gi,
            a == di + 3 * ri,
            sz == di + 1,
            q == sz * (gi + 1),
    ;
    assert(crate::sortnames::sort_bound(d + 2 * rn, rn) == 20 * (a * (c1 + 1)) + 24 * ri + 1) by (nonlinear_arith)
        requires
            crate::sortnames::sort_bound(d + 2 * rn, rn) == 20 * ((di + 2 * ri) + ri) * (c1 + 1) + 24 * ri + 1,
            a == di + 3 * ri,
    ;
    assert(20 * (4 * di) * (c2 + 1) == 20 * ((4 * di) * (c2 + 1))) by (nonlinear_arith);
}


/// The roots' term: the roots with references in their default values, times a root's search.
pub open spec fn root_term(t: Seq<u32>, s: crate::skeleton::Skeleton, o: Seq<u32>, d: &crate::dtdb::DtdRest, g: nat) -> int {
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let rs = dtd_roots(d.sa, x);
    let tt = crate::theorems::tree_sum(x, true);
    (roots_with_refs(rs, rs.len() as int) * ((tt + o.len() + 1) * (g + 1))) as int
}

/// The size term: `S · (G + 1)` with `S = |t| + T + |o| + 1`.
pub open spec fn size_term(t: Seq<u32>, s: crate::skeleton::Skeleton, o: Seq<u32>, g: nat) -> int {
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true);
    ((t.len() + tt + o.len() + 1) * (g + 1)) as int
}

/// **`OUT-OF-SCOPE-UNREAD-ENTITY`'s part (B)** (`oosb::unread_b_cost`): within `4000` times the
/// roots' term and `3000` times the size term.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_unread_b_le(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
    g: nat,
)
    requires
        yfacts(t, s, b, o, d, xg),
        logs_ok(t, s, o, d, xg, g),
    ensures
        crate::oosb::unread_b_cost(t, s, o, d, xg) <= 4000 * root_term(t, s, o, d, g) + 3000 * size_term(t, s, o, g),
{
    hide(crate::dfltall::root_bound);
    hide(crate::oosbroot::mark_extra);
    hide(crate::firstdef::bg_cost);
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let rs = dtd_roots(d.sa, x);
    let rn = rs.len() as int;
    let tt = crate::theorems::tree_sum(x, true);
    let lt = crate::dtree::lens(d.tv@);
    let rr = crate::rgraph::rw(xg.rts@, xg.rts@.len() as int);
    let nn = d.ge.gnm@.len() as nat;
    let ol = o.len() as int;
    let ub = crate::dfltall::root_bound(nn, lt, d.tv@.len(), rr, ol) + crate::oosbroot::mark_extra(lt, rr, nn, ol);
    let el = s.body.el_end - s.body.el_start;
    let lgv = clog(xg.gn.names.v@.len() as nat) as int;
    let n = xg.rts@.len() as int;
    let k = crate::oosb::grp_cap(t, s, o, d);
    let l = crate::oosb::len_cap(t, d);
    let dd = roots_with_refs(rs, rn) as int;
    let gi = g as int;
    let tl = t.len() as int;
    let sz = tl + tt + ol + 1;
    let q = sz * (gi + 1);
    let ru = (tt + ol + 1) * (gi + 1);
    assert(size_term(t, s, o, g) == q);
    assert(root_term(t, s, o, d, g) == dd * ru);
    lemma_ub_le(nn, tt, d.tv@.len(), rr, ol, g);
    assert(ub <= 4000 * ru && ub >= 0);
    assert(dd * ub <= 4000 * (dd * ru)) by (nonlinear_arith)
        requires
            0 <= ub <= 4000 * ru,
            dd >= 0,
    ;
    crate::xcost::lemma_rwr_le(rs, rn);
    lemma_bg_le(o.len(), rs.len(), g);
    let bgc = crate::firstdef::bg_cost(o.len() + 2 * rs.len(), rs.len(), 4 * o.len()) as int;
    assert(400 * ((ol + 1) * (gi + 1)) <= 400 * q) by (nonlinear_arith)
        requires
            ol + 1 <= sz,
            q == sz * (gi + 1),
            gi >= 0,
    ;
    let bw = crate::oosbwalk::bw_rate(l, k) as int;
    assert(bw <= 100 * (gi + 1));
    lemma_rate_le(bw, el, 100, gi);
    lemma_rate_le(bw + 42, rr, 142, gi);
    lemma_rate_le(6 * (bw + 42) + 58, n, 910, gi);
    lemma_rate_le(lgv + 1, el, 1, gi);
    assert(el * (gi + 1) <= q && rr * (gi + 1) <= q && n * (gi + 1) <= q && sz <= q) by (nonlinear_arith)
        requires
            0 <= el <= tl,
            0 <= rr <= tt,
            0 <= n <= tt,
            sz == tl + tt + ol + 1,
            q == sz * (gi + 1),
            gi >= 0,
            tl >= 0,
            ol >= 0,
    ;
    assert(crate::oosbwalk::bc_cost(crate::oosbwalk::cb_rate(l, k), rr, n) == (bw + 42) * rr + (6 * (bw + 42) + 58) * n + 2);
    assert((lgv + 1) * (5 * el) == 5 * ((lgv + 1) * el)) by (nonlinear_arith);
    assert(crate::oosbtab::oosb_cost(o.len(), rs.len(), dd as nat, ub) <= 185 * ol + 214 * rn + 20 + dd * ub + bgc);
}


/// **Check B** (`cascade::check_b_cost`): within `4000` times the roots' term and `10000` times the
/// size term.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_check_b_le(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    x: crate::xoutcome::XState,
    g: nat,
)
    requires
        yfacts(t, s, b, x.o@, &x.d, &x.xg),
        logs_ok(t, s, x.o@, &x.d, &x.xg, g),
    ensures
        crate::cascade::check_b_cost(t, s, x) <= 4000 * root_term(t, s, x.o@, &x.d, g) + 10000 * size_term(t, s, x.o@, g),
{
    hide(crate::oosb::unread_b_cost);
    let o = x.o@;
    let xg = &x.xg;
    lemma_unread_b_le(t, s, b, o, &x.d, xg, g);
    let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(xx, true);
    let el = s.body.el_end - s.body.el_start;
    let lgv = clog(xg.gn.names.v@.len() as nat) as int;
    let w = crate::rgraph::rw(xg.rts@, xg.rts@.len() as int);
    let n = xg.rts@.len() as int;
    let gi = g as int;
    let tl = t.len() as int;
    let ol = o.len() as int;
    let sz = tl + tt + ol + 1;
    let q = sz * (gi + 1);
    assert(size_term(t, s, o, g) == q);
    assert(el * (gi + 1) <= q && w * (gi + 1) <= q && n * (gi + 1) <= q && sz <= q && tl + ol + 1 <= q) by (nonlinear_arith)
        requires
            0 <= el <= tl,
            0 <= w <= tt,
            0 <= n <= tt,
            sz == tl + tt + ol + 1,
            q == sz * (gi + 1),
            gi >= 0,
            tl >= 0,
            ol >= 0,
            tt >= 0,
    ;
    lemma_rate_le(lgv + 1, el, 1, gi);
    lemma_rate_le(10 * lgv + 810, w, 820, gi);
    assert((lgv + 1) * (5 * el) == 5 * ((lgv + 1) * el)) by (nonlinear_arith);
    assert((lgv + 1) * (10 * el) == 10 * ((lgv + 1) * el)) by (nonlinear_arith);
}


/// **The tree's limits** (`tlimits::tl_cost`): within `4000` times the roots' term and `10000` times
/// the size term.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_tl_le(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    x: crate::xoutcome::XState,
    g: nat,
)
    requires
        yfacts(t, s, b, x.o@, &x.d, &x.xg),
        logs_ok(t, s, x.o@, &x.d, &x.xg, g),
    ensures
        crate::tlimits::tl_cost(t, s, x) <= 4000 * root_term(t, s, x.o@, &x.d, g) + 10000 * size_term(t, s, x.o@, g),
{
    hide(crate::dfltmeas::dmeas_bound);
    hide(crate::firstdef::bg_cost);
    let o = x.o@;
    let d = x.d;
    let xg = &x.xg;
    let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let rs = dtd_roots(d.sa, xx);
    let rn = rs.len() as int;
    let tt = crate::theorems::tree_sum(xx, true);
    let lt = crate::dtree::lens(d.tv@);
    let rr = crate::rgraph::rw(xg.rts@, xg.rts@.len() as int);
    let nn = d.ge.gnm@.len() as nat;
    let ol = o.len() as int;
    let nv = xg.gn.names.v@.len() as nat;
    let lgv = clog(nv) as int;
    let n = xg.rts@.len() as int;
    let el = crate::tlimits::el_len(s);
    let dd = roots_with_refs(rs, rn) as int;
    let gi = g as int;
    let tl = t.len() as int;
    let sz = tl + tt + ol + 1;
    let q = sz * (gi + 1);
    let ru = (tt + ol + 1) * (gi + 1);
    assert(size_term(t, s, o, g) == q);
    assert(root_term(t, s, o, &d, g) == dd * ru);
    lemma_ub_le(nn, tt, d.tv@.len(), rr, ol, g);
    let ub = crate::dfltmeas::dmeas_bound(nn, lt, d.tv@.len(), rr, ol);
    assert(dd * ub <= 4000 * (dd * ru)) by (nonlinear_arith)
        requires
            0 <= ub <= 4000 * ru,
            dd >= 0,
    ;
    crate::xcost::lemma_rwr_le(rs, rn);
    lemma_bg_le(o.len(), rs.len(), g);
    let cl = clog(lt) as int;
    assert(el <= tl);
    assert(el * (gi + 1) <= q && rr * (gi + 1) <= q && n * (gi + 1) <= q && ol * (gi + 1) <= q && sz <= q
        && 400 * ((ol + 1) * (gi + 1)) <= 400 * q) by (nonlinear_arith)
        requires
            0 <= el <= tl,
            0 <= rr <= tt,
            0 <= n <= tt,
            sz == tl + tt + ol + 1,
            q == sz * (gi + 1),
            gi >= 0,
            tl >= 0,
            ol >= 0,
            tt >= 0,
    ;
    lemma_rate_le(10 * (cl + 1) + 204, ol, 214, gi);
    let rate = crate::dwalk::dw_rate(crate::oosb::len_cap(t, &d) + 2, crate::oosb::grp_cap(t, s, o, &d), nv) as int;
    assert(rate <= 180 * (gi + 1));
    lemma_rate_le(lgv + 1, el, 1, gi);
    lemma_rate_le(rate, el, 180, gi);
    lemma_rate_le(2 * (9 * (rate + 42) + 3), n, 4002, gi);
    lemma_rate_le(2 * (rate + 42), rr, 444, gi);
    assert((lgv + 1) * (5 * el) == 5 * ((lgv + 1) * el)) by (nonlinear_arith);
    assert((2 * n) * (9 * (rate + 42) + 3) == (2 * (9 * (rate + 42) + 3)) * n) by (nonlinear_arith);
    assert(2 * (rate + 42) * rr == (2 * (rate + 42)) * rr) by (nonlinear_arith);
}


/// T4b's size for the cascade: `|t| + max_size + max_count + 1`, as in `xcost::xr_bound`.
pub open spec fn n0_of(t: Seq<u32>, b: pruvo_xml_spec::expansion::Budget) -> nat {
    t.len() + b.max_size as nat + b.max_count as nat + 1
}

/// The logs of what the stages read are within `2 · lg n0 + 8`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_logs(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    o: Seq<u32>,
    d: &crate::dtdb::DtdRest,
    xg: &crate::xresult::XGraph,
)
    requires
        yfacts(t, s, b, o, d, xg),
    ensures
        logs_ok(t, s, o, d, xg, 2 * lg(n0_of(t, b)) + 8),
{
    let n = n0_of(t, b);
    let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let tt = crate::theorems::tree_sum(x, true);
    let rs = dtd_roots(d.sa, x);
    let xl = x.len();
    assert(tt <= n * n) by (nonlinear_arith)
        requires
            tt <= xl * xl,
            xl < n,
    ;
    assert(n <= n * n) by (nonlinear_arith)
        requires
            n >= 1,
    ;
    let k1 = t.len() as nat;
    let k2 = xg.gn.names.v@.len() as nat;
    let k3 = rs.len() as nat;
    let k4 = 4 * o.len();
    let k5 = crate::oosb::len_cap(t, d);
    let k6 = k5 + 2;
    let k7 = crate::oosb::grp_cap(t, s, o, d);
    assert(o.len() <= 2 * n);
    assert(64 * n * n == 64 * (n * n)) by (nonlinear_arith);
    lemma_clog_poly(k1, n);
    lemma_clog_poly(tt, n);
    lemma_clog_poly(k2, n);
    lemma_clog_poly(k3, n);
    lemma_clog_poly(k4, n);
    lemma_clog_poly(k5, n);
    lemma_clog_poly(k6, n);
    lemma_clog_poly(k7, n);
}

/// **The cascade and the tree's limits are within T4b's shape**: `cascade::upto_cost` with the
/// skeleton and the expansion stage's state, and `tlimits::tl_cost`, are within
/// `2 000 000 · (n0 + bind_work + ref_work) · (lg n0 + 1)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_cascade_le(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    x: crate::xoutcome::XState,
)
    requires
        crate::skeleton::skeleton_ok(t, s),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s))),
        crate::xoutcome::xstate_ok(t, s, b, x),
    ensures
        ({
            let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
            let sa = pruvo_xml_spec::params::doc_standalone(t);
            let n = n0_of(t, b);
            crate::cascade::upto_cost(t, b, Some(s), Some(x)) + crate::tlimits::tl_cost(t, s, x)
                <= 2000000 * ((n + crate::theorems::bind_work_of(sa, xx) + crate::theorems::ref_work_of(sa, xx, b)) * (lg(n) + 1))
        }),
{
    hide(crate::cascade::check_a_cost);
    hide(crate::cascade::check_b_cost);
    hide(crate::tlimits::tl_cost);
    hide(crate::xcost::xr_bound);
    hide(root_term);
    hide(size_term);
    let o = x.o@;
    lemma_yfacts(t, s, b, o, &x.d, &x.xg, x.bs@);
    let n = n0_of(t, b);
    let g = 2 * lg(n) + 8;
    lemma_logs(t, s, b, o, &x.d, &x.xg);
    lemma_check_a_le(t, s, g);
    lemma_check_b_le(t, s, b, x, g);
    lemma_tl_le(t, s, b, x, g);
    let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let sa = pruvo_xml_spec::params::doc_standalone(t);
    let tt = crate::theorems::tree_sum(xx, true) as int;
    let bw = crate::theorems::bind_work_of(sa, xx) as int;
    let rw = crate::theorems::ref_work_of(sa, xx, b) as int;
    let rs = dtd_roots(sa, xx);
    let dd = roots_with_refs(rs, rs.len() as int) as int;
    let kk = switch_bindings(o, o.len() as int) as int;
    let ol = o.len() as int;
    let tl = t.len() as int;
    let ni = n as int;
    let li = lg(n) as int + 1;
    let gi = g as int;
    let m = ni + bw + rw;
    assert(x.d.sa == sa);
    assert(bw >= 2 * tt);
    assert(rw == (dd + kk) * (ol + xx.len() + tt));
    assert(ol <= 2 * ni);
    assert(dd <= ol);
    assert(dd * (tt + ol + 1) <= rw + 2 * ni) by (nonlinear_arith)
        requires
            rw == (dd + kk) * (ol + xx.len() + tt),
            0 <= dd <= ol <= 2 * ni,
            kk >= 0,
            tt >= 0,
            xx.len() >= 0,
    ;
    reveal(root_term);
    reveal(size_term);
    let rt = root_term(t, s, o, &x.d, g);
    let st = size_term(t, s, o, g);
    assert(rt == dd * ((tt + ol + 1) * (gi + 1)));
    assert(st == (tl + tt + ol + 1) * (gi + 1));
    assert(gi + 1 <= 9 * li);
    assert(rt <= 9 * ((rw + 2 * ni) * li)) by (nonlinear_arith)
        requires
            rt == dd * ((tt + ol + 1) * (gi + 1)),
            dd * (tt + ol + 1) <= rw + 2 * ni,
            0 <= gi + 1 <= 9 * li,
            dd >= 0,
            tt + ol + 1 >= 0,
    ;
    assert(tl + tt + ol + 1 <= 3 * m);
    assert(st <= 27 * (m * li)) by (nonlinear_arith)
        requires
            st == (tl + tt + ol + 1) * (gi + 1),
            0 <= tl + tt + ol + 1 <= 3 * m,
            0 <= gi + 1 <= 9 * li,
    ;
    assert((tl + tt + 1) * (gi + 1) <= 27 * (m * li)) by (nonlinear_arith)
        requires
            0 <= tl + tt + 1 <= 3 * m,
            0 <= gi + 1 <= 9 * li,
    ;
    assert(bw <= m * li && ni <= m * li && (rw + 2 * ni) * li <= 2 * (m * li)) by (nonlinear_arith)
        requires
            m == ni + bw + rw,
            ni >= 1,
            bw >= 0,
            rw >= 0,
            li >= 1,
    ;
    reveal(crate::xcost::xr_bound);
    let xb = crate::xcost::xr_bound(t, s, b) as int;
    assert(xb == 32768 * m * li);
    assert(32768 * m * li == 32768 * (m * li)) by (nonlinear_arith);
}


/// **The default values' reads are within the budget's size**: on a document the cascade passes
/// (`cascade::upto_limits` is `None`, so expansion is within budget), a read within every measure
/// of the default values (`expansion::dflt_measures`) is within `max_size`, since those measures
/// count in the document's (`doc_measures`, T4a).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_ssz_le(s0: Seq<u32>, b: pruvo_xml_spec::expansion::Budget, sk: crate::skeleton::Skeleton, x: crate::xoutcome::XState, ssz: int)
    requires
        crate::cascade::upto_limits(s0, b) is None,
        crate::skeleton::skeleton_ok(pruvo_xml_spec::normalize::le_norm(s0), sk),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(
            crate::skeleton::sub_x(pruvo_xml_spec::normalize::le_norm(s0), crate::skeleton::skel_subset(sk)),
        ),
        crate::xoutcome::xstate_ok(pruvo_xml_spec::normalize::le_norm(s0), sk, b, x),
        forall|m: (nat, nat, nat)|
            #[trigger] pruvo_xml_spec::expansion::dflt_measures(
                pruvo_xml_spec::normalize::le_norm(s0),
                crate::skeleton::sub_x(pruvo_xml_spec::normalize::le_norm(s0), crate::skeleton::skel_subset(sk)),
                m,
            ) ==> ssz <= m.2,
    ensures
        ssz <= b.max_size,
{
    let t = pruvo_xml_spec::normalize::le_norm(s0);
    let xs = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(sk));
    assert(pruvo_xml_spec::expansion::spec_expansion_result(t, b) == pruvo_xml_spec::expansion::ExpansionResult::WithinBudget) by {
        reveal(crate::cascade::upto_limits);
        reveal(crate::cascade::upto_oos);
    }
    pruvo_xml_spec::interp::t4a::lemma_within_not_exceeds(t, b);
    assert(crate::dtdb::rest_ok(t, sk, b, x.o@, &x.d)) by {
        reveal(crate::xoutcome::xstate_ok);
    }
    crate::xresult::lemma_split_ctx(t, sk, b, x.o@, &x.d);
    crate::entexempt::lemma_skel_parts(t, sk);
    let i0 = sk.body.el_start as int;
    let j0 = sk.body.el_end as int;
    pruvo_xml_spec::interp::t4a::lemma_doc_expansion_exists(t);
    let e = choose|e: Seq<u32>| pruvo_xml_spec::expansion::doc_expansion(t, e);
    pruvo_xml_spec::interp::t4a::lemma_doc_expansion_bound(t, e, b);
    let m = choose|m: (nat, nat, nat)| #[trigger] pruvo_xml_spec::expansion::doc_measures(t, m) && e.len() <= t.len() + m.2;
    let (x1, i1, j1, ns, f, md, mdf, me) = choose|
        x1: Seq<u32>,
        i1: int,
        j1: int,
        ns: Seq<(bool, Seq<u32>)>,
        f: nat,
        md: (nat, nat, nat),
        mdf: (nat, nat, nat),
        me: (nat, nat, nat),
    |
        #![trigger pruvo_xml_spec::expansion::doc_split_raw(t, x1, i1, j1), pruvo_xml_spec::expansion::measures_of(pruvo_xml_spec::expansion::measure_at(pruvo_xml_spec::params::dtd_text(t, x1), f), ns, me), pruvo_xml_spec::expansion::dtd_measure(t, x1, md), pruvo_xml_spec::expansion::dflt_measures(t, x1, mdf)]
        pruvo_xml_spec::expansion::doc_split_raw(t, x1, i1, j1) && pruvo_xml_spec::expansion::dtd_measure(t, x1, md)
            && pruvo_xml_spec::expansion::dflt_measures(t, x1, mdf) && pruvo_xml_spec::expansion::element_refs()(t.subrange(i1, j1), ns)
            && pruvo_xml_spec::expansion::measures_of(pruvo_xml_spec::expansion::measure_at(pruvo_xml_spec::params::dtd_text(t, x1), f), ns, me)
            && m == pruvo_xml_spec::expansion::combine_doc(pruvo_xml_spec::expansion::combine_doc(md, mdf), me);
    pruvo_xml_spec::interp::refscan::lemma_refs_scan();
    pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, xs, i0, j0, x1, i1, j1);
    assert(pruvo_xml_spec::expansion::dflt_measures(t, xs, mdf));
    pruvo_xml_spec::interp::t4a::lemma_t4a_measures(t, b, m);
}


/// **The document element's references have measures, and weigh no more than the budget's
/// count and size** (`doc_measures`, T4a).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_root_weight(s0: Seq<u32>, b: pruvo_xml_spec::expansion::Budget, sk: crate::skeleton::Skeleton, x: crate::xoutcome::XState)
    requires
        crate::cascade::upto_limits(s0, b) is None,
        crate::skeleton::skeleton_ok(pruvo_xml_spec::normalize::le_norm(s0), sk),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(
            crate::skeleton::sub_x(pruvo_xml_spec::normalize::le_norm(s0), crate::skeleton::skel_subset(sk)),
        ),
        crate::xoutcome::xstate_ok(pruvo_xml_spec::normalize::le_norm(s0), sk, b, x),
    ensures
        ({
            let t = pruvo_xml_spec::normalize::le_norm(s0);
            let xd = pruvo_xml_spec::params::dtd_text(t, crate::skeleton::sub_x(t, crate::skeleton::skel_subset(sk)));
            let ns = pruvo_xml_spec::interp::refscan::scan(
                false,
                pruvo_xml_spec::interp::refscan::Sc::Content,
                t.subrange(sk.body.el_start as int, sk.body.el_end as int),
            ).1;
            &&& forall|i: int| 0 <= i < ns.len() ==> #[trigger] crate::readle::has_meas(xd, ns[i].0, ns[i].1)
            &&& crate::readle::msum(xd, ns) <= b.max_count + b.max_size
        }),
{
    let t = pruvo_xml_spec::normalize::le_norm(s0);
    let xs = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(sk));
    let xd = pruvo_xml_spec::params::dtd_text(t, xs);
    assert(pruvo_xml_spec::expansion::spec_expansion_result(t, b) == pruvo_xml_spec::expansion::ExpansionResult::WithinBudget) by {
        reveal(crate::cascade::upto_limits);
        reveal(crate::cascade::upto_oos);
    }
    pruvo_xml_spec::interp::t4a::lemma_within_not_exceeds(t, b);
    assert(crate::dtdb::rest_ok(t, sk, b, x.o@, &x.d)) by {
        reveal(crate::xoutcome::xstate_ok);
    }
    crate::xresult::lemma_split_ctx(t, sk, b, x.o@, &x.d);
    crate::entexempt::lemma_skel_parts(t, sk);
    let i0 = sk.body.el_start as int;
    let j0 = sk.body.el_end as int;
    pruvo_xml_spec::interp::t4a::lemma_doc_expansion_exists(t);
    let e = choose|e: Seq<u32>| pruvo_xml_spec::expansion::doc_expansion(t, e);
    pruvo_xml_spec::interp::t4a::lemma_doc_expansion_bound(t, e, b);
    let m = choose|m: (nat, nat, nat)| #[trigger] pruvo_xml_spec::expansion::doc_measures(t, m) && e.len() <= t.len() + m.2;
    let (x1, i1, j1, ns, f, md, mdf, me) = choose|
        x1: Seq<u32>,
        i1: int,
        j1: int,
        ns: Seq<(bool, Seq<u32>)>,
        f: nat,
        md: (nat, nat, nat),
        mdf: (nat, nat, nat),
        me: (nat, nat, nat),
    |
        #![trigger pruvo_xml_spec::expansion::doc_split_raw(t, x1, i1, j1), pruvo_xml_spec::expansion::measures_of(pruvo_xml_spec::expansion::measure_at(pruvo_xml_spec::params::dtd_text(t, x1), f), ns, me), pruvo_xml_spec::expansion::dtd_measure(t, x1, md), pruvo_xml_spec::expansion::dflt_measures(t, x1, mdf)]
        pruvo_xml_spec::expansion::doc_split_raw(t, x1, i1, j1) && pruvo_xml_spec::expansion::dtd_measure(t, x1, md)
            && pruvo_xml_spec::expansion::dflt_measures(t, x1, mdf) && pruvo_xml_spec::expansion::element_refs()(t.subrange(i1, j1), ns)
            && pruvo_xml_spec::expansion::measures_of(pruvo_xml_spec::expansion::measure_at(pruvo_xml_spec::params::dtd_text(t, x1), f), ns, me)
            && m == pruvo_xml_spec::expansion::combine_doc(pruvo_xml_spec::expansion::combine_doc(md, mdf), me);
    pruvo_xml_spec::interp::refscan::lemma_refs_scan();
    pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, xs, i0, j0, x1, i1, j1);
    pruvo_xml_spec::interp::t4a::lemma_t4a_measures(t, b, m);
    let ms = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger pruvo_xml_spec::expansion::combine_measures(ms)]
        ms.len() == ns.len() && (forall|i: int|
            0 <= i < ns.len() ==> pruvo_xml_spec::expansion::measure_at(xd, f)(ns[i].0, ns[i].1, #[trigger] ms[i])) && me
            == pruvo_xml_spec::expansion::combine_measures(ms);
    assert(crate::anorm::mfor(xd, f, ns, ms));
    assert forall|i: int| 0 <= i < ns.len() implies #[trigger] crate::readle::has_meas(xd, ns[i].0, ns[i].1) by {
        assert(pruvo_xml_spec::expansion::measure_at(xd, f)(ns[i].0, ns[i].1, ms[i]));
    }
    crate::readle::lemma_combine_cs(ms);
    crate::readle::lemma_msum_meas(xd, f, ns, ms, ns.len() as int);
    assert(ns.subrange(0, ns.len() as int) =~= ns);
}

/// The replacement texts' lengths are within `rgraph::rw`.
pub proof fn lemma_rsum_le(ro: Seq<Option<Vec<u32>>>, n: int)
    ensures
        crate::pframe::rsum(ro, n) <= crate::rgraph::rw(ro, n),
    decreases n,
{
    if n > 0 {
        lemma_rsum_le(ro, n - 1);
    }
}

/// **The walk's tables** (`ptstage::ts_cost`), the default values reading `ssz` of replacement
/// texts: within `4000` times the roots' term, `10200` times the size term, and `27 (G + 1)` per
/// character read.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_ts_le(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    x: crate::xoutcome::XState,
    g: nat,
    ssz: int,
)
    requires
        yfacts(t, s, b, x.o@, &x.d, &x.xg),
        logs_ok(t, s, x.o@, &x.d, &x.xg, g),
        ssz >= 0,
    ensures
        crate::ptstage::ts_cost(t, s, x, ssz) <= 4000 * root_term(t, s, x.o@, &x.d, g) + 10200 * size_term(t, s, x.o@, g) + 27 * (ssz * (g
            + 1)),
{
    hide(crate::dfltmeas::dmeas_bound);
    hide(crate::firstdef::bg_cost);
    let o = x.o@;
    let d = x.d;
    let xg = &x.xg;
    let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let rs = dtd_roots(d.sa, xx);
    let rn = rs.len() as int;
    let tt = crate::theorems::tree_sum(xx, true);
    let lt = crate::dtree::lens(d.tv@);
    let ro = xg.rts@;
    let rr = crate::rgraph::rw(ro, ro.len() as int);
    let nn = d.ge.gnm@.len() as nat;
    let ol = o.len() as int;
    let n = ro.len() as int;
    let dd = roots_with_refs(rs, rn) as int;
    let gi = g as int;
    let tl = t.len() as int;
    let sz = tl + tt + ol + 1;
    let q = sz * (gi + 1);
    let ru = (tt + ol + 1) * (gi + 1);
    assert(size_term(t, s, o, g) == q);
    assert(root_term(t, s, o, &d, g) == dd * ru);
    lemma_ub_le(nn, tt, d.tv@.len(), rr, ol, g);
    let ub = crate::dfltmeas::dmeas_bound(nn, lt, d.tv@.len(), rr, ol);
    assert(dd * ub <= 4000 * (dd * ru)) by (nonlinear_arith)
        requires
            0 <= ub <= 4000 * ru,
            dd >= 0,
    ;
    crate::xcost::lemma_rwr_le(rs, rn);
    lemma_bg_le(o.len(), rs.len(), g);
    lemma_rsum_le(ro, n);
    let cl = clog(lt) as int;
    let c4 = clog(4 * o.len()) as int;
    assert(ol * (gi + 1) <= q && sz <= q && 400 * ((ol + 1) * (gi + 1)) <= 400 * q) by (nonlinear_arith)
        requires
            sz == tl + tt + ol + 1,
            q == sz * (gi + 1),
            gi >= 0,
            tl >= 0,
            ol >= 0,
            tt >= 0,
    ;
    lemma_rate_le(3 * cl + 224, ol, 227, gi);
    lemma_rate_le(3 * cl + 24, ssz, 27, gi);
    assert(crate::anorm::nrate(lt) == 3 * cl + 20);
    assert(100 * (4 * ol) * (c4 + 1) <= 400 * (ol * (gi + 1))) by (nonlinear_arith)
        requires
            0 <= c4 <= gi,
            ol >= 0,
    ;
    assert(27 * (ssz * (gi + 1)) <= 27 * (ssz * (gi + 1)));
    assert((3 * cl + 24) * ssz <= 24 * (ssz * (gi + 1)) + 3 * (ssz * gi)) by (nonlinear_arith)
        requires
            0 <= cl <= gi,
            ssz >= 0,
    ;
    assert(ssz * gi <= ssz * (gi + 1)) by (nonlinear_arith)
        requires
            ssz >= 0,
            gi >= 0,
    ;
    // The lookups of the texts' references (`ptstage::lk_cost`): within 200 times the size term.
    let cn = clog(xg.gn.names.v@.len() as nat) as int;
    let rsm = crate::pframe::rsum(ro, n) as int;
    assert(rsm <= tt && n <= tt);
    assert(5 * (cn + 3) * (tl + rsm + 7 * n) + 3 * n + 2 <= 200 * q) by (nonlinear_arith)
        requires
            0 <= cn <= gi,
            0 <= rsm <= tt,
            0 <= n <= tt,
            tl >= 0,
            ol >= 0,
            sz == tl + tt + ol + 1,
            q == sz * (gi + 1),
    ;
    assert(crate::ptstage::lk_cost(t, x) == 5 * (cn + 3) * (tl + rsm + 7 * n) + 3 * n + 2);
}


/// **The walk's tables are within T4b's shape**: `ptstage::ts_cost`, the default values reading at
/// most `max_size` of replacement texts (`lemma_ssz_le`), is within
/// `400 000 · (n0 + bind_work + ref_work) · (lg n0 + 1)`.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_tables_le(
    t: Seq<u32>,
    s: crate::skeleton::Skeleton,
    b: pruvo_xml_spec::expansion::Budget,
    x: crate::xoutcome::XState,
    ssz: int,
)
    requires
        crate::skeleton::skeleton_ok(t, s),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s))),
        crate::xoutcome::xstate_ok(t, s, b, x),
        0 <= ssz <= b.max_size,
    ensures
        ({
            let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
            let sa = pruvo_xml_spec::params::doc_standalone(t);
            let n = n0_of(t, b);
            crate::ptstage::ts_cost(t, s, x, ssz) <= 400000 * ((n + crate::theorems::bind_work_of(sa, xx) + crate::theorems::ref_work_of(
                sa,
                xx,
                b,
            )) * (lg(n) + 1))
        }),
{
    hide(crate::ptstage::ts_cost);
    hide(root_term);
    hide(size_term);
    let o = x.o@;
    lemma_yfacts(t, s, b, o, &x.d, &x.xg, x.bs@);
    let n = n0_of(t, b);
    let g = 2 * lg(n) + 8;
    lemma_logs(t, s, b, o, &x.d, &x.xg);
    lemma_ts_le(t, s, b, x, g, ssz);
    let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let sa = pruvo_xml_spec::params::doc_standalone(t);
    let tt = crate::theorems::tree_sum(xx, true) as int;
    let bw = crate::theorems::bind_work_of(sa, xx) as int;
    let rw = crate::theorems::ref_work_of(sa, xx, b) as int;
    let rs = dtd_roots(sa, xx);
    let dd = roots_with_refs(rs, rs.len() as int) as int;
    let kk = switch_bindings(o, o.len() as int) as int;
    let ol = o.len() as int;
    let tl = t.len() as int;
    let ni = n as int;
    let li = lg(n) as int + 1;
    let gi = g as int;
    let m = ni + bw + rw;
    assert(x.d.sa == sa);
    assert(bw >= 2 * tt);
    assert(rw == (dd + kk) * (ol + xx.len() + tt));
    assert(ol <= 2 * ni);
    assert(dd <= ol);
    assert(dd * (tt + ol + 1) <= rw + 2 * ni) by (nonlinear_arith)
        requires
            rw == (dd + kk) * (ol + xx.len() + tt),
            0 <= dd <= ol <= 2 * ni,
            kk >= 0,
            tt >= 0,
            xx.len() >= 0,
    ;
    reveal(root_term);
    reveal(size_term);
    let rt = root_term(t, s, o, &x.d, g);
    let st = size_term(t, s, o, g);
    assert(rt == dd * ((tt + ol + 1) * (gi + 1)));
    assert(st == (tl + tt + ol + 1) * (gi + 1));
    assert(gi + 1 <= 9 * li);
    assert(rt <= 9 * ((rw + 2 * ni) * li)) by (nonlinear_arith)
        requires
            rt == dd * ((tt + ol + 1) * (gi + 1)),
            dd * (tt + ol + 1) <= rw + 2 * ni,
            0 <= gi + 1 <= 9 * li,
            dd >= 0,
            tt + ol + 1 >= 0,
    ;
    assert(tl + tt + ol + 1 <= 3 * m);
    assert(st <= 27 * (m * li)) by (nonlinear_arith)
        requires
            st == (tl + tt + ol + 1) * (gi + 1),
            0 <= tl + tt + ol + 1 <= 3 * m,
            0 <= gi + 1 <= 9 * li,
    ;
    assert(ssz * (gi + 1) <= 9 * (m * li)) by (nonlinear_arith)
        requires
            0 <= ssz <= ni,
            m == ni + bw + rw,
            bw >= 0,
            rw >= 0,
            0 <= gi + 1 <= 9 * li,
    ;
    assert((rw + 2 * ni) * li <= 2 * (m * li)) by (nonlinear_arith)
        requires
            m == ni + bw + rw,
            ni >= 1,
            bw >= 0,
            rw >= 0,
            li >= 1,
    ;
}


/// **The tree walk is within `60000 · n0 · (lg n0 + 1)`** (T4b): `ptstage::walk_term`, its
/// rates within the logs of what the stages read (`lemma_logs`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_walk_le(t: Seq<u32>, s: crate::skeleton::Skeleton, b: pruvo_xml_spec::expansion::Budget, x: crate::xoutcome::XState)
    requires
        crate::skeleton::skeleton_ok(t, s),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s))),
        crate::xoutcome::xstate_ok(t, s, b, x),
    ensures
        crate::ptstage::walk_term(t, s, b, x) <= 60000 * (n0_of(t, b) * (lg(n0_of(t, b)) + 1)),
{
    let o = x.o@;
    lemma_yfacts(t, s, b, o, &x.d, &x.xg, x.bs@);
    let n = n0_of(t, b);
    let g = 2 * lg(n) + 8;
    lemma_logs(t, s, b, o, &x.d, &x.xg);
    let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let kn = x.xg.gn.names.v@.len() as nat;
    let k = (dtd_roots(x.d.sa, xx).len() + 4 * o.len()) as nat;
    assert(o.len() <= 2 * n);
    assert(k <= 64 * n * n) by (nonlinear_arith)
        requires
            k <= 5 * o.len(),
            o.len() <= 2 * n,
            n >= 1,
    ;
    lemma_clog_poly(k, n);
    let a = crate::pwalk::rate(kn) + 2 * crate::ptag::tag_rate(k, kn);
    assert(a <= 436 * (lg(n) + 1));
    let l = lg(n) as int;
    let m = 12 * t.len() + 100 * (b.max_count + b.max_size) + 7;
    assert(m <= 119 * n);
    assert(a * m <= (436 * (l + 1)) * (119 * n)) by (nonlinear_arith)
        requires
            0 <= a <= 436 * (l + 1),
            0 <= m <= 119 * n,
    ;
    assert((436 * (l + 1)) * (119 * n) == 51884 * (n * (l + 1))) by (nonlinear_arith);
    assert(n <= n * (l + 1)) by (nonlinear_arith)
        requires
            l >= 0,
            n >= 0,
    ;
}


/// **The stages after the cascade are within `2000000 · (n0 + bind_work + ref_work + rs) ·
/// (lg n0 + 1)`** (T4b), `rs` the model's size: the walk's tables (`lemma_tables_le`), the walk
/// (`lemma_walk_le`) and the namespace stages (`nswork::lemma_ns_le`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_tail_le(s0: Seq<u32>, b: pruvo_xml_spec::expansion::Budget, d: crate::docresult::Tail)
    requires
        crate::cascade::upto_limits(s0, b) is None,
        crate::docresult::tail_ok(pruvo_xml_spec::normalize::le_norm(s0), s0, d),
        d.ran,
        d.skel is Some,
        d.st is Some,
        d.bud == b,
        crate::skeleton::skeleton_ok(pruvo_xml_spec::normalize::le_norm(s0), d.skel->Some_0),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(
            crate::skeleton::sub_x(pruvo_xml_spec::normalize::le_norm(s0), crate::skeleton::skel_subset(d.skel->Some_0)),
        ),
        crate::xoutcome::xstate_ok(pruvo_xml_spec::normalize::le_norm(s0), d.skel->Some_0, b, d.st->Some_0),
    ensures
        ({
            let t = pruvo_xml_spec::normalize::le_norm(s0);
            let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(d.skel->Some_0));
            let sa = pruvo_xml_spec::params::doc_standalone(t);
            let n = n0_of(t, b);
            crate::docresult::tail_cost(t, d) <= 2000000 * ((n + crate::theorems::bind_work_of(sa, xx) + crate::theorems::ref_work_of(
                sa,
                xx,
                b,
            ) + d.rs) * (lg(n) + 1))
        }),
{
    hide(crate::ptstage::ts_cost);
    hide(crate::ptstage::walk_term);
    hide(crate::nsx::setup_cost);
    hide(crate::nsx::wk);
    hide(crate::nsproc::pk);
    hide(crate::docmodelx::model_cost);
    hide(crate::cascade::upto_limits);
    hide(crate::xoutcome::xstate_ok);
    hide(crate::skeleton::skeleton_ok);
    let t = pruvo_xml_spec::normalize::le_norm(s0);
    let sk = d.skel->Some_0;
    let x = d.st->Some_0;
    let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(sk));
    let sa = pruvo_xml_spec::params::doc_standalone(t);
    let n = n0_of(t, b);
    let bw = crate::theorems::bind_work_of(sa, xx) as int;
    let rw = crate::theorems::ref_work_of(sa, xx, b) as int;
    let l = lg(n) as int;
    let rs = d.rs as int;
    lemma_ssz_le(s0, b, sk, x, d.ssz);
    lemma_tables_le(t, sk, b, x, d.ssz);
    lemma_walk_le(t, sk, b, x);
    crate::nswork::lemma_ns_le(s0, b, d);
    let wb = 3 * t.len() + 3 * b.max_size;
    assert(wb + 41 <= 64 * n * n) by (nonlinear_arith)
        requires
            wb + 41 <= 3 * n + 41,
            n >= 1,
    ;
    lemma_clog_poly((wb + 41) as nat, n);
    let c = clog((wb + 41) as nat) as int;
    let ns = crate::nswork::ns_cost(t, d);
    assert(tail_cost_split(t, d)) by {
        reveal(crate::docresult::tail_cost);
    }
    assert(ns <= 3000 * ((wb + t.len() + rs + 41) * (c + 1)));
    assert(3000 * ((wb + t.len() + rs + 41) * (c + 1)) <= 1215000 * ((n + rs) * (l + 1))) by (nonlinear_arith)
        requires
            0 <= c <= 2 * l + 8,
            0 <= wb + t.len() + 41 <= 45 * n,
            rs >= 0,
            l >= 0,
            n >= 1,
    ;
    assert(n * (l + 1) <= (n + bw + rw + rs) * (l + 1) && (n + rs) * (l + 1) <= (n + bw + rw + rs) * (l + 1)
        && (n + bw + rw) * (l + 1) <= (n + bw + rw + rs) * (l + 1)) by (nonlinear_arith)
        requires
            bw >= 0,
            rw >= 0,
            rs >= 0,
            l >= 0,
            n >= 0,
    ;
}

/// The tail's cost, when it ran, is the walk's tables, the walk, and the namespace stages'.
pub open spec fn tail_cost_split(t: Seq<u32>, d: crate::docresult::Tail) -> bool {
    (d.ran && d.skel is Some && d.st is Some) ==> crate::docresult::tail_cost(t, d) == crate::ptstage::ts_cost(
        t,
        d.skel->Some_0,
        d.st->Some_0,
        d.ssz,
    ) + crate::ptstage::walk_term(t, d.skel->Some_0, d.bud, d.st->Some_0) + crate::nswork::ns_cost(t, d)
}


/// **A cascade that stops before or at expansion is within T4b's shape**: recognizing the document,
/// Check A and expansion (`cascade::upto_cost` with no expansion state).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_early_le(t: Seq<u32>, s: crate::skeleton::Skeleton, b: pruvo_xml_spec::expansion::Budget)
    requires
        crate::skeleton::skeleton_ok(t, s),
    ensures
        ({
            let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
            let sa = pruvo_xml_spec::params::doc_standalone(t);
            let n = n0_of(t, b);
            crate::cascade::upto_cost(t, b, Some(s), None) <= 2000000 * ((n + crate::theorems::bind_work_of(sa, xx)
                + crate::theorems::ref_work_of(sa, xx, b)) * (lg(n) + 1))
        }),
{
    hide(crate::cascade::check_a_cost);
    hide(crate::xcost::xr_bound);
    hide(crate::skeleton::skeleton_ok);
    let xx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    let sa = pruvo_xml_spec::params::doc_standalone(t);
    let n = n0_of(t, b);
    let g = 2 * lg(n) + 8;
    crate::xcost::lemma_skel_sizes(t, s);
    crate::dtree::lemma_sum_square(xx);
    let tt = crate::theorems::tree_sum(xx, true) as int;
    let tl = t.len() as int;
    let ni = n as int;
    assert(tt <= 64 * ni * ni) by (nonlinear_arith)
        requires
            tt <= xx.len() * xx.len(),
            xx.len() <= tl,
            tl < ni,
    ;
    assert(tl <= 64 * ni * ni) by (nonlinear_arith)
        requires
            0 <= tl < ni,
    ;
    lemma_clog_poly(t.len() as nat, n);
    lemma_clog_poly(tt as nat, n);
    lemma_check_a_le(t, s, g);
    let bw = crate::theorems::bind_work_of(sa, xx) as int;
    let rw = crate::theorems::ref_work_of(sa, xx, b) as int;
    let li = lg(n) as int + 1;
    let gi = g as int;
    let m = ni + bw + rw;
    assert(bw >= 2 * tt);
    let ca = crate::cascade::check_a_cost(t, s);
    assert(ca <= 4000 * bw + 8000 * ((tl + tt + 1) * (gi + 1)));
    assert((tl + tt + 1) * (gi + 1) <= 9 * (m * li)) by (nonlinear_arith)
        requires
            0 <= tl + tt + 1 <= m,
            0 <= gi + 1 <= 9 * li,
            m >= 0,
    ;
    assert(bw <= m * li && ni <= m * li) by (nonlinear_arith)
        requires
            m == ni + bw + rw,
            ni >= 1,
            bw >= 0,
            rw >= 0,
            li >= 1,
    ;
    reveal(crate::xcost::xr_bound);
    let xb = crate::xcost::xr_bound(t, s, b) as int;
    assert(xb == 32768 * m * li);
    assert(32768 * m * li == 32768 * (m * li)) by (nonlinear_arith);
}


/// Bind's work on the internal subset of the skeleton `sk`, if the cascade got one.
pub open spec fn bw_of(t: Seq<u32>, sk: Option<crate::skeleton::Skeleton>) -> nat {
    match sk {
        Some(s) => crate::theorems::bind_work_of(
            pruvo_xml_spec::params::doc_standalone(t),
            crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)),
        ),
        None => 0,
    }
}

/// The reference graph's work on the internal subset of the skeleton `sk`, if the cascade got one.
pub open spec fn rw_of(t: Seq<u32>, b: pruvo_xml_spec::expansion::Budget, sk: Option<crate::skeleton::Skeleton>) -> nat {
    match sk {
        Some(s) => crate::theorems::ref_work_of(
            pruvo_xml_spec::params::doc_standalone(t),
            crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)),
            b,
        ),
        None => 0,
    }
}

/// **The document stage is within T4b's shape** (`docresult::document_x`): the cascade, wherever
/// it stops, and the stages after it, within `4000000 · (n0 + bind_work + ref_work + rs) ·
/// (lg n0 + 1)`, `rs` the model's size.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_doc_le(s0: Seq<u32>, b: pruvo_xml_spec::expansion::Budget, up: crate::cascade::Upto, tl: crate::docresult::Tail)
    requires
        up.st is Some ==> up.skel is Some,
        up.skel is Some ==> crate::cascade::skel_facts(pruvo_xml_spec::normalize::le_norm(s0), b, up.skel->Some_0, up.st),
        tl.skel == up.skel,
        tl.st == up.st,
        tl.bud == b,
        crate::docresult::tail_ok(pruvo_xml_spec::normalize::le_norm(s0), s0, tl),
        tl.ran ==> crate::cascade::upto_limits(s0, b) is None,
    ensures
        ({
            let t = pruvo_xml_spec::normalize::le_norm(s0);
            let n = n0_of(t, b);
            crate::cascade::limits_cost(t, b, up.skel, up.st) + crate::docresult::tail_cost(t, tl) <= 4000000 * ((n + bw_of(t, up.skel)
                + rw_of(t, b, up.skel) + tl.rs) * (lg(n) + 1))
        }),
{
    hide(crate::cascade::upto_cost);
    hide(crate::tlimits::tl_cost);
    hide(crate::docresult::tail_cost);
    hide(crate::docresult::tail_ok);
    hide(crate::cascade::upto_limits);
    hide(crate::skeleton::skeleton_ok);
    hide(crate::xoutcome::xstate_ok);
    let t = pruvo_xml_spec::normalize::le_norm(s0);
    let n = n0_of(t, b);
    let ni = n as int;
    let li = lg(n) as int + 1;
    let bw = bw_of(t, up.skel) as int;
    let rw = rw_of(t, b, up.skel) as int;
    let rs = tl.rs as int;
    let m = ni + bw + rw;
    assert(m * li <= (m + rs) * li && ni <= m * li) by (nonlinear_arith)
        requires
            m == ni + bw + rw,
            ni >= 1,
            bw >= 0,
            rw >= 0,
            rs >= 0,
            li >= 1,
    ;
    let lc = crate::cascade::limits_cost(t, b, up.skel, up.st);
    let tc = crate::docresult::tail_cost(t, tl);
    match up.skel {
        None => {
            assert(lc == 510 * t.len() + 321) by {
                reveal(crate::cascade::upto_cost);
            }
            assert(tc == 0) by {
                reveal(crate::docresult::tail_cost);
            }
        },
        Some(s) => {
            match up.st {
                None => {
                    lemma_early_le(t, s, b);
                    assert(tc == 0) by {
                        reveal(crate::docresult::tail_cost);
                    }
                },
                Some(x) => {
                    lemma_cascade_le(t, s, b, x);
                    if tl.ran {
                        lemma_tail_le(s0, b, tl);
                    } else {
                        assert(tc == 0) by {
                            reveal(crate::docresult::tail_cost);
                        }
                    }
                },
            }
        },
    }
}

} // verus!
