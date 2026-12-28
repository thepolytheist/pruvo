//! The measures of the document (decision 0018, step 5; decision 0020, step 4;
//! `expansion::doc_measures`): those of reading its internal subset, of the default values
//! (`dfltmeas`), and of the references of its document element, combined. The element's
//! references are the roots of a search of the reference graph of the DTD as read, and their
//! summary is `measures::measure_roots`'; when they reach a cycle, there is none, and the element
//! breaks No Recursion (`norec::lemma_norec`).

use crate::badnames::Names;
use crate::getab::GeTab;
use crate::measures::measure_from;
#[cfg(verus_only)]
use crate::measures::mr_cost;
#[cfg(verus_only)]
use crate::norec::norec_all;
use crate::rgraph::RGraph;
#[cfg(verus_only)]
use crate::rgraph::{esum, graph_at, names_ok, path_ctx, rw};
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
use pruvo_xml_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::element_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{budget_lim, doc_split_raw, exceeds, over};
use pruvo_xml_spec::interp::entities::flags_of;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::{
    all_ok, dflt_p, dflt_upto, doc_part, lemma_exceeds_x, lemma_lim_of, lemma_point_summ,
    lemma_summ_same, lim_of, ok_m, point_m, same_m, x_exceeds,
};
use pruvo_xml_spec::interp::measure::{Sx, join_sx};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::measure::{
    caps_of, caps_ok, comb, cv, le_c, lemma_comb_summ, lemma_summ_over, msr, summ_ok, sv,
};
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::lemma_refs_scan;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::split::lemma_doc_split_unique;
#[cfg(verus_only)]
use pruvo_xml_spec::model::Limit;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{ReadB, doc_standalone, dtd_read_b, dtd_roots, dtd_text};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// **The summary of the measures of the document element `t[i..j]`'s references** `ns`
/// (`msr(o, ns)`, over the DTD as read `o`), or none when they reach a cycle, which breaks No
/// Recursion (`norec_all`). A scan of the element and `measure_roots`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn elem_meas(
    t: &[u32],
    i: usize,
    j: usize,
    sp: &crate::rtrefs::Spans,
    rs: &[Option<usize>],
    roots: &[usize],
    gr: &RGraph,
    rts: &[Option<Vec<u32>>],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    c: (u128, u128, u128),
    Ghost(o): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (res: (Option<Sx>, Ghost<Seq<RefT>>, Ghost<nat>))
    requires
        crate::rgraph::rs_ok(nl, t@.subrange(i as int, j as int), sp@, rs@),
        i <= j <= t@.len(),
        p_element()(t@.subrange(i as int, j as int)),
        crate::rtrefs::el_spans(t@.subrange(i as int, j as int), sp@),
        crate::rgraph::edges_ok(roots@, crate::rtrefs::spans_view(t@.subrange(i as int, j as int), sp@), g),
        roots@.len() <= sp@.len(),
        path_ctx(gr, rts@, g, o, bs),
        esum(gr.adj@, gr.adj@.len() as int) <= 2 * rw(rts@, rts@.len() as int),
        names_ok(nl, ids@, g, o),
        caps_ok(c),
    ensures
        element_refs()(t@.subrange(i as int, j as int), res.1@),
        res.0 is None ==> !norec_all(o, res.1@),
        res.0 matches Some(x) ==> summ_ok(msr(o, res.1@), sv(x), cv(c)) && le_c(sv(x), cv(c)),
        res.2@ <= 3 * (j - i) + 2 + mr_cost(
            rts@.len() as int,
            rw(rts@, rts@.len() as int),
            j - i,
            clog(nl.v@.len() as nat) as int,
        ),
{
    let el = slice_subrange(t, i, j);
    // The element's spans, as `docroots::doc_roots` found them.
    let ghost c0: nat = 0;
    let ghost ns = spans_view(el@, sp@);
    proof {
        lemma_refs_scan();
        assert(element_refs()(el@, ns));
        assert(rts@.len() == g.gnm@.len() && graph_at(gr, rts@, g, rts@.len() as int)) by {
            reveal(path_ctx);
        }
        crate::docroots::lemma_graph_ok(gr, rts@, g);
        assert(gr.adj@.len() == 2 * rts@.len()) by {
            reveal(graph_at);
        }
    }
    proof {
        // The lookups were paid for where the roots were found: none here, within any bound.
        let lg = clog(nl.v@.len() as nat) as int;
        assert((lg + 1) * (ssum(sp@) + 4 * sp@.len()) >= 0) by (nonlinear_arith)
            requires
                lg >= 0,
                ssum(sp@) >= 0,
        ;
    }
    let (m, Ghost(roots), Ghost(marks), Ghost(c1)) = measure_from(el, sp, Some(rs), roots, Ghost(0nat), gr, rts, nl, ids, g, c, Ghost(o), Ghost(bs));
    proof {
        if m is None {
            assert(crate::norec::nr_ctx(gr, rts@, g, o, bs, ns, roots, marks)) by {
                reveal(crate::norec::nr_ctx);
            }
            crate::norec::lemma_norec(gr, rts@, g, o, bs, ns, roots, marks);
        }
    }
    (m, Ghost(ns), Ghost(c0 + c1 + 1))
}

/// **The document `s` exceeds the limit `l` exactly when its one split's measures do**: with the
/// internal subset `x`, whose budgeted reading succeeds, and the document element `s[i..j]`, whose
/// references are `ns`, some measure of `doc_part` (the reading's, the default values' and the
/// element's, combined) is over `l`.
pub proof fn lemma_doc_exceeds(s: Seq<u32>, x: Seq<u32>, i: int, j: int, ns: Seq<RefT>, b: Budget, l: Limit)
    requires
        doc_split_raw(s, x, i, j),
        element_refs()(s.subrange(i, j), ns),
        dtd_read_b(doc_standalone(s), budget_lim(b), x) is Ok,
    ensures
        exceeds(s, b, l) <==> exists|m: (nat, nat, nat)|
            #[trigger] doc_part(s, x, ns, ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x)))(m) && over(l, m, b),
{
    let sa = doc_standalone(s);
    let lb = budget_lim(b);
    let u = ok_m(dtd_read_b(sa, lb, x));
    pruvo_xml_spec::interp::refscan::lemma_element_refs_iff(s.subrange(i, j));
    assert(p_element()(s.subrange(i, j)));
    assert(all_ok(s, b)) by {
        reveal(all_ok);
        assert forall|x2: Seq<u32>, i2: int, j2: int|
            #[trigger] doc_split_raw(s, x2, i2, j2) && p_element()(s.subrange(i2, j2)) implies dtd_read_b(sa, lb, x2) is Ok by {
            lemma_doc_split_unique(s, x, i, j, x2, i2, j2);
        }
    }
    lemma_exceeds_x(s, b, l);
    reveal(x_exceeds);
    if exceeds(s, b, l) {
        let x2 = choose|x2: Seq<u32>| #[trigger] x_exceeds(l, s, x2, b);
        let u2 = ok_m(dtd_read_b(sa, lb, x2));
        let (i2, j2, ns2, m) = choose|i2: int, j2: int, ns2: Seq<RefT>, m: (nat, nat, nat)|
            #[trigger] doc_split_raw(s, x2, i2, j2) && #[trigger] element_refs()(s.subrange(i2, j2), ns2) && #[trigger] doc_part(s, x2, ns2, u2)(m)
                && over(l, m, b);
        pruvo_xml_spec::interp::refscan::lemma_element_refs_iff(s.subrange(i2, j2));
        lemma_doc_split_unique(s, x, i, j, x2, i2, j2);
        crate::docroots::lemma_element_refs_unique(s.subrange(i, j), ns, ns2);
        assert(doc_part(s, x, ns, u)(m) && over(l, m, b));
    }
    if exists|m: (nat, nat, nat)| #[trigger] doc_part(s, x, ns, u)(m) && over(l, m, b) {
        let m = choose|m: (nat, nat, nat)| #[trigger] doc_part(s, x, ns, u)(m) && over(l, m, b);
        assert(doc_split_raw(s, x, i, j) && element_refs()(s.subrange(i, j), ns) && doc_part(s, x, ns, u)(m) && over(l, m, b));
        assert(x_exceeds(l, s, x, b));
    }
}

/// The reading's, the default values' and the element's summaries joined summarize `doc_part`.
#[verifier::spinoff_prover]
proof fn lemma_part_summ(s: Seq<u32>, x: Seq<u32>, ns: Seq<RefT>, b: Budget, u: (nat, nat, nat), sd: Option<(nat, nat, nat)>, se: Option<(nat, nat, nat)>)
    requires
        u.0 <= caps_of(b).0 && u.1 <= caps_of(b).1 && u.2 <= caps_of(b).2,
        summ_ok(dflt_upto(dtd_roots(doc_standalone(s), x), dtd_roots(doc_standalone(s), x).len() as int), sd, caps_of(b)),
        summ_ok(msr(dtd_text(s, x), ns), se, caps_of(b)),
    ensures
        summ_ok(doc_part(s, x, ns, u), pruvo_xml_spec::interp::measure::join_o(pruvo_xml_spec::interp::measure::join_o(Some(u), sd, caps_of(b)), se, caps_of(b)), caps_of(b)),
{
    let cc = caps_of(b);
    let rts = dtd_roots(doc_standalone(s), x);
    let pd = dflt_p(s, x);
    lemma_point_summ(u, cc);
    reveal(pruvo_xml_spec::expansion::dflt_measures);
    assert(same_m(dflt_upto(rts, rts.len() as int), pd));
    lemma_summ_same(dflt_upto(rts, rts.len() as int), pd, sd, cc);
    lemma_comb_summ(point_m(u), pd, Some(u), sd, cc);
    let sud = pruvo_xml_spec::interp::measure::join_o(Some(u), sd, cc);
    lemma_comb_summ(comb(point_m(u), pd), msr(dtd_text(s, x), ns), sud, se, cc);
}

/// **The limits of `b` the document `s` exceeds, `(depth, count, size)`** (`exceeds`), from the
/// measure `u` of reading its internal subset `x`, the summary `sd` of its default values'
/// measures (`dfltmeas::dmeas_all`) and the summary `se` of its document element's
/// (`elem_meas`), combined and capped.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn doc_limits(
    u: (u64, u64, u64),
    sd: Sx,
    se: Sx,
    b: Budget,
    Ghost(s): Ghost<Seq<u32>>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(i): Ghost<int>,
    Ghost(j): Ghost<int>,
    Ghost(ns): Ghost<Seq<RefT>>,
) -> (r: ((bool, bool, bool), Sx))
    requires
        doc_split_raw(s, x, i, j),
        element_refs()(s.subrange(i, j), ns),
        dtd_read_b(doc_standalone(s), budget_lim(b), x) matches ReadB::Ok(_, _, u2) && u2 == pruvo_xml_spec::interp::params::mv(u),
        summ_ok(dflt_upto(dtd_roots(doc_standalone(s), x), dtd_roots(doc_standalone(s), x).len() as int), sv(sd), caps_of(b)),
        le_c(sv(sd), caps_of(b)),
        summ_ok(msr(dtd_text(s, x), ns), sv(se), caps_of(b)),
        le_c(sv(se), caps_of(b)),
    ensures
        forall|l: Limit| #[trigger] lim_of(r.0, l) == exceeds(s, b, l),
        p_element()(s.subrange(i, j)) ==> summ_ok(|m: (nat, nat, nat)| pruvo_xml_spec::expansion::doc_measures(s, m), sv(r.1), caps_of(b)),
        le_c(sv(r.1), caps_of(b)),
{
    hide(doc_part);
    hide(dtd_read_b);
    hide(dflt_upto);
    hide(msr);
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let ghost ug = ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x));
    let su: Sx = Some((u.0 as u128, u.1 as u128, u.2 as u128));
    proof {
        assert(cv(c) == caps_of(b));
        assert(sv(su) == Some(ug));
        pruvo_xml_spec::interp::params::lemma_dtd_read_b_within(doc_standalone(s), budget_lim(b), x);
        reveal(dtd_read_b);
        assert(ug.0 <= caps_of(b).0 && ug.1 <= caps_of(b).1 && ug.2 <= caps_of(b).2);
        lemma_part_summ(s, x, ns, b, ug, sv(sd), sv(se));
        assert(le_c(sv(su), caps_of(b)));
    }
    let sud = join_sx(su, sd, c);
    let tot = join_sx(sud, se, c);
    let fl = flags_of(tot, b);
    proof {
        assert forall|l: Limit| #[trigger] lim_of(fl, l) == exceeds(s, b, l) by {
            lemma_summ_over(doc_part(s, x, ns, ug), sv(tot), b, l);
            lemma_lim_of(fl, sv(tot), b, l);
            lemma_doc_exceeds(s, x, i, j, ns, b, l);
        }
        if p_element()(s.subrange(i, j)) {
            assert forall|ns2: Seq<RefT>| #[trigger] element_refs()(s.subrange(i, j), ns2) <==> ns2 == ns by {
                if element_refs()(s.subrange(i, j), ns2) {
                    crate::docroots::lemma_element_refs_unique(s.subrange(i, j), ns, ns2);
                }
            }
            reveal(dtd_read_b);
            pruvo_xml_spec::interp::entities::lemma_doc_part_all(s, x, i, j, ns, b);
            assert(ug == ok_m(dtd_read_b(doc_standalone(s), budget_lim(b), x)));
            pruvo_xml_spec::interp::measure::lemma_summ_ext(doc_part(s, x, ns, ug), |m: (nat, nat, nat)| pruvo_xml_spec::expansion::doc_measures(s, m), sv(tot), caps_of(b));
        }
        pruvo_xml_spec::interp::measure::lemma_summ_le_c(doc_part(s, x, ns, ug), sv(tot), caps_of(b));
    }
    (fl, tot)
}

} // verus!
