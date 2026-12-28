//! Expansion for a document without a document type declaration (decision 0027, PR 3). The
//! internal subset is empty, so of the eight constraints of expansion only Legal Character on the
//! document element's character references and Entity Declared on its entity references can fail
//! (`nodtd::lemma_expansion_nodtd`). This stage reads the empty subset and builds the reference
//! graph over it as `xoutcome::expansion_state` does, finds the element's references once
//! (`docroots::doc_roots`), and checks those two rules, leaving out the checks of replacement texts
//! that none of the element's references can reach. Its state is the one `expansion_state` hands
//! on, and its cost is within the same bound (`xcost::xr_bound`).
#![allow(unused_imports)]

use crate::dtdb::DtdRest;
use crate::dtdb::dtd_b_state;
use crate::rtitems::text_legal_vec;
use crate::skeleton::Skeleton;
use crate::xoutcome::XState;
use pruvo_xml_spec::expansion::{Budget, ExpansionResult};
use pruvo_xml_spec::interp::params::ReadBX;
use pruvo_xml_spec::rules::Rule;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::dtdb::{dtdb_cost, rest_ok};
#[cfg(verus_only)]
use crate::entexempt::lemma_skel_parts;
#[cfg(verus_only)]
use crate::nodtd::{nd_ok, no_doctype};
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::theorems::tree_sum;
#[cfg(verus_only)]
use crate::xoutcome::xstate_ok;
#[cfg(verus_only)]
use crate::xresult::xgraph_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::spec_expansion_result;
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_read_b;

verus! {

/// What the reference scan of the document element needs of the graph over the DTD as read.
proof fn lemma_graph_facts(d: &DtdRest, o: Seq<u32>, xg: &crate::xresult::XGraph, bs: Seq<int>)
    requires
        xgraph_ok(d, o, xg, bs),
    ensures
        crate::rgraph::tab_ok(&d.ge, o),
        crate::rgraph::names_ok(&xg.gn.names, xg.gn.ids@, &d.ge, o),
        d.ge.gnm@.len() < usize::MAX / 2,
{
    reveal(crate::rgraph::path_ctx);
}

/// The stage's cost is within the expansion stage's (`xoutcome::xr_cost`), whose reference checks
/// include the graph and the scan, and whose Legal Character includes the element's.
#[verifier::spinoff_prover]
proof fn lemma_cost(
    t: Seq<u32>,
    s: Skeleton,
    b: Budget,
    o: Seq<u32>,
    d: &DtdRest,
    xg: &crate::xresult::XGraph,
    rg: &crate::declchecks::RawGraph,
    c0: nat,
    cl: nat,
    cg: nat,
    cr: nat,
    cd: nat,
    ce: nat,
    c2: nat,
)
    requires
        no_doctype(t, s),
        c0 <= dtdb_cost(t, s, b),
        cl <= 414 * o.len() + 882,
        cg <= crate::xresult::graph_cost(d, xg),
        cr <= (crate::sortnames::clog(xg.gn.names.v@.len() as nat) + 1) * (5 * (s.body.el_end - s.body.el_start)) + 14 * (s.body.el_end
            - s.body.el_start) + 3,
        cd <= crate::xresult::decl_cost(t, s, d, rg),
        ce <= 12 * (s.body.el_end - s.body.el_start) + 3,
        c2 <= crate::xoutcome::limits_cost(t, s, o, d, xg),
    ensures
        c0 + cl + cg + cr + cd + ce + c2 + 1 <= crate::xoutcome::xr_cost(t, s, b, o, d, xg, rg),
{
    lemma_el(t, s);
    crate::nodtd::lemma_sub_x_empty(t, s);
    crate::nodtd::lemma_no_roots(d.sa);
    let rts = xg.rts@;
    let w = crate::rgraph::rw(rts, rts.len() as int);
    crate::dfltall::lemma_rw_nonneg(rts, rts.len() as int);
    let rs = pruvo_xml_spec::params::dtd_roots(d.sa, sub_x(t, skel_subset(s)));
    assert(crate::theorems::roots_with_refs(rs, rs.len() as int) == 0);
    let lg = crate::sortnames::clog(xg.gn.names.v@.len() as nat);
    let el = s.body.el_end - s.body.el_start;
    let wu = crate::sortnames::wrange(xg.unp.v@, 0, xg.unp.v@.len() as int);
    let wx = crate::sortnames::wrange(xg.ext.v@, 0, xg.ext.v@.len() as int);
    let sw = crate::norec::rt_switch_count(rts, rts.len() as int);
    assert((lg + 1) * (5 * el + 2 * wu + 2 * wx) >= (lg + 1) * (5 * el)) by (nonlinear_arith)
        requires
            lg >= 0,
            wu >= 0,
            wx >= 0,
            el >= 0,
    ;
    assert(sw * (20 * rts.len() + 10 * w + 5) >= 0) by (nonlinear_arith)
        requires
            sw >= 0,
            w >= 0,
    ;
    assert(crate::xresult::ref_cost(t, s, o, d, xg) >= cg + cr);
    assert(crate::xresult::legal_cost(t, s) >= ce);
}

/// The first text of the tables is the internal subset.
proof fn lemma_tv0(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest)
    requires
        rest_ok(t, s, b, o, d),
    ensures
        d.tv@.len() > 0 && d.tv@[0] == sub_x(t, skel_subset(s)),
{
    reveal(rest_ok);
}

/// The document element of a document without a document type declaration is a [39] element.
proof fn lemma_el(t: Seq<u32>, s: Skeleton)
    requires
        no_doctype(t, s),
    ensures
        s.body.el_start <= s.body.el_end <= t.len(),
        pruvo_xml_spec::element::p_element()(t.subrange(s.body.el_start as int, s.body.el_end as int)),
        skeleton_ok(t, s),
        crate::element::tiles(t, s.body.events@, s.body.el_start as int, s.body.el_end as int),
        s.doctype is None,
{
    crate::check::lemma_subset_of(t, s);
}

/// **WFC Entity Declared without a document type declaration** (`entities::wfc_entity_declared`):
/// the document is exempt (`ex`), or every reference of the document element `ns` names a
/// predefined entity (`decl`), by `entexempt::lemma_wfc_ed` and `refsin::lemma_element_in_refs`.
#[verifier::spinoff_prover]
proof fn lemma_ed_nd(t: Seq<u32>, s: Skeleton, ns: Seq<pruvo_xml_spec::interp::refscan::RefT>, ex: bool, decl: bool)
    requires
        no_doctype(t, s),
        pruvo_xml_spec::expansion::element_refs()(t.subrange(s.body.el_start as int, s.body.el_end as int), ns),
        ex == (!crate::entexempt::skel_sa(t, s) && !crate::entexempt::skel_dg(t, s)),
        decl == nd_ok(5, t, s, ns),
    ensures
        (ex || decl) == pruvo_xml_spec::entities::wfc_entity_declared()(t),
{
    hide(pruvo_xml_spec::entities::element_in);
    hide(pruvo_xml_spec::entities::wfc_entity_declared);
    hide(pruvo_xml_spec::expansion::element_refs);
    hide(pruvo_xml_spec::grammar::cat);
    hide(pruvo_xml_spec::grammar::star);
    hide(skeleton_ok);
    let e = Seq::<u32>::empty();
    assert(skeleton_ok(t, s)) by {
        reveal(no_doctype);
    }
    crate::entexempt::lemma_wfc_ed(t, s);
    crate::nodtd::lemma_sub_x_empty(t, s);
    let dn = pruvo_xml_spec::entities::declared_names(e);
    crate::refsin::lemma_element_in_refs(dn, t.subrange(s.body.el_start as int, s.body.el_end as int), ns);
    assert forall|n: Seq<u32>| #[trigger] dn(n) == pruvo_xml_spec::entities::predefined_entity(n) by {
        crate::nodtd::lemma_empty_declares_none(n, pruvo_xml_spec::entities::unparsed_def());
    }
    reveal(nd_ok);
    if crate::refsin::pok(dn, ns) {
        assert forall|k: int| 0 <= k < ns.len() implies pruvo_xml_spec::entities::predefined_entity(#[trigger] ns[k].1) by {
            assert(dn(ns[k].1));
        }
    }
    if nd_ok(5, t, s, ns) {
        assert forall|k: int| 0 <= k < ns.len() implies #[trigger] dn(ns[k].1) by {
            assert(pruvo_xml_spec::entities::predefined_entity(ns[k].1));
        }
    }
    assert(crate::refsin::pok(dn, ns) == nd_ok(5, t, s, ns));
}

/// **The outcome of expansion of a document without a document type declaration**, with the
/// expansion stage's state when it is within budget: `expansion::spec_expansion_result`, as
/// `xoutcome::expansion_state` gives it, within the same bound.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
#[allow(unused_variables)]
pub fn nodtd_expansion(t: &[u32], s: &Skeleton, b: Budget) -> (r: (ExpansionResult, Option<XState>, Option<bool>, Ghost<nat>))
    requires
        no_doctype(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
    ensures
        r.0 == spec_expansion_result(t@, b),
        r.3@ <= crate::xcost::xr_bound(t@, *s, b),
        r.0 is WithinBudget ==> r.1 is Some,
        r.1 matches Some(x) ==> xstate_ok(t@, *s, b, x),
        r.2 matches Some(ed) ==> ed == pruvo_xml_spec::entities::wfc_entity_declared()(t@),
        r.0 is WithinBudget ==> r.2 is Some,
{
    hide(spec_expansion_result);
    hide(dtd_read_b);
    hide(xstate_ok);
    hide(rest_ok);
    hide(xgraph_ok);
    hide(dtdb_cost);
    hide(no_doctype);
    hide(skeleton_ok);
    hide(pruvo_xml_spec::element::p_element);
    hide(pruvo_xml_spec::expansion::element_refs);
    hide(pruvo_xml_spec::grammar::cat);
    hide(pruvo_xml_spec::grammar::star);
    hide(crate::xresult::decl_cost);
    hide(crate::xresult::graph_cost);
    hide(crate::xoutcome::limits_cost);
    hide(crate::rtrefs::el_spans);
    proof {
        lemma_el(t@, *s);
    }
    let (e, rb, d, Ghost(c0)) = dtd_b_state(t, s, b, None);
    if let Some(e) = e {
        proof {
            crate::xcost::lemma_dtdb_bound(t@, *s, b);
        }
        return (e, None, None, Ghost(c0 + 1));
    }
    let (mut o, um) = match rb {
        ReadBX::Ok(o, _, um) => (o, um),
        _ => {
            proof {
                assert(false);
            }
            return (ExpansionResult::WithinBudget, None, None, Ghost(0nat));
        },
    };
    proof {
        lemma_skel_parts(t@, *s);
    }
    let (lo, Ghost(cl)) = text_legal_vec(&mut o);
    let i = s.body.el_start;
    let j = s.body.el_end;
    let (xg0, Ghost(bs), Ghost(cg)) = crate::xresult::doc_graph(&d, Ghost(t@), Ghost(*s), Ghost(b), Ghost(o@));
    proof {
        lemma_graph_facts(&d, o@, &xg0, bs);
    }
    let (roots, Ghost(ns), Ghost(cr), sp, rs, chr) = crate::docroots::doc_roots(t, i, j, s.body.events.as_slice(), &xg0.gn.names, xg0.gn.ids.as_slice(), &d.ge, Ghost(o@));
    let (ex, decl, _dd, Ghost(rg), Ghost(ns2), Ghost(cd)) = crate::xresult::decl_checks(t, s, Ghost(b), Ghost(o@), &d, &sp, &xg0, rs.as_slice(), Ghost(bs));
    let ghost gc0 = crate::xresult::graph_cost(&d, &xg0);
    let xg = crate::xresult::with_roots(xg0, roots, sp, rs, Ghost(ns), Ghost(t@), Ghost(*s), Ghost(d.ge));
    proof {
        assert(xgraph_ok(&d, o@, &xg, bs)) by {
            reveal(xgraph_ok);
        }
        assert(crate::xresult::graph_cost(&d, &xg) == gc0) by {
            reveal(crate::xresult::graph_cost);
        }
        lemma_tv0(t@, *s, b, o@, &d);
        crate::nodtd::lemma_sub_x_empty(t@, *s);
        reveal(pruvo_xml_spec::expansion::element_refs);
        crate::docroots::lemma_element_refs_unique(t@.subrange(i as int, j as int), ns, ns2);
        assert(crate::xresult::xroots_ok(t@, *s, &d, &xg)) by {
            reveal(crate::xresult::xroots_ok);
            reveal(crate::atroots::droots_ok);
            crate::nodtd::lemma_no_roots(d.sa);
            assert(sub_x(t@, skel_subset(*s)) =~= Seq::<u32>::empty());
        }
        crate::nodtd::lemma_declared_all_empty(t@, *s, ns);
        crate::nodtd::lemma_nd1(t@, *s, ns);
        crate::nodtd::lemma_expansion_nodtd(t@, *s, b, ns);
        crate::nodtd::lemma_constraints_nodtd(0, t@, *s, ns);
        lemma_ed_nd(t@, *s, ns, ex, decl);
    }
    let ed = ex || decl;
    let (le, Ghost(ce)) = crate::legal::elem_legal(t, i, j, s.body.events.as_slice(), chr);
    if !le {
        proof {
            crate::xoutcome::lemma_limits_cost_nonneg_pub(t@, *s, o@, &d, &xg);
            lemma_cost(t@, *s, b, o@, &d, &xg, &rg, c0, cl, cg, cr, cd, ce, 0);
            crate::xcost::lemma_xr_bound(t@, *s, b, o@, &d, &xg, bs, &rg);
        }
        return (ExpansionResult::NotWellFormed(Rule::WfcLegalCharacter), None, Some(ed), Ghost(c0 + cl + cg + cr + cd + ce + 1));
    }
    if !decl {
        proof {
            crate::xoutcome::lemma_limits_cost_nonneg_pub(t@, *s, o@, &d, &xg);
            lemma_cost(t@, *s, b, o@, &d, &xg, &rg, c0, cl, cg, cr, cd, ce, 0);
            crate::xcost::lemma_xr_bound(t@, *s, b, o@, &d, &xg, bs, &rg);
        }
        return (ExpansionResult::NotWellFormed(Rule::WfcEntityDeclared), None, Some(ed), Ghost(c0 + cl + cg + cr + cd + ce + 1));
    }
    let (fl, dm, Ghost(c2)) = crate::xoutcome::limits_of(t, s, b, o.as_slice(), um, &d, &xg, Ghost(bs), Ghost(ns));
    let st = XState { o, d, xg, bs: Ghost(bs), dm };
    proof {
        assert(xstate_ok(t@, *s, b, st)) by {
            reveal(xstate_ok);
        }
        lemma_cost(t@, *s, b, st.o@, &st.d, &st.xg, &rg, c0, cl, cg, cr, cd, ce, c2);
        crate::xcost::lemma_xr_bound(t@, *s, b, st.o@, &st.d, &st.xg, bs, &rg);
    }
    (ExpansionResult::WithinBudget, Some(st), Some(ed), Ghost(c0 + cl + cg + cr + cd + ce + c2 + 1))
}

} // verus!
