//! The first event of the budgeted reading of the document's internal subset (decision 0018,
//! step 5d): the subset is read with the budget's limits as `params::dtd_read_b` reads it
//! (`readbm::read_budgeted`, over the tables Bind builds), and a failure or a limit met first is
//! the outcome of expansion (`expansion::spec_expansion_result`, through `dtd_fails` and
//! `dtd_limit`). A reading that succeeds is returned for the stages after it.

use crate::bind::Tree;
use crate::bind::bind_read;
#[cfg(verus_only)]
use crate::bind::bout_ok;
#[cfg(verus_only)]
use crate::dtree::{info_ok, lens};
#[cfg(verus_only)]
use crate::entexempt::lemma_skel_parts;
use crate::entexempt::xml_standalone;
#[cfg(verus_only)]
use crate::gepos::gpos_ok;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::{ge_ok, names_within};
#[cfg(verus_only)]
use crate::kindwalk::lemma_doc_sa;
#[cfg(verus_only)]
use crate::readbm::RK;
use crate::readbm::read_budgeted;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::theorems::tree_sum;
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
use pruvo_xml_spec::expansion::{Budget, ExpansionResult};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    budget_lim, doc_split_raw, dtd_fails, dtd_limit, spec_expansion_result,
};
use pruvo_xml_spec::interp::params::ReadBX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::params::{
    lemma_dtd_read_b, lemma_dtd_read_b_cases, mv, rbx_view, read_rule, strip,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::split::lemma_doc_split_unique;
use pruvo_xml_spec::model::Limit;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{Read, ReadB, doc_standalone, dtd_read, dtd_read_b};
#[cfg(verus_only)]
use pruvo_xml_spec::rules::Rule;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The budgeted reading of the document's internal subset, as the spec's split finds it, is the
/// reading of the skeleton's subset: `dtd_fails` and `dtd_limit` are its failures and limits.
pub proof fn lemma_dtd_b(t: Seq<u32>, s: Skeleton, b: Budget)
    requires
        skeleton_ok(t, s),
    ensures
        forall|rule: Rule|
            #[trigger] dtd_fails(t, b, rule) == (dtd_read_b(doc_standalone(t), budget_lim(b), sub_x(t, skel_subset(s)))
                == ReadB::Fail(rule)),
        forall|l: Limit|
            #[trigger] dtd_limit(t, b, l) == (dtd_read_b(doc_standalone(t), budget_lim(b), sub_x(t, skel_subset(s)))
                == ReadB::Limit(l)),
{
    hide(dtd_read_b);
    hide(p_element);
    let x = sub_x(t, skel_subset(s));
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    let sa = doc_standalone(t);
    let lim = budget_lim(b);
    lemma_skel_parts(t, s);
    assert(doc_split_raw(t, x, i, j));
    assert forall|rule: Rule| #[trigger] dtd_fails(t, b, rule) == (dtd_read_b(sa, lim, x) == ReadB::Fail(rule)) by {
        if dtd_fails(t, b, rule) {
            let (x2, q, r) = choose|x2: Seq<u32>, q: int, r: int|
                #[trigger] doc_split_raw(t, x2, q, r) && p_element()(t.subrange(q, r)) && dtd_read_b(sa, lim, x2) == ReadB::Fail(
                    rule,
                );
            lemma_doc_split_unique(t, x, i, j, x2, q, r);
        }
        if dtd_read_b(sa, lim, x) == ReadB::Fail(rule) {
            assert(doc_split_raw(t, x, i, j) && p_element()(t.subrange(i, j)) && dtd_read_b(sa, lim, x) == ReadB::Fail(rule));
        }
    }
    assert forall|l: Limit| #[trigger] dtd_limit(t, b, l) == (dtd_read_b(sa, lim, x) == ReadB::Limit(l)) by {
        if dtd_limit(t, b, l) {
            let (x2, q, r) = choose|x2: Seq<u32>, q: int, r: int|
                #[trigger] doc_split_raw(t, x2, q, r) && p_element()(t.subrange(q, r)) && dtd_read_b(sa, lim, x2) == ReadB::Limit(l);
            lemma_doc_split_unique(t, x, i, j, x2, q, r);
        }
        if dtd_read_b(sa, lim, x) == ReadB::Limit(l) {
            assert(doc_split_raw(t, x, i, j) && p_element()(t.subrange(i, j)) && dtd_read_b(sa, lim, x) == ReadB::Limit(l));
        }
    }
}

/// The outcome of expansion by the reading's first event: a failure or a limit decides it; a
/// reading that succeeds fails with no rule and meets no limit.
#[verifier::spinoff_prover]
pub proof fn lemma_first_event(t: Seq<u32>, s: Skeleton, b: Budget)
    requires
        skeleton_ok(t, s),
    ensures
        match dtd_read_b(doc_standalone(t), budget_lim(b), sub_x(t, skel_subset(s))) {
            ReadB::Fail(rule) => spec_expansion_result(t, b) == ExpansionResult::NotWellFormed(rule),
            ReadB::Limit(l) => spec_expansion_result(t, b) == ExpansionResult::ResourceLimit(l),
            ReadB::Ok(_, _, _) => (forall|rule: Rule| !#[trigger] dtd_fails(t, b, rule)) && (forall|l: Limit|
                !#[trigger] dtd_limit(t, b, l)),
            ReadB::Fuel => false,
        },
{
    hide(dtd_read_b);
    hide(dtd_fails);
    hide(dtd_limit);
    let x = sub_x(t, skel_subset(s));
    let sa = doc_standalone(t);
    let lim = budget_lim(b);
    lemma_skel_parts(t, s);
    lemma_dtd_b(t, s, b);
    lemma_dtd_read_b_cases(sa, lim, x);
    match dtd_read_b(sa, lim, x) {
        ReadB::Fail(rule) => {
            assert(read_rule(rule));
            assert(dtd_fails(t, b, rule));
            assert(!dtd_fails(t, b, Rule::WfcNoRecursion) || rule == Rule::WfcNoRecursion);
        },
        ReadB::Limit(l) => {
            assert(dtd_limit(t, b, l));
            assert(!dtd_fails(t, b, Rule::WfcNoRecursion));
            assert(!dtd_fails(t, b, Rule::WfcPeBetweenDeclarations));
            assert(!dtd_fails(t, b, Rule::WfcPEsInInternalSubset));
            assert(!dtd_limit(t, b, Limit::EntityExpansionDepth) || l == Limit::EntityExpansionDepth);
            assert(!dtd_limit(t, b, Limit::EntityExpansionCount) || l == Limit::EntityExpansionCount);
        },
        _ => {},
    }
}

/// The cost of `dtd_b_result` on the document `t` with the skeleton `s` and the budget `b`:
/// reading the standalone declaration, Bind's reading of the internal subset (which builds the
/// tables), and the budgeted reading, linear in the subset and the budget's count and size.
pub open spec fn dtdb_cost(t: Seq<u32>, s: Skeleton, b: Budget) -> int {
    let x = sub_x(t, skel_subset(s));
    20 * t.len() + 120 + 2 * crate::bind::bind_bound(doc_standalone(t), x) + (RK as int) * (x.len() + b.max_size + 3
        * b.max_count) + (RK as int) + crate::peids::ids_bound(tree_sum(x, true), tree_sum(x, false)) + 5 * tree_sum(x, true)
        + 7
}

/// What the stages after a budgeted reading that succeeds need: the document's standalone flag,
/// Bind's tree of the internal subset (`tv`) numbered by the reading's own table of general
/// entities (`ge`), and where each entity's binding declaration starts (`gs`) and ends (`gend`) in
/// the DTD as read (`gepos`).
pub struct DtdRest {
    pub sa: bool,
    pub tr: Tree,
    pub ge: GeTab,
    pub gend: Vec<usize>,
    pub gs: Ghost<Seq<int>>,
    pub tv: Ghost<Seq<Seq<u32>>>,
}

/// `d` describes the budgeted reading of the internal subset of the document `t` with the skeleton
/// `s` and the budget `b`, which succeeds with the DTD as read `o`, the same as the reading without
/// a budget.
pub open spec fn rest_ok(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest) -> bool {
    let x = sub_x(t, skel_subset(s));
    let tv = d.tv@;
    &&& d.sa == doc_standalone(t)
    &&& dtd_read_b(d.sa, budget_lim(b), x) matches ReadB::Ok(o2, _, _) && o2 == o
    &&& dtd_read(d.sa, x) matches Read::Ok(o3, _) && o3 == o
    &&& ge_ok(&d.tr, &d.ge, o, tv)
    &&& names_within(d.ge.gnm@, tv)
    &&& gpos_ok(d.ge.gk@, d.ge.gnm@, d.gs@, d.gend@, o)
    &&& d.tr.texts@.len() == tv.len()
    &&& forall|k: int| 0 <= k < tv.len() ==> #[trigger] d.tr.texts@[k]@ == tv[k]
    &&& forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] d.tr.infos@[k], tv)
    &&& tv.len() > 0 && tv[0] == x
    &&& lens(tv) == tree_sum(x, true)
    &&& tv.len() == tree_sum(x, false)
}

/// The budgeted reading of the internal subset of the document `t` with the skeleton `s` and the
/// budget `b` (`r.1`), and the outcome of expansion when the reading's first event decides it
/// (`r.0`): a failure (`WFC-NO-RECURSION`, `WFC-PE-BETWEEN-DECLARATIONS`,
/// `WFC-PES-IN-INTERNAL-SUBSET`) or a limit (depth, count, size). When the reading succeeds, `r.0`
/// is `None` and the outcome is decided by the stages after it, from the tables in `r.2`. `pre` is
/// what Bind's reading of the subset left, when it was read before (`kindwalk::kind_results`);
/// without it the subset is read here.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn dtd_b_state(t: &[u32], s: &Skeleton, b: Budget, pre: Option<crate::bind::BindOut>) -> (r: (Option<ExpansionResult>, ReadBX, DtdRest, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
        pre matches Some(p) ==> bout_ok(&p, doc_standalone(t@), sub_x(t@, skel_subset(*s))),
    ensures
        rbx_view(r.1) == dtd_read_b(doc_standalone(t@), budget_lim(b), sub_x(t@, skel_subset(*s))),
        r.0 matches Some(e) ==> e == spec_expansion_result(t@, b) && !(e is WithinBudget),
        r.0 is None ==> r.1 is Ok && (forall|rule: Rule| !#[trigger] dtd_fails(t@, b, rule)) && (forall|l: Limit|
            !#[trigger] dtd_limit(t@, b, l)),
        r.1 matches ReadBX::Ok(o, _, _) ==> rest_ok(t@, *s, b, o@, &r.2),
        r.3@ <= dtdb_cost(t@, *s, b),
{
    hide(dtd_read_b);
    hide(dtd_read);
    hide(spec_expansion_result);
    hide(dtd_fails);
    hide(dtd_limit);
    let ghost xs = sub_x(t@, skel_subset(*s));
    proof {
        lemma_doc_sa(t@, *s);
        lemma_first_event(t@, *s, b);
    }
    let (sa, Ghost(c0)) = if s.xml_end > 0 {
        xml_standalone(t, s.xml_end)
    } else {
        (false, Ghost(0nat))
    };
    let x: &[u32] = match &s.doctype {
        Some(d) => match &d.subset {
            Some(sub) => {
                proof {
                    assert(crate::skeleton::subset_ok(t@, d.subset, d.name_end as int, d.end as int));
                }
                slice_subrange(t, sub.start, sub.end)
            },
            None => slice_subrange(t, 0, 0),
        },
        None => slice_subrange(t, 0, 0),
    };
    proof {
        assert(x@ =~= xs);
        assert(sa == doc_standalone(t@));
    }
    let (mut out, Ghost(c1)) = match pre {
        Some(p) => {
            proof {
                reveal(bout_ok);
            }
            (p, Ghost(0nat))
        },
        None => {
            let (_rd, Ghost(_o), _cut, Ghost(c1), out) = bind_read(x, sa);
            (out, Ghost(c1))
        },
    };
    let lim = (b.max_depth, b.max_count, b.max_size);
    proof {
        assert(mv(lim) == budget_lim(b));
    }
    let ghost out0 = out;
    let (rb, Ghost(c2), ge, gids, gend, Ghost(gs)) = read_budgeted(&mut out, sa, lim);
    let e = match &rb {
        ReadBX::Fail(rule) => {
            Some(ExpansionResult::NotWellFormed(*rule))
        },
        ReadBX::Limit(l) => {
            let l2 = match l {
                Limit::EntityExpansionDepth => Limit::EntityExpansionDepth,
                Limit::EntityExpansionCount => Limit::EntityExpansionCount,
                Limit::EntityExpansionSize => Limit::EntityExpansionSize,
            };
            Some(ExpansionResult::ResourceLimit(l2))
        },
        _ => None,
    };
    let mut tr = out.tr;
    tr.gids = gids;
    let d = DtdRest { sa, tr, ge, gend, gs: Ghost(gs), tv: out.tv };
    proof {
        assert(out == out0);
        if rb is Ok {
            lemma_dtd_read_b(sa, budget_lim(b), xs);
            assert(strip(dtd_read_b(sa, budget_lim(b), xs)) == dtd_read(sa, xs));
        }
    }
    (e, rb, d, Ghost(c0 + c1 + c2 + 1))
}

/// The budgeted reading of the internal subset of the document `t` with the skeleton `s` and the
/// budget `b` (`r.1`), and the outcome of expansion when the reading's first event decides it
/// (`r.0`), as `dtd_b_state` finds them.
pub fn dtd_b_result(t: &[u32], s: &Skeleton, b: Budget) -> (r: (Option<ExpansionResult>, ReadBX, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
    ensures
        rbx_view(r.1) == dtd_read_b(doc_standalone(t@), budget_lim(b), sub_x(t@, skel_subset(*s))),
        r.0 matches Some(e) ==> e == spec_expansion_result(t@, b) && !(e is WithinBudget),
        r.0 is None ==> r.1 is Ok && (forall|rule: Rule| !#[trigger] dtd_fails(t@, b, rule)) && (forall|l: Limit|
            !#[trigger] dtd_limit(t@, b, l)),
        r.2@ <= dtdb_cost(t@, *s, b),
{
    let (e, rb, _d, c) = dtd_b_state(t, s, b, None);
    (e, rb, c)
}

} // verus!
