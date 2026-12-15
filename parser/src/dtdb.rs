//! The first event of the budgeted reading of the document's internal subset (decision 0018,
//! step 5d): the subset is read with the budget's limits as `params::dtd_read_b` reads it
//! (`readbm::read_budgeted`, over the tables Bind builds), and a failure or a limit met first is
//! the outcome of expansion (`expansion::spec_expansion_result`, through `dtd_fails` and
//! `dtd_limit`). A reading that succeeds is returned for the stages after it.

use crate::bind::bind_read;
#[cfg(verus_only)]
use crate::entexempt::lemma_skel_parts;
use crate::entexempt::xml_standalone;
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
use pruvo_spec::element::p_element;
use pruvo_spec::expansion::{Budget, ExpansionResult};
#[cfg(verus_only)]
use pruvo_spec::expansion::{
    budget_lim, doc_split_raw, dtd_fails, dtd_limit, spec_expansion_result,
};
use pruvo_spec::interp::params::ReadBX;
#[cfg(verus_only)]
use pruvo_spec::interp::params::{lemma_dtd_read_b_cases, mv, rbx_view, read_rule};
#[cfg(verus_only)]
use pruvo_spec::interp::split::lemma_doc_split_unique;
use pruvo_spec::model::Limit;
#[cfg(verus_only)]
use pruvo_spec::params::{ReadB, doc_standalone, dtd_read_b};
#[cfg(verus_only)]
use pruvo_spec::rules::Rule;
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
            assert(!dtd_fails(t, b, Rule::WfcEntityDeclared) || rule == Rule::WfcEntityDeclared);
            assert(!dtd_fails(t, b, Rule::WfcNoRecursion) || rule == Rule::WfcNoRecursion);
        },
        ReadB::Limit(l) => {
            assert(dtd_limit(t, b, l));
            assert(!dtd_fails(t, b, Rule::WfcEntityDeclared));
            assert(!dtd_fails(t, b, Rule::WfcNoRecursion));
            assert(!dtd_fails(t, b, Rule::WfcPeBetweenDeclarations));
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

/// The budgeted reading of the internal subset of the document `t` with the skeleton `s` and the
/// budget `b` (`r.1`), and the outcome of expansion when the reading's first event decides it
/// (`r.0`): a failure (`WFC-ENTITY-DECLARED`, `WFC-NO-RECURSION`, `WFC-PE-BETWEEN-DECLARATIONS`)
/// or a limit (depth, count, size). When the reading succeeds, `r.0` is `None` and the outcome
/// is decided by the stages after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn dtd_b_result(t: &[u32], s: &Skeleton, b: Budget) -> (r: (Option<ExpansionResult>, ReadBX, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
    ensures
        rbx_view(r.1) == dtd_read_b(doc_standalone(t@), budget_lim(b), sub_x(t@, skel_subset(*s))),
        r.0 matches Some(e) ==> e == spec_expansion_result(t@, b),
        r.0 is None ==> r.1 is Ok && (forall|rule: Rule| !#[trigger] dtd_fails(t@, b, rule)) && (forall|l: Limit|
            !#[trigger] dtd_limit(t@, b, l)),
        r.2@ <= dtdb_cost(t@, *s, b),
{
    hide(dtd_read_b);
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
    let (_rd, Ghost(_o), _cut, Ghost(c1), mut out) = bind_read(x, sa);
    let lim = (b.max_depth, b.max_count, b.max_size);
    proof {
        assert(mv(lim) == budget_lim(b));
    }
    let (rb, Ghost(c2), _ge, _gids, _gend, Ghost(_gs)) = read_budgeted(&mut out, sa, lim);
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
    (e, rb, Ghost(c0 + c1 + c2 + 1))
}

} // verus!
