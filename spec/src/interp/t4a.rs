//! Proofs toward theorem T4a (`expansion::t4a_statement`, decision 0006): the parts that follow
//! from `spec_expansion_result` itself. The existence of the expansion and its length bound
//! are a later step.

#[cfg(verus_only)]
use crate::expansion::*;
#[cfg(verus_only)]
use crate::model::Limit;
use vstd::prelude::*;

verus! {

/// The outcome is within budget only when no limit is exceeded.
proof fn lemma_within_not_exceeds(s: Seq<u32>, b: Budget)
    requires
        spec_expansion_result(s, b) == ExpansionResult::WithinBudget,
    ensures
        p_doc_ok(s),
        !exceeds(s, b, Limit::EntityExpansionDepth),
        !exceeds(s, b, Limit::EntityExpansionCount),
        !exceeds(s, b, Limit::EntityExpansionSize),
{
}

/// The five constraints and [1] `document`, as `spec_expansion_result` checks them first.
pub open spec fn p_doc_ok(s: Seq<u32>) -> bool {
    &&& crate::document::p_document()(s)
    &&& wfc_no_recursion()(s)
    &&& entities_legal_characters()(s)
    &&& entities_content()(s)
    &&& entities_att_no_lt()(s)
    &&& entities_att_text()(s)
}

/// **T4a, part 1 (measures)**: within budget, every measure of the document is within it.
pub proof fn lemma_t4a_measures(s: Seq<u32>, b: Budget, m: (nat, nat, nat))
    requires
        spec_expansion_result(s, b) == ExpansionResult::WithinBudget,
        doc_measures(s, m),
    ensures
        m.0 <= b.max_depth as nat && m.1 <= b.max_count as nat && m.2 <= b.max_size as nat,
{
    lemma_within_not_exceeds(s, b);
    assert(!over(Limit::EntityExpansionDepth, m, b));
    assert(!over(Limit::EntityExpansionCount, m, b));
    assert(!over(Limit::EntityExpansionSize, m, b));
}

/// **T4a, part 2 (without the expansion)**: over a limit only when the document is
/// well-formed by every constraint and its measure for that limit exceeds the budget.
pub proof fn lemma_t4a_limit(s: Seq<u32>, b: Budget, l: Limit)
    requires
        spec_expansion_result(s, b) == ExpansionResult::ResourceLimit(l),
    ensures
        p_doc_ok(s),
        exceeds(s, b, l),
{
}

/// **T4a, part 3**: a larger budget keeps a document within budget.
pub proof fn lemma_t4a_monotone(s: Seq<u32>, b: Budget, b2: Budget)
    requires
        spec_expansion_result(s, b) == ExpansionResult::WithinBudget,
        b.max_depth <= b2.max_depth,
        b.max_count <= b2.max_count,
        b.max_size <= b2.max_size,
    ensures
        spec_expansion_result(s, b2) == ExpansionResult::WithinBudget,
{
    lemma_within_not_exceeds(s, b);
    assert forall|l: Limit| !#[trigger] exceeds(s, b2, l) by {
        if exceeds(s, b2, l) {
            let m = choose|m: (nat, nat, nat)| #[trigger] doc_measures(s, m) && over(l, m, b2);
            assert(over(l, m, b));
            assert(exceeds(s, b, l));
        }
    }
}

} // verus!
