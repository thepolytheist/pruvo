//! The theorem statements of Phase 3 (plan §6.2; decision 0017), written before any proof.
//!
//! Each statement is a `spec fn` over the parser's result, so that the parser's entry point can
//! promise all of them in one `ensures` (`parse_contract`). Nothing here is proven yet. Decision
//! 0017 is accepted, so these statements are frozen: changing one needs a decision record
//! (AGENTS.md, rules for proofs and code). Decision 0019 amended `work_bound` with Bind's term.
//!
//! T1 (memory safety), T2 (no panics) and T3 (termination) are properties of the crate rather than
//! of a result, and are stated in decision 0017 with how they are checked. T8 (the spec says the
//! right thing) is not provable: the ledger of Phase 2 establishes it.
//!
//! Every import is behind `#[cfg(verus_only)]`: only spec functions use them, and Verus erases
//! spec functions from normal builds.

#[cfg(verus_only)]
use crate::gebinds::{ge_declares, ge_first};
#[cfg(verus_only)]
use pruvo_xml_spec::document::p_document;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::encoding::bytes_chars;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{Budget, attlist_default_refs, budget_lim, rt_of, rt_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::fuel::{ipd_of, ipd_rt};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::namespaces::{MEvent, ser_mnode};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::outcome::OutcomeX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::outcome::outcome_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::model::{
    Attribute, Document, Misc, Name, NamespaceBinding, Node, Outcome, XmlDeclaration,
};
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::{spec_bytes_result, subset_of};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{DefaultRoot, ReadB, dtd_read_b, dtd_roots};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{doc_standalone, first_item};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

/// The characters the input's bytes decode to, as `interp::outcome::bytes_result` relates its
/// result to them: empty when they do not decode (then the outcome names the encoding rule, and
/// no tree is compared).
pub open spec fn chars_of(x: Seq<u8>) -> Seq<u32> {
    match bytes_chars(x) {
        Ok(s) => s,
        Err(_) => Seq::empty(),
    }
}

/// **T5, soundness.** If the parser accepts `x` under the budget `b`, the spec accepts it, with
/// the same document: `outcome_ok` compares the parser's tree with the spec's
/// (`interp::docmodel::doc_ok`).
pub open spec fn t5_sound(x: Seq<u8>, b: Budget, r: OutcomeX) -> bool {
    r is Accepted ==> outcome_ok(chars_of(x), r, spec_bytes_result(x, b))
}

/// **T6, completeness.** If the spec accepts `x` under `b`, the parser accepts it, with the same
/// document. The budget is part of both sides, so "within budget" is the spec's own judgment.
pub open spec fn t6_complete(x: Seq<u8>, b: Budget, r: OutcomeX) -> bool {
    spec_bytes_result(x, b) is Accepted ==> outcome_ok(chars_of(x), r, spec_bytes_result(x, b))
}

/// **T7, error agreement (classes).** The parser rejects exactly when the spec does, and stops at
/// something v1 does not read, or at a resource limit, exactly when the spec does. Neither of those
/// says whether the input is well-formed (decision 0031).
pub open spec fn t7_classes(x: Seq<u8>, b: Budget, r: OutcomeX) -> bool {
    &&& (spec_bytes_result(x, b) is NotWellFormed <==> r is NotWellFormed)
    &&& (spec_bytes_result(x, b) is Unsupported <==> r is Unsupported)
    &&& (spec_bytes_result(x, b) is ResourceLimit <==> r is ResourceLimit)
}

/// **T7, exact.** The parser's outcome is the spec's: the same document, the same rule, the same
/// limit. With T5 and T6 this is the whole outcome; decision 0017 sets it as the v1 target,
/// with `t7_classes` as the fallback that a decision record would have to choose.
pub open spec fn t7_exact(x: Seq<u8>, b: Budget, r: OutcomeX) -> bool {
    outcome_ok(chars_of(x), r, spec_bytes_result(x, b))
}

/// `floor(log2(n))`, and 0 for `n <= 1`.
pub open spec fn lg(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + lg(n / 2)
    }
}

/// The length of an optional string, 0 for none.
pub open spec fn opt_len(o: Option<Seq<u32>>) -> nat {
    match o {
        Some(c) => c.len(),
        None => 0,
    }
}

/// The size of a name: one, plus the characters of its namespace name, local part and prefix.
pub open spec fn name_size(n: Name) -> nat {
    1 + opt_len(n.namespace) + n.local.len() + opt_len(n.prefix)
}

/// The size of a list of attributes: per attribute, its name's size and its value's length.
pub open spec fn atts_size(s: Seq<Attribute>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        name_size(s[0].name) + s[0].value.len() + atts_size(s.drop_first())
    }
}

/// The size of a list of namespace bindings: per binding, one plus its prefix and namespace name.
pub open spec fn nbs_size(s: Seq<NamespaceBinding>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        1 + opt_len(s[0].prefix) + s[0].namespace.len() + nbs_size(s.drop_first())
    }
}

/// The size of a comment or processing instruction: one plus its characters.
pub open spec fn misc_size(m: Misc) -> nat {
    match m {
        Misc::Comment(c) => 1 + c.len(),
        Misc::ProcessingInstruction { target, data } => 1 + target.len() + data.len(),
    }
}

/// The size of a list of comments and processing instructions.
pub open spec fn miscs_size(s: Seq<Misc>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        misc_size(s[0]) + miscs_size(s.drop_first())
    }
}

/// The size of one event of the document element (`interp::namespaces::MEvent`, what `doc_ok`
/// compares): a start tag carries its name, its attributes, its namespace attributes and the
/// namespace bindings in scope, each as its own copy.
pub open spec fn mev_size(e: MEvent) -> nat {
    match e {
        MEvent::Start(n, a, d, b) => 1 + name_size(n) + atts_size(a) + atts_size(d) + nbs_size(b),
        MEvent::End => 1,
        MEvent::Text(t) => 1 + t.len(),
        MEvent::Misc(m) => misc_size(m),
    }
}

/// The size of a list of events.
pub open spec fn mevs_size(s: Seq<MEvent>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        mev_size(s[0]) + mevs_size(s.drop_first())
    }
}

/// The size of an XML declaration.
pub open spec fn decl_size(d: Option<XmlDeclaration>) -> nat {
    match d {
        Some(x) => 1 + x.version.len() + opt_len(x.encoding),
        None => 0,
    }
}

/// The size of a document as `OutcomeX` holds it: every string it owns, and one per item. It is
/// a lower bound, up to a constant, on the memory any representation that `doc_ok` accepts must
/// allocate. It can grow quadratically in the input: every element owns a copy of its namespace
/// name and of the namespace bindings in scope (decision 0017, T4b).
pub open spec fn doc_size(d: Document) -> nat {
    decl_size(d.xml_declaration) + miscs_size(d.misc_before_root) + mevs_size(
        ser_mnode(Node::Element(d.root)),
    ) + miscs_size(d.misc_after_root)
}

/// The size of the output the spec's outcome requires: the document's size on acceptance, and 0
/// for a rejection or a limit.
pub open spec fn out_size(o: Outcome) -> nat {
    match o {
        Outcome::Accepted(d) => doc_size(d),
        _ => 0,
    }
}

// --- Bind's term (decision 0019) -----------------------------------------------------------------

/// The parameter-entity declarations of the text `t` and of the replacement texts beneath it, as
/// the *declaration tree* of decision 0019: `t` is a node, and each internal parameter-entity
/// declaration among a node's items ([28b] `intSubset`, split as `params::read_text` splits it)
/// has its replacement text as a child. `tree_sum(t, true)` is the tree's `S`: the sum of its
/// texts' lengths. `tree_sum(t, false)` is its `m`: the number of its nodes.
pub open spec fn tree_sum(t: Seq<u32>, len: bool) -> nat
    decreases t.len(), 1nat,
{
    (if len {
        t.len()
    } else {
        1
    }) + kids_sum(t, len)
}

/// The sum of `tree_sum` over the children of the node `t`: one per internal parameter-entity
/// declaration among its items.
pub open spec fn kids_sum(t: Seq<u32>, len: bool) -> nat
    decreases t.len(), 0nat,
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
        0
    } else {
        let i = first_item(t);
        if !(1 <= i <= t.len()) {
            0
        } else {
            let it = t.subrange(0, i);
            let rest = kids_sum(t.subrange(i, t.len() as int), len);
            if ipd_of(it) && ipd_rt(it).len() < it.len() {
                rest + tree_sum(ipd_rt(it), len)
            } else {
                rest
            }
        }
    }
}

/// One of the items of the text `t` ([28b] `intSubset`, split as `params::read_text` splits it)
/// is a [69] `PEReference`: a reference the reading would include, not a `%` in a comment, a
/// processing instruction or a literal.
pub open spec fn has_pe_ref(t: Seq<u32>) -> bool
    decreases t.len(),
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
        false
    } else {
        let i = first_item(t);
        if !(1 <= i <= t.len()) {
            false
        } else {
            p_pe_reference()(t.subrange(0, i)) || has_pe_ref(t.subrange(i, t.len() as int))
        }
    }
}

/// The tree's `R` below the node `t`: the sum of the lengths of the replacement texts beneath `t`
/// that contain a [69] `PEReference` (decision 0019; the root does not count).
pub open spec fn ref_sum(t: Seq<u32>) -> nat
    decreases t.len(),
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
        0
    } else {
        let i = first_item(t);
        if !(1 <= i <= t.len()) {
            0
        } else {
            let it = t.subrange(0, i);
            let rest = ref_sum(t.subrange(i, t.len() as int));
            if ipd_of(it) && ipd_rt(it).len() < it.len() {
                let r = ipd_rt(it);
                rest + (if has_pe_ref(r) {
                    r.len()
                } else {
                    0
                }) + ref_sum(r)
            } else {
                rest
            }
        }
    }
}

/// Bind's work on the internal subset `x0` of a document whose `standalone` is `sa` (decision
/// 0019): `2 · S` without `standalone='yes'`, and `2 · S + (m + 2) · R` with it.
pub open spec fn bind_work_of(sa: bool, x0: Seq<u32>) -> nat {
    let s = tree_sum(x0, true);
    if sa {
        2 * s + (tree_sum(x0, false) + 2) * ref_sum(x0)
    } else {
        2 * s
    }
}

/// Bind's work on the input `x`: on its decoded text with line ends normalized, when that is a
/// document, from its internal subset (`outcome::subset_of`); 0 otherwise.
pub open spec fn bind_work(x: Seq<u8>) -> nat {
    match bytes_chars(x) {
        Ok(s) => {
            let t = le_norm(s);
            if p_document()(t) {
                bind_work_of(doc_standalone(t), subset_of(t))
            } else {
                0
            }
        },
        Err(_) => 0,
    }
}

// --- The work bound -------------------------------------------------------------------------------

/// Whether the declaration of the default-value root `r` (`params::dtd_roots`) holds a reference
/// in its default values (`expansion::attlist_default_refs`, decision 0009).
pub open spec fn root_has_refs(r: DefaultRoot) -> bool {
    exists|ns: Seq<(bool, Seq<u32>)>| #[trigger] attlist_default_refs()(r.3, ns) && ns.len() > 0
}

/// The number of the first `m` default-value roots whose declaration holds a reference: D of
/// decision 0020.
pub open spec fn roots_with_refs(roots: Seq<DefaultRoot>, m: int) -> nat
    decreases m,
{
    if m <= 0 {
        0
    } else {
        roots_with_refs(roots, m - 1) + if root_has_refs(roots[m - 1]) {
            1nat
        } else {
            0nat
        }
    }
}

/// The replacement text `r`, read in content, holds a reference in an attribute value
/// (`expansion::rt_refs`): a switch of the reference graph (decision 0020, section 2).
pub open spec fn rt_switches(r: Seq<u32>) -> bool {
    exists|ns: Seq<(bool, Seq<u32>)>, k: int| #[trigger] rt_refs(false, r, ns) && 0 <= k < ns.len() && (#[trigger] ns[k]).0
}

/// The binding declaration of a general entity starts at position `p` of the DTD as read `o`
/// (`gebinds::ge_first`), and binds it to an internal entity whose replacement text holds a switch.
pub open spec fn switch_binding_at(o: Seq<u32>, p: int) -> bool {
    exists|n: Seq<u32>, r: Seq<u32>| #[trigger] ge_declares(o, n) && ge_first(o, n) == p && #[trigger] rt_of(o, n, r) && rt_switches(r)
}

/// The number of such binding declarations among the first `m` positions of `o`: K of decision
/// 0020, one per entity, since an entity has one binding declaration.
pub open spec fn switch_bindings(o: Seq<u32>, m: int) -> nat
    decreases m,
{
    if m <= 0 {
        0
    } else {
        switch_bindings(o, m - 1) + if switch_binding_at(o, m - 1) {
            1nat
        } else {
            0nat
        }
    }
}

/// The reference graph's work on the internal subset `x0` of a document whose `standalone` is
/// `sa`, under the budget `b` (decision 0020): `(D + K) · (|o| + |x0| + T)` when the budgeted
/// reading of `x0` succeeds with the DTD as read `o`, with `T` the size of Bind's tree
/// (`tree_sum`), and 0 otherwise.
pub open spec fn ref_work_of(sa: bool, x0: Seq<u32>, b: Budget) -> nat {
    match dtd_read_b(sa, budget_lim(b), x0) {
        ReadB::Ok(o, _, _) => {
            let roots = dtd_roots(sa, x0);
            (roots_with_refs(roots, roots.len() as int) + switch_bindings(o, o.len() as int)) * (o.len() + x0.len() + tree_sum(
                x0,
                true,
            ))
        },
        _ => 0,
    }
}

/// The reference graph's work on the input `x` under the budget `b`: on its decoded text with line
/// ends normalized, when that is a document, from its internal subset (`outcome::subset_of`); 0
/// otherwise (decision 0020).
pub open spec fn ref_work(x: Seq<u8>, b: Budget) -> nat {
    match bytes_chars(x) {
        Ok(s) => {
            let t = le_norm(s);
            if p_document()(t) {
                ref_work_of(doc_standalone(t), subset_of(t), b)
            } else {
                0
            }
        },
        Err(_) => 0,
    }
}

/// The constant of the work bound: fixed with the first proof of T4b, then part of the frozen
/// statement.
pub const WORK_C: u64 = 4194304;

/// The work the parser may spend on the input `x` under the budget `b`, when the output the spec
/// requires has size `out`: `WORK_C · N · (lg N + 1)` with
/// `N = x.len() + b.max_size + b.max_count + out + 1` (the count by decision 0021),
/// plus Bind's term `WORK_C · bind_work(x) · (lg N + 1)` (decision 0019) and the reference graph's
/// term `WORK_C · ref_work(x, b) · (lg N + 1)` (decision 0020). The budget's size counts
/// because expansion and copied attribute defaults may produce up to `b.max_size` characters (T4a,
/// decisions 0006, 0008, 0009 and 0012); the budget's count counts because each inclusion of a
/// parameter entity, even of an empty one, costs the reading steps and writes two spaces into the
/// DTD as read (decision 0021); the output's size counts because no parser can build its
/// output in less (decision 0017); Bind's term counts because the entity WFCs read the internal
/// subset's parameter entities without the budget, before any limit (decision 0019); the
/// reference graph's term counts because No Recursion across contexts and the default values' roots
/// need searches per switch and per root (decision 0020).
pub open spec fn work_bound(x: Seq<u8>, b: Budget, out: nat) -> nat {
    let big_n = x.len() + b.max_size as nat + b.max_count as nat + out + 1;
    WORK_C as nat * big_n * (lg(big_n) + 1) + WORK_C as nat * bind_work(x) * (lg(big_n) + 1) + WORK_C as nat * ref_work(x, b) * (lg(
        big_n,
    ) + 1)
}

/// **T4b, bounded work.** The parser's ghost step count is within `work_bound`, for the output
/// the spec's outcome requires. Decision 0017 fixes what a step is: every loop iteration and
/// every recursive call counts one, and an allocation of `k` elements counts `k`, so the same
/// bound also bounds the memory the parser allocates.
pub open spec fn t4b_work(x: Seq<u8>, b: Budget, steps: nat) -> bool {
    steps <= work_bound(x, b, out_size(spec_bytes_result(x, b)))
}

/// Everything the parser's entry point promises: T5, T6, T7 (exact) and T4b. Its frozen form
/// (decision 0017):
///
/// ```text
/// pub fn parse(x: &[u8], b: Budget) -> (res: (OutcomeX, Ghost<nat>))
///     requires
///         x.len() <= MAX_INPUT,
///         b.max_depth <= MAX_BUDGET && b.max_count <= MAX_BUDGET && b.max_size <= MAX_BUDGET,
///         usize::MAX == u64::MAX,
///     ensures parse_contract(x@, b, res.0, res.1@)
/// ```
pub open spec fn parse_contract(x: Seq<u8>, b: Budget, r: OutcomeX, steps: nat) -> bool {
    &&& t5_sound(x, b, r)
    &&& t6_complete(x, b, r)
    &&& t7_exact(x, b, r)
    &&& t4b_work(x, b, steps)
}

} // verus!
