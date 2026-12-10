//! The theorem statements of Phase 3 (plan §6.2; decision 0017), written before any proof.
//!
//! Each statement is a `spec fn` over the parser's result, so that the parser's entry point can
//! promise all of them in one `ensures` (`parse_contract`). Nothing here is proven: these are the
//! statements under review. Once decision 0017 is accepted they are frozen, and changing one
//! needs a decision record (AGENTS.md, rules for proofs and code).
//!
//! T1 (memory safety), T2 (no panics) and T3 (termination) are properties of the crate rather than
//! of a result, and are stated in decision 0017 with how they are checked. T8 (the spec says the
//! right thing) is not provable: the ledger of Phase 2 establishes it.
//!
//! Every import is behind `#[cfg(verus_only)]`: only spec functions use them, and Verus erases
//! spec functions from normal builds.

#[cfg(verus_only)]
use pruvo_spec::encoding::bytes_chars;
#[cfg(verus_only)]
use pruvo_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_spec::interp::namespaces::{MEvent, ser_mnode};
#[cfg(verus_only)]
use pruvo_spec::interp::outcome::OutcomeX;
#[cfg(verus_only)]
use pruvo_spec::interp::outcome::outcome_ok;
#[cfg(verus_only)]
use pruvo_spec::model::{
    Attribute, Document, Misc, Name, NamespaceBinding, Node, Outcome, XmlDeclaration,
};
#[cfg(verus_only)]
use pruvo_spec::outcome::spec_bytes_result;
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
/// a resource limit exactly when the spec does. A limit is not a rejection: it says nothing about
/// whether the input is well-formed.
pub open spec fn t7_classes(x: Seq<u8>, b: Budget, r: OutcomeX) -> bool {
    &&& (spec_bytes_result(x, b) is NotWellFormed <==> r is NotWellFormed)
    &&& (spec_bytes_result(x, b) is ResourceLimit <==> r is ResourceLimit)
}

/// **T7, exact.** The parser's outcome is the spec's: the same document, the same rule, the same
/// limit. With T5 and T6 this is the whole outcome; decision 0017 proposes it as the v1 target,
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

/// The constant of the work bound: fixed with the first proof of T4b, then part of the frozen
/// statement.
pub const WORK_C: u64 = 64;

/// The work the parser may spend on `n` input bytes under the budget `b`, when the output the
/// spec requires has size `out`: `WORK_C · N · (lg N + 1)` with `N = n + b.max_size + out + 1`.
/// The budget's size counts because expansion and copied attribute defaults may produce up to
/// `b.max_size` characters (T4a, decisions 0006, 0008, 0009 and 0012); the output's size counts
/// because no parser can build its output in less (decision 0017).
pub open spec fn work_bound(n: nat, b: Budget, out: nat) -> nat {
    let big_n = n + b.max_size as nat + out + 1;
    WORK_C as nat * big_n * (lg(big_n) + 1)
}

/// **T4b, bounded work.** The parser's ghost step count is within `work_bound`, for the output
/// the spec's outcome requires. Decision 0017 fixes what a step is: every loop iteration and
/// every recursive call counts one, and an allocation of `k` elements counts `k`, so the same
/// bound also bounds the memory the parser allocates.
pub open spec fn t4b_work(x: Seq<u8>, b: Budget, steps: nat) -> bool {
    steps <= work_bound(x.len(), b, out_size(spec_bytes_result(x, b)))
}

/// Everything the parser's entry point promises: T5, T6, T7 (exact) and T4b. Its frozen form
/// (decision 0017):
///
/// ```text
/// pub fn parse(x: &[u8], b: Budget) -> (res: (OutcomeX, Ghost<nat>))
///     ensures parse_contract(x@, b, res.0, res.1@)
/// ```
pub open spec fn parse_contract(x: Seq<u8>, b: Budget, r: OutcomeX, steps: nat) -> bool {
    &&& t5_sound(x, b, r)
    &&& t6_complete(x, b, r)
    &&& t7_exact(x, b, r)
    &&& t4b_work(x, b, steps)
}

} // verus!
