//! XML 1.0 (Fifth Edition) §3 Logical Structures: elements.
//!
//! **Spike fragment.** Covers only `"<" Name ">" "</" Name ">"`: the `STag content ETag`
//! branch of production [39] with no attributes, no whitespace and empty content. It exists
//! to exercise one well-formedness constraint end to end; it will be replaced by the full
//! productions [39] to [44].

#[cfg(verus_only)]
use crate::names::p_name;
#[cfg(verus_only)]
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;

verus! {

pub const LT: u32 = 0x3C; // '<'
pub const GT: u32 = 0x3E; // '>'
pub const SLASH: u32 = 0x2F; // '/'

/// The text `<start></end>`.
pub open spec fn bare_element(start: Seq<u32>, end: Seq<u32>) -> Seq<u32> {
    seq![LT] + start + seq![GT, LT, SLASH] + end + seq![GT]
}

/// The fragment's grammar: `"<" Name ">" "</" Name ">"`.
pub open spec fn p_bare_element(s: Seq<u32>) -> bool {
    exists|start: Seq<u32>, end: Seq<u32>|
        p_name(start) && p_name(end) && s == #[trigger] bare_element(start, end)
}

/// Well-formedness constraint: Element Type Match, XML 1.0 (Fifth Edition) §3.
///
/// "The Name in an element's end-tag MUST match the element type in the start-tag."
pub open spec fn wfc_element_type_match(s: Seq<u32>) -> bool {
    forall|start: Seq<u32>, end: Seq<u32>|
        p_name(start) && p_name(end) && s == #[trigger] bare_element(start, end) ==> start == end
}

/// The spec's verdict on the fragment: grammar first, then the constraint.
pub open spec fn spec_bare_element_result(s: Seq<u32>) -> WfResult {
    if !p_bare_element(s) {
        WfResult::NotWellFormed(Rule::P39Element)
    } else if !wfc_element_type_match(s) {
        WfResult::NotWellFormed(Rule::WfcElementTypeMatch)
    } else {
        WfResult::WellFormed
    }
}

} // verus!
