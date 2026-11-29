//! Checkers for XML 1.0 (Fifth Edition) §4.7 notation declarations, built with the generic
//! matcher in [`crate::interp::ends`].

#[cfg(verus_only)]
use crate::common::*;
#[cfg(verus_only)]
use crate::entity_decl::p_external_id;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::common::{ends_opt_s, ends_pubid_literal, ends_s};
use crate::interp::ends::*;
use crate::interp::entity_decl::{ends_external_id, ends_kw_gt, ends_kw_public};
use crate::interp::names::ends_name;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::notation::*;
use vstd::prelude::*;

verus! {

/// Ends of `'<!NOTATION'`.
pub fn ends_kw_notation(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<!NOTATION")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x4E, 0x4F, 0x54, 0x41, 0x54, 0x49, 0x4F, 0x4E];
    proof {
        reveal_strlit("<!NOTATION");
        assert(t@ =~= str("<!NOTATION"));
    }
    ends_lit(s, k, t)
}

/// Ends of [83] `PublicID`.
pub fn ends_public_id(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_public_id(), r@),
{
    ends_cat3(s, k, &ends_kw_public, &ends_s, &ends_pubid_literal, Ghost(lit(str("PUBLIC"))), Ghost(p_s()), Ghost(p_pubid_literal()))
}

/// Executable check for production [83] `PublicID`.
pub fn is_public_id(s: &[u32]) -> (r: bool)
    ensures
        r == p_public_id()(s@),
{
    matches(s, &ends_public_id, Ghost(p_public_id()))
}

/// Ends of `ExternalID | PublicID`.
fn ends_external_or_public_id(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, alt(p_external_id(), p_public_id()), r@),
{
    ends_alt(s, k, &ends_external_id, &ends_public_id, Ghost(p_external_id()), Ghost(p_public_id()))
}

/// Ends of [82] `NotationDecl`.
pub fn ends_notation_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_notation_decl(), r@),
{
    ends_cat7(s, k, &ends_kw_notation, &ends_s, &ends_name, &ends_s, &ends_external_or_public_id, &ends_opt_s, &ends_kw_gt, Ghost(lit(str("<!NOTATION"))), Ghost(p_s()), Ghost(p_name_grammar()), Ghost(p_s()), Ghost(alt(p_external_id(), p_public_id())), Ghost(opt(p_s())), Ghost(lit(str(">"))))
}

/// Executable check for production [82] `NotationDecl`.
pub fn is_notation_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_notation_decl()(s@),
{
    matches(s, &ends_notation_decl, Ghost(p_notation_decl()))
}

} // verus!
