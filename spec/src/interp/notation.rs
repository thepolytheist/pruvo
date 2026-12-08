//! Checkers for XML 1.0 (Fifth Edition) §4.7 notation declarations, built with the generic
//! matcher in [`crate::interp::ends`].

#[cfg(verus_only)]
use crate::common::*;
#[cfg(verus_only)]
use crate::entity_decl::p_external_id;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::common::{w_opt_s, w_pubid_literal, w_s};
use crate::interp::ends::*;
use crate::interp::entity_decl::{w_external_id, w_kw_gt, w_kw_public};
use crate::interp::names::w_name;
use crate::interp::wends::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::notation::*;
use vstd::prelude::*;

verus! {

/// Ends of `'<!NOTATION'`.
pub fn w_kw_notation(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("<!NOTATION")), r@),
{
    let t: &[u32] = &[0x3C, 0x21, 0x4E, 0x4F, 0x54, 0x41, 0x54, 0x49, 0x4F, 0x4E];
    proof {
        reveal_strlit("<!NOTATION");
        assert(t@ =~= str("<!NOTATION"));
    }
    w_lit(s, k, t)
}

/// Ends of [83] `PublicID`.
pub fn w_public_id(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_public_id(), r@),
{
    w_cat3(s, k, &w_kw_public, &w_s, &w_pubid_literal, Ghost(lit(str("PUBLIC"))), Ghost(p_s()), Ghost(p_pubid_literal()))
}

/// Executable check for production [83] `PublicID`.
pub fn is_public_id(s: &[u32]) -> (r: bool)
    ensures
        r == p_public_id()(s@),
{
    matches(s, &ends_public_id, Ghost(p_public_id()))
}

/// Ends of `ExternalID | PublicID`.
fn w_external_or_public_id(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(p_external_id(), p_public_id()), r@),
{
    w_alt(s, k, &w_external_id, &w_public_id, Ghost(p_external_id()), Ghost(p_public_id()))
}

/// Ends of [82] `NotationDecl`.
pub fn w_notation_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_notation_decl(), r@),
{
    w_cat7(s, k, &w_kw_notation, &w_s, &w_name, &w_s, &w_external_or_public_id, &w_opt_s, &w_kw_gt, Ghost(lit(str("<!NOTATION"))), Ghost(p_s()), Ghost(p_name_grammar()), Ghost(p_s()), Ghost(alt(p_external_id(), p_public_id())), Ghost(opt(p_s())), Ghost(lit(str(">"))))
}

/// Executable check for production [82] `NotationDecl`.
pub fn is_notation_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_notation_decl()(s@),
{
    matches(s, &ends_notation_decl, Ghost(p_notation_decl()))
}

/// Dense ends of `lit(str("<!NOTATION"))`, for callers not yet migrated (decision 0015).
pub fn ends_kw_notation(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, lit(str("<!NOTATION")), r@),
{
    dense_of_fn(s, k, &w_kw_notation, Ghost(lit(str("<!NOTATION"))))
}

/// Dense ends of `p_public_id()`, for callers not yet migrated (decision 0015).
pub fn ends_public_id(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_public_id(), r@),
{
    dense_of_fn(s, k, &w_public_id, Ghost(p_public_id()))
}

/// Dense ends of `p_notation_decl()`, for callers not yet migrated (decision 0015).
pub fn ends_notation_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_notation_decl(), r@),
{
    dense_of_fn(s, k, &w_notation_decl, Ghost(p_notation_decl()))
}

} // verus!
