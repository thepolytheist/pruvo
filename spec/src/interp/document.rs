//! Checker for XML 1.0 (Fifth Edition) §2.1 production [1] `document`.
//!
//! [1] contains two recursive productions: the content particles of element type
//! declarations in the prolog (`interp::element_decl`) and the elements of the body
//! (`interp::element`). The checker computes both tables once for the input and uses them as
//! operands.

#[cfg(verus_only)]
use crate::document::p_document;
#[cfg(verus_only)]
use crate::element::{p_element, wfc_element_type_match, wfc_unique_att_spec};
#[cfg(verus_only)]
use crate::element_decl::p_cp;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::dtd::lemma_dtd_gen;
use crate::interp::element::{element_match_table, element_table, unique_att_spec_table};
use crate::interp::element_decl::cp_table_full;
use crate::interp::ends::*;
use crate::interp::prolog::ends_prolog_gen;
#[cfg(verus_only)]
use crate::interp::prolog::prolog_gen;
use crate::interp::xml_decl::ends_misc;
#[cfg(verus_only)]
use crate::prolog::{p_misc, p_prolog};
use vstd::prelude::*;

verus! {

/// Ends of `Misc*`.
fn ends_star_misc(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(p_misc()), r@),
{
    ends_star(s, k, &ends_misc, Ghost(p_misc()))
}

/// Ends of `prolog root Misc*` from position 0, with the root element's table `tel` for the
/// language `root`.
pub fn document_ends(s: &[u32], tel: &[Vec<bool>], Ghost(root): Ghost<Lang>) -> (r: bool)
    requires
        tel@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, root, #[trigger] tel@[k]@),
    ensures
        r == cat(p_prolog(), cat(root, star(p_misc())))(s@),
{
    let tcp = cp_table_full(s);
    let _gr: Ghost<Lang> = Ghost(root);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] tcp@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends_of(&tcp[k2]) };
    let el = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tel@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, _gr@, #[trigger] tel@[k]@),
        ensures
            is_ends(_s2@, k2 as int, _gr@, r@),
        { copy_ends_of(&tel[k2]) };
    let prolog = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            tcp@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] tcp@[k]@),
        ensures
            is_ends(_s2@, k2 as int, prolog_gen(p_cp()), r@),
        { ends_prolog_gen(_s2, k2, &cp, Ghost(p_cp())) };
    proof {
        lemma_dtd_gen();
        assert(prolog_gen(p_cp()) == p_prolog());
    }
    let e = ends_cat3(
        s,
        0,
        &prolog,
        &el,
        &ends_star_misc,
        Ghost(prolog_gen(p_cp())),
        Ghost(root),
        Ghost(star(p_misc())),
    );
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

/// Executable check for production [1] `document`.
pub fn is_document(s: &[u32]) -> (r: bool)
    ensures
        r == p_document()(s@),
{
    let tel = element_table(s);
    document_ends(s, &tel, Ghost(p_element()))
}

/// Executable check of a document whose root element satisfies WFC Element Type Match:
/// `prolog`, an element in the constraint's language, then `Misc*`. Used by the differential
/// harness together with `is_document`.
pub fn is_document_type_match(s: &[u32]) -> (r: bool)
    ensures
        r == cat(p_prolog(), cat(wfc_element_type_match(), star(p_misc())))(s@),
{
    let tel = element_match_table(s);
    document_ends(s, &tel, Ghost(wfc_element_type_match()))
}

/// Executable check of a document whose root element satisfies WFC: Unique Att Spec:
/// `prolog`, an element in the constraint's language, then `Misc*`. Used by the differential
/// harness together with `is_document`.
pub fn is_document_unique_att_spec(s: &[u32]) -> (r: bool)
    ensures
        r == cat(p_prolog(), cat(wfc_unique_att_spec(), star(p_misc())))(s@),
{
    let tel = unique_att_spec_table(s);
    document_ends(s, &tel, Ghost(wfc_unique_att_spec()))
}

} // verus!
