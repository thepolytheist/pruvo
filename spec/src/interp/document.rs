//! Checker for XML 1.0 (Fifth Edition) §2.1 production [1] `document`.
//!
//! [1] contains two recursive productions: the content particles of element type
//! declarations in the prolog (`interp::element_decl`) and the elements of the body
//! (`interp::element`). The checker computes both tables once for the input and uses them as
//! operands.

#[cfg(verus_only)]
use crate::document::p_document;
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::element_decl::p_cp;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::dtd::lemma_dtd_gen;
use crate::interp::element::element_table;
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

/// Executable check for production [1] `document`.
pub fn is_document(s: &[u32]) -> (r: bool)
    ensures
        r == p_document()(s@),
{
    let tcp = cp_table_full(s);
    let tel = element_table(s);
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
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_element(), #[trigger] tel@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_element(), r@),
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
        Ghost(p_element()),
        Ghost(star(p_misc())),
    );
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

} // verus!
