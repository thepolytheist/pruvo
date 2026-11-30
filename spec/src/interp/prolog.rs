//! Checkers for XML 1.0 (Fifth Edition) §2.8.

#[cfg(verus_only)]
use crate::element_decl::p_cp;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::dtd::ends_doctypedecl_gen;
#[cfg(verus_only)]
use crate::interp::dtd::{doctypedecl_gen, lemma_dtd_gen};
use crate::interp::element_decl::{copy_ends, cp_table_full};
use crate::interp::ends::*;
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::xml_decl::{ends_misc, ends_xml_decl};
use crate::prolog::{DIGIT_0, DIGIT_9, DOT, ONE};
#[cfg(verus_only)]
use crate::prolog::{digit, p_misc, p_prolog, p_version_num, p_version_num_grammar, p_xml_decl};
use vstd::prelude::*;

verus! {

/// Executable check for production [26] `VersionNum`.
pub fn is_version_num(s: &[u32]) -> (r: bool)
    ensures
        r == p_version_num(s@),
{
    if s.len() < 3 || s[0] != ONE || s[1] != DOT {
        return false;
    }
    let mut i: usize = 2;
    while i < s.len()
        invariant
            2 <= i <= s@.len(),
            s@[0] == ONE && s@[1] == DOT,
            forall|j: int| 2 <= j < i ==> DIGIT_0 <= #[trigger] s@[j] && s@[j] <= DIGIT_9,
        decreases s@.len() - i,
    {
        if s[i] < DIGIT_0 || s[i] > DIGIT_9 {
            return false;
        }
        i += 1;
    }
    true
}


/// The hand-written `p_version_num` equals the combinator transcription of production [26].
pub proof fn lemma_version_num_grammar(s: Seq<u32>)
    ensures
        p_version_num(s) == p_version_num_grammar()(s),
{
    reveal_strlit("1.");
    assert(str("1.") =~= seq![ONE, DOT]);
    lemma_cat_lit_left(str("1."), plus(class(digit())), s);
    if s.len() >= 2 {
        let rest = s.subrange(2, s.len() as int);
        lemma_plus_class(digit(), rest);
        assert((s.subrange(0, 2) == seq![ONE, DOT]) == (s[0] == ONE && s[1] == DOT)) by {
            if s[0] == ONE && s[1] == DOT {
                assert(s.subrange(0, 2) =~= seq![ONE, DOT]);
            }
            assert(s.subrange(0, 2)[0] == s[0] && s.subrange(0, 2)[1] == s[1]);
        }
        assert forall|i: int| 2 <= i < s.len() implies rest[i - 2] == s[i] by {}
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] == s[i + 2] by {}
    }
}

// --- [22] prolog ----------------------------------------------------------------------------

/// [22] with the `cp` of the element declarations in its document type declaration as a
/// parameter.
pub open spec fn prolog_gen(cp: Lang) -> Lang {
    cat(opt(p_xml_decl()), cat(star(p_misc()), opt(cat(doctypedecl_gen(cp), star(p_misc())))))
}

/// Ends of `XMLDecl?`.
fn ends_opt_xml_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, opt(p_xml_decl()), r@),
{
    ends_opt(s, k, &ends_xml_decl, Ghost(p_xml_decl()))
}

/// Ends of `Misc*`.
fn ends_star_misc(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, star(p_misc()), r@),
{
    ends_star(s, k, &ends_misc, Ghost(p_misc()))
}

/// Ends of `prolog_gen(cp)`.
pub fn ends_prolog_gen<FC: Fn(&[u32], usize) -> Vec<bool>>(
    s: &[u32],
    k: usize,
    fcp: &FC,
    Ghost(cp): Ghost<Lang>,
) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        ends_fn_at(fcp, s, cp),
    ensures
        is_ends(s@, k as int, prolog_gen(cp), r@),
{
    let gcp: Ghost<Lang> = Ghost(cp);
    let dt = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, gcp@),
        ensures
            is_ends(s@, k as int, cat(doctypedecl_gen(gcp@), star(p_misc())), r@),
        {
            let d = |s: &[u32], k: usize| -> (r: Vec<bool>)
                requires
                    k <= s@.len(),
                    ends_fn_at(fcp, s, gcp@),
                ensures
                    is_ends(s@, k as int, doctypedecl_gen(gcp@), r@),
                { ends_doctypedecl_gen(s, k, fcp, gcp) };
            ends_cat(s, k, &d, &ends_star_misc, Ghost(doctypedecl_gen(gcp@)), Ghost(star(p_misc())))
        };
    let opt_dt = |s: &[u32], k: usize| -> (r: Vec<bool>)
        requires
            k <= s@.len(),
            ends_fn_at(fcp, s, gcp@),
        ensures
            is_ends(s@, k as int, opt(cat(doctypedecl_gen(gcp@), star(p_misc()))), r@),
        { ends_opt(s, k, &dt, Ghost(cat(doctypedecl_gen(gcp@), star(p_misc())))) };
    ends_cat3(
        s,
        k,
        &ends_opt_xml_decl,
        &ends_star_misc,
        &opt_dt,
        Ghost(opt(p_xml_decl())),
        Ghost(star(p_misc())),
        Ghost(opt(cat(doctypedecl_gen(cp), star(p_misc())))),
    )
}

/// Executable check for production [22] `prolog`.
pub fn is_prolog(s: &[u32]) -> (r: bool)
    ensures
        r == p_prolog()(s@),
{
    let t = cp_table_full(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Vec<bool>)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> is_ends(s@, k, p_cp(), #[trigger] t@[k]@),
        ensures
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { copy_ends(&t[k2]) };
    proof {
        lemma_dtd_gen();
    }
    let e = ends_prolog_gen(s, 0, &cp, Ghost(p_cp()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e[s.len()]
}

} // verus!
