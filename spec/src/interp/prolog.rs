//! Checkers for XML 1.0 (Fifth Edition) §2.8.

#[cfg(verus_only)]
use crate::element_decl::p_cp;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::dtd::w_doctypedecl_gen;
#[cfg(verus_only)]
use crate::interp::dtd::{doctypedecl_gen, lemma_dtd_gen};
use crate::interp::element_decl::cp_wtable;
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
use crate::interp::entities::{w_opt_xml_decl, w_star_misc};
#[cfg(verus_only)]
use crate::interp::grammar::*;
#[cfg(verus_only)]
use crate::interp::wends::wends_fn_at;
use crate::interp::wends::{Ends, w_cat, w_cat3, w_opt};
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

/// Windowed ends of `prolog_gen(cp)`.
pub fn w_prolog_gen<FC: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    k: usize,
    fcp: &FC,
    Ghost(cp): Ghost<Lang>,
) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(fcp, s, cp),
    ensures
        r.wf(),
        is_ends(s@, k as int, prolog_gen(cp), r@),
{
    let gcp: Ghost<Lang> = Ghost(cp);
    let dt = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, gcp@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(doctypedecl_gen(gcp@), star(p_misc())), r@),
        {
            let d = |s: &[u32], k: usize| -> (r: Ends)
                requires
                    k <= s@.len() < usize::MAX,
                    wends_fn_at(fcp, s, gcp@),
                ensures
                    r.wf(),
                    is_ends(s@, k as int, doctypedecl_gen(gcp@), r@),
                { w_doctypedecl_gen(s, k, fcp, gcp) };
            w_cat(s, k, &d, &w_star_misc, Ghost(doctypedecl_gen(gcp@)), Ghost(star(p_misc())))
        };
    let opt_dt = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fcp, s, gcp@),
        ensures
            r.wf(),
            is_ends(s@, k as int, opt(cat(doctypedecl_gen(gcp@), star(p_misc()))), r@),
        { w_opt(s, k, &dt, Ghost(cat(doctypedecl_gen(gcp@), star(p_misc())))) };
    w_cat3(
        s,
        k,
        &w_opt_xml_decl,
        &w_star_misc,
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
    let t = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, p_cp(), t@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { t[k2].copy() };
    proof {
        lemma_dtd_gen();
    }
    let e = w_prolog_gen(s, 0, &cp, Ghost(p_cp()));
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e.get(s.len())
}

} // verus!
