//! Checkers for XML 1.0 (Fifth Edition) §2.6.

#[cfg(verus_only)]
use crate::cdata::any_char;
#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::common::{p_s, space};
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::chars::is_char;
use crate::interp::common::is_space;
#[cfg(verus_only)]
use crate::interp::ends::{is_ends, lemma_starts_with_lit};
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::grammar::{contains_exec, has_prefix, has_suffix};
use crate::interp::names::is_name;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::wends::{Ends, dense_of_fn, w_whole_from};
#[cfg(verus_only)]
use crate::names::{p_name, p_name_grammar};
#[cfg(verus_only)]
use crate::pi::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Plain reading of `xml_any_case`: exactly three characters spelling `xml` in any case.
pub open spec fn is_xml_any_case(t: Seq<u32>) -> bool {
    &&& t.len() == 3
    &&& t[0] == 0x58 || t[0] == 0x78  // X x
    &&& t[1] == 0x4D || t[1] == 0x6D  // M m
    &&& t[2] == 0x4C || t[2] == 0x6C  // L l
}

pub proof fn lemma_xml_any_case(t: Seq<u32>)
    ensures
        xml_any_case()(t) == is_xml_any_case(t),
{
    reveal_strlit("X");
    reveal_strlit("x");
    reveal_strlit("M");
    reveal_strlit("m");
    reveal_strlit("L");
    reveal_strlit("l");
    assert(str("X") =~= seq![0x58u32]);
    assert(str("x") =~= seq![0x78u32]);
    assert(str("M") =~= seq![0x4Du32]);
    assert(str("m") =~= seq![0x6Du32]);
    assert(str("L") =~= seq![0x4Cu32]);
    assert(str("l") =~= seq![0x6Cu32]);
    lemma_alt_lits_class(0x58, 0x78);
    lemma_alt_lits_class(0x4D, 0x6D);
    lemma_alt_lits_class(0x4C, 0x6C);
    let cx = |c: u32| c == 0x58 || c == 0x78;
    let cm = |c: u32| c == 0x4D || c == 0x6D;
    let cl = |c: u32| c == 0x4C || c == 0x6C;
    lemma_cat_class_left(cx, cat(class(cm), class(cl)), t);
    if t.len() >= 1 {
        let t1 = t.subrange(1, t.len() as int);
        lemma_cat_class_left(cm, class(cl), t1);
        if t1.len() >= 1 {
            let t2 = t1.subrange(1, t1.len() as int);
            assert(t1[0] == t[1]);
            if t2.len() == 1 {
                assert(t2[0] == t[2]);
            }
        }
    }
}

/// A `Name` never contains whitespace, so neither does a `PITarget`.
pub(crate) proof fn lemma_name_has_no_space(t: Seq<u32>)
    requires
        p_name(t),
    ensures
        forall|j: int| 0 <= j < t.len() ==> !space()(#[trigger] t[j]),
{
    assert forall|j: int| 0 <= j < t.len() implies !space()(#[trigger] t[j]) by {
        if j > 0 {
            assert(crate::names::p_name_char(t[j]));
        }
    }
}

/// `pi_content` means: every character is a `Char`, and `?>` does not occur.
pub(crate) proof fn lemma_pi_content(x: Seq<u32>)
    ensures
        pi_content()(x) == ((forall|i: int| 0 <= i < x.len() ==> p_char(#[trigger] x[i]))
            && !contains(x, str("?>"))),
{
    reveal_strlit("?>");
    assert(str("?>") =~= seq![0x3Fu32, 0x3E]);
    lemma_star_without(any_char(), str("?>"), x);
}

/// `S (Char* - (Char* '?>' Char*))`: the leading whitespace can always be split after its
/// first character, because whitespace is a `Char` and is never part of `?>`.
pub(crate) proof fn lemma_s_then_content(r: Seq<u32>)
    ensures
        cat(p_s(), pi_content())(r) == (r.len() >= 1 && space()(r[0]) && pi_content()(
            r.subrange(1, r.len() as int),
        )),
{
    reveal_strlit("?>");
    assert(str("?>") =~= seq![0x3Fu32, 0x3E]);
    if r.len() >= 1 {
        let tail = r.subrange(1, r.len() as int);
        lemma_pi_content(tail);
        lemma_plus_class(space(), r.subrange(0, 1));
        assert(r.subrange(0, 1)[0] == r[0]);
        if cat(p_s(), pi_content())(r) {
            let i = choose|i: int|
                0 <= i <= r.len() && p_s()(r.subrange(0, i)) && pi_content()(
                    r.subrange(i, r.len() as int),
                );
            let sp = r.subrange(0, i);
            let rest = r.subrange(i, r.len() as int);
            lemma_plus_class(space(), sp);
            lemma_pi_content(rest);
            assert(sp[0] == r[0]);
            assert forall|j: int| 0 <= j < tail.len() implies p_char(#[trigger] tail[j]) by {
                if j + 1 < i {
                    assert(tail[j] == sp[j + 1]);
                    assert(space()(sp[j + 1]));
                } else {
                    assert(tail[j] == rest[j + 1 - i]);
                }
            }
            if contains(tail, str("?>")) {
                let k = choose|k: int|
                    0 <= k && k + 2 <= tail.len() && #[trigger] tail.subrange(k, k + 2) == str(
                        "?>",
                    );
                assert(tail.subrange(k, k + 2)[0] == tail[k]);
                assert(tail.subrange(k, k + 2)[1] == tail[k + 1]);
                if k + 1 < i {
                    assert(tail[k] == sp[k + 1]);
                    assert(space()(sp[k + 1]));
                } else {
                    let k2 = k + 1 - i;
                    assert(rest.subrange(k2, k2 + 2) =~= tail.subrange(k, k + 2));
                    assert(contains(rest, str("?>")));
                }
            }
        }
        if space()(r[0]) && pi_content()(tail) {
            assert(p_s()(r.subrange(0, 1)));
        }
    } else {
        assert forall|i: int| 0 <= i <= r.len() implies !p_s()(r.subrange(0, i)) by {
            lemma_plus_class(space(), r.subrange(0, i));
        }
    }
}

/// Every way of reading `m` (the text between `<?` and `?>`) as
/// `PITarget (S (Char* - (Char* '?>' Char*)))?` ends the target at `k`, the first
/// whitespace character (or the end).
proof fn lemma_pi_middle(m: Seq<u32>, k: int)
    requires
        0 <= k <= m.len(),
        forall|j: int| 0 <= j < k ==> !space()(#[trigger] m[j]),
        k < m.len() ==> space()(m[k]),
    ensures
        cat(p_pi_target(), opt(cat(p_s(), pi_content())))(m) == (p_pi_target()(m.subrange(0, k))
            && (k == m.len() || pi_content()(m.subrange(k + 1, m.len() as int)))),
{
    let tgt = m.subrange(0, k);
    let rest = m.subrange(k, m.len() as int);
    lemma_s_then_content(rest);
    if k < m.len() {
        assert(rest[0] == m[k]);
        assert(rest.subrange(1, rest.len() as int) =~= m.subrange(k + 1, m.len() as int));
    }
    if cat(p_pi_target(), opt(cat(p_s(), pi_content())))(m) {
        let i = choose|i: int|
            0 <= i <= m.len() && p_pi_target()(m.subrange(0, i)) && opt(cat(p_s(), pi_content()))(
                m.subrange(i, m.len() as int),
            );
        let t = m.subrange(0, i);
        let r = m.subrange(i, m.len() as int);
        lemma_name_grammar(t);
        lemma_name_has_no_space(t);
        lemma_s_then_content(r);
        // The target ends exactly at the first whitespace.
        if i < k {
            assert(r.len() > 0);
            assert(r[0] == m[i]);
        }
        if k < i {
            assert(t[k] == m[k]);
        }
        assert(i == k);
    }
    if p_pi_target()(tgt) && (k == m.len() || pi_content()(m.subrange(k + 1, m.len() as int))) {
        if k == m.len() {
            assert(rest.len() == 0);
        }
        assert(opt(cat(p_s(), pi_content()))(rest));
    }
}

/// Executable check for production [17] `PITarget`.
pub fn is_pi_target(s: &[u32]) -> (r: bool)
    ensures
        r == p_pi_target()(s@),
{
    proof {
        lemma_name_grammar(s@);
        lemma_xml_any_case(s@);
    }
    let xml = s.len() == 3 && (s[0] == 0x58 || s[0] == 0x78) && (s[1] == 0x4D || s[1] == 0x6D)
        && (s[2] == 0x4C || s[2] == 0x6C);
    is_name(s) && !xml
}

/// Executable check of `pi_content`.
pub fn is_pi_content(s: &[u32]) -> (r: bool)
    ensures
        r == pi_content()(s@),
{
    let pi_end: [u32; 2] = [0x3F, 0x3E];
    proof {
        reveal_strlit("?>");
        assert(pi_end@ =~= str("?>"));
        lemma_pi_content(s@);
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> p_char(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        if !is_char(s[i]) {
            proof {
                lemma_pi_content(s@);
            }
            return false;
        }
        i += 1;
    }
    !contains_exec(s, pi_end.as_slice())
}

/// Executable check for production [16] `PI`.
pub fn is_pi(s: &[u32]) -> (r: bool)
    ensures
        r == p_pi()(s@),
{
    let open: [u32; 2] = [0x3C, 0x3F];
    let close: [u32; 2] = [0x3F, 0x3E];
    proof {
        reveal_strlit("<?");
        reveal_strlit("?>");
        assert(open@ =~= str("<?"));
        assert(close@ =~= str("?>"));
        lemma_delimited(
            str("<?"),
            cat(p_pi_target(), opt(cat(p_s(), pi_content()))),
            str("?>"),
            s@,
        );
    }
    if s.len() < 4 || !has_prefix(s, open.as_slice()) || !has_suffix(s, close.as_slice()) {
        return false;
    }
    let m = slice_subrange(s, 2, s.len() - 2);
    // The target ends at the first whitespace character.
    let mut k: usize = 0;
    while k < m.len() && !is_space(m[k])
        invariant
            0 <= k <= m@.len(),
            forall|j: int| 0 <= j < k ==> !space()(#[trigger] m@[j]),
        decreases m@.len() - k,
    {
        k += 1;
    }
    proof {
        lemma_pi_middle(m@, k as int);
    }
    if !is_pi_target(slice_subrange(m, 0, k)) {
        return false;
    }
    k == m.len() || is_pi_content(slice_subrange(m, k + 1, m.len()))
}

/// Ends of [16] `PI`.
pub fn ends_pi(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_pi(), r@),
{
    dense_of_fn(s, k, &w_pi, Ghost(p_pi()))
}

/// Windowed ends of [16] `PI`.
pub fn w_pi(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_pi(), r@),
{
    proof {
        reveal_strlit("<?");
        lemma_starts_with_lit(str("<?"), cat(cat(p_pi_target(), opt(cat(p_s(), pi_content()))), lit(str("?>"))));
    }
    w_whole_from(s, k, &is_pi, Ghost(p_pi()), 0x3C)
}

} // verus!
