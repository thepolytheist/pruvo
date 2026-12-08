//! Checkers for XML 1.0 (Fifth Edition) §2.7.

#[cfg(verus_only)]
use crate::cdata::*;
#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::chars::is_char;
#[cfg(verus_only)]
use crate::interp::ends::{is_ends, lemma_starts_with_lit};
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::grammar::{contains_exec, has_prefix, has_suffix};
use crate::interp::wends::{Ends, dense_of_fn, w_whole_from};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Executable check for production [19] `CDStart`.
pub fn is_cd_start(s: &[u32]) -> (r: bool)
    ensures
        r == p_cd_start()(s@),
{
    let t: [u32; 9] = [0x3C, 0x21, 0x5B, 0x43, 0x44, 0x41, 0x54, 0x41, 0x5B];
    proof {
        reveal_strlit("<![CDATA[");
        assert(t@ =~= str("<![CDATA["));
    }
    let r = s.len() == 9 && has_prefix(s, t.as_slice());
    proof {
        if s@.len() == 9 {
            assert(s@.subrange(0, 9) =~= s@);
        }
    }
    r
}

/// Executable check for production [21] `CDEnd`.
pub fn is_cd_end(s: &[u32]) -> (r: bool)
    ensures
        r == p_cd_end()(s@),
{
    let t: [u32; 3] = [0x5D, 0x5D, 0x3E];
    proof {
        reveal_strlit("]]>");
        assert(t@ =~= str("]]>"));
    }
    let r = s.len() == 3 && has_prefix(s, t.as_slice());
    proof {
        if s@.len() == 3 {
            assert(s@.subrange(0, 3) =~= s@);
        }
    }
    r
}

/// Executable check for production [20] `CData`.
pub fn is_cdata(s: &[u32]) -> (r: bool)
    ensures
        r == p_cdata()(s@),
{
    let cd_end: [u32; 3] = [0x5D, 0x5D, 0x3E];
    proof {
        reveal_strlit("]]>");
        assert(cd_end@ =~= str("]]>"));
        lemma_star_without(any_char(), str("]]>"), s@);
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> any_char()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        if !is_char(s[i]) {
            proof {
                reveal_strlit("]]>");
                lemma_star_without(any_char(), str("]]>"), s@);
            }
            return false;
        }
        i += 1;
    }
    !contains_exec(s, cd_end.as_slice())
}

/// Executable check for production [18] `CDSect`.
pub fn is_cd_sect(s: &[u32]) -> (r: bool)
    ensures
        r == p_cd_sect()(s@),
{
    let open: [u32; 9] = [0x3C, 0x21, 0x5B, 0x43, 0x44, 0x41, 0x54, 0x41, 0x5B];
    let close: [u32; 3] = [0x5D, 0x5D, 0x3E];
    proof {
        reveal_strlit("<![CDATA[");
        reveal_strlit("]]>");
        assert(open@ =~= str("<![CDATA["));
        assert(close@ =~= str("]]>"));
        lemma_delimited(str("<![CDATA["), p_cdata(), str("]]>"), s@);
    }
    if s.len() < 12 || !has_prefix(s, open.as_slice()) || !has_suffix(s, close.as_slice()) {
        return false;
    }
    is_cdata(slice_subrange(s, 9, s.len() - 3))
}

/// Ends of [18] `CDSect`.
pub fn ends_cd_sect(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_cd_sect(), r@),
{
    dense_of_fn(s, k, &w_cd_sect, Ghost(p_cd_sect()))
}

/// Windowed ends of [18] `CDSect`: prefixes are tried only from a `<`.
pub fn w_cd_sect(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_cd_sect(), r@),
{
    proof {
        reveal_strlit("<![CDATA[");
        lemma_starts_with_lit(str("<![CDATA["), cat(p_cdata(), p_cd_end()));
    }
    w_whole_from(s, k, &is_cd_sect, Ghost(p_cd_sect()), 0x3C)
}

} // verus!
