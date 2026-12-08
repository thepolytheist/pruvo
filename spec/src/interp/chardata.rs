//! Checker for XML 1.0 (Fifth Edition) §2.4.

#[cfg(verus_only)]
use crate::chardata::*;
#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::chars::is_char;
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
use crate::interp::grammar::contains_exec;
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::wends::{Ends, dense_of_fn};
use vstd::prelude::*;

verus! {

/// Executable check for production [14] `CharData`.
pub fn is_char_data(s: &[u32]) -> (r: bool)
    ensures
        r == p_char_data()(s@),
{
    let cd_end: [u32; 3] = [0x5D, 0x5D, 0x3E];
    proof {
        reveal_strlit("]]>");
        assert(cd_end@ =~= str("]]>"));
        lemma_star_without(not_lt_amp(), str("]]>"), s@);
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> not_lt_amp()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        let c = s[i];
        if !is_char(c) || c == 0x3C || c == 0x26 {
            proof {
                reveal_strlit("]]>");
                lemma_star_without(not_lt_amp(), str("]]>"), s@);
            }
            return false;
        }
        i += 1;
    }
    !contains_exec(s, cd_end.as_slice())
}

// --- Ends of [14] in one scan -----------------------------------------------------------------
//
// [14] is closed under prefixes: a prefix of character data is character data. So the ends
// from a start `k` are every position up to the first character outside `[^<&]` or the end of
// the first `]]>`, found in one forward scan instead of a check of every candidate.

/// `s[k..m]` is character data, in the form of `lemma_star_without`.
pub open spec fn cd_ok(s: Seq<u32>, k: int, m: int) -> bool {
    &&& forall|i: int| k <= i < m ==> not_lt_amp()(#[trigger] s[i])
    &&& !contains(s.subrange(k, m), str("]]>"))
}

/// `t` occurs in `x + [c]` exactly when it occurs in `x` or ends at the new character.
proof fn lemma_contains_push(x: Seq<u32>, c: u32, t: Seq<u32>)
    requires
        t.len() > 0,
    ensures
        contains(x.push(c), t) == (contains(x, t) || (t.len() <= x.len() + 1 && x.push(c).subrange(
            x.len() + 1 - t.len(),
            x.len() + 1 as int,
        ) == t)),
{
    let y = x.push(c);
    if contains(y, t) {
        let i = choose|i: int|
            0 <= i && i + t.len() <= y.len() && #[trigger] y.subrange(i, i + t.len()) == t;
        if i + t.len() <= x.len() {
            assert(x.subrange(i, i + t.len()) =~= y.subrange(i, i + t.len()));
        }
    }
    if contains(x, t) {
        let i = choose|i: int|
            0 <= i && i + t.len() <= x.len() && #[trigger] x.subrange(i, i + t.len()) == t;
        assert(y.subrange(i, i + t.len()) =~= x.subrange(i, i + t.len()));
    }
    if t.len() <= x.len() + 1 && y.subrange(x.len() + 1 - t.len(), x.len() + 1 as int) == t {
        let i = x.len() + 1 - t.len();
        assert(y.subrange(i, i + t.len()) == t);
    }
}

/// An occurrence of `t` in `s[k..j]` is one in `s[k..m]` for every `m >= j`.
proof fn lemma_contains_extend(s: Seq<u32>, k: int, j: int, m: int, t: Seq<u32>)
    requires
        0 <= k <= j <= m <= s.len(),
        contains(s.subrange(k, j), t),
    ensures
        contains(s.subrange(k, m), t),
{
    let x = s.subrange(k, j);
    let y = s.subrange(k, m);
    let i = choose|i: int| 0 <= i && i + t.len() <= x.len() && #[trigger] x.subrange(i, i + t.len()) == t;
    assert(y.subrange(i, i + t.len()) =~= x.subrange(i, i + t.len()));
}

/// One scan step: `s[j]` is in `[^<&]` and does not complete a `]]>` that starts at or
/// after `k`.
fn char_data_step(s: &[u32], k: usize, j: usize) -> (r: bool)
    requires
        k <= j < s@.len(),
    ensures
        r == (not_lt_amp()(s@[j as int]) && !(j >= k + 2 && s@[j - 2] == 0x5Du32 && s@[j - 1]
            == 0x5Du32 && s@[j as int] == 0x3Eu32)),
{
    let c = s[j];
    if !(is_char(c) && c != 0x3C && c != 0x26) {
        return false;
    }
    !(j - k >= 2 && s[j - 2] == 0x5D && s[j - 1] == 0x5D && c == 0x3E)
}

/// Ends of [14] `CharData` (the windowed scan, widened).
pub fn ends_char_data(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_char_data(), r@),
{
    dense_of_fn(s, k, &w_char_data, Ghost(p_char_data()))
}

/// Windowed ends of [14] `CharData`, in one forward scan from `k`: the window from `k` to
/// where the scan stops, all of it ends.
pub fn w_char_data(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_char_data(), r@),
{
    let ghost t = str("]]>");
    proof {
        reveal_strlit("]]>");
        assert(t.len() == 3 && t[0] == 0x5Du32 && t[1] == 0x5Du32 && t[2] == 0x3Eu32);
        assert(!contains(s@.subrange(k as int, k as int), t));
    }
    let mut j: usize = k;
    while j < s.len() && char_data_step(s, k, j)
        invariant
            k <= j <= s@.len(),
            t == str("]]>"),
            t.len() == 3 && t[0] == 0x5Du32 && t[1] == 0x5Du32 && t[2] == 0x3Eu32,
            cd_ok(s@, k as int, j as int),
        decreases s@.len() - j,
    {
        proof {
            let x = s@.subrange(k as int, j as int);
            assert(s@.subrange(k as int, j + 1) =~= x.push(s@[j as int]));
            lemma_contains_push(x, s@[j as int], t);
            if t.len() <= x.len() + 1 {
                let y = x.push(s@[j as int]);
                let sfx = y.subrange(x.len() + 1 - 3, x.len() + 1 as int);
                assert(sfx[0] == s@[j - 2] && sfx[1] == s@[j - 1] && sfx[2] == s@[j as int]);
                if sfx == t {
                    assert(sfx[0] == t[0] && sfx[1] == t[1] && sfx[2] == t[2]);
                }
            }
        }
        j += 1;
    }
    let r = Ends { n: s.len(), lo: k, bits: vec![true; j - k + 1] };
    proof {
        assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> k <= m <= j) by {
            if k <= m <= j {
                assert(r.bits@[m - k]);
            }
        }
        assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (k <= m
            && p_char_data()(s@.subrange(k as int, m)))) by {
            if k <= m {
                let x = s@.subrange(k as int, m);
                lemma_star_without(not_lt_amp(), t, x);
                assert(forall|i: int| 0 <= i < x.len() ==> x[i] == s@[k + i]);
                if m <= j {
                    if contains(x, t) {
                        lemma_contains_extend(s@, k as int, m, j as int, t);
                    }
                    assert forall|i: int| 0 <= i < x.len() implies not_lt_amp()(#[trigger] x[i]) by {
                        assert(x[i] == s@[k + i]);
                    }
                } else {
                    // The scan stopped at j < m: s[j] is outside the class, or ends a `]]>`.
                    if !not_lt_amp()(s@[j as int]) {
                        assert(x[j - k] == s@[j as int]);
                    } else {
                        let w = j - 2 - k;
                        assert(x.subrange(w, w + 3) =~= seq![s@[j - 2], s@[j - 1], s@[j as int]]);
                        assert(x.subrange(w, w + 3) =~= t);
                    }
                }
            }
        }
    }
    r
}

} // verus!
