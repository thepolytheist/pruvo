//! Ends with a bounded window (decision 0015).
//!
//! An `Ends` is the ends vector of `interp::ends` (`is_ends`), stored as a window: entry `j` is
//! `bits[j - lo]` for `lo <= j < lo + bits.len()` and `false` everywhere else. Its view is the
//! same dense `Seq<bool>` of length `n + 1`, so a checker over `Ends` states the same
//! `is_ends(s@, k, l, r@)` as one over `Vec<bool>`. What changes is the cost: a result with no
//! ends has an empty window, and each combinator here touches only the windows of its operands.

#![allow(clippy::too_many_arguments)]

use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::ends::{
    cat_split, class_fn, ends_fn_at, is_ends, lemma_cat_at, lemma_star_append, lemma_star_last,
};
use vstd::prelude::*;

verus! {

/// Ends of matches from one start position in an input of length `n`, stored as a window.
pub struct Ends {
    pub n: usize,
    pub lo: usize,
    pub bits: Vec<bool>,
}

/// Entry `j` of the window `(lo, bits)`.
pub open spec fn win_at(lo: usize, bits: Seq<bool>, j: int) -> bool {
    lo <= j < lo + bits.len() && bits[j - lo]
}

impl View for Ends {
    type V = Seq<bool>;

    /// The dense ends vector: `n + 1` entries, `false` outside the window.
    open spec fn view(&self) -> Seq<bool> {
        Seq::new((self.n + 1) as nat, |j: int| win_at(self.lo, self.bits@, j))
    }
}

impl Ends {
    /// The window lies within the `n + 1` positions, and `n + 1` fits in a `usize`.
    pub open spec fn wf(&self) -> bool {
        &&& self.n < usize::MAX
        &&& self.lo + self.bits@.len() <= self.n + 1
    }

    /// No ends, in an input of length `n`.
    pub fn empty(n: usize) -> (r: Ends)
        requires
            n < usize::MAX,
        ensures
            r.wf(),
            r.n == n,
            r@.len() == n + 1,
            forall|j: int| 0 <= j < r@.len() ==> !#[trigger] r@[j],
    {
        Ends { n, lo: 0, bits: Vec::new() }
    }

    /// One end, at `j`.
    pub fn single(n: usize, j: usize) -> (r: Ends)
        requires
            j <= n < usize::MAX,
        ensures
            r.wf(),
            r.n == n,
            r@.len() == n + 1,
            forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k] <==> k == j),
    {
        Ends { n, lo: j, bits: vec![true] }
    }

    /// The window's end: one past its last entry.
    pub fn hi(&self) -> (h: usize)
        requires
            self.wf(),
        ensures
            h == self.lo + self.bits@.len(),
    {
        self.lo + self.bits.len()
    }

    /// Entry `j`.
    pub fn get(&self, j: usize) -> (b: bool)
        requires
            j <= self.n,
        ensures
            b == self@[j as int],
    {
        if j >= self.lo && j - self.lo < self.bits.len() {
            self.bits[j - self.lo]
        } else {
            false
        }
    }

    /// The dense vector.
    pub fn to_dense(&self) -> (v: Vec<bool>)
        requires
            self.wf(),
        ensures
            v@ == self@,
    {
        let mut v: Vec<bool> = vec![false; self.n + 1];
        let mut i: usize = 0;
        while i < self.bits.len()
            invariant
                self.wf(),
                v@.len() == self.n + 1,
                i <= self.bits@.len(),
                forall|j: int|
                    0 <= j < v@.len() ==> (#[trigger] v@[j] == (self.lo <= j < self.lo + i && self.bits@[j - self.lo])),
            decreases self.bits@.len() - i,
        {
            v.set(self.lo + i, self.bits[i]);
            i += 1;
        }
        assert(v@ =~= self@);
        v
    }
}

/// The window of a dense vector `v` (of length `n + 1`): from its first `true` to its last.
pub fn from_dense(v: &[bool]) -> (r: Ends)
    requires
        1 <= v@.len(),
    ensures
        r.wf(),
        r.n + 1 == v@.len(),
        r@ == v@,
{
    let n = v.len() - 1;
    let mut lo: usize = 0;
    while lo < v.len() && !v[lo]
        invariant
            lo <= v@.len(),
            forall|j: int| 0 <= j < lo ==> !#[trigger] v@[j],
        decreases v@.len() - lo,
    {
        lo += 1;
    }
    if lo == v.len() {
        let r = Ends::empty(n);
        assert(r@ =~= v@);
        return r;
    }
    let mut hi: usize = v.len();
    while hi > lo + 1 && !v[hi - 1]
        invariant
            lo < hi <= v@.len(),
            forall|j: int| hi <= j < v@.len() ==> !#[trigger] v@[j],
        decreases hi,
    {
        hi -= 1;
    }
    let bits = vstd::slice::slice_to_vec(vstd::slice::slice_subrange(v, lo, hi));
    let r = Ends { n, lo, bits };
    assert(r@ =~= v@);
    r
}

/// The union of two ends of the same input: `r[j] == a[j] || b[j]`, in the window that covers
/// both.
pub fn union(a: &Ends, b: &Ends) -> (r: Ends)
    requires
        a.n == b.n,
        a.wf(),
        b.wf(),
    ensures
        r.wf(),
        r.n == a.n,
        forall|j: int| 0 <= j <= a.n ==> #[trigger] r@[j] == (a@[j] || b@[j]),
{
    if b.bits.is_empty() {
        let r = Ends { n: a.n, lo: a.lo, bits: vstd::slice::slice_to_vec(a.bits.as_slice()) };
        return r;
    }
    if a.bits.is_empty() {
        let r = Ends { n: b.n, lo: b.lo, bits: vstd::slice::slice_to_vec(b.bits.as_slice()) };
        return r;
    }
    let lo = if a.lo < b.lo { a.lo } else { b.lo };
    let ah = a.hi();
    let bh = b.hi();
    let hi = if ah > bh { ah } else { bh };
    let mut bits: Vec<bool> = vec![false; hi - lo];
    let mut i: usize = 0;
    while i < hi - lo
        invariant
            lo <= hi <= a.n + 1,
            lo == (if a.lo < b.lo { a.lo } else { b.lo }),
            a.n == b.n,
            ah == a.lo + a.bits@.len(),
            bh == b.lo + b.bits@.len(),
            hi == (if ah > bh { ah } else { bh }),
            bits@.len() == hi - lo,
            i <= hi - lo,
            forall|k: int| 0 <= k < i ==> #[trigger] bits@[k] == (a@[lo + k] || b@[lo + k]),
        decreases hi - lo - i,
    {
        let x = a.get(lo + i) || b.get(lo + i);
        bits.set(i, x);
        i += 1;
    }
    let r = Ends { n: a.n, lo, bits };
    assert forall|j: int| 0 <= j <= a.n implies #[trigger] r@[j] == (a@[j] || b@[j]) by {
        if !(lo <= j < hi) {
            assert(!a@[j] && !b@[j]);
        }
    }
    r
}

// --- Combinators over windows ---------------------------------------------------------------

/// `f` computes well-formed windowed ends of `l` from any start position in `s` (the windowed
/// `ends_fn_at`).
#[verifier::prophetic]
pub open spec fn wends_fn_at<F: Fn(&[u32], usize) -> Ends>(f: &F, s: &[u32], l: Lang) -> bool {
    &&& forall|k: usize| k <= s@.len() ==> #[trigger] f.requires((s, k))
    &&& forall|k: usize, r: Ends|
        k <= s@.len() && #[trigger] f.ensures((s, k), r) ==> r.wf() && is_ends(s@, k as int, l, r@)
}

/// Ends of `lit(t)`.
pub fn w_lit(s: &[u32], i: usize, t: &[u32]) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, i as int, lit(t@), r@),
{
    let n = s.len();
    let mut ok = t.len() <= n - i;
    let mut q: usize = 0;
    while ok && q < t.len()
        invariant
            i <= n == s@.len(),
            ok ==> t@.len() <= n - i,
            q <= t@.len(),
            ok ==> forall|m: int| 0 <= m < q ==> s@[i + m] == t@[m],
            !ok ==> (t@.len() > n - i || exists|m: int| 0 <= m < q && s@[i + m] != t@[m]),
        decreases t@.len() - q,
    {
        if s[i + q] != t[q] {
            ok = false;
        }
        q += 1;
    }
    let r = if ok { Ends::single(n, i + t.len()) } else { Ends::empty(n) };
    assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (i <= j && lit(t@)(s@.subrange(i as int, j)))) by {
        if ok {
            assert(s@.subrange(i as int, i + t@.len()) =~= t@);
        }
        if i <= j && s@.subrange(i as int, j) == t@ {
            if !ok && t@.len() <= n - i {
                let m = choose|m: int| 0 <= m < q && s@[i + m] != t@[m];
                assert(s@.subrange(i as int, j)[m] == s@[i + m]);
            }
        }
    }
    r
}

/// Ends of `class(p)`, given an executable predicate `c` for `p`.
pub fn w_class<C: Fn(u32) -> bool>(s: &[u32], i: usize, c: &C, Ghost(p): Ghost<spec_fn(u32) -> bool>) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        class_fn(c, p),
    ensures
        r.wf(),
        is_ends(s@, i as int, class(p), r@),
{
    let n = s.len();
    let r = if i < n && c(s[i]) { Ends::single(n, i + 1) } else { Ends::empty(n) };
    assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (i <= j && class(p)(s@.subrange(i as int, j)))) by {
        if j == i + 1 {
            assert(s@.subrange(i as int, j)[0] == s@[i as int]);
        }
    }
    r
}

/// Ends of `alt(a, b)`.
pub fn w_alt<FA: Fn(&[u32], usize) -> Ends, FB: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    fa: &FA,
    fb: &FB,
    Ghost(a): Ghost<Lang>,
    Ghost(b): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
        wends_fn_at(fb, s, b),
    ensures
        r.wf(),
        is_ends(s@, i as int, alt(a, b), r@),
{
    let ra = fa(s, i);
    let rb = fb(s, i);
    union(&ra, &rb)
}

/// Ends of `opt(a)`.
pub fn w_opt<FA: Fn(&[u32], usize) -> Ends>(s: &[u32], i: usize, fa: &FA, Ghost(a): Ghost<Lang>) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
    ensures
        r.wf(),
        is_ends(s@, i as int, opt(a), r@),
{
    let ra = fa(s, i);
    let e = Ends::single(s.len(), i);
    let r = union(&ra, &e);
    assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (i <= j && opt(a)(s@.subrange(i as int, j)))) by {
        if j == i {
            assert(s@.subrange(i as int, j).len() == 0);
        }
    }
    r
}

/// Ends of `minus(a, b)`.
pub fn w_minus<FA: Fn(&[u32], usize) -> Ends, FB: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    fa: &FA,
    fb: &FB,
    Ghost(a): Ghost<Lang>,
    Ghost(b): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
        wends_fn_at(fb, s, b),
    ensures
        r.wf(),
        is_ends(s@, i as int, minus(a, b), r@),
{
    let ra = fa(s, i);
    let rb = fb(s, i);
    let mut bits: Vec<bool> = vec![false; ra.bits.len()];
    let mut q: usize = 0;
    while q < ra.bits.len()
        invariant
            ra.wf(),
            rb.wf(),
            ra.n == rb.n == s@.len(),
            bits@.len() == ra.bits@.len(),
            q <= ra.bits@.len(),
            forall|m: int| 0 <= m < q ==> #[trigger] bits@[m] == (ra.bits@[m] && !rb@[ra.lo + m]),
        decreases ra.bits@.len() - q,
    {
        let x = ra.bits[q] && !rb.get(ra.lo + q);
        bits.set(q, x);
        q += 1;
    }
    let r = Ends { n: ra.n, lo: ra.lo, bits };
    assert forall|j: int| 0 <= j <= s@.len() implies #[trigger] r@[j] == (ra@[j] && !rb@[j]) by {}
    r
}

/// Ends of `cat(a, b)`: `b` from each end of `a`, only within `a`'s window.
pub fn w_cat<FA: Fn(&[u32], usize) -> Ends, FB: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    fa: &FA,
    fb: &FB,
    Ghost(a): Ghost<Lang>,
    Ghost(b): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
        wends_fn_at(fb, s, b),
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(a, b), r@),
{
    let ra = fa(s, i);
    let mut r = Ends::empty(s.len());
    proof {
        assert forall|j: int, m: int| #[trigger] cat_split(a, b, s@, i as int, m, j) && 0 <= j <= s@.len() implies m >= ra.lo by {
            assert(ra@[m]);
        }
    }
    let mut q: usize = 0;
    while q < ra.bits.len()
        invariant
            i <= s@.len() < usize::MAX,
            wends_fn_at(fb, s, b),
            ra.wf(),
            is_ends(s@, i as int, a, ra@),
            q <= ra.bits@.len(),
            r.wf(),
            r.n == s@.len(),
            forall|j: int|
                0 <= j <= s@.len() ==> (#[trigger] r@[j] <==> exists|m: int|
                    m < ra.lo + q && #[trigger] cat_split(a, b, s@, i as int, m, j)),
        decreases ra.bits@.len() - q,
    {
        let k = ra.lo + q;
        proof {
            assert(ra@[k as int] == ra.bits@[q as int]);
        }
        if ra.bits[q] {
            let rb = fb(s, k);
            let ghost r0 = r@;
            r = union(&r, &rb);
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> exists|m: int|
                m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j)) by {
                if r@[j] && !r0[j] {
                    assert(cat_split(a, b, s@, i as int, k as int, j));
                }
                if exists|m: int| m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j) {
                    let m = choose|m: int| m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j);
                    if m < k {
                        assert(r0[j]);
                    }
                }
            }
        } else {
            assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> exists|m: int|
                m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j)) by {
                if exists|m: int| m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j) {
                    let m = choose|m: int| m < k + 1 && #[trigger] cat_split(a, b, s@, i as int, m, j);
                    if m < k {
                    } else {
                        assert(m == k);
                    }
                }
            }
        }
        q += 1;
    }
    assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (i <= j && cat(a, b)(s@.subrange(i as int, j)))) by {
        if i <= j {
            lemma_cat_at(a, b, s@, i as int, j);
            if exists|m: int| #[trigger] cat_split(a, b, s@, i as int, m, j) {
                let m = choose|m: int| #[trigger] cat_split(a, b, s@, i as int, m, j);
                assert(ra@[m]);
                assert(ra.lo <= m < ra.lo + ra.bits@.len());
            }
        }
        if r@[j] {
            let m = choose|m: int| m < ra.lo + q && #[trigger] cat_split(a, b, s@, i as int, m, j);
        }
    }
    r
}

/// Whether the whole of `s` matches `l`, given a windowed ends function for `l`.
pub fn w_matches<F: Fn(&[u32], usize) -> Ends>(s: &[u32], f: &F, Ghost(l): Ghost<Lang>) -> (r: bool)
    requires
        s@.len() < usize::MAX,
        wends_fn_at(f, s, l),
    ensures
        r == l(s@),
{
    let e = f(s, 0);
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e.get(s.len())
}

// --- Adapters between dense and windowed ends ----------------------------------------------

/// The windowed ends of a dense ends function: for a migrated checker calling one that is not.
pub fn w_of_dense<F: Fn(&[u32], usize) -> Vec<bool>>(s: &[u32], k: usize, f: &F, Ghost(l): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        ends_fn_at(f, s, l),
    ensures
        r.wf(),
        is_ends(s@, k as int, l, r@),
{
    let v = f(s, k);
    from_dense(v.as_slice())
}

/// The dense ends of a windowed ends function: for a checker not yet migrated calling one that
/// is.
pub fn dense_of_w<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, f: &F, Ghost(l): Ghost<Lang>) -> (r: Vec<bool>)
    requires
        k <= s@.len() < usize::MAX,
        wends_fn_at(f, s, l),
    ensures
        is_ends(s@, k as int, l, r@),
{
    let e = f(s, k);
    e.to_dense()
}

} // verus!
