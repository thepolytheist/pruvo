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
use crate::interp::ends::no_ends;
#[cfg(verus_only)]
use crate::interp::ends::{
    cat_split, class_fn, ends_fn_at, is_ends, lemma_cat_at, lemma_star_append, lemma_star_last,
    starts_with, whole_fn,
};
#[cfg(verus_only)]
use crate::interp::grammar::{avoids, free_of, lemma_plus_class, lemma_star_class};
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

    /// A copy.
    pub fn copy(&self) -> (r: Ends)
        ensures
            r.n == self.n,
            r.lo == self.lo,
            r.bits@ == self.bits@,
            r@ == self@,
    {
        Ends { n: self.n, lo: self.lo, bits: vstd::slice::slice_to_vec(self.bits.as_slice()) }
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

/// The same ends in a window that starts further left, at `lo`: `r.lo - lo` `false` entries,
/// then `e.bits`.
pub fn widen_left(e: &Ends, lo: usize) -> (r: Ends)
    requires
        e.wf(),
        lo <= e.lo,
    ensures
        r.wf(),
        r.n == e.n,
        r.lo == lo,
        r.bits@.len() == e.lo - lo + e.bits@.len(),
        r@ == e@,
{
    let pad = e.lo - lo;
    let mut bits: Vec<bool> = Vec::with_capacity(pad + e.bits.len());
    let mut i: usize = 0;
    while i < pad
        invariant
            i <= pad,
            bits@.len() == i,
            forall|q: int| 0 <= q < i ==> !#[trigger] bits@[q],
        decreases pad - i,
    {
        bits.push(false);
        i += 1;
    }
    let mut k: usize = 0;
    while k < e.bits.len()
        invariant
            e.wf(),
            pad == e.lo - lo,
            k <= e.bits@.len(),
            bits@.len() == pad + k,
            forall|q: int| 0 <= q < pad ==> !#[trigger] bits@[q],
            forall|q: int| 0 <= q < k ==> #[trigger] bits@[pad + q] == e.bits@[q],
        decreases e.bits@.len() - k,
    {
        let b = e.bits[k];
        bits.push(b);
        k += 1;
    }
    let r = Ends { n: e.n, lo, bits };
    assert(r@ =~= e@) by {
        assert forall|j: int| 0 <= j < r@.len() implies r@[j] == e@[j] by {
            if e.lo <= j < e.lo + e.bits@.len() {
                assert(r.bits@[pad + (j - e.lo)] == e.bits@[j - e.lo]);
            }
        }
    }
    r
}

/// `r := r | x`, in place: only `x`'s window is visited. The window of `r` grows to the right by
/// pushing. When `x` has a true end left of it, the window is first widened to the left by at
/// least its own width, so the widenings over a run of merges cost linear time in total.
pub fn merge_into(r: &mut Ends, x: &Ends)
    requires
        old(r).wf(),
        x.wf(),
        old(r).n == x.n,
    ensures
        final(r).wf(),
        final(r).n == x.n,
        forall|j: int| 0 <= j <= x.n ==> #[trigger] final(r)@[j] == (old(r)@[j] || x@[j]),
{
    if x.bits.is_empty() {
        return;
    }
    if r.bits.is_empty() {
        let u = union(r, x);
        *r = u;
        return;
    }
    // Entries of `x` left of `r`'s window: only a `true` among them needs a rebuild.
    let ghost r_init = r@;
    let mut q0: usize = 0;
    if x.lo < r.lo {
        while q0 < x.bits.len() && x.lo + q0 < r.lo && !x.bits[q0]
            invariant
                x.wf(),
                r.wf(),
                r.n == x.n,
                r@ == r_init,
                r_init == old(r)@,
                x.lo < r.lo,
                q0 <= x.bits@.len(),
                x.lo + q0 <= r.lo,
                forall|m: int| 0 <= m < q0 ==> !#[trigger] x.bits@[m],
            decreases x.bits@.len() - q0,
        {
            q0 += 1;
        }
        if q0 == x.bits.len() {
            assert forall|j: int| 0 <= j <= x.n implies #[trigger] r@[j] == (old(r)@[j] || x@[j]) by {
                if x.lo <= j < x.lo + x.bits@.len() {
                    assert(!x.bits@[j - x.lo]);
                }
            }
            return;
        }
        if x.lo + q0 < r.lo {
            // A true end left of the window: widen it to cover that end and at least double.
            let w = r.bits.len();
            let d = r.lo.saturating_sub(w);
            let nlo = if x.lo + q0 < d {
                x.lo + q0
            } else {
                d
            };
            let u = widen_left(r, nlo);
            *r = u;
        }
    }
    let ghost r0 = r@;
    let xh = x.hi();
    while r.lo + r.bits.len() < xh
        invariant
            r.wf(),
            r.n == x.n,
            x.wf(),
            x.lo + q0 >= r.lo,
            q0 < x.bits@.len(),
            forall|m: int| 0 <= m < q0 ==> !#[trigger] x.bits@[m],
            xh == x.lo + x.bits@.len(),
            xh <= x.n + 1,
            r@ == r0,
        decreases xh - (r.lo + r.bits@.len()),
    {
        let ghost b0 = r.bits@;
        r.bits.push(false);
        proof {
            assert(r@ =~= r0) by {
                assert forall|j: int| 0 <= j < r@.len() implies r@[j] == r0[j] by {
                    if r.lo <= j < r.lo + b0.len() {
                        assert(r.bits@[j - r.lo] == b0[j - r.lo]);
                    }
                }
            }
        }
    }
    proof {
        assert forall|j: int| 0 <= j <= x.n implies #[trigger] r@[j] == (r0[j] || (x.lo <= j < x.lo + q0 && x.bits@[j - x.lo])) by {
            if x.lo <= j < x.lo + q0 {
                assert(!x.bits@[j - x.lo]);
            }
        }
    }
    let mut q: usize = q0;
    while q < x.bits.len()
        invariant
            r.wf(),
            r.n == x.n,
            x.wf(),
            x.lo + q0 >= r.lo,
            q0 <= q,
            forall|m: int| 0 <= m < q0 ==> !#[trigger] x.bits@[m],
            x.lo + x.bits@.len() <= r.lo + r.bits@.len(),
            q <= x.bits@.len(),
            forall|j: int| 0 <= j <= x.n ==> #[trigger] r@[j] == (r0[j] || (x.lo <= j < x.lo + q && x.bits@[j - x.lo])),
        decreases x.bits@.len() - q,
    {
        let ghost v0 = r@;
        let ghost b0 = r.bits@;
        if x.bits[q] {
            let idx = x.lo + q - r.lo;
            r.bits.set(idx, true);
            proof {
                assert forall|j: int| 0 <= j <= x.n implies #[trigger] r@[j] == (v0[j] || j == x.lo + q) by {
                    if r.lo <= j < r.lo + r.bits@.len() && j != x.lo + q {
                        assert(r.bits@[j - r.lo] == b0[j - r.lo]);
                    }
                }
            }
        }
        proof {
            assert forall|j: int| 0 <= j <= x.n implies #[trigger] r@[j] == (r0[j] || (x.lo <= j < x.lo + q + 1 && x.bits@[j - x.lo])) by {
                if j == x.lo + q {
                    assert(x.bits@[j - x.lo] == x.bits@[q as int]);
                }
            }
        }
        q += 1;
    }
    proof {
        assert forall|j: int| 0 <= j <= x.n implies #[trigger] r@[j] == (r0[j] || x@[j]) by {}
    }
}

/// The same ends in the smallest window: from the first `true` to the last, empty if none.
pub fn trim(e: Ends) -> (r: Ends)
    requires
        e.wf(),
    ensures
        r.wf(),
        r.n == e.n,
        r@ == e@,
{
    let mut a: usize = 0;
    while a < e.bits.len() && !e.bits[a]
        invariant
            a <= e.bits@.len(),
            forall|q: int| 0 <= q < a ==> !#[trigger] e.bits@[q],
        decreases e.bits@.len() - a,
    {
        a += 1;
    }
    if a == e.bits.len() {
        let r = Ends::empty(e.n);
        assert(r@ =~= e@);
        return r;
    }
    let mut b: usize = e.bits.len();
    while b > a + 1 && !e.bits[b - 1]
        invariant
            a < b <= e.bits@.len(),
            forall|q: int| b <= q < e.bits@.len() ==> !#[trigger] e.bits@[q],
        decreases b,
    {
        b -= 1;
    }
    if a == 0 && b == e.bits.len() {
        return e;
    }
    let bits = vstd::slice::slice_to_vec(vstd::slice::slice_subrange(e.bits.as_slice(), a, b));
    let r = Ends { n: e.n, lo: e.lo + a, bits };
    assert(r@ =~= e@);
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
    let r0 = Ends { n: ra.n, lo: ra.lo, bits };
    assert forall|j: int| 0 <= j <= s@.len() implies #[trigger] r0@[j] == (ra@[j] && !rb@[j]) by {}
    trim(r0)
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
            merge_into(&mut r, &rb);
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

/// Completeness of `w_star` once its scan has passed the window: every match of `A*` from `i`
/// is in `r`, by induction on its end, through its last piece.
proof fn lemma_star_complete(a: Lang, s: Seq<u32>, i: int, k: int, r: Seq<bool>, j: int)
    requires
        0 <= i <= j <= s.len(),
        r.len() == s.len() + 1,
        r[i],
        forall|q: int| 0 <= q <= s.len() && #[trigger] r[q] ==> q < k,
        forall|q: int| i <= q < k && in_star(a, s.subrange(i, q)) ==> #[trigger] r[q],
        forall|m: int, q: int| i <= m < k && r[m] && m < q <= s.len() && #[trigger] a(s.subrange(m, q)) ==> r[q],
        in_star(a, s.subrange(i, j)),
    ensures
        r[j],
    decreases j,
{
    if j > i {
        let x = s.subrange(i, j);
        let m0 = lemma_star_last(a, x);
        let m = i + m0;
        assert(x.subrange(0, m0) =~= s.subrange(i, m));
        assert(x.subrange(m0, x.len() as int) =~= s.subrange(m, j));
        lemma_star_complete(a, s, i, k, r, m);
        assert(a(s.subrange(m, j)));
    }
}

/// Ends of `star(a)`: the scan stops at the end of the window, which grows with each end found.
pub fn w_star<FA: Fn(&[u32], usize) -> Ends>(s: &[u32], i: usize, fa: &FA, Ghost(a): Ghost<Lang>) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
    ensures
        r.wf(),
        is_ends(s@, i as int, star(a), r@),
{
    let mut r = Ends::single(s.len(), i);
    assert(in_star(a, s@.subrange(i as int, i as int)));
    let mut k: usize = i;
    while k < r.hi()
        invariant
            wends_fn_at(fa, s, a),
            i <= k <= s@.len() + 1,
            s@.len() < usize::MAX,
            r.wf(),
            r.n == s@.len(),
            r@[i as int],
            forall|j: int| 0 <= j <= s@.len() && #[trigger] r@[j] ==> i <= j && in_star(a, s@.subrange(i as int, j)),
            forall|j: int| i <= j < k && in_star(a, s@.subrange(i as int, j)) ==> #[trigger] r@[j],
            forall|m: int, j: int| i <= m < k && r@[m] && m < j <= s@.len() && #[trigger] a(s@.subrange(m, j)) ==> r@[j],
        decreases s@.len() + 1 - k,
    {
        proof {
            if k > i && in_star(a, s@.subrange(i as int, k as int)) {
                let x = s@.subrange(i as int, k as int);
                let m0 = lemma_star_last(a, x);
                let m = i + m0;
                assert(x.subrange(0, m0) =~= s@.subrange(i as int, m));
                assert(x.subrange(m0, x.len() as int) =~= s@.subrange(m, k as int));
                assert(r@[m]);
                assert(a(s@.subrange(m, k as int)));
            }
        }
        if r.get(k) {
            let ra = fa(s, k);
            let ghost r0 = r@;
            merge_into(&mut r, &ra);
            proof {
                assert forall|j: int| 0 <= j <= s@.len() && #[trigger] r@[j] implies i <= j && in_star(a, s@.subrange(i as int, j)) by {
                    if !r0[j] {
                        assert(ra@[j]);
                        if j > k {
                            let x = s@.subrange(i as int, k as int);
                            let y = s@.subrange(k as int, j);
                            lemma_star_append(a, x, y);
                            assert(x + y =~= s@.subrange(i as int, j));
                        }
                    }
                }
                assert forall|m: int, j: int| i <= m < k + 1 && r@[m] && m < j <= s@.len() && #[trigger] a(s@.subrange(m, j)) implies r@[j] by {
                    if m == k {
                        assert(ra@[j]);
                    } else {
                        assert(r0[m]);
                    }
                }
            }
        } else {
            proof {
                assert forall|m: int, j: int| i <= m < k + 1 && r@[m] && m < j <= s@.len() && #[trigger] a(s@.subrange(m, j)) implies r@[j] by {
                    if m == k {
                        assert(!r@[k as int]);
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|q: int| 0 <= q <= s@.len() && #[trigger] r@[q] implies q < k by {}
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (i <= j && star(a)(s@.subrange(i as int, j)))) by {
            if i <= j && in_star(a, s@.subrange(i as int, j)) {
                lemma_star_complete(a, s@, i as int, k as int, r@, j);
            }
        }
    }
    r
}

/// Ends of `plus(a)`, that is `cat(a, star(a))`.
pub fn w_plus<FA: Fn(&[u32], usize) -> Ends>(s: &[u32], i: usize, fa: &FA, Ghost(a): Ghost<Lang>) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
    ensures
        r.wf(),
        is_ends(s@, i as int, plus(a), r@),
{
    let ga: Ghost<Lang> = Ghost(a);
    let fs = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(fa, s, ga@),
        ensures
            r.wf(),
            is_ends(s@, k as int, star(ga@), r@),
        { w_star(s, k, fa, ga) };
    w_cat(s, i, fa, &fs, Ghost(a), Ghost(star(a)))
}

// --- n-ary concatenation ------------------------------------------------------------------

/// Ends of `cat(l1, cat(l2, l3))`.
pub fn w_cat3<F1: Fn(&[u32], usize) -> Ends, F2: Fn(&[u32], usize) -> Ends, F3: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(f1, s, l1),
        wends_fn_at(f2, s, l2),
        wends_fn_at(f3, s, l3),
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(l1, cat(l2, l3)), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let rest = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f2, s, g2@),
            wends_fn_at(f3, s, g3@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(g2@, g3@), r@),
        { w_cat(s, k, f2, f3, g2, g3) };
    w_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, l3)))
}

/// Ends of `cat(l1, cat(l2, cat(l3, l4)))`.
pub fn w_cat4<F1: Fn(&[u32], usize) -> Ends, F2: Fn(&[u32], usize) -> Ends, F3: Fn(&[u32], usize) -> Ends, F4: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(f1, s, l1),
        wends_fn_at(f2, s, l2),
        wends_fn_at(f3, s, l3),
        wends_fn_at(f4, s, l4),
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, l4))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let rest = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f2, s, g2@),
            wends_fn_at(f3, s, g3@),
            wends_fn_at(f4, s, g4@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(g2@, cat(g3@, g4@)), r@),
        { w_cat3(s, k, f2, f3, f4, g2, g3, g4) };
    w_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, l4))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, l5))))`.
pub fn w_cat5<F1: Fn(&[u32], usize) -> Ends, F2: Fn(&[u32], usize) -> Ends, F3: Fn(&[u32], usize) -> Ends, F4: Fn(&[u32], usize) -> Ends, F5: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(f1, s, l1),
        wends_fn_at(f2, s, l2),
        wends_fn_at(f3, s, l3),
        wends_fn_at(f4, s, l4),
        wends_fn_at(f5, s, l5),
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, l5)))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let rest = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f2, s, g2@),
            wends_fn_at(f3, s, g3@),
            wends_fn_at(f4, s, g4@),
            wends_fn_at(f5, s, g5@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, g5@))), r@),
        { w_cat4(s, k, f2, f3, f4, f5, g2, g3, g4, g5) };
    w_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, l5)))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, l6)))))`.
pub fn w_cat6<F1: Fn(&[u32], usize) -> Ends, F2: Fn(&[u32], usize) -> Ends, F3: Fn(&[u32], usize) -> Ends, F4: Fn(&[u32], usize) -> Ends, F5: Fn(&[u32], usize) -> Ends, F6: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    f6: &F6,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
    Ghost(l6): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(f1, s, l1),
        wends_fn_at(f2, s, l2),
        wends_fn_at(f3, s, l3),
        wends_fn_at(f4, s, l4),
        wends_fn_at(f5, s, l5),
        wends_fn_at(f6, s, l6),
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, l6))))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let g6: Ghost<Lang> = Ghost(l6);
    let rest = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f2, s, g2@),
            wends_fn_at(f3, s, g3@),
            wends_fn_at(f4, s, g4@),
            wends_fn_at(f5, s, g5@),
            wends_fn_at(f6, s, g6@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, cat(g5@, g6@)))), r@),
        { w_cat5(s, k, f2, f3, f4, f5, f6, g2, g3, g4, g5, g6) };
    w_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, cat(l5, l6))))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, l7))))))`.
pub fn w_cat7<F1: Fn(&[u32], usize) -> Ends, F2: Fn(&[u32], usize) -> Ends, F3: Fn(&[u32], usize) -> Ends, F4: Fn(&[u32], usize) -> Ends, F5: Fn(&[u32], usize) -> Ends, F6: Fn(&[u32], usize) -> Ends, F7: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    f6: &F6,
    f7: &F7,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
    Ghost(l6): Ghost<Lang>,
    Ghost(l7): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(f1, s, l1),
        wends_fn_at(f2, s, l2),
        wends_fn_at(f3, s, l3),
        wends_fn_at(f4, s, l4),
        wends_fn_at(f5, s, l5),
        wends_fn_at(f6, s, l6),
        wends_fn_at(f7, s, l7),
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, l7)))))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let g6: Ghost<Lang> = Ghost(l6);
    let g7: Ghost<Lang> = Ghost(l7);
    let rest = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f2, s, g2@),
            wends_fn_at(f3, s, g3@),
            wends_fn_at(f4, s, g4@),
            wends_fn_at(f5, s, g5@),
            wends_fn_at(f6, s, g6@),
            wends_fn_at(f7, s, g7@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, cat(g5@, cat(g6@, g7@))))), r@),
        { w_cat6(s, k, f2, f3, f4, f5, f6, f7, g2, g3, g4, g5, g6, g7) };
    w_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, l7)))))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, l8)))))))`.
pub fn w_cat8<F1: Fn(&[u32], usize) -> Ends, F2: Fn(&[u32], usize) -> Ends, F3: Fn(&[u32], usize) -> Ends, F4: Fn(&[u32], usize) -> Ends, F5: Fn(&[u32], usize) -> Ends, F6: Fn(&[u32], usize) -> Ends, F7: Fn(&[u32], usize) -> Ends, F8: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    f6: &F6,
    f7: &F7,
    f8: &F8,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
    Ghost(l6): Ghost<Lang>,
    Ghost(l7): Ghost<Lang>,
    Ghost(l8): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(f1, s, l1),
        wends_fn_at(f2, s, l2),
        wends_fn_at(f3, s, l3),
        wends_fn_at(f4, s, l4),
        wends_fn_at(f5, s, l5),
        wends_fn_at(f6, s, l6),
        wends_fn_at(f7, s, l7),
        wends_fn_at(f8, s, l8),
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, l8))))))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let g6: Ghost<Lang> = Ghost(l6);
    let g7: Ghost<Lang> = Ghost(l7);
    let g8: Ghost<Lang> = Ghost(l8);
    let rest = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f2, s, g2@),
            wends_fn_at(f3, s, g3@),
            wends_fn_at(f4, s, g4@),
            wends_fn_at(f5, s, g5@),
            wends_fn_at(f6, s, g6@),
            wends_fn_at(f7, s, g7@),
            wends_fn_at(f8, s, g8@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, cat(g5@, cat(g6@, cat(g7@, g8@)))))), r@),
        { w_cat7(s, k, f2, f3, f4, f5, f6, f7, f8, g2, g3, g4, g5, g6, g7, g8) };
    w_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, l8))))))))
}

/// Ends of `cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, cat(l8, l9))))))))`.
pub fn w_cat9<F1: Fn(&[u32], usize) -> Ends, F2: Fn(&[u32], usize) -> Ends, F3: Fn(&[u32], usize) -> Ends, F4: Fn(&[u32], usize) -> Ends, F5: Fn(&[u32], usize) -> Ends, F6: Fn(&[u32], usize) -> Ends, F7: Fn(&[u32], usize) -> Ends, F8: Fn(&[u32], usize) -> Ends, F9: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    f1: &F1,
    f2: &F2,
    f3: &F3,
    f4: &F4,
    f5: &F5,
    f6: &F6,
    f7: &F7,
    f8: &F8,
    f9: &F9,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
    Ghost(l3): Ghost<Lang>,
    Ghost(l4): Ghost<Lang>,
    Ghost(l5): Ghost<Lang>,
    Ghost(l6): Ghost<Lang>,
    Ghost(l7): Ghost<Lang>,
    Ghost(l8): Ghost<Lang>,
    Ghost(l9): Ghost<Lang>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(f1, s, l1),
        wends_fn_at(f2, s, l2),
        wends_fn_at(f3, s, l3),
        wends_fn_at(f4, s, l4),
        wends_fn_at(f5, s, l5),
        wends_fn_at(f6, s, l6),
        wends_fn_at(f7, s, l7),
        wends_fn_at(f8, s, l8),
        wends_fn_at(f9, s, l9),
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(l1, cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, cat(l8, l9)))))))), r@),
{
    let g2: Ghost<Lang> = Ghost(l2);
    let g3: Ghost<Lang> = Ghost(l3);
    let g4: Ghost<Lang> = Ghost(l4);
    let g5: Ghost<Lang> = Ghost(l5);
    let g6: Ghost<Lang> = Ghost(l6);
    let g7: Ghost<Lang> = Ghost(l7);
    let g8: Ghost<Lang> = Ghost(l8);
    let g9: Ghost<Lang> = Ghost(l9);
    let rest = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
            wends_fn_at(f2, s, g2@),
            wends_fn_at(f3, s, g3@),
            wends_fn_at(f4, s, g4@),
            wends_fn_at(f5, s, g5@),
            wends_fn_at(f6, s, g6@),
            wends_fn_at(f7, s, g7@),
            wends_fn_at(f8, s, g8@),
            wends_fn_at(f9, s, g9@),
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(g2@, cat(g3@, cat(g4@, cat(g5@, cat(g6@, cat(g7@, cat(g8@, g9@))))))), r@),
        { w_cat8(s, k, f2, f3, f4, f5, f6, f7, f8, f9, g2, g3, g4, g5, g6, g7, g8, g9) };
    w_cat(s, i, f1, &rest, Ghost(l1), Ghost(cat(l2, cat(l3, cat(l4, cat(l5, cat(l6, cat(l7, cat(l8, l9)))))))))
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

// --- Linear leaves and tables ----------------------------------------------------------------

/// Ends of `star(class(p))`: the run of `p` characters from `i`, all of whose prefixes match.
pub fn w_star_class<C: Fn(u32) -> bool>(s: &[u32], i: usize, c: &C, Ghost(p): Ghost<spec_fn(u32) -> bool>) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        class_fn(c, p),
    ensures
        r.wf(),
        is_ends(s@, i as int, star(class(p)), r@),
{
    let mut j: usize = i;
    while j < s.len() && c(s[j])
        invariant
            i <= j <= s@.len(),
            class_fn(c, p),
            forall|q: int| i <= q < j ==> p(#[trigger] s@[q]),
        decreases s@.len() - j,
    {
        j += 1;
    }
    let r = Ends { n: s.len(), lo: i, bits: vec![true; j - i + 1] };
    assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (i <= m && star(class(p))(s@.subrange(i as int, m)))) by {
        if i <= m {
            let x = s@.subrange(i as int, m);
            lemma_star_class(p, x);
            if m <= j {
                assert forall|q: int| 0 <= q < x.len() implies p(#[trigger] x[q]) by {
                    assert(x[q] == s@[i + q]);
                }
            } else {
                assert(x[j - i] == s@[j as int]);
            }
        }
    }
    r
}

/// Ends of `plus(class(p))`: as `w_star_class`, without the empty match.
pub fn w_plus_class<C: Fn(u32) -> bool>(s: &[u32], i: usize, c: &C, Ghost(p): Ghost<spec_fn(u32) -> bool>) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        class_fn(c, p),
    ensures
        r.wf(),
        is_ends(s@, i as int, plus(class(p)), r@),
{
    let mut j: usize = i;
    while j < s.len() && c(s[j])
        invariant
            i <= j <= s@.len(),
            class_fn(c, p),
            forall|q: int| i <= q < j ==> p(#[trigger] s@[q]),
        decreases s@.len() - j,
    {
        j += 1;
    }
    let r = if j > i { Ends { n: s.len(), lo: i + 1, bits: vec![true; j - i] } } else { Ends::empty(s.len()) };
    assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (i <= m && plus(class(p))(s@.subrange(i as int, m)))) by {
        if i <= m {
            let x = s@.subrange(i as int, m);
            lemma_star_class(p, x);
            lemma_plus_class(p, x);
            if m <= j {
                assert forall|q: int| 0 <= q < x.len() implies p(#[trigger] x[q]) by {
                    assert(x[q] == s@[i + q]);
                }
            } else {
                assert(x[j - i] == s@[j as int]);
            }
        }
    }
    r
}

/// Ends of a language decided by a whole-string checker `f`.
pub fn w_whole<F: Fn(&[u32]) -> bool>(s: &[u32], i: usize, f: &F, Ghost(l): Ghost<Lang>) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        whole_fn(f, l),
    ensures
        r.wf(),
        is_ends(s@, i as int, l, r@),
{
    // The window grows as the prefixes are tried: nothing is stored before the first accepted
    // end, and the `false` entries for rejected prefixes are written only when a later prefix is
    // accepted. At most one `bool` per position, as in the dense form, and none after the last
    // accepted end.
    let mut lo: usize = i;
    let mut bits: Vec<bool> = Vec::new();
    let mut j: usize = i;
    while j <= s.len()
        invariant
            i <= j <= s@.len() + 1,
            s@.len() < usize::MAX,
            whole_fn(f, l),
            i <= lo,
            lo + bits@.len() <= j,
            forall|q: int| i <= q < lo ==> !l(#[trigger] s@.subrange(i as int, q)),
            forall|q: int| lo <= q < lo + bits@.len() ==> (#[trigger] bits@[q - lo] <==> l(s@.subrange(i as int, q))),
            forall|q: int| lo + bits@.len() <= q < j ==> !l(#[trigger] s@.subrange(i as int, q)),
        decreases s@.len() + 1 - j,
    {
        let x = vstd::slice::slice_subrange(s, i, j);
        if f(x) {
            if bits.is_empty() {
                lo = j;
            }
            let ghost b0 = bits@;
            while lo + bits.len() < j
                invariant
                    i <= lo <= j <= s@.len(),
                    b0.len() <= bits@.len(),
                    lo + bits@.len() <= j,
                    forall|q: int| 0 <= q < b0.len() ==> #[trigger] bits@[q] == b0[q],
                    forall|q: int| b0.len() <= q < bits@.len() ==> !#[trigger] bits@[q],
                decreases j - (lo + bits@.len()),
            {
                bits.push(false);
            }
            bits.push(true);
            proof {
                assert forall|q: int| lo <= q < lo + bits@.len() implies (#[trigger] bits@[q - lo] <==> l(s@.subrange(i as int, q))) by {
                    if q - lo < b0.len() {
                        assert(bits@[q - lo] == b0[q - lo]);
                    } else if q < j {
                        assert(!bits@[q - lo]);
                    }
                }
            }
        }
        j += 1;
    }
    if bits.is_empty() {
        let r = Ends::empty(s.len());
        assert forall|q: int| 0 <= q <= s@.len() implies (#[trigger] r@[q] <==> (i <= q && l(s@.subrange(i as int, q)))) by {}
        return r;
    }
    let r = Ends { n: s.len(), lo, bits };
    assert forall|q: int| 0 <= q <= s@.len() implies (#[trigger] r@[q] <==> (i <= q && l(s@.subrange(i as int, q)))) by {}
    r
}

/// Ends of a language decided by a whole-string checker `f`, tried only where the input has
/// the character every string of the language starts with.
pub fn w_whole_from<F: Fn(&[u32]) -> bool>(s: &[u32], i: usize, f: &F, Ghost(l): Ghost<Lang>, c: u32) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        whole_fn(f, l),
        starts_with(l, c),
    ensures
        r.wf(),
        is_ends(s@, i as int, l, r@),
{
    if i < s.len() && s[i] == c {
        w_whole(s, i, f, Ghost(l))
    } else {
        let r = Ends::empty(s.len());
        assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (i <= m && l(s@.subrange(i as int, m)))) by {
            if i <= m && l(s@.subrange(i as int, m)) {
                assert(s@.subrange(i as int, m)[0] == s@[i as int]);
            }
        }
        r
    }
}

/// Ends of `cat(a, opt(class(p)))`, from `a`'s ends in one pass over their window.
pub fn w_cat_opt_class<FA: Fn(&[u32], usize) -> Ends, C: Fn(u32) -> bool>(
    s: &[u32],
    i: usize,
    fa: &FA,
    Ghost(a): Ghost<Lang>,
    c: &C,
    Ghost(p): Ghost<spec_fn(u32) -> bool>,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
        class_fn(c, p),
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(a, opt(class(p))), r@),
{
    let ra = fa(s, i);
    if ra.bits.is_empty() {
        let r = Ends::empty(s.len());
        assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (i <= m && cat(a, opt(class(p)))(s@.subrange(i as int, m)))) by {
            if i <= m {
                let x = s@.subrange(i as int, m);
                if cat(a, opt(class(p)))(x) {
                    let q = choose|q: int| 0 <= q <= x.len() && a(x.subrange(0, q)) && opt(class(p))(x.subrange(q, x.len() as int));
                    assert(x.subrange(0, q) =~= s@.subrange(i as int, i + q));
                    assert(ra@[i + q]);
                }
            }
        }
        return r;
    }
    let lo = ra.lo;
    let hi = if ra.hi() <= s.len() { ra.hi() + 1 } else { ra.hi() };
    let mut bits: Vec<bool> = vec![false; hi - lo];
    let mut q: usize = 0;
    while q < hi - lo
        invariant
            ra.wf(),
            ra.n == s@.len(),
            lo == ra.lo,
            lo < hi <= s@.len() + 1,
            bits@.len() == hi - lo,
            q <= hi - lo,
            class_fn(c, p),
            forall|m: int| 0 <= m < q ==> #[trigger] bits@[m] == (ra@[lo + m] || (lo + m >= 1 && ra@[lo + m - 1] && p(s@[lo + m - 1]))),
        decreases hi - lo - q,
    {
        let j = lo + q;
        let v = ra.get(j) || (j >= 1 && ra.get(j - 1) && c(s[j - 1]));
        bits.set(q, v);
        q += 1;
    }
    let r = Ends { n: s.len(), lo, bits };
    assert forall|m: int| 0 <= m <= s@.len() implies (#[trigger] r@[m] <==> (i <= m && cat(a, opt(class(p)))(s@.subrange(i as int, m)))) by {
        let d = ra@[m] || (m >= 1 && ra@[m - 1] && p(s@[m - 1]));
        assert(r@[m] == d) by {
            if !(lo <= m < hi) {
                if m >= 1 && ra@[m - 1] {
                    assert(lo <= m - 1 < ra.lo + ra.bits@.len());
                }
            }
        }
        if i <= m {
            let x = s@.subrange(i as int, m);
            if cat(a, opt(class(p)))(x) {
                let q = choose|q: int| 0 <= q <= x.len() && a(x.subrange(0, q)) && opt(class(p))(x.subrange(q, x.len() as int));
                assert(x.subrange(0, q) =~= s@.subrange(i as int, i + q));
                if q < x.len() {
                    assert(q == x.len() - 1);
                    assert(x.subrange(q, x.len() as int)[0] == s@[m - 1]);
                } else {
                    assert(x.subrange(0, q) =~= x);
                }
            }
            if ra@[m] {
                assert(x.subrange(0, x.len() as int) =~= x);
                assert(x.subrange(x.len() as int, x.len() as int).len() == 0);
            } else if m >= 1 && ra@[m - 1] && p(s@[m - 1]) {
                let q = x.len() - 1;
                assert(i <= m - 1);
                assert(x.subrange(0, q) =~= s@.subrange(i as int, m - 1));
                assert(x.subrange(q, x.len() as int) =~= seq![s@[m - 1]]);
                assert(class(p)(x.subrange(q, x.len() as int)));
            }
        }
    }
    r
}

/// The first position at or after `a` that holds `sep`, or the end of `s`.
pub fn next_sep(s: &[u32], a: usize, sep: u32) -> (b: usize)
    requires
        a <= s@.len(),
    ensures
        a <= b <= s@.len(),
        b == s@.len() || s@[b as int] == sep,
        forall|j: int| a <= j < b ==> s@[j] != sep,
{
    let mut b = a;
    while b < s.len() && s[b] != sep
        invariant
            a <= b <= s@.len(),
            forall|j: int| a <= j < b ==> s@[j] != sep,
        decreases s@.len() - b,
    {
        b += 1;
    }
    b
}

/// Ends of `A B` when no string in `A` contains `c` and every string in `B` starts with `c`:
/// `B` is matched from the first `c` from `i` alone (`interp::ends::ends_cat_sep`).
pub fn w_cat_sep<FA: Fn(&[u32], usize) -> Ends, FB: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    fa: &FA,
    fb: &FB,
    Ghost(a): Ghost<Lang>,
    Ghost(b): Ghost<Lang>,
    c: u32,
) -> (r: Ends)
    requires
        i <= s@.len() < usize::MAX,
        wends_fn_at(fa, s, a),
        wends_fn_at(fb, s, b),
        avoids(a, c),
        forall|x: Seq<u32>| #[trigger] b(x) ==> x.len() > 0 && x[0] == c,
    ensures
        r.wf(),
        is_ends(s@, i as int, cat(a, b), r@),
{
    let e = next_sep(s, i, c);
    let r = if e == s.len() {
        Ends::empty(s.len())
    } else {
        let ra = fa(s, i);
        if ra.get(e) {
            fb(s, e)
        } else {
            Ends::empty(s.len())
        }
    };
    proof {
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (i <= j && cat(a, b)(s@.subrange(i as int, j)))) by {
            if i <= j {
                let x = s@.subrange(i as int, j);
                if cat(a, b)(x) {
                    let q = choose|q: int| 0 <= q <= x.len() && a(x.subrange(0, q)) && b(x.subrange(q, x.len() as int));
                    let y = x.subrange(q, x.len() as int);
                    assert(y[0] == s@[i + q]);
                    assert(free_of(x.subrange(0, q), c));
                    assert forall|m: int| i <= m < i + q implies s@[m] != c by {
                        assert(x.subrange(0, q)[m - i] == s@[m]);
                    }
                    assert(i + q == e);
                    assert(x.subrange(0, q) =~= s@.subrange(i as int, e as int));
                    assert(y =~= s@.subrange(e as int, j));
                }
                if e < s@.len() && r@[j] {
                    assert(e <= j);
                    let q = e - i;
                    assert(x.subrange(0, q) =~= s@.subrange(i as int, e as int));
                    assert(x.subrange(q, x.len() as int) =~= s@.subrange(e as int, j));
                }
            }
        }
    }
    r
}

/// The ends of `l` from every start position in `s`, computed once (the windowed `table_of`).
pub fn w_table_of<F: Fn(&[u32], usize) -> Ends>(s: &[u32], f: &F, Ghost(l): Ghost<Lang>) -> (t: Vec<Ends>)
    requires
        s@.len() < usize::MAX,
        wends_fn_at(f, s, l),
    ensures
        t@.len() == s@.len() + 1,
        forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, l, t@[k]@),
{
    let mut t: Vec<Ends> = Vec::new();
    let mut k: usize = 0;
    while k <= s.len()
        invariant
            s@.len() < usize::MAX,
            wends_fn_at(f, s, l),
            k <= s@.len() + 1,
            t@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] t@[k2]).wf() && is_ends(s@, k2, l, t@[k2]@),
        decreases s@.len() + 1 - k,
    {
        let r = f(s, k);
        t.push(r);
        k += 1;
    }
    t
}

/// The input is shorter than `usize::MAX`, as the windowed combinators require: a vector of
/// `s.len() + 1` entries is allocated, and its length, a `usize`, bounds the input. For entry
/// points whose callers cannot show the bound themselves.
pub fn len_below_max(s: &[u32])
    ensures
        s@.len() < usize::MAX,
{
    let mut v: Vec<bool> = vec![false; s.len()];
    v.push(false);
    let _l = v.len();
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

/// The dense ends of a windowed ends function, for a caller that cannot show the input is
/// shorter than `usize::MAX`: the dense vector is allocated first, and its length, a `usize`,
/// bounds the input. Then the window is copied in. This is how a migrated module keeps its
/// dense entry points for callers not yet migrated.
pub fn dense_of_fn<F: Fn(&[u32], usize) -> Ends>(s: &[u32], k: usize, f: &F, Ghost(l): Ghost<Lang>) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
        s@.len() < usize::MAX ==> wends_fn_at(f, s, l),
    ensures
        is_ends(s@, k as int, l, r@),
{
    let mut r = no_ends(s);
    let _len = r.len();
    assert(_len == s@.len() + 1);
    let e = f(s, k);
    let mut q: usize = 0;
    while q < e.bits.len()
        invariant
            e.wf(),
            r@.len() == s@.len() + 1,
            q <= e.bits@.len(),
            is_ends(s@, k as int, l, e@),
            forall|j: int| 0 <= j <= s@.len() ==> (#[trigger] r@[j] <==> (e.lo <= j < e.lo + q && e.bits@[j - e.lo])),
        decreases e.bits@.len() - q,
    {
        if e.bits[q] {
            r.set(e.lo + q, true);
        }
        q += 1;
    }
    proof {
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && l(s@.subrange(k as int, j)))) by {
            assert(e@[j] == win_at(e.lo, e.bits@, j));
        }
    }
    r
}

/// The windowed ends of `l` from `k` in `s`, from its windowed ends from `k - a` in the window
/// `s[a..b]` (the windowed `embed_row`). No string in `l` contains `sep`, and the window stops
/// at a `sep` or at the end of `s`, so no end lies past the window: the window's entries keep
/// their bits and move right by `a`.
pub fn embed_w(
    s: &[u32],
    a: usize,
    e: &Ends,
    Ghost(b): Ghost<usize>,
    Ghost(k): Ghost<usize>,
    Ghost(l): Ghost<Lang>,
    Ghost(sep): Ghost<u32>,
) -> (r: Ends)
    requires
        a <= k <= b <= s@.len() < usize::MAX,
        b == s@.len() || s@[b as int] == sep,
        avoids(l, sep),
        e.wf(),
        is_ends(s@.subrange(a as int, b as int), (k - a) as int, l, e@),
    ensures
        r.wf(),
        is_ends(s@, k as int, l, r@),
{
    let ghost win = s@.subrange(a as int, b as int);
    let r = Ends { n: s.len(), lo: a + e.lo, bits: vstd::slice::slice_to_vec(e.bits.as_slice()) };
    proof {
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && l(s@.subrange(k as int, j)))) by {
            if a <= j <= b {
                assert(r@[j] == e@[j - a]);
                assert(e@[j - a] <==> ((k - a) <= j - a && l(win.subrange(k - a, j - a))));
                if k <= j {
                    assert(win.subrange(k - a, j - a) =~= s@.subrange(k as int, j));
                }
            } else if j > b && k <= j {
                let x = s@.subrange(k as int, j);
                if l(x) {
                    assert(free_of(x, sep));
                    assert(x[b - k] == s@[b as int]);
                }
            }
        }
    }
    r
}

/// Whether two ends of the same input are equal, comparing only the union of their windows
/// (outside both windows both are `false`).
pub fn same_ends(a: &Ends, b: &Ends) -> (r: bool)
    requires
        a.wf(),
        b.wf(),
        a.n == b.n,
    ensures
        r == (a@ == b@),
{
    if a.bits.is_empty() && b.bits.is_empty() {
        assert(a@ =~= b@);
        return true;
    }
    // The lower of the two windows' starts, ignoring an empty window.
    let lo = if a.bits.is_empty() || (!b.bits.is_empty() && b.lo <= a.lo) {
        b.lo
    } else {
        a.lo
    };
    let ah = a.hi();
    let bh = b.hi();
    let hi = if ah > bh {
        ah
    } else {
        bh
    };
    let mut j: usize = lo;
    while j < hi
        invariant
            a.wf(),
            b.wf(),
            a.n == b.n,
            ah == a.lo + a.bits@.len(),
            bh == b.lo + b.bits@.len(),
            hi == (if ah > bh { ah } else { bh }),
            hi <= a.n + 1,
            lo <= j,
            forall|q: int| lo <= q < j ==> #[trigger] a@[q] == b@[q],
        decreases hi - j,
    {
        if a.get(j) != b.get(j) {
            return false;
        }
        j += 1;
    }
    proof {
        assert forall|q: int| 0 <= q < a@.len() implies #[trigger] a@[q] == b@[q] by {
            if q < lo || q >= hi {
                assert(!win_at(a.lo, a.bits@, q));
                assert(!win_at(b.lo, b.bits@, q));
            }
        }
        assert(a@ =~= b@);
    }
    true
}

} // verus!
