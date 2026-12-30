//! Finding the longest name of a character reference that the input has at a place.
//!
//! The names are in order, so those that start with the characters read so far are next to each other
//! in the table. Each character narrows them down, by two searches by halves.

#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::entities::{has_at, longest, name, rows};
use pruvo_html_spec::entities::{row, row_count};
#[cfg(verus_only)]
use pruvo_html_spec::interp::entities::{lemma_rows, lemma_short, lemma_sorted};
#[cfg(verus_only)]
use pruvo_html_spec::interp::spelling::{lt, lt_at, short};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::utf8::is_ascii_chars_encode_utf8;

verus! {

/// The most steps that [`find`] takes.
pub const FIND_C: u64 = 900;

/// Row `k`'s name as bytes, which are its characters.
pub fn letters(k: usize) -> (r: &'static [u8])
    requires
        k < rows(),
    ensures
        r@.len() == name(k as int).len(),
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == name(k as int)[i],
{
    let s = row(k).0;
    proof {
        lemma_short(k as int);
        assert forall|i: int| 0 <= i < s@.len() implies '\0' <= #[trigger] s@[i] <= '\u{7f}' by {
            assert(str(s)[i] == s@[i] as u32);
        }
        is_ascii_chars_encode_utf8(s@);
        assert forall|i: int| 0 <= i < s@.len() implies #[trigger] vstd::utf8::encode_utf8(s@)[i] == str(s)[i] by {
            assert(s@[i] as u8 == vstd::utf8::encode_utf8(s@)[i]);
            assert(str(s)[i] == s@[i] as u32);
        }
    }
    s.as_bytes()
}

/// Row `k`'s name starts with the `d` characters that `x` has at `i`.
spec fn starts(x: Seq<u32>, i: int, d: int, k: int) -> bool {
    &&& name(k).len() >= d
    &&& forall|m: int| 0 <= m < d ==> #[trigger] name(k)[m] == x[i + m]
}

/// How often `n` can be halved until it is 0.
spec fn halvings(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        1 + halvings(n / 2)
    }
}

proof fn lemma_halvings(a: nat, b: nat)
    requires
        a <= b,
    ensures
        halvings(a) <= halvings(b),
    decreases b,
{
    if a > 0 {
        lemma_halvings(a / 2, b / 2);
    }
}

/// Among names with the same start, the next characters are in order.
proof fn lemma_next(x: Seq<u32>, i: int, d: int, j: int, k: int)
    requires
        0 <= j < k < rows(),
        0 <= d,
        starts(x, i, d, j),
        starts(x, i, d, k),
    ensures
        name(k).len() > d,
        name(j).len() > d ==> name(j)[d] <= name(k)[d],
{
    lemma_sorted(j, k);
    let p = choose|p: int| #[trigger] lt_at(name(j), name(k), p);
    if p < d {
        assert(name(j)[p] == x[i + p]);
        assert(name(k)[p] == x[i + p]);
    }
    if d < p {
        assert(name(j)[d] == name(k)[d]);
    }
}

/// The first row from `lo` to `hi` whose next character is `c` or more, or with `over`, more than `c`.
fn bound(Ghost(x): Ghost<Seq<u32>>, Ghost(i): Ghost<int>, d: usize, lo: usize, hi: usize, c: u32, over: bool) -> (r: (
    usize,
    Ghost<nat>,
))
    requires
        lo <= hi <= rows(),
        rows() == 2231,
        forall|k: int| #![trigger starts(x, i, d as int, k)] #![trigger name(k)] lo <= k < hi ==> starts(x, i, d as int, k) && name(k).len() > d,
    ensures
        lo <= r.0 <= hi,
        forall|k: int| lo <= k < r.0 ==> #[trigger] name(k)[d as int] < c || (over && name(k)[d as int] == c),
        forall|k: int| r.0 <= k < hi ==> #[trigger] name(k)[d as int] > c || (!over && name(k)[d as int] == c),
        r.1@ <= 13,
{
    let mut l = lo;
    let mut h = hi;
    let ghost mut cost: nat = 0;
    while l < h
        invariant
            lo <= l <= h <= hi <= rows(),
            rows() == 2231,
            forall|k: int| #![trigger starts(x, i, d as int, k)] #![trigger name(k)] lo <= k < hi ==> starts(x, i, d as int, k) && name(k).len() > d,
            forall|k: int| lo <= k < l ==> #[trigger] name(k)[d as int] < c || (over && name(k)[d as int] == c),
            forall|k: int| h <= k < hi ==> #[trigger] name(k)[d as int] > c || (!over && name(k)[d as int] == c),
            cost + halvings((h - l) as nat) <= halvings((hi - lo) as nat),
        decreases h - l,
    {
        let m = l + (h - l) / 2;
        assert(starts(x, i, d as int, m as int));
        let e = letters(m)[d] as u32;
        proof {
            assert forall|k: int| lo <= k < m implies #[trigger] name(k)[d as int] <= e by {
                assert(starts(x, i, d as int, k));
                lemma_next(x, i, d as int, k, m as int);
            }
            assert forall|k: int| m < k < hi implies #[trigger] name(k)[d as int] >= e by {
                assert(starts(x, i, d as int, k));
                lemma_next(x, i, d as int, m as int, k);
            }
            cost = cost + 1;
            lemma_halvings((h - (m + 1)) as nat, ((h - l) / 2) as nat);
        }
        if e < c || (over && e == c) {
            l = m + 1;
        } else {
            h = m;
        }
    }
    proof {
        lemma_halvings((hi - lo) as nat, 2231);
        assert(halvings(2231) <= 12) by (compute);
    }
    (l, Ghost(cost + 1))
}

/// `longest` is the row that no other matching row is as long as.
proof fn lemma_longest(x: Seq<u32>, i: int, n: nat, k: int)
    requires
        0 <= k < rows(),
        n <= rows(),
        has_at(x, i, name(k)),
        forall|j: int| 0 <= j < rows() && j != k && has_at(x, i, #[trigger] name(j)) ==> name(j).len() < name(k).len(),
    ensures
        k < n ==> longest(x, i, n) == Some(k),
        k >= n ==> (longest(x, i, n) matches Some(j) ==> 0 <= j < n && has_at(x, i, name(j))),
    decreases n,
{
    if n > 0 {
        lemma_longest(x, i, (n - 1) as nat, k);
        let _ = name(n - 1);
    }
}

proof fn lemma_none(x: Seq<u32>, i: int, n: nat)
    requires
        n <= rows(),
        forall|j: int| 0 <= j < rows() ==> !has_at(x, i, #[trigger] name(j)),
    ensures
        longest(x, i, n) is None,
    decreases n,
{
    if n > 0 {
        lemma_none(x, i, (n - 1) as nat);
        let _ = name(n - 1);
    }
}

/// A row that `x` has at `i` starts with what is there.
proof fn lemma_has(x: Seq<u32>, i: int, k: int)
    requires
        has_at(x, i, name(k)),
    ensures
        starts(x, i, name(k).len() as int, k),
{
    let s = x.subrange(i, i + name(k).len());
    assert forall|m: int| 0 <= m < name(k).len() implies #[trigger] name(k)[m] == x[i + m] by {
        assert(s[m] == x[i + m]);
    }
}

proof fn lemma_starts(x: Seq<u32>, i: int, k: int)
    requires
        0 <= i,
        i + name(k).len() <= x.len(),
        starts(x, i, name(k).len() as int, k),
    ensures
        has_at(x, i, name(k)),
{
    assert(x.subrange(i, i + name(k).len()) =~= name(k));
}

/// The row of the longest name that `x` has at `i`.
pub fn find(x: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= x@.len(),
    ensures
        match r.0 {
            Some(k) => k < rows() && longest(x@, i as int, rows()) == Some(k as int) && i + name(k as int).len() <= x@.len(),
            None => longest(x@, i as int, rows()) is None,
        },
        r.1@ <= FIND_C,
{
    proof {
        lemma_rows();
    }
    let ghost s = x@;
    let ghost p = i as int;
    let mut lo: usize = 0;
    let mut hi: usize = row_count();
    let mut d: usize = 0;
    let mut best: Option<usize> = None;
    let ghost mut cost: nat = 0;
    while lo < hi
        invariant_except_break
            d <= 32,
            cost <= 27 * d,
        invariant
            rows() == 2231,
            s == x@,
            p == i,
            lo <= hi <= rows(),
            i + d <= x@.len(),
            forall|k: int| lo <= k < hi ==> #[trigger] starts(s, p, d as int, k),
            forall|k: int| 0 <= k < rows() && has_at(s, p, #[trigger] name(k)) ==> lo <= k < hi || (best matches Some(b) && name(k).len() <= name(b as int).len()),
            best matches Some(b) ==> b < rows() && has_at(s, p, name(b as int)) && name(b as int).len() <= d,
        ensures
            cost <= 27 * d + 1,
            d <= 32,
            forall|k: int| 0 <= k < rows() && has_at(s, p, #[trigger] name(k)) ==> (best matches Some(b) && name(k).len() <= name(b as int).len()),
        decreases 32 - d, hi - lo,
    {
        assert(starts(s, p, d as int, lo as int));
        proof {
            lemma_short(lo as int);
        }
        let ghost first = lo;
        if letters(lo).len() == d {
            proof {
                lemma_starts(s, p, lo as int);
            }
            best = Some(lo);
            lo += 1;
        }
        proof {
            assert forall|k: int| #![trigger starts(s, p, d as int, k)] #![trigger name(k)] lo <= k < hi implies starts(s, p, d as int, k) && name(k).len() > d by {
                assert(starts(s, p, d as int, k));
                if k > first {
                    lemma_next(s, p, d as int, first as int, k);
                }
            }
        }
        if x.len() - i <= d {
            proof {
                cost = cost + 1;
                assert forall|k: int| lo <= k < hi implies !has_at(s, p, #[trigger] name(k)) by {
                    assert(starts(s, p, d as int, k));
                }
            }
            break ;
        }
        if lo >= hi {
            proof {
                cost = cost + 1;
            }
            break ;
        }
        let c = x[i + d];
        let ghost (lo0, hi0) = (lo, hi);
        let (l, Ghost(c1)) = bound(Ghost(s), Ghost(p), d, lo, hi, c, false);
        assert(forall|k: int| #![trigger starts(s, p, d as int, k)] #![trigger name(k)] l <= k < hi ==> starts(s, p, d as int, k) && name(k).len() > d);
        let (h, Ghost(c2)) = bound(Ghost(s), Ghost(p), d, l, hi, c, true);
        proof {
            lemma_short(lo0 as int);
            assert(starts(s, p, d as int, lo0 as int));
            assert forall|k: int| l <= k < h implies #[trigger] starts(s, p, d + 1, k) by {
                assert(starts(s, p, d as int, k));
                assert(name(k)[d as int] == c);
            }
            assert forall|k: int| lo0 <= k < hi0 && has_at(s, p, #[trigger] name(k)) implies l <= k < h by {
                assert(starts(s, p, d as int, k));
                lemma_has(s, p, k);
                assert(name(k)[d as int] == s[p + d]);
            }
            cost = cost + 1 + c1 + c2;
        }
        lo = l;
        hi = h;
        d += 1;
    }
    proof {
        match best {
            Some(b) => {
                assert forall|j: int| 0 <= j < rows() && j != b && has_at(s, p, #[trigger] name(j)) implies name(j).len() < name(b as int).len() by {
                    if name(j).len() == name(b as int).len() {
                        assert(name(j) =~= name(b as int));
                        if j < b {
                            lemma_sorted(j, b as int);
                        } else {
                            lemma_sorted(b as int, j);
                        }
                        let q = choose|q: int| #[trigger] lt_at(name(j), name(j), q);
                    }
                }
                lemma_longest(s, p, rows(), b as int);
            },
            None => lemma_none(s, p, rows()),
        }
    }
    (best, Ghost(cost + 1))
}

} // verus!
