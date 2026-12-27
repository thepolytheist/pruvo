//! Whether two of a tag's attributes have the same name, in `N log N` (decision 0018, step 4): a
//! merge sort of the attributes by name, in the lexicographic order of their characters, then a
//! comparison of each name with the next. Two names are equal exactly when two neighbours in the
//! sorted order are.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{att_name, names_distinct};
use vstd::prelude::*;

verus! {

// --- The lexicographic order ------------------------------------------------------------------------

/// `a` comes before `b`, or is `b`, in the lexicographic order of their characters.
pub open spec fn lex_le(a: Seq<u32>, b: Seq<u32>) -> bool
    decreases a.len(),
{
    if a.len() == 0 {
        true
    } else if b.len() == 0 {
        false
    } else if a[0] != b[0] {
        a[0] < b[0]
    } else {
        lex_le(a.drop_first(), b.drop_first())
    }
}

/// Every two sequences are in order one way or the other.
pub proof fn lemma_lex_total(a: Seq<u32>, b: Seq<u32>)
    ensures
        lex_le(a, b) || lex_le(b, a),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_lex_total(a.drop_first(), b.drop_first());
    }
}

/// Two sequences in order both ways are the same.
pub proof fn lemma_lex_antisym(a: Seq<u32>, b: Seq<u32>)
    requires
        lex_le(a, b),
        lex_le(b, a),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_lex_antisym(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    } else {
        assert(b.len() == 0);
        assert(a =~= b);
    }
}

/// The order is transitive.
pub proof fn lemma_lex_trans(a: Seq<u32>, b: Seq<u32>, c: Seq<u32>)
    requires
        lex_le(a, b),
        lex_le(b, c),
    ensures
        lex_le(a, c),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_lex_trans(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

/// A sequence is in order with itself.
pub proof fn lemma_lex_refl(a: Seq<u32>)
    ensures
        lex_le(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_lex_refl(a.drop_first());
    }
}

/// After a common prefix of length `i`, the order is that of the rests.
proof fn lemma_lex_after(a: Seq<u32>, b: Seq<u32>, i: int)
    requires
        0 <= i <= a.len(),
        i <= b.len(),
        a.subrange(0, i) == b.subrange(0, i),
    ensures
        lex_le(a, b) == lex_le(a.subrange(i, a.len() as int), b.subrange(i, b.len() as int)),
    decreases i,
{
    if i > 0 {
        assert(a[0] == a.subrange(0, i)[0]);
        assert(b[0] == b.subrange(0, i)[0]);
        assert(a.drop_first().subrange(0, i - 1) =~= a.subrange(1, i));
        assert(b.drop_first().subrange(0, i - 1) =~= b.subrange(1, i));
        assert(a.subrange(1, i) =~= a.subrange(0, i).drop_first());
        assert(b.subrange(1, i) =~= b.subrange(0, i).drop_first());
        lemma_lex_after(a.drop_first(), b.drop_first(), i - 1);
        assert(a.drop_first().subrange(i - 1, a.len() - 1) =~= a.subrange(i, a.len() as int));
        assert(b.drop_first().subrange(i - 1, b.len() - 1) =~= b.subrange(i, b.len() as int));
    } else {
        assert(a.subrange(0, a.len() as int) =~= a);
        assert(b.subrange(0, b.len() as int) =~= b);
    }
}

/// How `t[a0..a1]` compares with `t[b0..b1]`: whether it is in order before it, and whether they
/// are the same. At most the shorter length plus two steps.
pub fn cmp_text(t: &[u32], a0: usize, a1: usize, b0: usize, b1: usize) -> (r: (bool, bool, Ghost<nat>))
    requires
        a0 <= a1 <= t@.len(),
        b0 <= b1 <= t@.len(),
    ensures
        r.0 == lex_le(t@.subrange(a0 as int, a1 as int), t@.subrange(b0 as int, b1 as int)),
        r.1 == (t@.subrange(a0 as int, a1 as int) == t@.subrange(b0 as int, b1 as int)),
        r.2@ <= (if a1 - a0 <= b1 - b0 { a1 - a0 } else { b1 - b0 }) + 2,
{
    cmp2(t, a0, a1, t, b0, b1)
}

/// As `cmp_text`, for `t[a0..a1]` and `u[b0..b1]` in two texts.
pub fn cmp2(t: &[u32], a0: usize, a1: usize, u: &[u32], b0: usize, b1: usize) -> (r: (bool, bool, Ghost<nat>))
    requires
        a0 <= a1 <= t@.len(),
        b0 <= b1 <= u@.len(),
    ensures
        r.0 == lex_le(t@.subrange(a0 as int, a1 as int), u@.subrange(b0 as int, b1 as int)),
        r.1 == (t@.subrange(a0 as int, a1 as int) == u@.subrange(b0 as int, b1 as int)),
        r.2@ <= (if a1 - a0 <= b1 - b0 { a1 - a0 } else { b1 - b0 }) + 2,
{
    let ghost x = t@.subrange(a0 as int, a1 as int);
    let ghost y = u@.subrange(b0 as int, b1 as int);
    // Read as slices of their own, so that the compiler can leave out the checks of the indices.
    let p = vstd::slice::slice_subrange(t, a0, a1);
    let q = vstd::slice::slice_subrange(u, b0, b1);
    let la = p.len();
    let lb = q.len();
    let m = if la <= lb {
        la
    } else {
        lb
    };
    let mut i: usize = 0;
    while i < m
        invariant
            x == t@.subrange(a0 as int, a1 as int),
            y == u@.subrange(b0 as int, b1 as int),
            a0 <= a1 <= t@.len(),
            b0 <= b1 <= u@.len(),
            x == p@,
            y == q@,
            la == p@.len(),
            lb == q@.len(),
            la == a1 - a0,
            lb == b1 - b0,
            m <= la && m <= lb,
            i <= m,
            x.subrange(0, i as int) == y.subrange(0, i as int),
        decreases m - i,
    {
        let ca = p[i];
        let cb = q[i];
        proof {
            assert(x[i as int] == ca);
            assert(y[i as int] == cb);
        }
        if ca != cb {
            proof {
                lemma_lex_after(x, y, i as int);
                let xr = x.subrange(i as int, x.len() as int);
                let yr = y.subrange(i as int, y.len() as int);
                assert(xr[0] == ca && yr[0] == cb);
                assert(x[i as int] != y[i as int]);
            }
            return (ca < cb, false, Ghost((i + 2) as nat));
        }
        proof {
            assert(x.subrange(0, i + 1) =~= x.subrange(0, i as int).push(ca));
            assert(y.subrange(0, i + 1) =~= y.subrange(0, i as int).push(cb));
        }
        i += 1;
    }
    proof {
        lemma_lex_after(x, y, m as int);
        let xr = x.subrange(m as int, x.len() as int);
        let yr = y.subrange(m as int, y.len() as int);
        if la == lb {
            assert(x =~= x.subrange(0, m as int));
            assert(y =~= y.subrange(0, m as int));
        } else {
            assert(x.len() != y.len());
        }
        if la <= lb {
            assert(xr.len() == 0);
        } else {
            assert(yr.len() == 0);
        }
    }
    (la <= lb, la == lb, Ghost((m + 2) as nat))
}

// --- Sorting attributes by name ---------------------------------------------------------------------

/// The name of attribute `x` of `v`.
pub open spec fn nm(t: Seq<u32>, v: Seq<Att>, x: int) -> Seq<u32> {
    att_name(t, v[x])
}

/// What comparing attribute `x`'s name may cost: its length plus two.
pub open spec fn w1(v: Seq<Att>, x: int) -> nat {
    if v[x].start <= v[x].name_end {
        (v[x].name_end - v[x].start + 2) as nat
    } else {
        2
    }
}

/// The comparison costs of the attributes `s` lists.
pub open spec fn wsum(v: Seq<Att>, s: Seq<usize>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        wsum(v, s.drop_last()) + w1(v, s.last() as int)
    }
}

/// The comparison costs of the attributes `a..b`.
pub open spec fn wrange(v: Seq<Att>, a: int, b: int) -> nat
    decreases b - a,
{
    if b <= a {
        0
    } else {
        wrange(v, a, b - 1) + w1(v, b - 1)
    }
}

/// `ceil(log2(m))`, and 0 for `m <= 1`: the depth of the merge sort.
pub open spec fn clog(m: nat) -> nat
    decreases m,
{
    if m <= 1 {
        0
    } else {
        1 + clog(((m + 1) / 2) as nat)
    }
}

/// `clog` grows with `m`.
pub proof fn lemma_clog_mono(m1: nat, m2: nat)
    requires
        m1 <= m2,
    ensures
        clog(m1) <= clog(m2),
    decreases m2,
{
    if m1 > 1 {
        lemma_clog_mono(((m1 + 1) / 2) as nat, ((m2 + 1) / 2) as nat);
    }
}

/// The attributes `s` lists are the attributes `a..b`, each once, in order of their names.
pub open spec fn sorted_perm(t: Seq<u32>, v: Seq<Att>, s: Seq<usize>, a: int, b: int) -> bool {
    &&& s.len() == b - a
    &&& forall|k: int| 0 <= k < s.len() ==> a <= #[trigger] s[k] < b
    &&& forall|p: int, q: int| 0 <= p < q < s.len() ==> #[trigger] s[p] != #[trigger] s[q]
    &&& forall|x: usize| a <= x < b ==> #[trigger] s.contains(x)
    &&& forall|p: int, q: int| 0 <= p < q < s.len() ==> lex_le(nm(t, v, #[trigger] s[p] as int), nm(t, v, #[trigger] s[q] as int))
}

/// The attributes have names inside the text.
pub open spec fn spans_ok(t: Seq<u32>, v: Seq<Att>, a: int, b: int) -> bool {
    &&& 0 <= a <= b <= v.len()
    &&& forall|x: int| a <= x < b ==> (#[trigger] v[x]).start <= v[x].name_end <= t.len()
}

/// The costs of two lists one after the other.
pub proof fn lemma_wsum_append(v: Seq<Att>, s1: Seq<usize>, s2: Seq<usize>)
    ensures
        wsum(v, s1 + s2) == wsum(v, s1) + wsum(v, s2),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        lemma_wsum_append(v, s1, s2.drop_last());
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        assert((s1 + s2).last() == s2.last());
    }
}

/// The cost of a list of one attribute.
proof fn lemma_wsum_one(v: Seq<Att>, x: usize)
    ensures
        wsum(v, seq![x]) == w1(v, x as int),
{
    reveal_with_fuel(wsum, 2);
    assert(seq![x].drop_last() =~= Seq::<usize>::empty());
}

/// The cost of a list without its entry `p`.
proof fn lemma_wsum_remove(v: Seq<Att>, s: Seq<usize>, p: int)
    requires
        0 <= p < s.len(),
    ensures
        wsum(v, s) == wsum(v, s.subrange(0, p) + s.subrange(p + 1, s.len() as int)) + w1(v, s[p] as int),
{
    let s1 = s.subrange(0, p);
    let s2 = s.subrange(p + 1, s.len() as int);
    assert(s =~= s1 + seq![s[p]] + s2);
    lemma_wsum_append(v, s1 + seq![s[p]], s2);
    lemma_wsum_append(v, s1, seq![s[p]]);
    lemma_wsum_append(v, s1, s2);
    lemma_wsum_one(v, s[p]);
}

/// The cost of a list of distinct attributes among `a..b` is at most that of all of them.
#[verifier::spinoff_prover]
pub proof fn lemma_wsum_le(v: Seq<Att>, s: Seq<usize>, a: int, b: int)
    requires
        0 <= a,
        b <= usize::MAX as int,
        forall|k: int| 0 <= k < s.len() ==> a <= #[trigger] s[k] < b,
        forall|p: int, q: int| 0 <= p < q < s.len() ==> #[trigger] s[p] != #[trigger] s[q],
    ensures
        wsum(v, s) <= wrange(v, a, b),
    decreases b - a,
{
    if b <= a {
        if s.len() > 0 {
            assert(a <= s[0] < b);
        }
        assert(s.len() == 0);
    } else {
        let top = (b - 1) as usize;
        assert(top as int == b - 1);
        if exists|p: int| 0 <= p < s.len() && s[p] == top {
            let p = choose|p: int| 0 <= p < s.len() && s[p] == top;
            assert(wrange(v, a, b) == wrange(v, a, b - 1) + w1(v, b - 1));
            let r = s.subrange(0, p) + s.subrange(p + 1, s.len() as int);
            lemma_wsum_remove(v, s, p);
            assert forall|k: int| 0 <= k < r.len() implies a <= #[trigger] r[k] < b - 1 by {
                if k < p {
                    assert(r[k] == s[k]);
                } else {
                    assert(r[k] == s[k + 1]);
                }
            }
            assert forall|x: int, y: int| 0 <= x < y < r.len() implies #[trigger] r[x] != #[trigger] r[y] by {
                let xs = if x < p { x } else { x + 1 };
                let ys = if y < p { y } else { y + 1 };
                assert(r[x] == s[xs] && r[y] == s[ys]);
            }
            lemma_wsum_le(v, r, a, b - 1);
        } else {
            assert forall|k: int| 0 <= k < s.len() implies a <= #[trigger] s[k] < b - 1 by {
                assert(s[k] != top);
            }
            lemma_wsum_le(v, s, a, b - 1);
            assert(wrange(v, a, b) == wrange(v, a, b - 1) + w1(v, b - 1));
        }
    }
}

/// The costs of `a..b` split at `m`.
pub proof fn lemma_wrange_split(v: Seq<Att>, a: int, m: int, b: int)
    requires
        a <= m <= b,
    ensures
        wrange(v, a, b) == wrange(v, a, m) + wrange(v, m, b),
    decreases b - m,
{
    if b > m {
        lemma_wrange_split(v, a, m, b - 1);
    }
}

/// One more entry in the cost of a prefix.
pub proof fn lemma_wsum_prefix(v: Seq<Att>, s: Seq<usize>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        wsum(v, s.subrange(0, i + 1)) == wsum(v, s.subrange(0, i)) + w1(v, s[i] as int),
{
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));
}

/// The merge's state: `out` holds `sa[..i]` and `sb[..j]` in order, each once, and every one of
/// them comes before every name still to read.
pub open spec fn merge_inv(
    t: Seq<u32>,
    v: Seq<Att>,
    sa: Seq<usize>,
    sb: Seq<usize>,
    out: Seq<usize>,
    i: int,
    j: int,
    a: int,
    b: int,
) -> bool {
    &&& 0 <= i <= sa.len()
    &&& 0 <= j <= sb.len()
    &&& out.len() == i + j
    &&& forall|k: int| 0 <= k < out.len() ==> a <= #[trigger] out[k] < b
    &&& forall|k: int| 0 <= k < out.len() ==> sa.subrange(0, i).contains(#[trigger] out[k]) || sb.subrange(0, j).contains(out[k])
    &&& forall|p: int| 0 <= p < i ==> out.contains(#[trigger] sa[p])
    &&& forall|p: int| 0 <= p < j ==> out.contains(#[trigger] sb[p])
    &&& forall|p: int, q: int| 0 <= p < q < out.len() ==> #[trigger] out[p] != #[trigger] out[q]
    &&& forall|p: int, q: int| 0 <= p < q < out.len() ==> lex_le(nm(t, v, #[trigger] out[p] as int), nm(t, v, #[trigger] out[q] as int))
    &&& forall|k: int, p: int| 0 <= k < out.len() && i <= p < sa.len() ==> lex_le(nm(t, v, #[trigger] out[k] as int), nm(t, v, #[trigger] sa[p] as int))
    &&& forall|k: int, p: int| 0 <= k < out.len() && j <= p < sb.len() ==> lex_le(nm(t, v, #[trigger] out[k] as int), nm(t, v, #[trigger] sb[p] as int))
}

/// The merge takes `x`, the next of one list, which comes before the rest of both.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_merge_take(
    t: Seq<u32>,
    v: Seq<Att>,
    sa: Seq<usize>,
    sb: Seq<usize>,
    out: Seq<usize>,
    i: int,
    j: int,
    a: int,
    mid: int,
    b: int,
    from_a: bool,
)
    requires
        merge_inv(t, v, sa, sb, out, i, j, a, b),
        sorted_perm(t, v, sa, a, mid),
        sorted_perm(t, v, sb, mid, b),
        from_a ==> i < sa.len(),
        !from_a ==> j < sb.len(),
        from_a && j < sb.len() ==> lex_le(nm(t, v, sa[i] as int), nm(t, v, sb[j] as int)),
        !from_a && i < sa.len() ==> lex_le(nm(t, v, sb[j] as int), nm(t, v, sa[i] as int)),
    ensures
        from_a ==> merge_inv(t, v, sa, sb, out.push(sa[i]), i + 1, j, a, b),
        !from_a ==> merge_inv(t, v, sa, sb, out.push(sb[j]), i, j + 1, a, b),
{
    let x = if from_a { sa[i] } else { sb[j] };
    let o2 = out.push(x);
    let (i2, j2) = if from_a { (i + 1, j) } else { (i, j + 1) };
    assert(o2[out.len() as int] == x);
    // `x` is in its own list before `i2` or `j2`, and in neither list's part read so far.
    if from_a {
        assert(sa.subrange(0, i2)[i] == x);
    } else {
        assert(sb.subrange(0, j2)[j] == x);
    }
    assert forall|k: int| 0 <= k < o2.len() implies a <= #[trigger] o2[k] < b by {
        if k < out.len() {
            assert(o2[k] == out[k]);
        }
    }
    assert forall|k: int| 0 <= k < o2.len() implies sa.subrange(0, i2).contains(#[trigger] o2[k]) || sb.subrange(0, j2).contains(
        o2[k],
    ) by {
        if k < out.len() {
            assert(o2[k] == out[k]);
            if sa.subrange(0, i).contains(out[k]) {
                let p = choose|p: int| 0 <= p < i && sa.subrange(0, i)[p] == out[k];
                assert(sa.subrange(0, i2)[p] == out[k]);
            } else {
                let p = choose|p: int| 0 <= p < j && sb.subrange(0, j)[p] == out[k];
                assert(sb.subrange(0, j2)[p] == out[k]);
            }
        }
    }
    assert forall|p: int| 0 <= p < i2 implies o2.contains(#[trigger] sa[p]) by {
        if p < i {
            let k = choose|k: int| 0 <= k < out.len() && out[k] == sa[p];
            assert(o2[k] == sa[p]);
        }
    }
    assert forall|p: int| 0 <= p < j2 implies o2.contains(#[trigger] sb[p]) by {
        if p < j {
            let k = choose|k: int| 0 <= k < out.len() && out[k] == sb[p];
            assert(o2[k] == sb[p]);
        }
    }
    assert forall|p: int, q: int| 0 <= p < q < o2.len() implies #[trigger] o2[p] != #[trigger] o2[q] by {
        if q < out.len() {
            assert(o2[p] == out[p] && o2[q] == out[q]);
        } else {
            assert(o2[p] == out[p]);
            // `out[p]` is in a part already read; `x` is not.
            if sa.subrange(0, i).contains(out[p]) {
                let r = choose|r: int| 0 <= r < i && sa.subrange(0, i)[r] == out[p];
                if from_a {
                    assert(sa[r] != sa[i]);
                } else {
                    assert(sa[r] < mid);
                }
            } else {
                let r = choose|r: int| 0 <= r < j && sb.subrange(0, j)[r] == out[p];
                if from_a {
                    assert(sb[r] >= mid);
                } else {
                    assert(sb[r] != sb[j]);
                }
            }
        }
    }
    assert forall|p: int, q: int| 0 <= p < q < o2.len() implies lex_le(nm(t, v, #[trigger] o2[p] as int), nm(t, v, #[trigger] o2[q] as int)) by {
        assert(o2[p] == out[p]);
        if q < out.len() {
            assert(o2[q] == out[q]);
        }
    }
    assert forall|k: int, p: int| 0 <= k < o2.len() && i2 <= p < sa.len() implies lex_le(nm(t, v, #[trigger] o2[k] as int), nm(t, v, #[trigger] sa[p] as int)) by {
        if k < out.len() {
            assert(o2[k] == out[k]);
        } else if from_a {
            assert(lex_le(nm(t, v, sa[i] as int), nm(t, v, sa[p] as int)));
        } else {
            assert(lex_le(nm(t, v, sa[i] as int), nm(t, v, sa[p] as int)) || p == i);
            if p > i {
                lemma_lex_trans(nm(t, v, sb[j] as int), nm(t, v, sa[i] as int), nm(t, v, sa[p] as int));
            }
        }
    }
    assert forall|k: int, p: int| 0 <= k < o2.len() && j2 <= p < sb.len() implies lex_le(nm(t, v, #[trigger] o2[k] as int), nm(t, v, #[trigger] sb[p] as int)) by {
        if k < out.len() {
            assert(o2[k] == out[k]);
        } else if !from_a {
            assert(lex_le(nm(t, v, sb[j] as int), nm(t, v, sb[p] as int)));
        } else {
            if p > j {
                lemma_lex_trans(nm(t, v, sa[i] as int), nm(t, v, sb[j] as int), nm(t, v, sb[p] as int));
            }
        }
    }
}

/// Merges two lists of attributes sorted by name, of `a..mid` and `mid..b`, into one of `a..b`.
/// Each step compares two names and costs at most the length of the one it takes, plus six.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
fn merge(t: &[u32], v: &[Att], sa: Vec<usize>, sb: Vec<usize>, Ghost(a): Ghost<int>, Ghost(mid): Ghost<int>, Ghost(b): Ghost<int>) -> (r: (Vec<usize>, Ghost<nat>))
    requires
        spans_ok(t@, v@, a, b),
        a <= mid <= b,
        sorted_perm(t@, v@, sa@, a, mid),
        sorted_perm(t@, v@, sb@, mid, b),
    ensures
        sorted_perm(t@, v@, r.0@, a, b),
        r.1@ <= wsum(v@, sa@) + wsum(v@, sb@) + 8 * (b - a) + 16,
{
    // Room for both lists at once: the pushes below never grow it. They hold `b - a` indices of `v`.
    #[allow(unused_variables)] // read by the proof below: the indices fit
    let n = v.len();
    proof {
        assert(sa@.len() + sb@.len() == b - a && b <= n);
    }
    let mut out: Vec<usize> = Vec::with_capacity(sa.len() + sb.len());
    let mut i: usize = 0;
    let mut j: usize = 0;
    let ghost mut cost: nat = 16;
    proof {
        assert(sa@.subrange(0, 0).len() == 0);
        assert(sb@.subrange(0, 0).len() == 0);
    }
    while i < sa.len() || j < sb.len()
        invariant
            spans_ok(t@, v@, a, b),
            a <= mid <= b,
            sorted_perm(t@, v@, sa@, a, mid),
            sorted_perm(t@, v@, sb@, mid, b),
            merge_inv(t@, v@, sa@, sb@, out@, i as int, j as int, a, b),
            cost <= wsum(v@, sa@.subrange(0, i as int)) + wsum(v@, sb@.subrange(0, j as int)) + 8 * (i + j) + 16,
        decreases sa.len() + sb.len() - i - j,
    {
        let ghost o0 = out@;
        let take_a = if i < sa.len() && j < sb.len() {
            let x = sa[i];
            let y = sb[j];
            proof {
                assert(a <= x < b && a <= y < b);
            }
            let (le, _eq, Ghost(cc)) = cmp_text(t, v[x].start, v[x].name_end, v[y].start, v[y].name_end);
            proof {
                if le {
                    assert(cc <= w1(v@, x as int));
                } else {
                    assert(cc <= w1(v@, y as int));
                    lemma_lex_total(nm(t@, v@, x as int), nm(t@, v@, y as int));
                }
                cost = cost + cc;
            }
            le
        } else {
            proof {
                if i < sa.len() {
                    cost = cost + 2;
                } else {
                    cost = cost + 2;
                }
            }
            i < sa.len()
        };
        if take_a {
            proof {
                lemma_merge_take(t@, v@, sa@, sb@, o0, i as int, j as int, a, mid, b, true);
                lemma_wsum_prefix(v@, sa@, i as int);
            }
            out.push(sa[i]);
            i += 1;
        } else {
            proof {
                lemma_merge_take(t@, v@, sa@, sb@, o0, i as int, j as int, a, mid, b, false);
                lemma_wsum_prefix(v@, sb@, j as int);
            }
            out.push(sb[j]);
            j += 1;
        }
        proof {
            cost = cost + 6;
        }
    }
    proof {
        assert(sa@.subrange(0, sa@.len() as int) =~= sa@);
        assert(sb@.subrange(0, sb@.len() as int) =~= sb@);
        assert forall|x: usize| a <= x < b implies #[trigger] out@.contains(x) by {
            if x < mid {
                assert(sa@.contains(x));
                let p = choose|p: int| 0 <= p < sa@.len() && sa@[p] == x;
                assert(out@.contains(sa@[p]));
            } else {
                assert(sb@.contains(x));
                let p = choose|p: int| 0 <= p < sb@.len() && sb@[p] == x;
                assert(out@.contains(sb@[p]));
            }
        }
    }
    (out, Ghost(cost))
}

/// The bound on sorting `m` attributes whose comparisons cost `w`.
pub open spec fn sort_bound(w: nat, m: nat) -> nat {
    20 * (w + m) * (clog(m) + 1) + 24 * m + 1
}

/// The two halves of a sort fit its bound.
proof fn lemma_sort_bound(wa: nat, wb: nat, ma: nat, mb: nat, wsa: nat, wsb: nat, ca: nat, cb: nat, cm: nat)
    requires
        ma == (ma + mb) / 2,
        mb == ma + mb - (ma + mb) / 2,
        ma + mb >= 2,
        ca <= sort_bound(wa, ma),
        cb <= sort_bound(wb, mb),
        wsa <= wa,
        wsb <= wb,
        cm <= wsa + wsb + 8 * (ma + mb) + 16,
    ensures
        ca + cb + cm + 1 <= sort_bound(wa + wb, ma + mb),
{
    let m = ma + mb;
    let c = clog(m);
    assert(mb == ((m + 1) / 2) as nat);
    assert(c == 1 + clog(mb));
    lemma_clog_mono(ma, mb);
    let ka = clog(ma) + 1;
    let kb = clog(mb) + 1;
    assert(ka <= c && kb <= c);
    assert(20 * (wa + ma) * ka <= 20 * (wa + ma) * c) by (nonlinear_arith)
        requires ka <= c;
    assert(20 * (wb + mb) * kb <= 20 * (wb + mb) * c) by (nonlinear_arith)
        requires kb <= c;
    assert(20 * (wa + ma) * c + 20 * (wb + mb) * c == 20 * (wa + wb + m) * c) by (nonlinear_arith)
        requires m == ma + mb;
    assert(20 * (wa + wb + m) * (c + 1) == 20 * (wa + wb + m) * c + 20 * (wa + wb + m)) by (nonlinear_arith);
}

/// Three attributes `a..a+3`, listed once each with each name in order before the next: sorted.
proof fn lemma_three(t: Seq<u32>, v: Seq<Att>, s: Seq<usize>, a: int)
    requires
        s.len() == 3,
        s.contains(a as usize) && s.contains((a + 1) as usize) && s.contains((a + 2) as usize),
        forall|k: int| 0 <= k < 3 ==> a <= #[trigger] s[k] < a + 3,
        s[0] != s[1] && s[1] != s[2] && s[0] != s[2],
        lex_le(nm(t, v, s[0] as int), nm(t, v, s[1] as int)),
        lex_le(nm(t, v, s[1] as int), nm(t, v, s[2] as int)),
    ensures
        sorted_perm(t, v, s, a, a + 3),
{
    lemma_lex_trans(nm(t, v, s[0] as int), nm(t, v, s[1] as int), nm(t, v, s[2] as int));
    assert forall|x: usize| a <= x < a + 3 implies #[trigger] s.contains(x) by {
        if x == a {
        } else if x == a + 1 {
        } else {
            assert(x == a + 2);
        }
    }
    assert forall|p: int, q: int| 0 <= p < q < s.len() implies lex_le(nm(t, v, #[trigger] s[p] as int), nm(t, v, #[trigger] s[q] as int)) by {
        if p == 0 && q == 2 {
        }
    }
}

/// Sorts the attributes `a..b`, at least one, by name: the merge sort, by halves.
#[verifier::spinoff_prover]
pub fn sort_atts(t: &[u32], v: &[Att], a: usize, b: usize) -> (r: (Vec<usize>, Ghost<nat>))
    requires
        spans_ok(t@, v@, a as int, b as int),
        a < b,
    ensures
        sorted_perm(t@, v@, r.0@, a as int, b as int),
        r.1@ <= sort_bound(wrange(v@, a as int, b as int), (b - a) as nat),
    decreases b - a,
{
    if b - a == 1 {
        let out: Vec<usize> = vec![a];
        proof {
            assert forall|x: usize| a <= x < b implies #[trigger] out@.contains(x) by {
                assert(out@[0] == x);
            }
        }
        return (out, Ghost(20));
    }
    // Two attributes: one comparison and one allocation, where the halves would take three.
    if b - a == 2 {
        let x = a;
        let y = a + 1;
        let (le, _eq, Ghost(cc)) = cmp_text(t, v[x].start, v[x].name_end, v[y].start, v[y].name_end);
        let out: Vec<usize> = if le { vec![x, y] } else { vec![y, x] };
        proof {
            assert(nm(t@, v@, x as int) == t@.subrange(v@[x as int].start as int, v@[x as int].name_end as int));
            assert(nm(t@, v@, y as int) == t@.subrange(v@[y as int].start as int, v@[y as int].name_end as int));
            if !le {
                lemma_lex_total(nm(t@, v@, x as int), nm(t@, v@, y as int));
            }
            assert forall|z: usize| a <= z < b implies #[trigger] out@.contains(z) by {
                if z == x {
                    if le { assert(out@[0] == z); } else { assert(out@[1] == z); }
                } else {
                    if le { assert(out@[1] == z); } else { assert(out@[0] == z); }
                }
            }
            reveal_with_fuel(wrange, 3);
            assert(cc <= w1(v@, x as int));
            assert(sort_bound(wrange(v@, a as int, b as int), 2) >= 20 * 2 * 2) by (nonlinear_arith)
                requires sort_bound(wrange(v@, a as int, b as int), 2) == 20 * (wrange(v@, a as int, b as int) + 2) * (clog(2) + 1) + 49, clog(2) + 1 >= 1;
            assert(wrange(v@, a as int, b as int) == w1(v@, x as int) + w1(v@, y as int));
            assert(sort_bound(wrange(v@, a as int, b as int), 2) >= wrange(v@, a as int, b as int) + 49) by (nonlinear_arith)
                requires sort_bound(wrange(v@, a as int, b as int), 2) == 20 * (wrange(v@, a as int, b as int) + 2) * (clog(2) + 1) + 49, clog(2) + 1 >= 1;
        }
        return (out, Ghost(cc + 3));
    }
    // Three, the commonest case after: three comparisons and one allocation, where the halves
    // would take three allocations.
    if b - a == 3 {
        let x0 = a;
        let x1 = a + 1;
        let x2 = a + 2;
        let (l01, _e, Ghost(c01)) = cmp_text(t, v[x0].start, v[x0].name_end, v[x1].start, v[x1].name_end);
        let (l12, _e, Ghost(c12)) = cmp_text(t, v[x1].start, v[x1].name_end, v[x2].start, v[x2].name_end);
        let (l02, _e, Ghost(c02)) = cmp_text(t, v[x0].start, v[x0].name_end, v[x2].start, v[x2].name_end);
        let ghost n0 = nm(t@, v@, x0 as int);
        let ghost n1 = nm(t@, v@, x1 as int);
        let ghost n2 = nm(t@, v@, x2 as int);
        proof {
            lemma_lex_total(n0, n1);
            lemma_lex_total(n1, n2);
            lemma_lex_total(n0, n2);
        }
        let out: Vec<usize> = if l01 {
            if l12 {
                vec![x0, x1, x2]
            } else if l02 {
                vec![x0, x2, x1]
            } else {
                vec![x2, x0, x1]
            }
        } else if l02 {
            vec![x1, x0, x2]
        } else if l12 {
            vec![x1, x2, x0]
        } else {
            vec![x2, x1, x0]
        };
        proof {
            assert(out@.contains(x0) && out@.contains(x1) && out@.contains(x2)) by {
                assert(out@[0] == x0 || out@[1] == x0 || out@[2] == x0);
                assert(out@[0] == x1 || out@[1] == x1 || out@[2] == x1);
                assert(out@[0] == x2 || out@[1] == x2 || out@[2] == x2);
            }
            lemma_three(t@, v@, out@, a as int);
            reveal_with_fuel(wrange, 4);
            assert(c01 <= w1(v@, x0 as int) && c12 <= w1(v@, x1 as int) && c02 <= w1(v@, x2 as int));
            assert(wrange(v@, a as int, b as int) == w1(v@, x0 as int) + w1(v@, x1 as int) + w1(v@, x2 as int));
            assert(sort_bound(wrange(v@, a as int, b as int), 3) >= wrange(v@, a as int, b as int) + 50) by (nonlinear_arith)
                requires sort_bound(wrange(v@, a as int, b as int), 3) == 20 * (wrange(v@, a as int, b as int) + 3) * (clog(3) + 1) + 73, clog(3) + 1 >= 1;
        }
        return (out, Ghost(c01 + c12 + c02 + 4));
    }
    let mid = a + (b - a) / 2;
    let (sa, Ghost(ca)) = sort_atts(t, v, a, mid);
    let (sb, Ghost(cb)) = sort_atts(t, v, mid, b);
    let (out, Ghost(cm)) = merge(t, v, sa, sb, Ghost(a as int), Ghost(mid as int), Ghost(b as int));
    proof {
        lemma_wsum_le(v@, sa@, a as int, mid as int);
        lemma_wsum_le(v@, sb@, mid as int, b as int);
        lemma_wrange_split(v@, a as int, mid as int, b as int);
        lemma_sort_bound(
            wrange(v@, a as int, mid as int),
            wrange(v@, mid as int, b as int),
            (mid - a) as nat,
            (b - mid) as nat,
            wsum(v@, sa@),
            wsum(v@, sb@),
            ca,
            cb,
            cm,
        );
    }
    (out, Ghost(ca + cb + cm + 1))
}

/// In the sorted order, two names are equal exactly when two neighbours' are.
proof fn lemma_sorted_dups(t: Seq<u32>, v: Seq<Att>, s: Seq<usize>, lo: int, hi: int)
    requires
        0 <= lo,
        hi <= usize::MAX as int,
        sorted_perm(t, v, s, lo, hi),
        forall|k: int| 0 <= k < s.len() - 1 ==> nm(t, v, #[trigger] s[k] as int) != nm(t, v, s[k + 1] as int),
    ensures
        names_distinct(t, v, lo, hi),
{
    assert forall|x: int, y: int| lo <= x < y < hi implies att_name(t, #[trigger] v[x]) != att_name(t, #[trigger] v[y]) by {
        if att_name(t, v[x]) == att_name(t, v[y]) {
            let xu = x as usize;
            let yu = y as usize;
            assert(xu as int == x && yu as int == y);
            assert(lo <= xu < hi && lo <= yu < hi);
            assert(s.contains(xu));
            assert(s.contains(yu));
            let px = choose|p: int| 0 <= p < s.len() && s[p] == xu;
            let py = choose|p: int| 0 <= p < s.len() && s[p] == yu;
            let (p, q) = if px < py { (px, py) } else { (py, px) };
            assert(p != q);
            assert(nm(t, v, s[p] as int) == nm(t, v, s[q] as int));
            if p + 1 < q {
                assert(lex_le(nm(t, v, s[p] as int), nm(t, v, s[p + 1] as int)));
                assert(lex_le(nm(t, v, s[p + 1] as int), nm(t, v, s[q] as int)));
                lemma_lex_antisym(nm(t, v, s[p] as int), nm(t, v, s[p + 1] as int));
            }
            assert(nm(t, v, s[p] as int) != nm(t, v, s[p + 1] as int));
        }
    }
}

/// The cost of a prefix of a sorted list of `lo..hi` is at most that of all of `lo..hi`.
proof fn lemma_prefix_le(v: Seq<Att>, s: Seq<usize>, lo: int, hi: int, k: int)
    requires
        0 <= lo,
        hi <= usize::MAX as int,
        0 <= k <= s.len(),
        forall|q: int| 0 <= q < s.len() ==> lo <= #[trigger] s[q] < hi,
        forall|p: int, q: int| 0 <= p < q < s.len() ==> #[trigger] s[p] != #[trigger] s[q],
    ensures
        wsum(v, s.subrange(0, k)) <= wrange(v, lo, hi),
{
    let sk = s.subrange(0, k);
    assert forall|q: int| 0 <= q < sk.len() implies lo <= #[trigger] sk[q] < hi by {
        assert(sk[q] == s[q]);
    }
    assert forall|p: int, q: int| 0 <= p < q < sk.len() implies #[trigger] sk[p] != #[trigger] sk[q] by {
        assert(sk[p] == s[p] && sk[q] == s[q]);
    }
    lemma_wsum_le(v, sk, lo, hi);
}

/// Two neighbours with the same name are two attributes with the same name.
proof fn lemma_dup_found(t: Seq<u32>, v: Seq<Att>, s: Seq<usize>, lo: int, hi: int, k: int)
    requires
        sorted_perm(t, v, s, lo, hi),
        0 <= k < s.len() - 1,
        nm(t, v, s[k] as int) == nm(t, v, s[k + 1] as int),
    ensures
        !names_distinct(t, v, lo, hi),
{
    let x = s[k] as int;
    let y = s[k + 1] as int;
    assert(x != y);
    if x < y {
        assert(att_name(t, v[x]) == att_name(t, v[y]));
    } else {
        assert(att_name(t, v[y]) == att_name(t, v[x]));
    }
}

/// Whether no two of the attributes `lo..hi` have the same name: sort them by name, then compare
/// each with the next.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn distinct_names(t: &[u32], v: &[Att], lo: usize, hi: usize) -> (r: (bool, Ghost<nat>))
    requires
        spans_ok(t@, v@, lo as int, hi as int),
    ensures
        r.0 == names_distinct(t@, v@, lo as int, hi as int),
        r.1@ <= sort_bound(wrange(v@, lo as int, hi as int), (hi - lo) as nat) + wrange(v@, lo as int, hi as int) + 2 * (hi
            - lo) + 2,
{
    if hi - lo < 2 {
        return (true, Ghost(1));
    }
    // Two names, the commonest case after one: compared directly, without sorting.
    if hi - lo == 2 {
        let x = lo;
        let y = lo + 1;
        let (_le, eq, Ghost(cc)) = cmp_text(t, v[x].start, v[x].name_end, v[y].start, v[y].name_end);
        proof {
            assert(wrange(v@, lo as int, hi as int) == w1(v@, x as int) + w1(v@, y as int)) by {
                reveal_with_fuel(wrange, 3);
            }
            assert(cc <= w1(v@, x as int));
        }
        return (!eq, Ghost(cc + 1));
    }
    let (s, Ghost(c0)) = sort_atts(t, v, lo, hi);
    proof {
        lemma_wsum_le(v@, s@, lo as int, hi as int);
    }
    let n = s.len();
    if n < 2 {
        proof {
            lemma_sorted_dups(t@, v@, s@, lo as int, hi as int);
        }
        return (true, Ghost(c0 + 1));
    }
    let mut k: usize = 0;
    let ghost mut cost: nat = c0 + 1;
    while k + 1 < n
        invariant
            n == s@.len(),
            n >= 2,
            k + 1 <= n,
            spans_ok(t@, v@, lo as int, hi as int),
            sorted_perm(t@, v@, s@, lo as int, hi as int),
            forall|q: int| 0 <= q < k ==> nm(t@, v@, #[trigger] s@[q] as int) != nm(t@, v@, s@[q + 1] as int),
            cost <= c0 + 1 + wsum(v@, s@.subrange(0, k as int)) + 2 * k,
            c0 <= sort_bound(wrange(v@, lo as int, hi as int), (hi - lo) as nat),
        decreases n - k,
    {
        let x = s[k];
        let y = s[k + 1];
        proof {
            assert(lo <= x < hi && lo <= y < hi);
        }
        let (_le, eq, Ghost(cc)) = cmp_text(t, v[x].start, v[x].name_end, v[y].start, v[y].name_end);
        if eq {
            proof {
                lemma_dup_found(t@, v@, s@, lo as int, hi as int, k as int);
                assert(cc <= w1(v@, x as int));
                lemma_wsum_prefix(v@, s@, k as int);
                lemma_prefix_le(v@, s@, lo as int, hi as int, k + 1);
                assert(wsum(v@, s@.subrange(0, k + 1)) <= wrange(v@, lo as int, hi as int));
                assert(cost + cc <= c0 + 1 + wsum(v@, s@.subrange(0, k + 1)) + 2 * k);
                assert(c0 <= sort_bound(wrange(v@, lo as int, hi as int), (hi - lo) as nat));
                assert(n == hi - lo);
            }
            return (false, Ghost(cost + cc + 2));
        }
        proof {
            assert(cc <= w1(v@, x as int));
            lemma_wsum_prefix(v@, s@, k as int);
            cost = cost + cc + 2;
        }
        k += 1;
    }
    proof {
        lemma_sorted_dups(t@, v@, s@, lo as int, hi as int);
        lemma_prefix_le(v@, s@, lo as int, hi as int, k as int);
    }
    (true, Ghost(cost + 1))
}

} // verus!
