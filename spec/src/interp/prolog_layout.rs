//! Layout lemmas for the XML declaration (XML 1.0 (Fifth Edition) §2.8, §2.9 and §4.3.3):
//! where whitespace ends, and the shape of every `name = "value"` part. The checker
//! [`crate::interp::xml_decl::is_xml_decl`] uses these to find the one way an `XMLDecl`
//! splits.

#[cfg(verus_only)]
use crate::common::{p_s, space};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::grammar::*;
#[cfg(verus_only)]
use crate::prolog::p_eq;
use vstd::prelude::*;

verus! {

/// `f` is the index of the first non-whitespace character of `x` (or `x.len()`).
pub open spec fn first_nonspace(x: Seq<u32>, f: int) -> bool {
    &&& 0 <= f <= x.len()
    &&& forall|j: int| 0 <= j < f ==> space()(#[trigger] x[j])
    &&& f < x.len() ==> !space()(x[f])
}

/// Every string of `r` starts with a non-whitespace character.
pub open spec fn starts_nonspace(r: Lang) -> bool {
    forall|y: Seq<u32>| #[trigger] r(y) ==> y.len() > 0 && !space()(y[0])
}

/// `S R` splits at the first non-whitespace character.
pub proof fn lemma_s_then(r: Lang, x: Seq<u32>, f: int)
    requires
        first_nonspace(x, f),
        starts_nonspace(r),
    ensures
        cat(p_s(), r)(x) == (f >= 1 && r(x.subrange(f, x.len() as int))),
{
    if cat(p_s(), r)(x) {
        let i = choose|i: int|
            0 <= i <= x.len() && p_s()(x.subrange(0, i)) && r(x.subrange(i, x.len() as int));
        let sp = x.subrange(0, i);
        let rest = x.subrange(i, x.len() as int);
        lemma_plus_class(space(), sp);
        assert(rest[0] == x[i]);
        if f < i {
            assert(sp[f] == x[f]);
        }
        assert(i == f);
    }
    if f >= 1 && r(x.subrange(f, x.len() as int)) {
        let sp = x.subrange(0, f);
        assert forall|j: int| 0 <= j < sp.len() implies space()(#[trigger] sp[j]) by {
            assert(sp[j] == x[j]);
        }
        lemma_plus_class(space(), sp);
    }
}

/// `S? R` splits at the first non-whitespace character.
pub proof fn lemma_opt_s_then(r: Lang, x: Seq<u32>, f: int)
    requires
        first_nonspace(x, f),
        starts_nonspace(r),
    ensures
        cat(opt(p_s()), r)(x) == r(x.subrange(f, x.len() as int)),
{
    if cat(opt(p_s()), r)(x) {
        let i = choose|i: int|
            0 <= i <= x.len() && opt(p_s())(x.subrange(0, i)) && r(x.subrange(i, x.len() as int));
        let sp = x.subrange(0, i);
        let rest = x.subrange(i, x.len() as int);
        lemma_plus_class(space(), sp);
        assert(rest[0] == x[i]);
        if f < i {
            assert(sp[f] == x[f]);
        }
        assert(i == f);
    }
    if r(x.subrange(f, x.len() as int)) {
        let sp = x.subrange(0, f);
        assert forall|j: int| 0 <= j < sp.len() implies space()(#[trigger] sp[j]) by {
            assert(sp[j] == x[j]);
        }
        lemma_plus_class(space(), sp);
        assert(opt(p_s())(sp));
    }
}


/// `'` or `"`.
pub open spec fn is_quote(c: u32) -> bool {
    c == 0x27 || c == 0x22
}

/// `"v"` or `'v'`.
pub open spec fn quoted(v: Lang) -> Lang {
    alt(
        cat(lit(seq![0x27u32]), cat(v, lit(seq![0x27u32]))),
        cat(lit(seq![0x22u32]), cat(v, lit(seq![0x22u32]))),
    )
}

pub proof fn lemma_quoted_value(v: Lang, z: Seq<u32>)
    ensures
        quoted(v)(z) == (z.len() >= 2 && is_quote(z[0]) && z[z.len() - 1] == z[0] && v(
            z.subrange(1, z.len() - 1),
        )),
{
    lemma_delimited(seq![0x27u32], v, seq![0x27u32], z);
    lemma_delimited(seq![0x22u32], v, seq![0x22u32], z);
    if z.len() >= 1 {
        assert(z.subrange(0, 1)[0] == z[0]);
        assert(z.subrange(z.len() - 1, z.len() as int)[0] == z[z.len() - 1]);
        if z[0] == 0x27 {
            assert(z.subrange(0, 1) =~= seq![0x27u32]);
        }
        if z[0] == 0x22 {
            assert(z.subrange(0, 1) =~= seq![0x22u32]);
        }
        if z[z.len() - 1] == 0x27 {
            assert(z.subrange(z.len() - 1, z.len() as int) =~= seq![0x27u32]);
        }
        if z[z.len() - 1] == 0x22 {
            assert(z.subrange(z.len() - 1, z.len() as int) =~= seq![0x22u32]);
        }
    }
}

/// `t R` with a non-empty literal `t` starts with `t[0]`.
proof fn lemma_lit_then_starts(t: Seq<u32>, b: Lang)
    requires
        t.len() > 0,
        !space()(t[0]),
    ensures
        starts_nonspace(cat(lit(t), b)),
{
    assert forall|y: Seq<u32>| #[trigger] cat(lit(t), b)(y) implies y.len() > 0 && !space()(
        y[0],
    ) by {
        lemma_cat_lit_left(t, b, y);
        assert(y.subrange(0, t.len() as int)[0] == y[0]);
    }
}

/// `Eq Q`: the `=` is the first non-whitespace character, and `Q` starts at the next one.
pub proof fn lemma_eq_then(q: Lang, y: Seq<u32>, g1: int, g2: int)
    requires
        starts_nonspace(q),
        first_nonspace(y, g1),
        g1 < y.len() ==> first_nonspace(y.subrange(g1 + 1, y.len() as int), g2),
    ensures
        cat(p_eq(), q)(y) == (g1 < y.len() && y[g1] == 0x3D && q(
            y.subrange(g1 + 1 + g2, y.len() as int),
        )),
{
    reveal_strlit("=");
    assert(str("=") =~= seq![0x3Du32]);
    let eq_rest = cat(lit(str("=")), opt(p_s()));
    let x1 = cat(eq_rest, q);
    let x2 = cat(lit(str("=")), cat(opt(p_s()), q));
    lemma_cat_assoc(opt(p_s()), eq_rest, q, y);
    assert forall|z: Seq<u32>| #[trigger] x1(z) == x2(z) by {
        lemma_cat_assoc(lit(str("=")), opt(p_s()), q, z);
    }
    assert(x1 =~= x2);
    lemma_lit_then_starts(str("="), cat(opt(p_s()), q));
    lemma_opt_s_then(x2, y, g1);
    let z = y.subrange(g1, y.len() as int);
    lemma_cat_lit_left(str("="), cat(opt(p_s()), q), z);
    if g1 < y.len() {
        assert(z.subrange(0, 1)[0] == y[g1]);
        if y[g1] == 0x3D {
            assert(z.subrange(0, 1) =~= seq![0x3Du32]);
        }
        let w = z.subrange(1, z.len() as int);
        assert(w =~= y.subrange(g1 + 1, y.len() as int));
        lemma_opt_s_then(q, w, g2);
        assert(w.subrange(g2, w.len() as int) =~= y.subrange(g1 + 1 + g2, y.len() as int));
    }
}

/// `S 'kw' Eq ("'" v "'" | '"' v '"')`, the shape of [24], [80] and [32].
pub open spec fn kv(kw: Seq<u32>, v: Lang) -> Lang {
    cat(p_s(), cat(lit(kw), cat(p_eq(), quoted(v))))
}

/// A keyword the layout lemmas accept: non-empty, with no whitespace, `=` or quote.
pub open spec fn plain_keyword(kw: Seq<u32>) -> bool {
    &&& kw.len() > 0
    &&& forall|i: int|
        0 <= i < kw.len() ==> !space()(#[trigger] kw[i]) && kw[i] != 0x3D && !is_quote(kw[i])
}

/// The structure of a `kv` string, given its whitespace boundaries: `f1` (end of the
/// leading `S`), `g1` (end of the whitespace after the keyword), `g2` (end of the whitespace
/// after `=`), each relative to where its scan starts.
pub proof fn lemma_kv(kw: Seq<u32>, v: Lang, x: Seq<u32>, f1: int, g1: int, g2: int)
    requires
        plain_keyword(kw),
        first_nonspace(x, f1),
        f1 + kw.len() <= x.len() ==> first_nonspace(x.subrange(f1 + kw.len(), x.len() as int), g1),
        f1 + kw.len() + g1 < x.len() ==> first_nonspace(
            x.subrange(f1 + kw.len() + g1 + 1, x.len() as int),
            g2,
        ),
    ensures
        kv(kw, v)(x) == (f1 >= 1 && f1 + kw.len() <= x.len() && f1 + kw.len() + g1 < x.len()
            && x.subrange(
            f1,
            f1 + kw.len(),
        ) == kw && x[f1 + kw.len() + g1] == 0x3D && quoted(v)(
            x.subrange(f1 + kw.len() + g1 + 1 + g2, x.len() as int),
        )),
{
    let e = f1 + kw.len();
    let q = quoted(v);
    assert forall|z: Seq<u32>| #[trigger] q(z) implies z.len() > 0 && !space()(z[0]) by {
        lemma_quoted_value(v, z);
    }
    lemma_lit_then_starts(kw, cat(p_eq(), q));
    lemma_s_then(cat(lit(kw), cat(p_eq(), q)), x, f1);
    let y = x.subrange(f1, x.len() as int);
    lemma_cat_lit_left(kw, cat(p_eq(), q), y);
    if e <= x.len() {
        let w = y.subrange(kw.len() as int, y.len() as int);
        assert(w =~= x.subrange(e, x.len() as int));
        assert(y.subrange(0, kw.len() as int) =~= x.subrange(f1, e));
        if g1 < w.len() {
            assert(w[g1] == x[e + g1]);
            assert(w.subrange(g1 + 1, w.len() as int) =~= x.subrange(e + g1 + 1, x.len() as int));
            assert(w.subrange(g1 + 1 + g2, w.len() as int) =~= x.subrange(
                e + g1 + 1 + g2,
                x.len() as int,
            ));
        }
        lemma_eq_then(q, w, g1, g2);
    }
}


// --- Counting quotes --------------------------------------------------------------------

/// The number of quote characters in `x`.
pub open spec fn qcount(x: Seq<u32>) -> nat
    decreases x.len(),
{
    if x.len() == 0 {
        0
    } else {
        qcount(x.drop_last()) + if is_quote(x.last()) {
            1nat
        } else {
            0nat
        }
    }
}

/// `x` ends with a quote and contains exactly two: the shape of every `kv` string.
pub open spec fn quote_shape(x: Seq<u32>) -> bool {
    x.len() >= 1 && is_quote(x[x.len() - 1]) && qcount(x) == 2
}

pub proof fn lemma_qcount_append(a: Seq<u32>, b: Seq<u32>)
    ensures
        qcount(a + b) == qcount(a) + qcount(b),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_qcount_append(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    } else {
        assert(a + b =~= a);
    }
}

pub proof fn lemma_qcount_none(y: Seq<u32>)
    requires
        forall|j: int| 0 <= j < y.len() ==> !is_quote(#[trigger] y[j]),
    ensures
        qcount(y) == 0,
    decreases y.len(),
{
    if y.len() > 0 {
        let p = y.drop_last();
        assert forall|j: int| 0 <= j < p.len() implies !is_quote(#[trigger] p[j]) by {
            assert(p[j] == y[j]);
        }
        lemma_qcount_none(p);
    }
}

pub proof fn lemma_qcount_one(c: u32)
    ensures
        qcount(seq![c]) == if is_quote(c) {
            1nat
        } else {
            0nat
        },
{
    reveal_with_fuel(qcount, 2);
    assert(seq![c].drop_last() =~= Seq::<u32>::empty());
    assert(seq![c].last() == c);
    assert(qcount(Seq::<u32>::empty()) == 0);
}

/// Prefixes have no more quotes than the whole.
pub proof fn lemma_qcount_prefix(x: Seq<u32>, i: int)
    requires
        0 <= i <= x.len(),
    ensures
        qcount(x.subrange(0, i)) <= qcount(x),
{
    lemma_qcount_append(x.subrange(0, i), x.subrange(i, x.len() as int));
    assert(x.subrange(0, i) + x.subrange(i, x.len() as int) =~= x);
}

/// Two prefixes of `x` with the `kv` quote shape are the same prefix.
pub proof fn lemma_quote_shape_unique(x: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= x.len(),
        0 <= j <= x.len(),
        quote_shape(x.subrange(0, i)),
        quote_shape(x.subrange(0, j)),
    ensures
        i == j,
{
    if i < j {
        let mid = x.subrange(i, j - 1);
        lemma_qcount_append(x.subrange(0, i), mid);
        lemma_qcount_append(x.subrange(0, i) + mid, seq![x[j - 1]]);
        lemma_qcount_one(x[j - 1]);
        assert(x.subrange(0, i) + mid + seq![x[j - 1]] =~= x.subrange(0, j));
        assert(x.subrange(0, j)[j - 1] == x[j - 1]);
    } else if j < i {
        let mid = x.subrange(j, i - 1);
        lemma_qcount_append(x.subrange(0, j), mid);
        lemma_qcount_append(x.subrange(0, j) + mid, seq![x[i - 1]]);
        lemma_qcount_one(x[i - 1]);
        assert(x.subrange(0, j) + mid + seq![x[i - 1]] =~= x.subrange(0, i));
        assert(x.subrange(0, i)[i - 1] == x[i - 1]);
    }
}

// --- First non-whitespace character -----------------------------------------------------

/// The index of the first non-whitespace character of `x` (or `x.len()`).
pub open spec fn fns_index(x: Seq<u32>) -> int
    decreases x.len(),
{
    if x.len() == 0 {
        0
    } else if !space()(x[0]) {
        0
    } else {
        1 + fns_index(x.subrange(1, x.len() as int))
    }
}

pub proof fn lemma_fns_index(x: Seq<u32>)
    ensures
        first_nonspace(x, fns_index(x)),
    decreases x.len(),
{
    if x.len() > 0 && space()(x[0]) {
        let r = x.subrange(1, x.len() as int);
        lemma_fns_index(r);
        assert forall|j: int| 0 <= j < fns_index(x) implies space()(#[trigger] x[j]) by {
            if j > 0 {
                assert(r[j - 1] == x[j]);
            }
        }
        if fns_index(x) < x.len() {
            assert(r[fns_index(r)] == x[fns_index(x)]);
        }
    }
}

pub proof fn lemma_fns_unique(x: Seq<u32>, f: int, g: int)
    requires
        first_nonspace(x, f),
        first_nonspace(x, g),
    ensures
        f == g,
{
}

/// The first non-whitespace character of `x` exists and is `ch`.
pub open spec fn fns_char_is(x: Seq<u32>, ch: u32) -> bool {
    let f = fns_index(x);
    f < x.len() && x[f] == ch
}

/// A non-empty prefix whose first non-whitespace character is inside it fixes that of `x`.
pub proof fn lemma_fns_prefix(x: Seq<u32>, i: int, ch: u32)
    requires
        0 <= i <= x.len(),
        fns_char_is(x.subrange(0, i), ch),
    ensures
        fns_char_is(x, ch),
{
    let p = x.subrange(0, i);
    lemma_fns_index(p);
    lemma_fns_index(x);
    let f = fns_index(p);
    assert forall|j: int| 0 <= j < f implies space()(#[trigger] x[j]) by {
        assert(p[j] == x[j]);
    }
    assert(p[f] == x[f]);
    assert(first_nonspace(x, f));
    lemma_fns_unique(x, f, fns_index(x));
}

// --- The shape of `kv` strings ----------------------------------------------------------

/// Strings of `v` contain no quotes.
pub open spec fn no_quotes(v: Lang) -> bool {
    forall|y: Seq<u32>| #[trigger] v(y) ==> forall|j: int| 0 <= j < y.len() ==> !is_quote(y[j])
}

/// Every `kv` string has exactly two quotes, ends with one, and starts (after whitespace)
/// with the keyword's first letter.
pub proof fn lemma_kv_shape(kw: Seq<u32>, v: Lang, x: Seq<u32>)
    requires
        plain_keyword(kw),
        no_quotes(v),
        kv(kw, v)(x),
    ensures
        quote_shape(x),
        fns_char_is(x, kw[0]),
{
    let f1 = fns_index(x);
    lemma_fns_index(x);
    let e = f1 + kw.len();
    let w1 = x.subrange(e, x.len() as int);
    let g1 = fns_index(w1);
    lemma_fns_index(w1);
    let w2 = x.subrange(e + g1 + 1, x.len() as int);
    let g2 = fns_index(w2);
    lemma_fns_index(w2);
    lemma_kv(kw, v, x, f1, g1, g2);
    let c = e + g1 + 1 + g2;
    let z = x.subrange(c, x.len() as int);
    lemma_quoted_value(v, z);
    let n = x.len() as int;
    // Where the quotes are: at `c` and at the end; nowhere else.
    let pre = x.subrange(0, c);
    assert forall|j: int| 0 <= j < pre.len() implies !is_quote(#[trigger] pre[j]) by {
        assert(pre[j] == x[j]);
        if j < f1 {
        } else if j < e {
            assert(x.subrange(f1, e)[j - f1] == x[j]);
        } else if j < e + g1 {
            assert(w1[j - e] == x[j]);
        } else if j == e + g1 {
        } else {
            assert(w2[j - (e + g1 + 1)] == x[j]);
        }
    }
    let val = z.subrange(1, z.len() - 1);
    assert(val =~= x.subrange(c + 1, n - 1));
    lemma_qcount_none(pre);
    lemma_qcount_none(val);
    assert(z[0] == x[c]);
    assert(z[z.len() - 1] == x[n - 1]);
    lemma_qcount_one(x[c]);
    lemma_qcount_one(x[n - 1]);
    lemma_qcount_append(pre, seq![x[c]]);
    lemma_qcount_append(pre + seq![x[c]], val);
    lemma_qcount_append(pre + seq![x[c]] + val, seq![x[n - 1]]);
    assert(pre + seq![x[c]] + val + seq![x[n - 1]] =~= x);
    // First non-whitespace character.
    assert(x.subrange(f1, e)[0] == x[f1]);
}

// --- Choosing whether an optional part is present ---------------------------------------

/// `A? B`, where every `A` string starts (after whitespace) with `ch` and no `B` string
/// does: the part is present exactly when the next non-whitespace character is `ch`.
pub proof fn lemma_opt_by_first(a: Lang, b: Lang, y: Seq<u32>, ch: u32)
    requires
        forall|z: Seq<u32>| #[trigger] a(z) ==> fns_char_is(z, ch),
        forall|z: Seq<u32>| #[trigger] b(z) ==> !fns_char_is(z, ch),
    ensures
        cat(opt(a), b)(y) == if fns_char_is(y, ch) {
            cat(a, b)(y)
        } else {
            b(y)
        },
{
    if cat(opt(a), b)(y) {
        let i = choose|i: int|
            0 <= i <= y.len() && opt(a)(y.subrange(0, i)) && b(y.subrange(i, y.len() as int));
        if i == 0 {
            assert(y.subrange(0, 0).len() == 0);
            assert(y.subrange(0, y.len() as int) =~= y);
        } else {
            lemma_fns_prefix(y, i, ch);
        }
    }
    if fns_char_is(y, ch) {
        if cat(a, b)(y) {
            let i = choose|i: int|
                0 <= i <= y.len() && a(y.subrange(0, i)) && b(y.subrange(i, y.len() as int));
            assert(opt(a)(y.subrange(0, i)));
        }
    } else if b(y) {
        assert(y.subrange(0, y.len() as int) =~= y);
        assert(opt(a)(y.subrange(0, 0)));
    }
}

/// `A B` where every `A` string has the `kv` quote shape: `A` ends at the second quote.
pub proof fn lemma_cat_quoted_prefix(a: Lang, b: Lang, x: Seq<u32>, k: int)
    requires
        forall|z: Seq<u32>| #[trigger] a(z) ==> quote_shape(z),
        0 <= k < x.len(),
        quote_shape(x.subrange(0, k + 1)),
    ensures
        cat(a, b)(x) == (a(x.subrange(0, k + 1)) && b(x.subrange(k + 1, x.len() as int))),
{
    if cat(a, b)(x) {
        let i = choose|i: int|
            0 <= i <= x.len() && a(x.subrange(0, i)) && b(x.subrange(i, x.len() as int));
        lemma_quote_shape_unique(x, i, k + 1);
    }
}

/// `A B` cannot match if `x` has fewer than two quotes and every `A` string has two.
pub proof fn lemma_cat_quoted_none(a: Lang, b: Lang, x: Seq<u32>)
    requires
        forall|z: Seq<u32>| #[trigger] a(z) ==> quote_shape(z),
        qcount(x) < 2,
    ensures
        !cat(a, b)(x),
{
    if cat(a, b)(x) {
        let i = choose|i: int|
            0 <= i <= x.len() && a(x.subrange(0, i)) && b(x.subrange(i, x.len() as int));
        lemma_qcount_prefix(x, i);
    }
}

} // verus!
