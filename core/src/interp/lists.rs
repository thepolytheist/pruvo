//! Taking `A B` and lists with separators apart and putting them together: how a proof goes between a
//! grammar rule and the value its text stands for. JSON's and TOML's use them.

#[cfg(verus_only)]
use crate::grammar::*;
use vstd::prelude::*;

verus! {

/// Two parts, joined.
pub proof fn lemma_join(a: Lang, b: Lang, x: Seq<u32>, y: Seq<u32>)
    requires
        a(x),
        b(y),
    ensures
        cat(a, b)(x + y),
{
    let s = x + y;
    assert(s.subrange(0, x.len() as int) =~= x);
    assert(s.subrange(x.len() as int, s.len() as int) =~= y);
}

/// The two parts of a string of `A B`.
pub proof fn lemma_split(a: Lang, b: Lang, s: Seq<u32>) -> (r: (Seq<u32>, Seq<u32>))
    requires
        cat(a, b)(s),
    ensures
        a(r.0),
        b(r.1),
        s == r.0 + r.1,
{
    let i = choose|i: int| 0 <= i <= s.len() && a(s.subrange(0, i)) && b(s.subrange(i, s.len() as int));
    assert(s =~= s.subrange(0, i) + s.subrange(i, s.len() as int));
    (s.subrange(0, i), s.subrange(i, s.len() as int))
}

/// `a *( sep a )`.
pub open spec fn list(a: Lang, sep: Lang) -> Lang {
    cat(a, star(cat(sep, a)))
}

/// One item is a list.
pub proof fn lemma_list_one(a: Lang, sep: Lang, x: Seq<u32>)
    requires
        a(x),
    ensures
        list(a, sep)(x),
{
    lemma_join(a, star(cat(sep, a)), x, Seq::empty());
    assert(x + Seq::<u32>::empty() =~= x);
}

/// An item and a separator in front of a list make a list.
pub proof fn lemma_list_cons(a: Lang, sep: Lang, x: Seq<u32>, y: Seq<u32>, z: Seq<u32>)
    requires
        a(x),
        sep(y),
        y.len() > 0,
        list(a, sep)(z),
    ensures
        list(a, sep)(x + (y + z)),
{
    let p = cat(sep, a);
    let (z1, z2) = lemma_split(a, star(p), z);
    lemma_join(sep, a, y, z1);
    let w = y + z;
    let n = (y + z1).len() as int;
    assert(w.subrange(0, n) =~= y + z1);
    assert(w.subrange(n, w.len() as int) =~= z2);
    assert(in_star(p, w));
    lemma_join(a, star(p), x, w);
}

/// A list is one item, or an item and a separator in front of a shorter list.
pub proof fn lemma_list_split(a: Lang, sep: Lang, s: Seq<u32>) -> (r: (Seq<u32>, Seq<u32>, Seq<u32>))
    requires
        list(a, sep)(s),
        forall|t: Seq<u32>| #[trigger] sep(t) ==> t.len() > 0,
    ensures
        a(r.0),
        r.0 == s || (sep(r.1) && list(a, sep)(r.2) && s == r.0 + (r.1 + r.2) && r.2.len() < s.len()),
{
    let p = cat(sep, a);
    let (x, w) = lemma_split(a, star(p), s);
    if w.len() == 0 {
        assert(x =~= s);
        (x, w, w)
    } else {
        let i = choose|i: int| 1 <= i <= w.len() && #[trigger] p(w.subrange(0, i)) && in_star(p, w.subrange(i, w.len() as int));
        let (y, z1) = lemma_split(sep, a, w.subrange(0, i));
        let z2 = w.subrange(i, w.len() as int);
        lemma_join(a, star(p), z1, z2);
        assert(w =~= w.subrange(0, i) + z2);
        assert(w =~= y + (z1 + z2));
        (x, y, z1 + z2)
    }
}

} // verus!
