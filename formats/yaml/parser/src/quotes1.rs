//! A quoted scalar's text on one line: [111] and [122], the text of a key, against [114] and [123], the text
//! of the lines of a longer one.

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::P;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

/// `a` is a kind of character in which white space stands for itself.
pub open spec fn whites_plain(a: P) -> bool {
    &&& forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        a(t, i, j, o) ==> 0 <= i < j <= t.len()
    &&& forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] a(t, i, j, o) && is_s_white(t[i])
        ==> white_content()(t, i, j, o)
    &&& forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        white_content()(t, i, j, o) ==> a(t, i, j, o)
}

/// `a` without the white space.
pub open spec fn solid_part(a: P) -> P {
    g_minus(a, skip(|c: u32| is_s_white(c)))
}

/// `( s-white* a )*`.
pub open spec fn words(a: P) -> P {
    g_star(g_cat(g_star(white_content()), solid_part(a)))
}

/// One more part before a repetition.
pub proof fn star_cons(a: P, t: Seq<u32>, i: int, m: int, j: int, p: Seq<Item>, q: Seq<Item>)
    requires
        i < m <= j,
        a(t, i, m, p),
        g_star(a)(t, m, j, q),
    ensures
        g_star(a)(t, i, j, p + q),
{
    let o = p + q;
    assert(o.take(p.len() as int) =~= p);
    assert(o.skip(p.len() as int) =~= q);
    assert(a(t, i, m, o.take(p.len() as int)));
}

pub proof fn cat_of(a: P, b: P, t: Seq<u32>, i: int, m: int, j: int, p: Seq<Item>, q: Seq<Item>)
    requires
        i <= m <= j,
        a(t, i, m, p),
        b(t, m, j, q),
    ensures
        g_cat(a, b)(t, i, j, p + q),
{
    let o = p + q;
    assert(o.take(p.len() as int) =~= p);
    assert(o.skip(p.len() as int) =~= q);
    assert(a(t, i, m, o.take(p.len() as int)));
}

pub proof fn star_append(a: P, t: Seq<u32>, i: int, m: int, j: int, p: Seq<Item>, q: Seq<Item>)
    requires
        i <= m <= j,
        g_star(a)(t, i, m, p),
        g_star(a)(t, m, j, q),
    ensures
        g_star(a)(t, i, j, p + q),
    decreases m - i,
{
    if i == m {
        assert(p + q =~= q);
    } else {
        let (k, n) = choose|k: int, n: int|
            i < k <= m && 0 <= n <= p.len() && #[trigger] a(t, i, k, p.take(n)) && in_g_star(
                a,
                t,
                k,
                m,
                p.skip(n),
            );
        star_append(a, t, k, m, j, p.skip(n), q);
        star_cons(a, t, i, k, j, p.take(n), p.skip(n) + q);
        assert(p.take(n) + (p.skip(n) + q) =~= p + q);
    }
}

pub proof fn star_monotone(a: P, b: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        forall|i: int, j: int, o: Seq<Item>| #[trigger] a(t, i, j, o) ==> g_star(b)(t, i, j, o),
        g_star(a)(t, i, j, o),
        0 <= i <= j <= t.len(),
    ensures
        g_star(b)(t, i, j, o),
    decreases j - i,
{
    if i < j {
        let (k, n) = choose|k: int, n: int|
            i < k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && in_g_star(
                a,
                t,
                k,
                j,
                o.skip(n),
            );
        assert(g_star(b)(t, i, k, o.take(n)));
        star_monotone(a, b, t, k, j, o.skip(n));
        star_append(b, t, i, k, j, o.take(n), o.skip(n));
        assert(o.take(n) + o.skip(n) =~= o);
    }
}

/// `a*` is `( s-white* a )* s-white*`.
proof fn words_of(a: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        whites_plain(a),
        0 <= i <= j <= t.len(),
        g_star(a)(t, i, j, o),
    ensures
        g_cat(words(a), g_star(white_content()))(t, i, j, o),
    decreases j - i,
{
    let w = g_star(white_content());
    let u = g_cat(w, solid_part(a));
    if i == j {
        assert(words(a)(t, i, i, e()) && w(t, i, i, e()));
        cat_of(words(a), w, t, i, i, i, e(), e());
        assert(e() + e() =~= o);
    } else {
        let (m, n) = choose|m: int, n: int|
            i < m <= j && 0 <= n <= o.len() && #[trigger] a(t, i, m, o.take(n)) && in_g_star(
                a,
                t,
                m,
                j,
                o.skip(n),
            );
        let p = o.take(n);
        let r = o.skip(n);
        assert(p + r =~= o);
        words_of(a, t, m, j, r);
        let (k, l) = choose|k: int, l: int|
            m <= k <= j && 0 <= l <= r.len() && #[trigger] words(a)(t, m, k, r.take(l)) && w(
                t,
                k,
                j,
                r.skip(l),
            );
        assert(r.take(l) + r.skip(l) =~= r);
        if is_s_white(t[i]) {
            assert(white_content()(t, i, m, p));
            if m == k {
                assert(r.take(l) =~= e());
                star_cons(white_content(), t, i, m, j, p, r.skip(l));
                assert(words(a)(t, i, i, e()));
                cat_of(words(a), w, t, i, i, j, e(), p + r.skip(l));
                assert(e() + (p + r.skip(l)) =~= o);
            } else {
                let s = r.take(l);
                let (x, y) = choose|x: int, y: int|
                    m < x <= k && 0 <= y <= s.len() && #[trigger] u(t, m, x, s.take(y)) && in_g_star(
                        u,
                        t,
                        x,
                        k,
                        s.skip(y),
                    );
                let v = s.take(y);
                let (z, h) = choose|z: int, h: int|
                    m <= z <= x && 0 <= h <= v.len() && #[trigger] w(t, m, z, v.take(h)) && solid_part(
                        a,
                    )(t, z, x, v.skip(h));
                star_cons(white_content(), t, i, m, z, p, v.take(h));
                cat_of(w, solid_part(a), t, i, z, x, p + v.take(h), v.skip(h));
                assert(p + v.take(h) + v.skip(h) =~= p + v);
                assert(u(t, i, x, p + v));
                star_cons(u, t, i, x, k, p + v, s.skip(y));
                assert(p + v + s.skip(y) =~= p + s);
                cat_of(words(a), w, t, i, k, j, p + s, r.skip(l));
                assert(p + s + r.skip(l) =~= o);
            }
        } else {
            assert(solid_part(a)(t, i, m, p));
            assert(w(t, i, i, e()));
            cat_of(w, solid_part(a), t, i, i, m, e(), p);
            assert(e() + p =~= p);
            star_cons(u, t, i, m, k, p, r.take(l));
            cat_of(words(a), w, t, i, k, j, p + r.take(l), r.skip(l));
            assert(p + r.take(l) + r.skip(l) =~= o);
        }
    }
}

proof fn of_words(a: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        whites_plain(a),
        0 <= i <= j <= t.len(),
        g_cat(words(a), g_star(white_content()))(t, i, j, o),
    ensures
        g_star(a)(t, i, j, o),
{
    let w = g_star(white_content());
    let u = g_cat(w, solid_part(a));
    let (k, n) = choose|k: int, n: int|
        i <= k <= j && 0 <= n <= o.len() && #[trigger] words(a)(t, i, k, o.take(n)) && w(
            t,
            k,
            j,
            o.skip(n),
        );
    assert(o.take(n) + o.skip(n) =~= o);
    assert forall|i: int, j: int, o: Seq<Item>| #[trigger] white_content()(t, i, j, o) implies g_star(a)(
        t,
        i,
        j,
        o,
    ) by {
        one_star(a, t, i, j, o);
    }
    star_monotone(white_content(), a, t, k, j, o.skip(n));
    assert forall|i: int, j: int, o: Seq<Item>| #[trigger] u(t, i, j, o) implies g_star(a)(t, i, j, o) by {
        let (z, h) = choose|z: int, h: int|
            i <= z <= j && 0 <= h <= o.len() && #[trigger] w(t, i, z, o.take(h)) && solid_part(a)(
                t,
                z,
                j,
                o.skip(h),
            );
        assert(a(t, z, j, o.skip(h)));
        if i < z {
            let q = o.take(h);
            assert(in_g_star(white_content(), t, i, z, q));
            let (x, y) = choose|x: int, y: int|
                i < x <= z && 0 <= y <= q.len() && #[trigger] white_content()(t, i, x, q.take(y))
                    && in_g_star(white_content(), t, x, z, q.skip(y));
            assert(0 <= i);
        }
        star_monotone(white_content(), a, t, i, z, o.take(h));
        one_star(a, t, z, j, o.skip(h));
        star_append(a, t, i, z, j, o.take(h), o.skip(h));
        assert(o.take(h) + o.skip(h) =~= o);
    }
    star_monotone(u, a, t, i, k, o.take(n));
    star_append(a, t, i, k, j, o.take(n), o.skip(n));
}

pub proof fn one_star(a: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        a(t, i, j, o),
        0 <= i < j <= t.len(),
    ensures
        g_star(a)(t, i, j, o),
{
    assert(g_star(a)(t, j, j, e()));
    star_cons(a, t, i, j, j, o, e());
    assert(o + e() =~= o);
}

/// The text of a key is the text of any quoted scalar with no line break in it.
pub proof fn flat_words(a: P, next: P)
    requires
        whites_plain(a),
        flat(a, a),
        breaks(next),
    ensures
        flat(g_star(a), g_cat(words(a), g_alt(next, g_star(white_content())))),
{
    let w = g_star(white_content());
    let x = g_star(a);
    let y = g_cat(words(a), g_alt(next, w));
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] x(t, i, j, o) implies y(t, i, j, o) && one_line(t, i, j) by {
        words_of(a, t, i, j, o);
        flat_star(a, a);
        reveal(flat);
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] words(a)(t, i, k, o.take(n)) && w(
                t,
                k,
                j,
                o.skip(n),
            );
        assert(g_alt(next, w)(t, k, j, o.skip(n)));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] y(t, i, j, o) && one_line(t, i, j) implies x(t, i, j, o) by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] words(a)(t, i, k, o.take(n)) && g_alt(
                next,
                w,
            )(t, k, j, o.skip(n));
        assert(one_line(t, k, j));
        assert(w(t, k, j, o.skip(n)));
        assert(g_cat(words(a), w)(t, i, j, o));
        of_words(a, t, i, j, o);
    }
    flat_by(x, y);
}

} // verus!
