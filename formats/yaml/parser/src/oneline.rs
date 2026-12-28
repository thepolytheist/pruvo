//! How the grammar behaves on one line: `flat(a, b)` says that `a` matches what `b` matches without a line
//! break. The combinators keep it, so it follows for a production from its parts.
//!
//! It is stated for a part that ends before the end of the text. A comment can end there without a line
//! break, but a key never does, since its `:` follows.

#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::P;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

/// No line break from `i` up to `j`.
pub open spec fn one_line(t: Seq<u32>, i: int, j: int) -> bool {
    forall|k: int| i <= k < j ==> !is_b_char(#[trigger] t[k])
}

#[verifier::opaque]
pub open spec fn flat(a: P, b: P) -> bool {
    forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() ==> (#[trigger] a(t, i, j, o) <==> #[trigger] b(t, i, j, o) && one_line(t, i, j))
}

/// `flat`, from its two directions.
pub proof fn flat_by(a: P, b: P)
    requires
        forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
            0 <= i <= j < t.len() && #[trigger] a(t, i, j, o) ==> b(t, i, j, o) && one_line(t, i, j),
        forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
            0 <= i <= j < t.len() && #[trigger] b(t, i, j, o) && one_line(t, i, j) ==> a(t, i, j, o),
    ensures
        flat(a, b),
{
    reveal(flat);
}

pub broadcast proof fn flat_cat(a: P, b: P, c: P, d: P)
    requires
        flat(a, c),
        flat(b, d),
    ensures
        #[trigger] flat(g_cat(a, b), g_cat(c, d)),
{
    reveal(flat);
    let x = g_cat(a, b);
    let y = g_cat(c, d);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] x(t, i, j, o) implies y(t, i, j, o) && one_line(t, i, j) by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && b(t, k, j, o.skip(n));
        assert(c(t, i, k, o.take(n)) && d(t, k, j, o.skip(n)));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] y(t, i, j, o) && one_line(t, i, j) implies x(t, i, j, o) by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] c(t, i, k, o.take(n)) && d(t, k, j, o.skip(n));
        assert(one_line(t, i, k) && one_line(t, k, j));
        assert(a(t, i, k, o.take(n)) && b(t, k, j, o.skip(n)));
    }
}

pub broadcast proof fn flat_alt(a: P, b: P, c: P, d: P)
    requires
        flat(a, c),
        flat(b, d),
    ensures
        #[trigger] flat(g_alt(a, b), g_alt(c, d)),
{
    reveal(flat);
}

/// A condition on the position itself.
pub broadcast proof fn flat_here(p: spec_fn(Seq<u32>, int) -> bool)
    ensures
        #[trigger] flat(g_here(p), g_here(p)),
{
    reveal(flat);
}

pub broadcast proof fn flat_opt(a: P, c: P)
    requires
        flat(a, c),
    ensures
        #[trigger] flat(g_opt(a), g_opt(c)),
{
    let p = |t: Seq<u32>, i: int| true;
    flat_here(p);
    flat_alt(g_here(p), a, g_here(p), c);
}

proof fn flat_star_at(a: P, c: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        flat(a, c),
        0 <= i <= j < t.len(),
    ensures
        in_g_star(a, t, i, j, o) <==> in_g_star(c, t, i, j, o) && one_line(t, i, j),
    decreases j - i,
{
    reveal(flat);
    if i < j {
        if in_g_star(a, t, i, j, o) {
            let (k, n) = choose|k: int, n: int|
                i < k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && in_g_star(
                    a,
                    t,
                    k,
                    j,
                    o.skip(n),
                );
            flat_star_at(a, c, t, k, j, o.skip(n));
            assert(c(t, i, k, o.take(n)));
        }
        if in_g_star(c, t, i, j, o) && one_line(t, i, j) {
            let (k, n) = choose|k: int, n: int|
                i < k <= j && 0 <= n <= o.len() && #[trigger] c(t, i, k, o.take(n)) && in_g_star(
                    c,
                    t,
                    k,
                    j,
                    o.skip(n),
                );
            assert(one_line(t, i, k) && one_line(t, k, j));
            flat_star_at(a, c, t, k, j, o.skip(n));
            assert(a(t, i, k, o.take(n)));
        }
    }
}

pub broadcast proof fn flat_star(a: P, c: P)
    requires
        flat(a, c),
    ensures
        #[trigger] flat(g_star(a), g_star(c)),
{
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| 0 <= i <= j < t.len() implies (#[trigger] g_star(
        a,
    )(t, i, j, o) <==> #[trigger] g_star(c)(t, i, j, o) && one_line(t, i, j)) by {
        flat_star_at(a, c, t, i, j, o);
    }
    reveal(flat);
}

pub broadcast proof fn flat_plus(a: P, c: P)
    requires
        flat(a, c),
    ensures
        #[trigger] flat(g_plus(a), g_plus(c)),
{
    flat_star(a, c);
    flat_cat(a, g_star(a), c, g_star(c));
}

pub broadcast proof fn flat_minus(a: P, c: P, b: P)
    requires
        flat(a, c),
    ensures
        #[trigger] flat(g_minus(a, b), g_minus(c, b)),
{
    reveal(flat);
}

pub broadcast proof fn flat_where(a: P, c: P, p: spec_fn(Seq<u32>, int, int) -> bool)
    requires
        flat(a, c),
    ensures
        #[trigger] flat(g_where(a, p), g_where(c, p)),
{
    reveal(flat);
}

pub broadcast proof fn flat_node(a: P, c: P, w: spec_fn(Seq<Item>, Item) -> bool)
    requires
        flat(a, c),
    ensures
        #[trigger] flat(g_node(a, w), g_node(c, w)),
{
    reveal(flat);
    let x = g_node(a, w);
    let y = g_node(c, w);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] x(t, i, j, o) implies y(t, i, j, o) && one_line(t, i, j) by {
        let (inner, z) = choose|inner: Seq<Item>, z: Item| #[trigger]
            a(t, i, j, inner) && #[trigger] w(inner, z) && o == seq![z];
        assert(c(t, i, j, inner));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] y(t, i, j, o) && one_line(t, i, j) implies x(t, i, j, o) by {
        let (inner, z) = choose|inner: Seq<Item>, z: Item| #[trigger]
            c(t, i, j, inner) && #[trigger] w(inner, z) && o == seq![z];
        assert(a(t, i, j, inner));
    }
}

pub proof fn flat_some(f: spec_fn(nat) -> P, g: spec_fn(nat) -> P)
    requires
        forall|m: nat| flat(#[trigger] f(m), g(m)),
    ensures
        flat(g_some(f), g_some(g)),
{
    let x = g_some(f);
    let y = g_some(g);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] x(t, i, j, o) implies y(t, i, j, o) && one_line(t, i, j) by {
        let m = choose|m: nat| (#[trigger] f(m))(t, i, j, o);
        assert(flat(f(m), g(m)));
        reveal(flat);
        assert(g(m)(t, i, j, o));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] y(t, i, j, o) && one_line(t, i, j) implies x(t, i, j, o) by {
        let m = choose|m: nat| (#[trigger] g(m))(t, i, j, o);
        assert(flat(f(m), g(m)));
        reveal(flat);
        assert(f(m)(t, i, j, o));
    }
    flat_by(x, y);
}

/// One character that is no line break.
pub proof fn flat_emit(c: spec_fn(u32) -> bool, out: spec_fn(u32) -> Seq<Item>)
    requires
        !c(0x0A),
        !c(0x0D),
    ensures
        flat(g_emit(c, out), g_emit(c, out)),
{
    reveal(flat);
}

pub broadcast proof fn flat_ch(c: char)
    requires
        c as u32 != 0x0A,
        c as u32 != 0x0D,
    ensures
        #[trigger] flat(ch(c), ch(c)),
        #[trigger] flat(emit_ch(c), emit_ch(c)),
{
    flat_emit(|x: u32| x == c as u32, |x: u32| Seq::<Item>::empty());
    flat_emit(|x: u32| x == c as u32, |x: u32| seq![Item::Char(x)]);
}

pub proof fn flat_class(c: spec_fn(u32) -> bool)
    requires
        !c(0x0A),
        !c(0x0D),
    ensures
        flat(skip(c), skip(c)),
        flat(emit(c), emit(c)),
{
    flat_emit(c, |x: u32| Seq::<Item>::empty());
    flat_emit(c, |x: u32| seq![Item::Char(x)]);
}

pub proof fn flat_lit(s: Seq<u32>)
    requires
        forall|k: int| 0 <= k < s.len() ==> !is_b_char(#[trigger] s[k]),
    ensures
        flat(g_lit(s), g_lit(s)),
{
    reveal(flat);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] g_lit::<Item>(s)(t, i, j, o) implies one_line(t, i, j) by {
        assert forall|k: int| i <= k < j implies !is_b_char(#[trigger] t[k]) by {
            assert(t.subrange(i, j)[k - i] == t[k]);
        }
    }
}

pub broadcast group flats {
    flat_cat,
    flat_alt,
    flat_here,
    flat_opt,
    flat_star,
    flat_plus,
    flat_minus,
    flat_where,
    flat_node,
}

// --- Parts that have a line break -----------------------------------------------------------------

/// `a` never matches within one line.
pub open spec fn breaks(a: P) -> bool {
    forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        a(t, i, j, o) && 0 <= i <= j <= t.len() ==> !one_line(t, i, j)
}

pub proof fn breaks_cat(a: P, b: P)
    requires
        breaks(a) || breaks(b),
    ensures
        breaks(g_cat(a, b)),
{
    let x = g_cat(a, b);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        x(t, i, j, o) && 0 <= i <= j <= t.len() implies !one_line(t, i, j) by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && b(t, k, j, o.skip(n));
        if one_line(t, i, j) {
            assert(one_line(t, i, k) && one_line(t, k, j));
        }
    }
}

pub proof fn breaks_alt(a: P, b: P)
    requires
        breaks(a),
        breaks(b),
    ensures
        breaks(g_alt(a, b)),
{
}

pub proof fn breaks_b_break()
    ensures
        breaks(p_b_break()),
        breaks(standing_for(p_b_break(), 0x0A)),
        breaks(standing_for(p_b_break(), 0x20)),
{
    let cr = |c: u32| is_b_carriage_return(c);
    let lf = |c: u32| is_b_line_feed(c);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] skip(cr)(t, i, j, o) implies !one_line(
        t,
        i,
        j,
    ) by {
        assert(is_b_char(t[i]));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] skip(lf)(t, i, j, o) implies !one_line(
        t,
        i,
        j,
    ) by {
        assert(is_b_char(t[i]));
    }
    breaks_cat(skip(cr), skip(lf));
    breaks_cat(skip(cr), g_not_ahead(skip(lf)));
    breaks_alt(g_cat(skip(cr), g_not_ahead(skip(lf))), skip(lf));
    assert(breaks(p_b_break()));
}

/// `a`, then any number of parts that have line breaks.
pub proof fn flat_then_breaks(a: P, c: P, b: P)
    requires
        flat(a, c),
        breaks(b),
    ensures
        flat(a, g_cat(c, g_star(b))),
{
    let y = g_cat(c, g_star(b));
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] a(t, i, j, o) implies y(t, i, j, o) && one_line(t, i, j) by {
        reveal(flat);
        assert(o.take(o.len() as int) =~= o);
        assert(c(t, i, j, o.take(o.len() as int)));
        assert(g_star(b)(t, j, j, o.skip(o.len() as int)));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        0 <= i <= j < t.len() && #[trigger] y(t, i, j, o) && one_line(t, i, j) implies a(t, i, j, o) by {
        reveal(flat);
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] c(t, i, k, o.take(n)) && g_star(b)(
                t,
                k,
                j,
                o.skip(n),
            );
        if k < j {
            let p = o.skip(n);
            let (m, l) = choose|m: int, l: int|
                k < m <= j && 0 <= l <= p.len() && #[trigger] b(t, k, m, p.take(l)) && in_g_star(
                    b,
                    t,
                    m,
                    j,
                    p.skip(l),
                );
            assert(one_line(t, k, m));
        }
        assert(o.skip(n).len() == 0);
        assert(o.take(n) =~= o);
    }
    flat_by(a, y);
}

} // verus!
