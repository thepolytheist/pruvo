//! The attributes of a tag for WFC Unique Att Spec (decision 0018, step 4): the attribute list
//! `(S Attribute)*` of [40] `STag` and [44] `EmptyElemTag` splits one way, into the attributes
//! the tag recognizer reads, so a tag meets the constraint (`element::stag_unique`,
//! `element::empty_elem_tag_unique`) exactly when no two of those attributes have the same name.

#[cfg(verus_only)]
use crate::lex::longest_run;
#[cfg(verus_only)]
use crate::seq::lemma_cat_at;
#[cfg(verus_only)]
use crate::tags::{close_of, closer, tag_of};
#[cfg(verus_only)]
use crate::typematch::{lemma_after_name, lemma_name_is_run};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_att_value, p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::element::*;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::s_attr;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, name_start_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::p_eq;
use vstd::prelude::*;

verus! {

/// One attribute of a tag: where it starts (its name), where its name ends, and where it ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Att {
    pub start: usize,
    pub name_end: usize,
    pub end: usize,
}

/// The attribute `a`, after white space from `b`: `S Attribute` from `b`, its `Attribute` ending
/// only at `a.end`, its name the run of name characters from `a.start`.
pub open spec fn att_ok(t: Seq<u32>, b: int, a: Att) -> bool {
    &&& 0 <= b < a.start < a.name_end <= a.end <= t.len()
    &&& forall|q: int| b <= q < a.start ==> space()(#[trigger] t[q])
    &&& p_name_grammar()(t.subrange(a.start as int, a.name_end as int))
    &&& longest_run(name_char(), t, a.start + 1, a.name_end as int)
    &&& p_attribute()(t.subrange(a.start as int, a.end as int))
    &&& forall|e: int| a.start <= e <= t.len() && #[trigger] p_attribute()(t.subrange(a.start as int, e)) ==> e == a.end
}

/// Where the attribute `x` of the run `v[lo..]` from `m` starts its white space: `m` for the
/// first, the end of the one before for the others. `bd(v, lo, m, hi)` is where the run ends.
pub open spec fn bd(v: Seq<Att>, lo: int, m: int, x: int) -> int {
    if x == lo {
        m
    } else {
        v[x - 1].end as int
    }
}

/// The attributes `v[lo..hi]` follow each other from `m`.
pub open spec fn atts_tile(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int) -> bool {
    &&& 0 <= lo <= hi <= v.len()
    &&& 0 <= m <= t.len()
    &&& forall|x: int| lo <= x < hi ==> att_ok(t, bd(v, lo, m, x), #[trigger] v[x])
}

/// The name of the attribute `a`.
pub open spec fn att_name(t: Seq<u32>, a: Att) -> Seq<u32> {
    t.subrange(a.start as int, a.name_end as int)
}

/// No two of the attributes `v[lo..hi]` have the same name.
pub open spec fn names_distinct(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int) -> bool {
    forall|x: int, y: int| lo <= x < y < hi ==> att_name(t, #[trigger] v[x]) != att_name(t, #[trigger] v[y])
}

/// One boundary to the next.
proof fn lemma_bd_step(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
    ensures
        0 <= bd(v, lo, m, x) < bd(v, lo, m, x + 1) <= t.len(),
{
    assert(att_ok(t, bd(v, lo, m, x), v[x]));
}

/// The boundaries grow.
pub proof fn lemma_bd_mono(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int, y: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x <= y <= hi,
    ensures
        0 <= bd(v, lo, m, x) <= bd(v, lo, m, y) <= t.len(),
        x < y ==> bd(v, lo, m, x) < bd(v, lo, m, y),
        0 <= lo <= hi <= v.len(),
    decreases y - lo,
{
    hide(atts_tile);
    lemma_tile_basic(t, v, lo, hi, m);
    if y > lo {
        lemma_bd_step(t, v, lo, hi, m, y - 1);
        if x < y {
            lemma_bd_mono(t, v, lo, hi, m, x, y - 1);
        } else {
            lemma_bd_mono(t, v, lo, hi, m, y - 1, y - 1);
        }
    }
}

/// The basic bounds of a run.
proof fn lemma_tile_basic(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int)
    requires
        atts_tile(t, v, lo, hi, m),
    ensures
        0 <= lo <= hi <= v.len(),
        0 <= m <= t.len(),
        bd(v, lo, m, lo) == m,
{
}

/// The attribute `x` of the run, after its white space from boundary `x`.
pub proof fn lemma_att_at(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
    ensures
        att_ok(t, bd(v, lo, m, x), v[x]),
        bd(v, lo, m, x + 1) == v[x].end,
{
}

/// `S Attribute` from the boundary `x` ends only at the next boundary.
pub proof fn lemma_piece_one(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int, e: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
        bd(v, lo, m, x) <= e <= t.len(),
        s_attr()(t.subrange(bd(v, lo, m, x), e)),
    ensures
        e == v[x].end,
{
    let b = bd(v, lo, m, x);
    let a = v[x];
    assert(att_ok(t, b, a));
    let q = lemma_mid(p_s(), p_attribute(), t, b, e);
    lemma_plus_class(space(), t.subrange(b, q));
    lemma_attribute_head(t.subrange(q, e));
    lemma_name_grammar(t.subrange(a.start as int, a.name_end as int));
    assert(t.subrange(a.start as int, a.name_end as int)[0] == t[a.start as int]);
    if q < a.start {
        assert(t.subrange(q, e)[0] == t[q]);
    } else if q > a.start {
        assert(t.subrange(b, q)[a.start - b] == t[a.start as int]);
    }
}

/// An `Attribute` starts with a name start character, never white space, `>` or `/`.
pub proof fn lemma_attribute_head(w: Seq<u32>)
    requires
        p_attribute()(w),
    ensures
        w.len() >= 1,
        name_start_char()(w[0]),
        !space()(w[0]),
        w[0] != 0x3E && w[0] != 0x2F,
{
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let q = lemma_mid(p_name_grammar(), cat(p_eq(), p_att_value()), w, 0, n);
    lemma_name_grammar(w.subrange(0, q));
    assert(w.subrange(0, q)[0] == w[0]);
}

/// No `S Attribute` starts where `S? cl` does.
pub proof fn lemma_no_piece_at_close(t: Seq<u32>, k: int, j: int, cl: Seq<u32>, e: int)
    requires
        closer(cl),
        0 <= k <= j <= t.len(),
        close_of(cl)(t.subrange(k, j)),
        k <= e <= t.len(),
    ensures
        !s_attr()(t.subrange(k, e)),
{
    if s_attr()(t.subrange(k, e)) {
        let g = lemma_mid(opt(p_s()), lit(cl), t, k, j);
        assert(cl.len() >= 1 && (cl[0] == 0x3E || cl[0] == 0x2F));
        assert(t.subrange(g, j) == cl);
        if g > k {
            lemma_plus_class(space(), t.subrange(k, g));
        }
        assert(t.subrange(g, j)[0] == t[g]);
        let q = lemma_mid(p_s(), p_attribute(), t, k, e);
        lemma_plus_class(space(), t.subrange(k, q));
        lemma_attribute_head(t.subrange(q, e));
        assert(t.subrange(q, e)[0] == t[q]);
        if q < g {
            assert(t.subrange(k, g)[q - k] == t[q]);
        } else if q > g {
            assert(t.subrange(k, q)[g - k] == t[g]);
        }
    }
}

/// A run of `S Attribute` from a boundary, inside a tag that closes at the last boundary, ends at
/// a boundary.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_star_bd(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, cl: Seq<u32>, j: int, x: int, e: int) -> (y: int)
    requires
        atts_tile(t, v, lo, hi, m),
        closer(cl),
        bd(v, lo, m, hi) <= j <= t.len(),
        close_of(cl)(t.subrange(bd(v, lo, m, hi), j)),
        lo <= x <= hi,
        bd(v, lo, m, x) <= e <= t.len(),
        in_star(s_attr(), t.subrange(bd(v, lo, m, x), e)),
    ensures
        x <= y <= hi,
        e == bd(v, lo, m, y),
    decreases e - bd(v, lo, m, x),
{
    hide(atts_tile);
    hide(att_ok);
    lemma_bd_mono(t, v, lo, hi, m, x, hi);
    let b = bd(v, lo, m, x);
    let s = t.subrange(b, e);
    if s.len() == 0 {
        x
    } else {
        let i = choose|i: int| 1 <= i <= s.len() && #[trigger] s_attr()(s.subrange(0, i)) && in_star(s_attr(), s.subrange(i, s.len() as int));
        assert(s.subrange(0, i) =~= t.subrange(b, b + i));
        assert(s.subrange(i, s.len() as int) =~= t.subrange(b + i, e));
        if x == hi {
            lemma_no_piece_at_close(t, b, j, cl, b + i);
            assert(false);
            x
        } else {
            lemma_piece_one(t, v, lo, hi, m, x, b + i);
            lemma_att_at(t, v, lo, hi, m, x);
            lemma_star_bd(t, v, lo, hi, m, cl, j, x + 1, e)
        }
    }
}

/// The attributes from boundary `x` to boundary `y` are a run of `S Attribute`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_star_build(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int, y: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x <= y <= hi,
        bd(v, lo, m, hi) <= t.len() || x == y,
    ensures
        in_star(s_attr(), t.subrange(bd(v, lo, m, x), bd(v, lo, m, y))),
    decreases y - x,
{
    hide(atts_tile);
    lemma_bd_mono(t, v, lo, hi, m, x, y);
    if x < y {
        lemma_bd_mono(t, v, lo, hi, m, x + 1, y);
        lemma_bd_mono(t, v, lo, hi, m, x, x + 1);
        lemma_star_build(t, v, lo, hi, m, x + 1, y);
        let b = bd(v, lo, m, x);
        let a = v[x];
        lemma_att_at(t, v, lo, hi, m, x);
        lemma_plus_class(space(), t.subrange(b, a.start as int));
        assert forall|q: int| 0 <= q < t.subrange(b, a.start as int).len() implies space()(#[trigger] t.subrange(b, a.start as int)[q]) by {
            assert(t.subrange(b, a.start as int)[q] == t[b + q]);
        }
        lemma_cat_at(p_s(), p_attribute(), t, b, a.start as int, a.end as int);
        let e = bd(v, lo, m, y);
        let s = t.subrange(b, e);
        assert(s.subrange(0, a.end - b) =~= t.subrange(b, a.end as int));
        assert(s.subrange(a.end - b, s.len() as int) =~= t.subrange(a.end as int, e));
    } else {
        assert(t.subrange(bd(v, lo, m, x), bd(v, lo, m, y)).len() == 0);
    }
}

/// `Eq AttValue` starts with white space or `=`, neither a name character.
proof fn lemma_eq_head(w: Seq<u32>)
    requires
        cat(p_eq(), p_att_value())(w),
    ensures
        w.len() >= 1,
        !name_char()(w[0]),
{
    reveal_strlit("=");
    assert(str("=") =~= seq![0x3Du32]);
    crate::decls::lemma_name_class();
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let q = lemma_mid(p_eq(), p_att_value(), w, 0, n);
    let g = lemma_mid(opt(p_s()), cat(lit(str("=")), opt(p_s())), w, 0, q);
    if g > 0 {
        lemma_plus_class(space(), w.subrange(0, g));
        assert(w.subrange(0, g)[0] == w[0]);
    } else {
        let h = lemma_mid(lit(str("=")), opt(p_s()), w, 0, q);
        assert(w.subrange(0, h)[0] == w[0]);
    }
}

/// The attribute `x` is `S n Eq AttValue` with its own name `n`, from boundary `x`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_san_own(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
    ensures
        s_attribute_named(att_name(t, v[x]))(t.subrange(bd(v, lo, m, x), v[x].end as int)),
{
    hide(atts_tile);
    let b = bd(v, lo, m, x);
    let a = v[x];
    lemma_att_at(t, v, lo, hi, m, x);
    let ai = a.start as int;
    let ne = a.name_end as int;
    let ae = a.end as int;
    let rest = cat(p_eq(), p_att_value());
    let nm = t.subrange(ai, ne);
    let q = lemma_mid(p_name_grammar(), rest, t, ai, ae);
    lemma_name_grammar(t.subrange(ai, q));
    lemma_eq_head(t.subrange(q, ae));
    assert(t.subrange(q, ae)[0] == t[q]);
    assert(t.subrange(ai, ai + (q - ai)) =~= t.subrange(ai, q));
    lemma_name_is_run(t, ai, ne, t.subrange(ai, q), ae);
    assert(lit(nm)(t.subrange(ai, ne)));
    lemma_cat_at(lit(nm), rest, t, ai, ne, ae);
    lemma_plus_class(space(), t.subrange(b, ai));
    assert forall|r: int| 0 <= r < t.subrange(b, ai).len() implies space()(#[trigger] t.subrange(b, ai)[r]) by {
        assert(t.subrange(b, ai)[r] == t[b + r]);
    }
    lemma_cat_at(p_s(), cat(lit(nm), rest), t, b, ai, ae);
}

/// The facts of `att_ok`, one by one.
proof fn lemma_att_unpack(t: Seq<u32>, b: int, a: Att)
    requires
        att_ok(t, b, a),
    ensures
        0 <= b < a.start < a.name_end <= a.end <= t.len(),
        forall|q: int| b <= q < a.start ==> space()(#[trigger] t[q]),
        p_name_grammar()(t.subrange(a.start as int, a.name_end as int)),
        longest_run(name_char(), t, a.start + 1, a.name_end as int),
        p_attribute()(t.subrange(a.start as int, a.end as int)),
{
}

/// Any `S n Eq AttValue` from boundary `x` is the attribute `x`, with its name.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_san_any(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int, n: Seq<u32>, e: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
        p_name_grammar()(n),
        bd(v, lo, m, x) <= e <= t.len(),
        s_attribute_named(n)(t.subrange(bd(v, lo, m, x), e)),
    ensures
        e == v[x].end,
        n == att_name(t, v[x]),
{
    hide(atts_tile);
    hide(att_ok);
    let b = bd(v, lo, m, x);
    let a = v[x];
    lemma_san_sub(n);
    lemma_piece_one(t, v, lo, hi, m, x, e);
    lemma_att_at(t, v, lo, hi, m, x);
    lemma_att_unpack(t, b, a);
    let ai = a.start as int;
    let ne = a.name_end as int;
    let rest = cat(p_eq(), p_att_value());
    let nm = t.subrange(ai, ne);
    let q1 = lemma_mid(p_s(), cat(lit(n), rest), t, b, e);
    let q2 = lemma_mid(lit(n), rest, t, q1, e);
    assert(lit(n)(t.subrange(q1, q2)));
    lemma_plus_class(space(), t.subrange(b, q1));
    lemma_name_grammar(n);
    assert(t.subrange(q1, q2)[0] == t[q1]);
    lemma_name_grammar(nm);
    assert(nm[0] == t[ai]);
    if q1 < ai {
        assert(space()(t[q1]));
    } else if q1 > ai {
        assert(t.subrange(b, q1)[ai - b] == t[ai]);
    }
    lemma_eq_head(t.subrange(q2, e));
    assert(t.subrange(q2, e)[0] == t[q2]);
    assert(t.subrange(ai, ai + n.len()) =~= t.subrange(q1, q2));
    lemma_name_is_run(t, ai, ne, n, e);
}

/// The attribute `x` is `S n Eq AttValue` with its name `n`, from boundary `x`; and any
/// `S n Eq AttValue` from boundary `x` is that one, with that name.
pub proof fn lemma_san_at(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
    ensures
        s_attribute_named(att_name(t, v[x]))(t.subrange(bd(v, lo, m, x), v[x].end as int)),
        forall|n: Seq<u32>, e: int|
            #![trigger s_attribute_named(n)(t.subrange(bd(v, lo, m, x), e))]
            p_name_grammar()(n) && bd(v, lo, m, x) <= e <= t.len() && s_attribute_named(n)(t.subrange(bd(v, lo, m, x), e))
                ==> e == v[x].end && n == att_name(t, v[x]),
{
    lemma_san_own(t, v, lo, hi, m, x);
    assert forall|n: Seq<u32>, e: int|
        #![trigger s_attribute_named(n)(t.subrange(bd(v, lo, m, x), e))]
        p_name_grammar()(n) && bd(v, lo, m, x) <= e <= t.len() && s_attribute_named(n)(t.subrange(bd(v, lo, m, x), e))
            implies e == v[x].end && n == att_name(t, v[x]) by {
        lemma_san_any(t, v, lo, hi, m, x, n, e);
    }
}

/// The attribute list from `m` to its end `K` repeats a name exactly when two of its attributes
/// have the same name.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_repeating_iff(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, cl: Seq<u32>, j: int)
    requires
        atts_tile(t, v, lo, hi, m),
        closer(cl),
        bd(v, lo, m, hi) <= j <= t.len(),
        close_of(cl)(t.subrange(bd(v, lo, m, hi), j)),
    ensures
        attributes_repeating()(t.subrange(m, bd(v, lo, m, hi))) == !names_distinct(t, v, lo, hi),
{
    hide(atts_tile);
    lemma_tile_basic(t, v, lo, hi, m);
    lemma_bd_mono(t, v, lo, hi, m, lo, hi);
    let kk = bd(v, lo, m, hi);
    let at = attributes();
    if attributes_repeating()(t.subrange(m, kk)) {
        let n = choose|n: Seq<u32>|
            p_name_grammar()(n) && #[trigger] cat(at, cat(s_attribute_named(n), cat(at, cat(s_attribute_named(n), at))))(
                t.subrange(m, kk),
            );
        let san = s_attribute_named(n);
        let p1 = lemma_mid(at, cat(san, cat(at, cat(san, at))), t, m, kk);
        let y0 = lemma_star_bd(t, v, lo, hi, m, cl, j, lo, p1);
        let p2 = lemma_mid(san, cat(at, cat(san, at)), t, p1, kk);
        if y0 == hi {
            lemma_san_sub(n);
            lemma_no_piece_at_close(t, kk, j, cl, p2);
        }
        lemma_san_at(t, v, lo, hi, m, y0);
        lemma_att_at(t, v, lo, hi, m, y0);
        let p3 = lemma_mid(at, cat(san, at), t, p2, kk);
        let y1 = lemma_star_bd(t, v, lo, hi, m, cl, j, y0 + 1, p3);
        let p4 = lemma_mid(san, at, t, p3, kk);
        if y1 == hi {
            lemma_san_sub(n);
            lemma_no_piece_at_close(t, kk, j, cl, p4);
        }
        lemma_san_at(t, v, lo, hi, m, y1);
        assert(att_name(t, v[y0]) == att_name(t, v[y1]));
    }
    if !names_distinct(t, v, lo, hi) {
        let (x, y) = choose|x: int, y: int| lo <= x < y < hi && att_name(t, #[trigger] v[x]) == att_name(t, #[trigger] v[y]);
        let n = att_name(t, v[x]);
        let san = s_attribute_named(n);
        lemma_san_at(t, v, lo, hi, m, x);
        lemma_san_at(t, v, lo, hi, m, y);
        lemma_att_at(t, v, lo, hi, m, x);
        lemma_att_at(t, v, lo, hi, m, y);
        lemma_bd_mono(t, v, lo, hi, m, lo, x);
        lemma_bd_mono(t, v, lo, hi, m, x + 1, y);
        lemma_bd_mono(t, v, lo, hi, m, y + 1, hi);
        lemma_star_build(t, v, lo, hi, m, lo, x);
        lemma_star_build(t, v, lo, hi, m, x + 1, y);
        lemma_star_build(t, v, lo, hi, m, y + 1, hi);
        let b1 = bd(v, lo, m, x);
        let b2 = bd(v, lo, m, x + 1);
        let b3 = bd(v, lo, m, y);
        let b4 = bd(v, lo, m, y + 1);
        assert(at(t.subrange(m, b1)));
        assert(at(t.subrange(b2, b3)));
        assert(at(t.subrange(b4, kk)));
        lemma_cat_at(san, at, t, b3, b4, kk);
        lemma_cat_at(at, cat(san, at), t, b2, b3, kk);
        lemma_cat_at(san, cat(at, cat(san, at)), t, b1, b2, kk);
        lemma_cat_at(at, cat(san, cat(at, cat(san, at))), t, m, b1, kk);
        assert(p_name_grammar()(n));
    }
}

/// `S n Eq AttValue` is an `S Attribute`, for a name `n`.
proof fn lemma_san_sub(n: Seq<u32>)
    requires
        p_name_grammar()(n),
    ensures
        forall|w: Seq<u32>| #[trigger] s_attribute_named(n)(w) ==> s_attr()(w),
{
    let rest = cat(p_eq(), p_att_value());
    assert(crate::seq::sub_lang(lit(n), p_name_grammar()));
    assert(crate::seq::sub_lang(rest, rest));
    assert(crate::seq::sub_lang(p_s(), p_s()));
    crate::seq::lemma_cat_sub(lit(n), p_name_grammar(), rest, rest);
    crate::seq::lemma_cat_sub(p_s(), p_s(), cat(lit(n), rest), p_attribute());
}

/// [40] or [44] with its attribute list in `a`: `'<' Name a S? cl`.
pub open spec fn tag_with(a: Lang, cl: Seq<u32>) -> Lang {
    cat(lit(str("<")), cat(p_name_grammar(), cat(a, close_of(cl))))
}

/// A tag with unique attribute names: [40] `STag` and [44] `EmptyElemTag` under WFC Unique Att
/// Spec are `tag_with(attributes_unique(), cl)`.
pub proof fn lemma_unique_forms()
    ensures
        stag_unique() == tag_with(attributes_unique(), seq![0x3Eu32]),
        empty_elem_tag_unique() == tag_with(attributes_unique(), seq![0x2Fu32, 0x3Eu32]),
        tag_of(seq![0x3Eu32]) == tag_with(attributes(), seq![0x3Eu32]),
        tag_of(seq![0x2Fu32, 0x3Eu32]) == tag_with(attributes(), seq![0x2Fu32, 0x3Eu32]),
{
    reveal_strlit(">");
    reveal_strlit("/>");
    assert(str(">") =~= seq![0x3Eu32]);
    assert(str("/>") =~= seq![0x2Fu32, 0x3Eu32]);
}

/// Where a tag closes, no attribute starts: the close is white space and then `>` or `/`.
proof fn lemma_close_not_piece(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, y: int, cl: Seq<u32>, j: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= y < hi,
        closer(cl),
        bd(v, lo, m, y) <= j <= t.len(),
    ensures
        !close_of(cl)(t.subrange(bd(v, lo, m, y), j)),
{
    hide(atts_tile);
    hide(att_ok);
    let b = bd(v, lo, m, y);
    lemma_att_at(t, v, lo, hi, m, y);
    lemma_att_unpack(t, b, v[y]);
    let ai = v[y].start as int;
    lemma_attribute_head(t.subrange(ai, v[y].end as int));
    assert(t.subrange(ai, v[y].end as int)[0] == t[ai]);
    if close_of(cl)(t.subrange(b, j)) {
        let g = lemma_mid(opt(p_s()), lit(cl), t, b, j);
        assert(cl.len() >= 1 && (cl[0] == 0x3E || cl[0] == 0x2F));
        assert(t.subrange(g, j) == cl);
        assert(t.subrange(g, j)[0] == t[g]);
        if g > b {
            lemma_plus_class(space(), t.subrange(b, g));
        }
        if g < ai {
            assert(space()(t[g]));
        } else if g > ai {
            assert(t.subrange(b, g)[ai - b] == t[ai]);
        }
    }
}

/// What follows a tag's name starts outside the name characters: white space, `>` or `/`.
proof fn lemma_after_tag_name(a: Lang, cl: Seq<u32>, w: Seq<u32>)
    requires
        closer(cl),
        crate::seq::sub_lang(a, attributes()),
        cat(a, close_of(cl))(w),
    ensures
        w.len() >= 1,
        !name_char()(w[0]),
{
    crate::decls::lemma_name_class();
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let q = lemma_mid(a, close_of(cl), w, 0, n);
    if q > 0 {
        let u = w.subrange(0, q);
        assert(in_star(s_attr(), u));
        let p1 = choose|p1: int| 1 <= p1 <= u.len() && #[trigger] s_attr()(u.subrange(0, p1)) && in_star(s_attr(), u.subrange(p1, u.len() as int));
        let r = lemma_mid(p_s(), p_attribute(), u, 0, p1);
        lemma_plus_class(space(), u.subrange(0, r));
        assert(u.subrange(0, r)[0] == w[0]);
    } else {
        let z = w.subrange(q, n);
        assert(z =~= w);
        let g = lemma_mid(opt(p_s()), lit(cl), w, 0, n);
        assert(cl.len() >= 1 && (cl[0] == 0x3E || cl[0] == 0x2F));
        if g > 0 {
            lemma_plus_class(space(), w.subrange(0, g));
            assert(w.subrange(0, g)[0] == w[0]);
        } else {
            assert(w.subrange(g, n) == cl);
            assert(w.subrange(g, n)[0] == w[0]);
        }
    }
}

/// A tag from `i` with the name `t[i + 1..m]` and the attributes `v[lo..hi]`, closing with `cl`
/// at `j`: with its attribute list in `a`, it is one exactly when `a` holds of that list.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_tag_with(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int, a: Lang)
    requires
        0 <= i,
        i + 1 < m,
        t[i] == 0x3C,
        p_name_grammar()(t.subrange(i + 1, m)),
        longest_run(name_char(), t, i + 2, m),
        atts_tile(t, v, lo, hi, m),
        closer(cl),
        bd(v, lo, m, hi) <= j <= t.len(),
        close_of(cl)(t.subrange(bd(v, lo, m, hi), j)),
        crate::seq::sub_lang(a, attributes()),
    ensures
        tag_with(a, cl)(t.subrange(i, j)) == a(t.subrange(m, bd(v, lo, m, hi))),
{
    hide(atts_tile);
    lemma_tile_basic(t, v, lo, hi, m);
    lemma_bd_mono(t, v, lo, hi, m, lo, hi);
    reveal_strlit("<");
    assert(str("<") =~= seq![0x3Cu32]);
    let kk = bd(v, lo, m, hi);
    let rest = cat(a, close_of(cl));
    if tag_with(a, cl)(t.subrange(i, j)) {
        crate::seq::lemma_cat_lit(str("<"), cat(p_name_grammar(), rest), t, i, j);
        let q2 = lemma_mid(p_name_grammar(), rest, t, i + 1, j);
        lemma_after_tag_name(a, cl, t.subrange(q2, j));
        assert(t.subrange(q2, j)[0] == t[q2]);
        lemma_name_grammar(t.subrange(i + 1, q2));
        assert(t.subrange(i + 1, i + 1 + (q2 - i - 1)) =~= t.subrange(i + 1, q2));
        lemma_name_is_run(t, i + 1, m, t.subrange(i + 1, q2), j);
        let q3 = lemma_mid(a, close_of(cl), t, m, j);
        assert(in_star(s_attr(), t.subrange(m, q3)));
        let y = lemma_star_bd(t, v, lo, hi, m, cl, j, lo, q3);
        if y < hi {
            lemma_close_not_piece(t, v, lo, hi, m, y, cl, j);
        }
    }
    if a(t.subrange(m, kk)) {
        lemma_cat_at(a, close_of(cl), t, m, kk, j);
        lemma_cat_at(p_name_grammar(), rest, t, i + 1, m, j);
        assert(t.subrange(i, i + 1) =~= seq![0x3Cu32]);
        lemma_cat_at(lit(str("<")), cat(p_name_grammar(), rest), t, i, i + 1, j);
    }
}

/// A tag meets WFC Unique Att Spec exactly when no two of its attributes have the same name.
pub proof fn lemma_tag_unique(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int)
    requires
        0 <= i,
        i + 1 < m,
        t[i] == 0x3C,
        p_name_grammar()(t.subrange(i + 1, m)),
        longest_run(name_char(), t, i + 2, m),
        atts_tile(t, v, lo, hi, m),
        closer(cl),
        bd(v, lo, m, hi) <= j <= t.len(),
        close_of(cl)(t.subrange(bd(v, lo, m, hi), j)),
    ensures
        tag_with(attributes(), cl)(t.subrange(i, j)),
        tag_with(attributes_unique(), cl)(t.subrange(i, j)) == names_distinct(t, v, lo, hi),
{
    assert(crate::seq::sub_lang(attributes(), attributes()));
    assert(crate::seq::sub_lang(attributes_unique(), attributes()));
    lemma_tag_with(t, i, m, v, lo, hi, cl, j, attributes());
    lemma_tag_with(t, i, m, v, lo, hi, cl, j, attributes_unique());
    lemma_bd_mono(t, v, lo, hi, m, lo, hi);
    lemma_tile_basic(t, v, lo, hi, m);
    lemma_star_build(t, v, lo, hi, m, lo, hi);
    lemma_repeating_iff(t, v, lo, hi, m, cl, j);
}

} // verus!
