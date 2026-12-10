//! Checkers for the parts of a start tag (`tree::tag_parts_t`, decision 0012, point 4).

#[cfg(verus_only)]
use crate::common::{p_att_value, p_s, space};
#[cfg(verus_only)]
use crate::expansion::nothing;
#[cfg(verus_only)]
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::common::{w_att_value, w_opt_s, w_s};
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
#[cfg(verus_only)]
use crate::interp::entities::{lemma_cat_in, lemma_mid};
#[cfg(verus_only)]
use crate::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::names::w_name;
use crate::interp::normalize::find_cat_split;
#[cfg(verus_only)]
use crate::interp::traced::lemma_t_star_append;
#[cfg(verus_only)]
use crate::interp::traced::lemma_t_star_first;
#[cfg(verus_only)]
use crate::interp::unique::{anything, det, lemma_det2, lemma_literals_det, lemma_starts, quote_c};
#[cfg(verus_only)]
use crate::interp::wends::wends_fn_at;
use crate::interp::wends::{Ends, len_below_max, w_alt, w_cat, w_lit, w_star};
use crate::interp::xml_decl::w_eq;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::names::{p_name, p_name_char, p_name_start_char};
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::tag_parts_t;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Emits the string itself, as one item.
pub open spec fn one() -> spec_fn(Seq<u32>) -> Seq<Seq<u32>> {
    |s: Seq<u32>| seq![s]
}

/// One attribute of a tag, traced: `S Name Eq AttValue`, emitting the name and the value.
pub open spec fn att_piece() -> Traced<Seq<u32>> {
    t_cat(t_lang(p_s(), nothing()), t_cat(t_lang(p_name_grammar(), one()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one()))))
}

/// The end of a tag: `S? ('>' | '/>')`.
pub open spec fn tag_end() -> Traced<Seq<u32>> {
    t_cat(t_opt(t_lang(p_s(), nothing())), t_alt(t_lang(lit(str(">")), nothing()), t_lang(lit(str("/>")), nothing())))
}

pub proof fn lemma_shape()
    ensures
        tag_parts_t() == t_cat(
            t_lang(lit(str("<")), nothing()),
            t_cat(t_lang(p_name_grammar(), one()), t_cat(t_star(att_piece()), tag_end())),
        ),
{
}

// --- One trace per tag ----------------------------------------------------------------------------

/// Two runs of characters in `p` from `i`, each ending at the end of `x` or before a character
/// not in `p`, end together.
pub proof fn lemma_run_max(x: Seq<u32>, i: int, j1: int, j2: int, p: spec_fn(u32) -> bool)
    requires
        0 <= i <= j1 <= x.len(),
        i <= j2 <= x.len(),
        forall|q: int| i <= q < j1 ==> p(#[trigger] x[q]),
        forall|q: int| i <= q < j2 ==> p(#[trigger] x[q]),
        j1 == x.len() || !p(x[j1]),
        j2 == x.len() || !p(x[j2]),
    ensures
        j1 == j2,
{
}

/// The halves of a `t_cat` match of `x[lo..hi]`.
pub proof fn lemma_t_mid<A>(a: Traced<A>, b: Traced<A>, x: Seq<u32>, lo: int, hi: int, o: Seq<A>) -> (res: (int, int))
    requires
        0 <= lo <= hi <= x.len(),
        t_cat(a, b)(x.subrange(lo, hi), o),
    ensures
        lo <= res.0 <= hi,
        0 <= res.1 <= o.len(),
        a(x.subrange(lo, res.0), o.subrange(0, res.1)),
        b(x.subrange(res.0, hi), o.subrange(res.1, o.len() as int)),
{
    let y = x.subrange(lo, hi);
    let (i, j) = choose|i: int, j: int|
        0 <= i <= y.len() && 0 <= j <= o.len() && a(y.subrange(0, i), o.subrange(0, j)) && b(y.subrange(i, y.len() as int), o.subrange(j, o.len() as int));
    assert(y.subrange(0, i) =~= x.subrange(lo, lo + i));
    assert(y.subrange(i, y.len() as int) =~= x.subrange(lo + i, hi));
    (lo + i, j)
}

/// White space `x[a..b]`: every character is white space.
proof fn lemma_s_chars(x: Seq<u32>, a: int, b: int)
    requires
        0 <= a <= b <= x.len(),
        opt(p_s())(x.subrange(a, b)),
    ensures
        forall|q: int| a <= q < b ==> space()(#[trigger] x[q]),
{
    if b > a {
        lemma_plus_class(space(), x.subrange(a, b));
        assert forall|q: int| a <= q < b implies space()(#[trigger] x[q]) by {
            assert(x.subrange(a, b)[q - a] == x[q]);
        }
    }
}

/// A name `x[a..b]`: a `NameStartChar`, then `NameChar`s.
proof fn lemma_name_chars(x: Seq<u32>, a: int, b: int)
    requires
        0 <= a <= b <= x.len(),
        p_name_grammar()(x.subrange(a, b)),
    ensures
        a < b,
        p_name_start_char(x[a]),
        forall|q: int| a <= q < b ==> p_name_char(#[trigger] x[q]),
{
    lemma_name_grammar(x.subrange(a, b));
    assert(x.subrange(a, b)[0] == x[a]);
    assert forall|q: int| a <= q < b implies p_name_char(#[trigger] x[q]) by {
        assert(x.subrange(a, b)[q - a] == x[q]);
    }
}

/// [25] `Eq` at `x[a..b]`: one `=`, at `e`, and white space around it.
proof fn lemma_eq_chars(x: Seq<u32>, a: int, b: int) -> (e: int)
    requires
        0 <= a <= b <= x.len(),
        p_eq()(x.subrange(a, b)),
    ensures
        a <= e < b,
        x[e] == 0x3D,
        forall|q: int| a <= q < b && q != e ==> space()(#[trigger] x[q]),
{
    reveal_strlit("=");
    let e = crate::interp::entities::lemma_mid(opt(p_s()), cat(lit(str("=")), opt(p_s())), x, a, b);
    let f = crate::interp::entities::lemma_mid(lit(str("=")), opt(p_s()), x, e, b);
    lemma_s_chars(x, a, e);
    lemma_s_chars(x, f, b);
    assert(x.subrange(e, f).len() == 1);
    assert(x.subrange(e, f)[0] == x[e]);
    e
}

/// An [10] `AttValue` starts with a quote.
pub(crate) proof fn lemma_av_start(x: Seq<u32>, a: int, b: int)
    requires
        0 <= a <= b <= x.len(),
        p_att_value()(x.subrange(a, b)),
    ensures
        a < b,
        quote_c()(x[a]),
{
    lemma_literals_det(anything());
    assert(x.subrange(a, b)[0] == x[a]);
}

/// The parts of an attribute piece `x[q..k]` emitting `e`: white space to `s`, the name to `n`,
/// `Eq` to `m`, the value to `k`.
pub proof fn lemma_piece_parts(x: Seq<u32>, q: int, k: int, e: Seq<Seq<u32>>) -> (res: (int, int, int))
    requires
        0 <= q <= k <= x.len(),
        att_piece()(x.subrange(q, k), e),
    ensures
        ({
            let (s, n, m) = res;
            &&& q < s < n <= m < k
            &&& forall|i: int| q <= i < s ==> space()(#[trigger] x[i])
            &&& p_s()(x.subrange(q, s))
            &&& p_name_grammar()(x.subrange(s, n))
            &&& p_eq()(x.subrange(n, m))
            &&& p_att_value()(x.subrange(m, k))
            &&& e == seq![x.subrange(s, n), x.subrange(m, k)]
        }),
{
    let l_s = t_lang(p_s(), nothing::<Seq<u32>>());
    let l_n = t_lang(p_name_grammar(), one());
    let l_e = t_lang(p_eq(), nothing::<Seq<u32>>());
    let l_v = t_lang(p_att_value(), one());
    let (s, j1) = lemma_t_mid(l_s, t_cat(l_n, t_cat(l_e, l_v)), x, q, k, e);
    let e1 = e.subrange(j1, e.len() as int);
    let (n, j2) = lemma_t_mid(l_n, t_cat(l_e, l_v), x, s, k, e1);
    let e2 = e1.subrange(j2, e1.len() as int);
    let (m, j3) = lemma_t_mid(l_e, l_v, x, n, k, e2);
    lemma_plus_class(space(), x.subrange(q, s));
    lemma_s_chars(x, q, s);
    lemma_name_chars(x, s, n);
    let _ = lemma_eq_chars(x, n, m);
    lemma_av_start(x, m, k);
    assert(e =~= e.subrange(0, j1) + e1);
    assert(e1 =~= e1.subrange(0, j2) + e2);
    assert(e2 =~= e2.subrange(0, j3) + e2.subrange(j3, e2.len() as int));
    assert(e =~= seq![x.subrange(s, n), x.subrange(m, k)]);
    (s, n, m)
}

/// Two attribute pieces at `q` end at the same place and emit the same.
pub proof fn lemma_piece_same(x: Seq<u32>, q: int, k1: int, e1: Seq<Seq<u32>>, k2: int, e2: Seq<Seq<u32>>)
    requires
        0 <= q <= k1 <= x.len(),
        q <= k2 <= x.len(),
        att_piece()(x.subrange(q, k1), e1),
        att_piece()(x.subrange(q, k2), e2),
    ensures
        k1 == k2,
        e1 == e2,
{
    let (s1, n1, m1) = lemma_piece_parts(x, q, k1, e1);
    let (s2, n2, m2) = lemma_piece_parts(x, q, k2, e2);
    lemma_name_chars(x, s1, n1);
    lemma_name_chars(x, s2, n2);
    lemma_run_max(x, q, s1, s2, space());
    let q1 = lemma_eq_chars(x, n1, m1);
    let q2 = lemma_eq_chars(x, n2, m2);
    // The name ends where `Eq` starts: at white space or `=`.
    assert(x[n1] == 0x3D || space()(x[n1]));
    assert(x[n2] == 0x3D || space()(x[n2]));
    lemma_run_max(x, s1, n1, n2, |c: u32| p_name_char(c));
    // `Eq` ends before the value's quote.
    lemma_av_start(x, m1, k1);
    lemma_av_start(x, m2, k2);
    if m1 < m2 {
        assert(x[m1] == 0x3D || space()(x[m1]));
    }
    if m2 < m1 {
        assert(x[m2] == 0x3D || space()(x[m2]));
    }
    lemma_literals_det(anything());
    lemma_starts(anything(), x, k1, k1);
    lemma_starts(anything(), x, k2, k2);
    lemma_det2(p_att_value(), p_att_value(), anything(), x, m1, k1, k2);
}

/// The end of a tag emits nothing: white space, then `>` or `/`.
pub proof fn lemma_end_parts(x: Seq<u32>, q: int, hi: int, o: Seq<Seq<u32>>) -> (t: int)
    requires
        0 <= q <= hi <= x.len(),
        tag_end()(x.subrange(q, hi), o),
    ensures
        o.len() == 0,
        q <= t < hi,
        forall|i: int| q <= i < t ==> space()(#[trigger] x[i]),
        x[t] == 0x3E || x[t] == 0x2F,
{
    reveal_strlit(">");
    reveal_strlit("/>");
    let os = t_opt(t_lang(p_s(), nothing::<Seq<u32>>()));
    let gt = t_alt(t_lang(lit(str(">")), nothing::<Seq<u32>>()), t_lang(lit(str("/>")), nothing::<Seq<u32>>()));
    let (t, j) = lemma_t_mid(os, gt, x, q, hi, o);
    if t > q {
        lemma_s_chars(x, q, t);
    }
    let w = x.subrange(t, hi);
    assert(w == str(">") || w == str("/>"));
    assert(str(">")[0] == 0x3E && str("/>")[0] == 0x2F);
    assert(w.len() >= 1);
    assert(w[0] == x[t]);
    assert(o =~= o.subrange(0, j) + o.subrange(j, o.len() as int));
    t
}

/// The first piece of a run of pieces `x[q..a]` emitting `p`, and the rest of the tag after it.
proof fn lemma_first_piece(x: Seq<u32>, q: int, a: int, hi: int, p: Seq<Seq<u32>>, tl: Seq<Seq<u32>>) -> (res: (int, Seq<Seq<u32>>))
    requires
        0 <= q < a <= hi <= x.len(),
        in_t_star(att_piece(), x.subrange(q, a), p),
        tag_end()(x.subrange(a, hi), tl),
    ensures
        q < res.0 <= a,
        att_piece()(x.subrange(q, res.0), res.1),
        res.1.len() <= p.len(),
        p.subrange(0, res.1.len() as int) == res.1,
        t_cat(t_star(att_piece()), tag_end())(x.subrange(res.0, hi), p.subrange(res.1.len() as int, p.len() as int) + tl),
{
    let u = x.subrange(q, a);
    assert(u.subrange(0, u.len() as int) =~= u);
    let (k, e) = lemma_t_star_first(att_piece(), u, 0, p);
    assert(u.subrange(0, k) =~= x.subrange(q, q + k));
    assert(u.subrange(k, u.len() as int) =~= x.subrange(q + k, a));
    let rest = p.subrange(e.len() as int, p.len() as int);
    let w = x.subrange(q + k, hi);
    assert(w.subrange(0, a - q - k) =~= x.subrange(q + k, a));
    assert(w.subrange(a - q - k, w.len() as int) =~= x.subrange(a, hi));
    assert((rest + tl).subrange(0, rest.len() as int) =~= rest);
    assert((rest + tl).subrange(rest.len() as int, (rest + tl).len() as int) =~= tl);
    assert(t_cat(t_star(att_piece()), tag_end())(w, rest + tl));
    (q + k, e)
}

/// The rest of a tag after its name, `(S Name Eq AttValue)* S? ('>' | '/>')`, has one trace.
pub proof fn lemma_rest_unique(x: Seq<u32>, q: int, hi: int, o1: Seq<Seq<u32>>, o2: Seq<Seq<u32>>)
    requires
        0 <= q <= hi <= x.len(),
        t_cat(t_star(att_piece()), tag_end())(x.subrange(q, hi), o1),
        t_cat(t_star(att_piece()), tag_end())(x.subrange(q, hi), o2),
    ensures
        o1 == o2,
    decreases hi - q,
{
    hide(att_piece);
    hide(tag_end);
    hide(p_name_grammar);
    hide(p_att_value);
    hide(p_eq);
    let (a1, j1) = lemma_t_mid(t_star(att_piece()), tag_end(), x, q, hi, o1);
    let (a2, j2) = lemma_t_mid(t_star(att_piece()), tag_end(), x, q, hi, o2);
    let tl1 = o1.subrange(j1, o1.len() as int);
    let tl2 = o2.subrange(j2, o2.len() as int);
    let t1 = lemma_end_parts(x, a1, hi, tl1);
    let t2 = lemma_end_parts(x, a2, hi, tl2);
    let p1 = o1.subrange(0, j1);
    let p2 = o2.subrange(0, j2);
    assert(o1 =~= p1 + tl1);
    assert(o2 =~= p2 + tl2);
    if a1 == q {
        assert(p1.len() == 0);
    }
    if a2 == q {
        assert(p2.len() == 0);
    }
    if a1 > q && a2 > q {
        let (k1, e1) = lemma_first_piece(x, q, a1, hi, p1, tl1);
        let (k2, e2) = lemma_first_piece(x, q, a2, hi, p2, tl2);
        lemma_piece_same(x, q, k1, e1, k2, e2);
        let r1 = p1.subrange(e1.len() as int, p1.len() as int) + tl1;
        let r2 = p2.subrange(e2.len() as int, p2.len() as int) + tl2;
        lemma_rest_unique(x, k1, hi, r1, r2);
        assert(o1 =~= e1 + r1);
        assert(o2 =~= e2 + r2);
    } else if a1 > q {
        let (k1, e1) = lemma_first_piece(x, q, a1, hi, p1, tl1);
        let (s, n, m) = lemma_piece_parts(x, q, k1, e1);
        lemma_name_chars(x, s, n);
        lemma_run_max(x, q, s, t2, space());
    } else if a2 > q {
        let (k2, e2) = lemma_first_piece(x, q, a2, hi, p2, tl2);
        let (s, n, m) = lemma_piece_parts(x, q, k2, e2);
        lemma_name_chars(x, s, n);
        lemma_run_max(x, q, s, t1, space());
    }
}

/// What follows a tag's name: an attribute piece, which starts with white space, or the end of
/// the tag.
proof fn lemma_after_name(x: Seq<u32>, n: int, hi: int, r: Seq<Seq<u32>>)
    requires
        0 <= n <= hi <= x.len(),
        t_cat(t_star(att_piece()), tag_end())(x.subrange(n, hi), r),
    ensures
        n < hi,
        x[n] == 0x3E || x[n] == 0x2F || space()(x[n]),
{
    let (a, k) = lemma_t_mid(t_star(att_piece()), tag_end(), x, n, hi, r);
    let t = lemma_end_parts(x, a, hi, r.subrange(k, r.len() as int));
    if a > n {
        let (f, e) = lemma_first_piece(x, n, a, hi, r.subrange(0, k), r.subrange(k, r.len() as int));
        let (s, _, _) = lemma_piece_parts(x, n, f, e);
    }
}

/// A start tag has one trace of its parts (`tree::tag_parts_t`).
pub proof fn lemma_tag_parts_unique(tag: Seq<u32>, ps1: Seq<Seq<u32>>, ps2: Seq<Seq<u32>>)
    requires
        tag_parts_t()(tag, ps1),
        tag_parts_t()(tag, ps2),
    ensures
        ps1 == ps2,
{
    reveal_strlit("<");
    lemma_shape();
    let len = tag.len() as int;
    assert(tag.subrange(0, len) =~= tag);
    let lt = t_lang(lit(str("<")), nothing::<Seq<u32>>());
    let nm = t_lang(p_name_grammar(), one());
    let rest = t_cat(t_star(att_piece()), tag_end());
    let (b1, i1) = lemma_t_mid(lt, t_cat(nm, rest), tag, 0, len, ps1);
    let (b2, i2) = lemma_t_mid(lt, t_cat(nm, rest), tag, 0, len, ps2);
    assert(tag.subrange(0, b1).len() == 1 && tag.subrange(0, b2).len() == 1);
    let q1 = ps1.subrange(i1, ps1.len() as int);
    let q2 = ps2.subrange(i2, ps2.len() as int);
    let (n1, j1) = lemma_t_mid(nm, rest, tag, 1, len, q1);
    let (n2, j2) = lemma_t_mid(nm, rest, tag, 1, len, q2);
    lemma_name_chars(tag, 1, n1);
    lemma_name_chars(tag, 1, n2);
    let r1 = q1.subrange(j1, q1.len() as int);
    let r2 = q2.subrange(j2, q2.len() as int);
    lemma_after_name(tag, n1, len, r1);
    lemma_after_name(tag, n2, len, r2);
    lemma_rest_unique(tag, n1, len, r1, r2);
    let nm1 = q1.subrange(0, j1);
    let nm2 = q2.subrange(0, j2);
    assert(q1 =~= nm1 + r1);
    assert(q2 =~= nm2 + r2);
    assert(ps1 =~= ps1.subrange(0, i1) + q1);
    assert(ps2 =~= ps2.subrange(0, i2) + q2);
}

// --- The parts, executable --------------------------------------------------------------------------

/// An attribute piece, untraced: `S Name Eq AttValue`.
pub open spec fn piece_l() -> Lang {
    cat(p_s(), cat(p_name_grammar(), cat(p_eq(), p_att_value())))
}

/// The end of a tag, untraced.
pub open spec fn end_l() -> Lang {
    cat(opt(p_s()), alt(lit(str(">")), lit(str("/>"))))
}

/// The rest of a tag after its name, untraced.
pub open spec fn rest_l() -> Lang {
    cat(star(piece_l()), end_l())
}

/// The views of a list of strings.
pub open spec fn vv(v: Seq<Vec<u32>>) -> Seq<Seq<u32>> {
    v.map_values(|w: Vec<u32>| w@)
}

/// A traced piece is a piece.
proof fn lemma_piece_lang(x: Seq<u32>, q: int, k: int, e: Seq<Seq<u32>>)
    requires
        0 <= q <= k <= x.len(),
        att_piece()(x.subrange(q, k), e),
    ensures
        piece_l()(x.subrange(q, k)),
        q < k,
{
    let (s, n, m) = lemma_piece_parts(x, q, k, e);
    lemma_cat_in(p_eq(), p_att_value(), x, n, m, k);
    lemma_cat_in(p_name_grammar(), cat(p_eq(), p_att_value()), x, s, n, k);
    lemma_cat_in(p_s(), cat(p_name_grammar(), cat(p_eq(), p_att_value())), x, q, s, k);
}

/// A piece `x[q..k]` split at `s`, `n`, `m` is a traced piece emitting its name and value.
proof fn lemma_piece_trace(x: Seq<u32>, q: int, s: int, n: int, m: int, k: int)
    requires
        0 <= q <= s <= n <= m <= k <= x.len(),
        p_s()(x.subrange(q, s)),
        p_name_grammar()(x.subrange(s, n)),
        p_eq()(x.subrange(n, m)),
        p_att_value()(x.subrange(m, k)),
    ensures
        att_piece()(x.subrange(q, k), seq![x.subrange(s, n), x.subrange(m, k)]),
{
    let e = seq![x.subrange(s, n), x.subrange(m, k)];
    let l_s = t_lang(p_s(), nothing::<Seq<u32>>());
    let l_n = t_lang(p_name_grammar(), one());
    let l_e = t_lang(p_eq(), nothing::<Seq<u32>>());
    let l_v = t_lang(p_att_value(), one());
    let y3 = x.subrange(n, k);
    let e3 = seq![x.subrange(m, k)];
    assert(y3.subrange(0, m - n) =~= x.subrange(n, m));
    assert(y3.subrange(m - n, y3.len() as int) =~= x.subrange(m, k));
    assert(e3.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
    assert(e3.subrange(0, e3.len() as int) =~= e3);
    assert(t_cat(l_e, l_v)(y3, e3));
    let y2 = x.subrange(s, k);
    assert(y2.subrange(0, n - s) =~= x.subrange(s, n));
    assert(y2.subrange(n - s, y2.len() as int) =~= y3);
    assert(e.subrange(0, 1) =~= seq![x.subrange(s, n)]);
    assert(e.subrange(1, 2) =~= e3);
    assert(t_cat(l_n, t_cat(l_e, l_v))(y2, e));
    let y1 = x.subrange(q, k);
    assert(y1.subrange(0, s - q) =~= x.subrange(q, s));
    assert(y1.subrange(s - q, y1.len() as int) =~= y2);
    assert(e.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
    assert(e.subrange(0, 2) =~= e);
    assert(t_cat(l_s, t_cat(l_n, t_cat(l_e, l_v)))(y1, e));
}

/// A traced end of a tag is an end of a tag, and back, with no items.
proof fn lemma_end_lang(x: Seq<u32>, q: int, hi: int)
    ensures
        0 <= q <= hi <= x.len() ==> (end_l()(x.subrange(q, hi)) <==> tag_end()(x.subrange(q, hi), Seq::empty())),
        0 <= q <= hi <= x.len() ==> forall|o: Seq<Seq<u32>>| #[trigger] tag_end()(x.subrange(q, hi), o) ==> end_l()(x.subrange(q, hi)),
{
    if 0 <= q <= hi <= x.len() {
        let os = t_opt(t_lang(p_s(), nothing::<Seq<u32>>()));
        let gt = t_alt(t_lang(lit(str(">")), nothing::<Seq<u32>>()), t_lang(lit(str("/>")), nothing::<Seq<u32>>()));
        assert forall|o: Seq<Seq<u32>>| #[trigger] tag_end()(x.subrange(q, hi), o) implies end_l()(x.subrange(q, hi)) by {
            let (t, j) = lemma_t_mid(os, gt, x, q, hi, o);
            lemma_cat_in(opt(p_s()), alt(lit(str(">")), lit(str("/>"))), x, q, t, hi);
        }
        if end_l()(x.subrange(q, hi)) {
            let t = lemma_mid(opt(p_s()), alt(lit(str(">")), lit(str("/>"))), x, q, hi);
            let y = x.subrange(q, hi);
            let em = Seq::<Seq<u32>>::empty();
            assert(y.subrange(0, t - q) =~= x.subrange(q, t));
            assert(y.subrange(t - q, y.len() as int) =~= x.subrange(t, hi));
            assert(em.subrange(0, 0) =~= em);
            assert(os(x.subrange(q, t), em));
            assert(gt(x.subrange(t, hi), em));
            assert(tag_end()(y, em));
        }
    }
}

/// A traced rest of a tag is a rest of a tag.
proof fn lemma_rest_lang(x: Seq<u32>, q: int, hi: int, o: Seq<Seq<u32>>)
    requires
        0 <= q <= hi <= x.len(),
        t_cat(t_star(att_piece()), tag_end())(x.subrange(q, hi), o),
    ensures
        rest_l()(x.subrange(q, hi)),
    decreases hi - q,
{
    hide(att_piece);
    hide(p_name_grammar);
    let (a, j) = lemma_t_mid(t_star(att_piece()), tag_end(), x, q, hi, o);
    lemma_end_lang(x, a, hi);
    if a == q {
        assert(in_star(piece_l(), x.subrange(q, q)));
        lemma_cat_in(star(piece_l()), end_l(), x, q, q, hi);
    } else {
        let tl = o.subrange(j, o.len() as int);
        let (k, e) = lemma_first_piece(x, q, a, hi, o.subrange(0, j), tl);
        reveal(att_piece);
        lemma_piece_lang(x, q, k, e);
        lemma_rest_lang(x, k, hi, o.subrange(0, j).subrange(e.len() as int, j) + tl);
        let b = lemma_mid(star(piece_l()), end_l(), x, k, hi);
        let u = x.subrange(q, b);
        assert(u.subrange(0, k - q) =~= x.subrange(q, k));
        assert(u.subrange(k - q, u.len() as int) =~= x.subrange(k, b));
        assert(in_star(piece_l(), u));
        lemma_cat_in(star(piece_l()), end_l(), x, q, b, hi);
    }
}

/// A rest of a tag that is not its end starts with a piece.
proof fn lemma_rest_step(x: Seq<u32>, q: int, hi: int)
    requires
        0 <= q <= hi <= x.len(),
        rest_l()(x.subrange(q, hi)),
        !end_l()(x.subrange(q, hi)),
    ensures
        cat(piece_l(), rest_l())(x.subrange(q, hi)),
{
    let m = lemma_mid(star(piece_l()), end_l(), x, q, hi);
    if m == q {
        assert(false);
    }
    let u = x.subrange(q, m);
    let i = choose|i: int| 1 <= i <= u.len() && #[trigger] piece_l()(u.subrange(0, i)) && in_star(piece_l(), u.subrange(i, u.len() as int));
    assert(u.subrange(0, i) =~= x.subrange(q, q + i));
    assert(u.subrange(i, u.len() as int) =~= x.subrange(q + i, m));
    lemma_cat_in(star(piece_l()), end_l(), x, q + i, m, hi);
    lemma_cat_in(piece_l(), rest_l(), x, q, q + i, hi);
}

/// One more piece `x[q..k]`, split at `s`, `nm`, `m`, appended to the run of pieces `x[n..q]`.
proof fn lemma_step(x: Seq<u32>, n: int, q: int, s: int, nm: int, m: int, k: int, acc: Seq<Seq<u32>>)
    requires
        0 <= n <= q <= s <= nm <= m <= k <= x.len(),
        in_t_star(att_piece(), x.subrange(n, q), acc),
        p_s()(x.subrange(q, s)),
        p_name_grammar()(x.subrange(s, nm)),
        p_eq()(x.subrange(nm, m)),
        p_att_value()(x.subrange(m, k)),
    ensures
        q < k,
        in_t_star(att_piece(), x.subrange(n, k), acc + seq![x.subrange(s, nm), x.subrange(m, k)]),
{
    let e = seq![x.subrange(s, nm), x.subrange(m, k)];
    lemma_piece_trace(x, q, s, nm, m, k);
    lemma_plus_class(space(), x.subrange(q, s));
    lemma_t_star_append(att_piece(), x.subrange(n, q), acc, x.subrange(q, k), e);
    assert(x.subrange(n, q) + x.subrange(q, k) =~= x.subrange(n, k));
}

/// The trace of a tag from its parts: `<`, the name `x[1..n]`, the pieces `x[n..q]`, the end.
proof fn lemma_assemble(x: Seq<u32>, n: int, q: int, acc: Seq<Seq<u32>>)
    requires
        1 <= n <= q <= x.len(),
        x[0] == 0x3C,
        p_name_grammar()(x.subrange(1, n)),
        in_t_star(att_piece(), x.subrange(n, q), acc),
        end_l()(x.subrange(q, x.len() as int)),
    ensures
        tag_parts_t()(x, seq![x.subrange(1, n)] + acc),
{
    hide(att_piece);
    hide(tag_end);
    hide(p_name_grammar);
    hide(end_l);
    reveal_strlit("<");
    lemma_shape();
    let len = x.len() as int;
    lemma_end_lang(x, q, len);
    let em = Seq::<Seq<u32>>::empty();
    let y = x.subrange(n, len);
    assert(y.subrange(0, q - n) =~= x.subrange(n, q));
    assert(y.subrange(q - n, y.len() as int) =~= x.subrange(q, len));
    assert((acc + em).subrange(0, acc.len() as int) =~= acc);
    assert((acc + em).subrange(acc.len() as int, acc.len() as int) =~= em);
    assert(t_cat(t_star(att_piece()), tag_end())(y, acc + em));
    assert(acc + em =~= acc);
    let w = x.subrange(1, len);
    let nmo = seq![x.subrange(1, n)];
    assert(w.subrange(0, n - 1) =~= x.subrange(1, n));
    assert(w.subrange(n - 1, w.len() as int) =~= y);
    assert((nmo + acc).subrange(0, 1) =~= nmo);
    assert((nmo + acc).subrange(1, (nmo + acc).len() as int) =~= acc);
    assert(t_cat(t_lang(p_name_grammar(), one()), t_cat(t_star(att_piece()), tag_end()))(w, nmo + acc));
    assert(x.subrange(0, 1) =~= seq![0x3Cu32]);
    assert(str("<") =~= seq![0x3Cu32]);
    assert(x.subrange(1, x.len() as int) =~= w);
    assert((nmo + acc).subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
    assert((nmo + acc).subrange(0, (nmo + acc).len() as int) =~= nmo + acc);
}

/// Executable: the parts of a start tag (`tree::tag_parts_t`): its element type, then each
/// attribute's name and value as written. The only trace.
pub fn tag_parts_of(tag: &[u32]) -> (res: Option<Vec<Vec<u32>>>)
    ensures
        forall|ps: Seq<Seq<u32>>| #[trigger] tag_parts_t()(tag@, ps) <==> (res.is_some() && ps == vv(res.unwrap()@)),
{
    hide(att_piece);
    hide(tag_end);
    hide(p_name_grammar);
    hide(p_att_value);
    hide(p_eq);
    let len = tag.len();
    len_below_max(tag);
    let ghost x = tag@;
    proof {
        reveal_strlit("<");
        lemma_shape();
        assert(x.subrange(0, len as int) =~= x);
    }
    let gt: &[u32] = &[0x3E];
    let sgt: &[u32] = &[0x2F, 0x3E];
    proof {
        reveal_strlit(">");
        reveal_strlit("/>");
        assert(gt@ =~= str(">"));
        assert(sgt@ =~= str("/>"));
    }
    let f_end = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, end_l(), r@),
        {
            let f_gt = |s2: &[u32], k2: usize| -> (r2: Ends)
                requires
                    k2 <= s2@.len() < usize::MAX,
                ensures
                    r2.wf(),
                    is_ends(s2@, k2 as int, lit(str(">")), r2@),
                { w_lit(s2, k2, gt) };
            let f_sgt = |s2: &[u32], k2: usize| -> (r2: Ends)
                requires
                    k2 <= s2@.len() < usize::MAX,
                ensures
                    r2.wf(),
                    is_ends(s2@, k2 as int, lit(str("/>")), r2@),
                { w_lit(s2, k2, sgt) };
            let f_alt = |s2: &[u32], k2: usize| -> (r2: Ends)
                requires
                    k2 <= s2@.len() < usize::MAX,
                ensures
                    r2.wf(),
                    is_ends(s2@, k2 as int, alt(lit(str(">")), lit(str("/>"))), r2@),
                { w_alt(s2, k2, &f_gt, &f_sgt, Ghost(lit(str(">"))), Ghost(lit(str("/>")))) };
            w_cat(s, k, &w_opt_s, &f_alt, Ghost(opt(p_s())), Ghost(alt(lit(str(">")), lit(str("/>")))))
        };
    let f_av = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_eq(), p_att_value()), r@),
        { w_cat(s, k, &w_eq, &w_att_value, Ghost(p_eq()), Ghost(p_att_value())) };
    let f_nav = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_name_grammar(), cat(p_eq(), p_att_value())), r@),
        { w_cat(s, k, &w_name, &f_av, Ghost(p_name_grammar()), Ghost(cat(p_eq(), p_att_value()))) };
    let f_piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, piece_l(), r@),
        { w_cat(s, k, &w_s, &f_nav, Ghost(p_s()), Ghost(cat(p_name_grammar(), cat(p_eq(), p_att_value())))) };
    let f_rest = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, rest_l(), r@),
        {
            let f_sp = |s2: &[u32], k2: usize| -> (r2: Ends)
                requires
                    k2 <= s2@.len() < usize::MAX,
                ensures
                    r2.wf(),
                    is_ends(s2@, k2 as int, star(piece_l()), r2@),
                { w_star(s2, k2, &f_piece, Ghost(piece_l())) };
            w_cat(s, k, &f_sp, &f_end, Ghost(star(piece_l())), Ghost(end_l()))
        };
    // No trace unless `<`, a name and the rest match.
    proof {
        assert forall|ps: Seq<Seq<u32>>| #[trigger] tag_parts_t()(x, ps) implies len >= 1 && x[0] == 0x3C && cat(p_name_grammar(), rest_l())(
            x.subrange(1, len as int),
        ) by {
            let lt = t_lang(lit(str("<")), nothing::<Seq<u32>>());
            let nm = t_lang(p_name_grammar(), one());
            let rest = t_cat(t_star(att_piece()), tag_end());
            let (b, i) = lemma_t_mid(lt, t_cat(nm, rest), x, 0, len as int, ps);
            assert(x.subrange(0, b).len() == 1);
            assert(x.subrange(0, b)[0] == x[0]);
            let q = ps.subrange(i, ps.len() as int);
            let (n, j) = lemma_t_mid(nm, rest, x, 1, len as int, q);
            lemma_rest_lang(x, n, len as int, q.subrange(j, q.len() as int));
            lemma_cat_in(p_name_grammar(), rest_l(), x, 1, n, len as int);
        }
    }
    if len == 0 || tag[0] != 0x3C {
        return None;
    }
    let n = match find_cat_split(tag, 1, len, &w_name, &f_rest, Ghost(p_name_grammar()), Ghost(rest_l())) {
        Some(n) => n,
        None => {
            return None;
        },
    };
    let name = slice_subrange(tag, 1, n);
    let mut out: Vec<Vec<u32>> = Vec::new();
    out.push(crate::interp::entities::copy_slice(name));
    let ghost mut acc: Seq<Seq<u32>> = Seq::empty();
    let mut q: usize = n;
    proof {
        assert(in_t_star(att_piece(), x.subrange(n as int, n as int), acc));
        assert(vv(out@) =~= seq![x.subrange(1, n as int)] + acc);
    }
    loop
        invariant
            x == tag@,
            len == tag@.len(),
            len < usize::MAX,
            1 <= n <= q <= len,
            rest_l()(x.subrange(q as int, len as int)),
            in_t_star(att_piece(), x.subrange(n as int, q as int), acc),
            vv(out@) == seq![x.subrange(1, n as int)] + acc,
            p_name_grammar()(x.subrange(1, n as int)),
            forall|k: usize| k <= tag@.len() ==> #[trigger] f_end.requires((tag, k)),
            forall|k: usize, r: Ends| k <= tag@.len() && #[trigger] f_end.ensures((tag, k), r) ==> is_ends(tag@, k as int, end_l(), r@),
            wends_fn_at(&f_piece, tag, piece_l()),
            wends_fn_at(&f_rest, tag, rest_l()),
            wends_fn_at(&f_nav, tag, cat(p_name_grammar(), cat(p_eq(), p_att_value()))),
            wends_fn_at(&f_av, tag, cat(p_eq(), p_att_value())),
        ensures
            1 <= n <= q <= len,
            in_t_star(att_piece(), x.subrange(n as int, q as int), acc),
            vv(out@) == seq![x.subrange(1, n as int)] + acc,
            end_l()(x.subrange(q as int, len as int)),
        decreases len - q,
    {
        let te = f_end(tag, q);
        if te.get(len) {
            proof {
                assert(end_l()(x.subrange(q as int, len as int)));
            }
            break;
        }
        proof {
            lemma_rest_step(x, q as int, len as int);
        }
        let k = match find_cat_split(tag, q, len, &f_piece, &f_rest, Ghost(piece_l()), Ghost(rest_l())) {
            Some(k) => k,
            None => {
                proof {
                    assert(false);
                }
                return None;
            },
        };
        let s = match find_cat_split(tag, q, k, &w_s, &f_nav, Ghost(p_s()), Ghost(cat(p_name_grammar(), cat(p_eq(), p_att_value())))) {
            Some(v) => v,
            None => {
                proof {
                    assert(false);
                }
                return None;
            },
        };
        let nm = match find_cat_split(tag, s, k, &w_name, &f_av, Ghost(p_name_grammar()), Ghost(cat(p_eq(), p_att_value()))) {
            Some(v) => v,
            None => {
                proof {
                    assert(false);
                }
                return None;
            },
        };
        let m = match find_cat_split(tag, nm, k, &w_eq, &w_att_value, Ghost(p_eq()), Ghost(p_att_value())) {
            Some(v) => v,
            None => {
                proof {
                    assert(false);
                }
                return None;
            },
        };
        let ghost o0 = out@;
        out.push(crate::interp::entities::copy_slice(slice_subrange(tag, s, nm)));
        out.push(crate::interp::entities::copy_slice(slice_subrange(tag, m, k)));
        proof {
            let e = seq![x.subrange(s as int, nm as int), x.subrange(m as int, k as int)];
            lemma_step(x, n as int, q as int, s as int, nm as int, m as int, k as int, acc);
            acc = acc + e;
            assert(vv(out@) =~= vv(o0) + e);
        }
        q = k;
    }
    proof {
        lemma_assemble(x, n as int, q as int, acc);
        assert forall|ps: Seq<Seq<u32>>| #[trigger] tag_parts_t()(x, ps) implies ps == vv(out@) by {
            lemma_tag_parts_unique(x, ps, seq![x.subrange(1, n as int)] + acc);
        }
    }
    Some(out)
}

} // verus!
