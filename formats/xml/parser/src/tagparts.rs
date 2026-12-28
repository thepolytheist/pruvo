//! The parts of a start tag the parser recognized (decision 0018, step 6: the tree;
//! `tree::tag_parts_t`): its element type, then each attribute's name and [10] `AttValue` as
//! written. An attribute's value starts at its first quotation mark (`entdecl::fq`).

#[cfg(verus_only)]
use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{att_name, att_ok, atts_tile, bd};
#[cfg(verus_only)]
use crate::entdecl::{fq, is_quote};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_att_value, p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::nothing;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::tags::{att_piece, one, tag_end};
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::p_eq;
#[cfg(verus_only)]
use pruvo_xml_spec::traced::*;
use vstd::prelude::*;

verus! {

/// Where the value of the attribute `a` starts: its first quotation mark.
pub open spec fn vstart(t: Seq<u32>, a: Att) -> int {
    a.start + fq(t.subrange(a.start as int, a.end as int), 0)
}

/// The [10] `AttValue` of the attribute `a`, as written.
pub open spec fn aval(t: Seq<u32>, a: Att) -> Seq<u32> {
    t.subrange(vstart(t, a), a.end as int)
}

/// `Eq AttValue` starts with white space or `=`, outside the name characters.
proof fn lemma_eq_value_outside()
    ensures
        crate::element::starts_outside(cat(p_eq(), p_att_value()), name_char()),
{
    crate::decls::lemma_name_class();
    reveal_strlit("=");
    assert(str("=") =~= seq![0x3Du32]);
    assert forall|w: Seq<u32>| #[trigger] cat(p_eq(), p_att_value())(w) implies w.len() >= 1 && !name_char()(w[0]) by {
        let n = w.len() as int;
        assert(w.subrange(0, n) =~= w);
        let i2 = lemma_mid(p_eq(), p_att_value(), w, 0, n);
        let g1 = lemma_mid(opt(p_s()), cat(lit(str("=")), opt(p_s())), w, 0, i2);
        let g2 = lemma_mid(lit(str("=")), opt(p_s()), w, g1, i2);
        if g1 > 0 {
            pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w.subrange(0, g1));
            assert(w.subrange(0, g1)[0] == w[0]);
        } else {
            assert(w.subrange(g1, g2)[0] == w[0]);
            assert(w[0] == 0x3D);
        }
    }
}

/// **An attribute's parts**: after its white space from `b`, its name, `Eq`, and its value from its
/// first quotation mark.
pub proof fn lemma_att_parts(t: Seq<u32>, b: int, a: Att)
    requires
        att_ok(t, b, a),
    ensures
        a.name_end <= vstart(t, a) < a.end,
        p_s()(t.subrange(b, a.start as int)),
        p_name_grammar()(att_name(t, a)),
        p_eq()(t.subrange(a.name_end as int, vstart(t, a))),
        p_att_value()(aval(t, a)),
{
    let w = t.subrange(a.start as int, a.end as int);
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    // White space before.
    assert forall|q: int| 0 <= q < t.subrange(b, a.start as int).len() implies space()(#[trigger] t.subrange(b, a.start as int)[q]) by {
        assert(t.subrange(b, a.start as int)[q] == t[b + q]);
    }
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), t.subrange(b, a.start as int));
    // The name ends where the run of name characters does.
    lemma_eq_value_outside();
    crate::decls::lemma_name_then(cat(p_eq(), p_att_value()), t, a.start as int, a.name_end as int, a.end as int);
    let ne = a.name_end - a.start;
    assert(t.subrange(a.name_end as int, a.end as int) =~= w.subrange(ne, n));
    // `Eq` ends at the first quotation mark.
    let i2 = lemma_mid(p_eq(), p_att_value(), w, ne, n);
    assert(w.subrange(0, ne) =~= t.subrange(a.start as int, a.name_end as int));
    crate::entdecl::lemma_no_quote_prefix(w, ne, i2);
    crate::entdecl::lemma_value_in(|s: Seq<u32>| true, w.subrange(i2, n));
    assert(w.subrange(i2, n)[0] == w[i2]);
    crate::entdecl::lemma_fq(w, 0);
    if fq(w, 0) > i2 {
        assert(!is_quote(w[i2]));
    }
    if fq(w, 0) < i2 {
        assert(!is_quote(w[fq(w, 0)]));
    }
    assert(fq(w, 0) == i2);
    assert(w.subrange(ne, i2) =~= t.subrange(a.name_end as int, vstart(t, a)));
    assert(w.subrange(i2, n) =~= aval(t, a));
}

/// One attribute's piece, traced: `S Name Eq AttValue` from `b`, emitting its name and value.
pub proof fn lemma_att_piece(t: Seq<u32>, b: int, a: Att)
    requires
        att_ok(t, b, a),
    ensures
        att_piece()(t.subrange(b, a.end as int), seq![att_name(t, a), aval(t, a)]),
{
    lemma_att_parts(t, b, a);
    let s = t.subrange(b, a.end as int);
    let o = seq![att_name(t, a), aval(t, a)];
    let e = Seq::<Seq<u32>>::empty();
    let p1 = a.start - b;
    let p2 = a.name_end - b;
    let p3 = vstart(t, a) - b;
    let s4 = s.subrange(p3, s.len() as int);
    assert(s4 =~= aval(t, a));
    assert(t_lang(p_att_value(), one())(s4, seq![aval(t, a)]));
    let s3 = s.subrange(p2, s.len() as int);
    assert(s3.subrange(0, p3 - p2) =~= t.subrange(a.name_end as int, vstart(t, a)));
    assert(s3.subrange(p3 - p2, s3.len() as int) =~= s4);
    assert(seq![aval(t, a)].subrange(0, 0) =~= e);
    assert(seq![aval(t, a)].subrange(0, 1) =~= seq![aval(t, a)]);
    assert(t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one()))(s3, seq![aval(t, a)]));
    let s2 = s.subrange(p1, s.len() as int);
    assert(s2.subrange(0, p2 - p1) =~= att_name(t, a));
    assert(s2.subrange(p2 - p1, s2.len() as int) =~= s3);
    let o2 = o;
    assert(o2.subrange(0, 1) =~= seq![att_name(t, a)]);
    assert(o2.subrange(1, 2) =~= seq![aval(t, a)]);
    assert(t_cat(t_lang(p_name_grammar(), one()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one())))(s2, o));
    assert(s.subrange(0, p1) =~= t.subrange(b, a.start as int));
    assert(o.subrange(0, 0) =~= e);
    assert(o.subrange(0, o.len() as int) =~= o);
}


/// The names and values of the attributes `v[lo..hi]`, in turn.
pub open spec fn pairs(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int) -> Seq<Seq<u32>> {
    Seq::new((2 * (hi - lo)) as nat, |r: int| if r % 2 == 0 { att_name(t, v[lo + r / 2]) } else { aval(t, v[lo + r / 2]) })
}

/// The parts of the tag from `i` whose name ends at `m` and whose attributes are `v[lo..hi]`.
pub open spec fn tps(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int) -> Seq<Seq<u32>> {
    seq![t.subrange(i + 1, m)] + pairs(t, v, lo, hi)
}

/// The attributes `v[lo..x]` from `m`, traced.
#[verifier::spinoff_prover]
proof fn lemma_pieces(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x <= hi,
    ensures
        m <= bd(v, lo, m, x) <= t.len(),
        in_t_star(att_piece(), t.subrange(m, bd(v, lo, m, x)), pairs(t, v, lo, x)),
    decreases x - lo,
{
    hide(att_ok);
    hide(att_piece);
    if x == lo {
        assert(t.subrange(m, m) =~= Seq::<u32>::empty());
        assert(pairs(t, v, lo, x) =~= Seq::<Seq<u32>>::empty());
    } else {
        lemma_pieces(t, v, lo, hi, m, x - 1);
        let b = bd(v, lo, m, x - 1);
        assert(att_ok(t, b, v[x - 1]));
        assert(0 <= b < v[x - 1].start < v[x - 1].end <= t.len()) by {
            reveal(att_ok);
        }
        assert(bd(v, lo, m, x) == v[x - 1].end);
        lemma_att_piece(t, b, v[x - 1]);
        let pc = t.subrange(b, v[x - 1].end as int);
        pruvo_xml_spec::interp::traced::lemma_t_star_append(
            att_piece(),
            t.subrange(m, b),
            pairs(t, v, lo, x - 1),
            pc,
            seq![att_name(t, v[x - 1]), aval(t, v[x - 1])],
        );
        assert(t.subrange(m, b) + pc =~= t.subrange(m, bd(v, lo, m, x)));
        lemma_pairs_push(t, v, lo, x);
    }
}

/// One more attribute's name and value.
proof fn lemma_pairs_push(t: Seq<u32>, v: Seq<Att>, lo: int, x: int)
    requires
        lo < x,
    ensures
        pairs(t, v, lo, x - 1) + seq![att_name(t, v[x - 1]), aval(t, v[x - 1])] == pairs(t, v, lo, x),
{
    let p0 = pairs(t, v, lo, x - 1);
    let p1 = pairs(t, v, lo, x);
    assert forall|r: int| 0 <= r < p1.len() implies (p0 + seq![att_name(t, v[x - 1]), aval(t, v[x - 1])])[r] == p1[r] by {
        if r < p0.len() {
            assert(p0[r] == p1[r]);
        } else if r == p0.len() {
            assert(r % 2 == 0 && lo + r / 2 == x - 1) by (nonlinear_arith)
                requires
                    r == 2 * (x - 1 - lo),
            ;
        } else {
            assert(r % 2 == 1 && lo + r / 2 == x - 1) by (nonlinear_arith)
                requires
                    r == 2 * (x - 1 - lo) + 1,
            ;
        }
    }
    assert(p0 + seq![att_name(t, v[x - 1]), aval(t, v[x - 1])] =~= p1);
}

/// A tag's end, traced: `S? cl`.
proof fn lemma_end(te: Seq<u32>, cl: Seq<u32>)
    requires
        crate::tags::closer(cl),
        crate::tags::close_of(cl)(te),
    ensures
        tag_end()(te, Seq::<Seq<u32>>::empty()),
{
    reveal_strlit(">");
    reveal_strlit("/>");
    assert(str(">") =~= seq![0x3Eu32]);
    assert(str("/>") =~= seq![0x2Fu32, 0x3Eu32]);
    let e = Seq::<Seq<u32>>::empty();
    let n = te.len() as int;
    assert(te.subrange(0, n) =~= te);
    let g = lemma_mid(opt(p_s()), lit(cl), te, 0, n);
    assert(e.subrange(0, 0) =~= e);
    assert(t_opt(t_lang(p_s(), nothing()))(te.subrange(0, g), e.subrange(0, 0)));
    assert(t_alt(t_lang(lit(str(">")), nothing()), t_lang(lit(str("/>")), nothing()))(te.subrange(g, n), e.subrange(0, 0)));
}

/// What follows a tag's name, traced: its attributes, then its end.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_tail(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int)
    requires
        crate::tags::tag_parts(t, i, m, v, lo, hi, cl, j),
    ensures
        t_cat(t_star(att_piece()), tag_end())(t.subrange(m, j), pairs(t, v, lo, hi)),
{
    hide(att_piece);
    hide(tag_end);
    hide(atts_tile);
    let e = Seq::<Seq<u32>>::empty();
    let b = bd(v, lo, m, hi);
    assert(lo <= hi) by {
        reveal(atts_tile);
    }
    lemma_pieces(t, v, lo, hi, m, hi);
    let te = t.subrange(b, j);
    lemma_end(te, cl);
    let ta = t.subrange(m, j);
    let pa = pairs(t, v, lo, hi);
    assert(ta.subrange(0, b - m) =~= t.subrange(m, b));
    assert(ta.subrange(b - m, ta.len() as int) =~= te);
    assert(pa.subrange(0, pa.len() as int) =~= pa);
    assert(pa.subrange(pa.len() as int, pa.len() as int) =~= e);
}

/// **A tag the parser recognized has the parts `tps`** (`tree::tag_parts_t`).
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub proof fn lemma_tag_parts(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, cl: Seq<u32>, j: int)
    requires
        crate::tags::tag_parts(t, i, m, v, lo, hi, cl, j),
    ensures
        pruvo_xml_spec::tree::tag_parts_t()(t.subrange(i, j), tps(t, i, m, v, lo, hi)),
{
    hide(att_piece);
    hide(tag_end);
    hide(crate::tags::tag_parts);
    hide(p_name_grammar);
    pruvo_xml_spec::interp::tags::lemma_shape();
    reveal_strlit("<");
    assert(str("<") =~= seq![0x3Cu32]);
    lemma_tail(t, i, m, v, lo, hi, cl, j);
    assert(0 <= i && i + 1 < m <= j <= t.len() && t[i] == 0x3C && p_name_grammar()(t.subrange(i + 1, m))) by {
        reveal(crate::tags::tag_parts);
    }
    let e = Seq::<Seq<u32>>::empty();
    let ta = t.subrange(m, j);
    let pa = pairs(t, v, lo, hi);
    let tn = t.subrange(i + 1, j);
    let o = tps(t, i, m, v, lo, hi);
    assert(tn.subrange(0, m - i - 1) =~= t.subrange(i + 1, m));
    assert(tn.subrange(m - i - 1, tn.len() as int) =~= ta);
    assert(o.subrange(0, 1) =~= seq![t.subrange(i + 1, m)]);
    assert(o.subrange(1, o.len() as int) =~= pa);
    assert(t_cat(t_lang(p_name_grammar(), one()), t_cat(t_star(att_piece()), tag_end()))(tn, o));
    let tg = t.subrange(i, j);
    assert(tg.subrange(0, 1) =~= seq![0x3Cu32]);
    assert(tg.subrange(1, tg.len() as int) =~= tn);
    assert(o.subrange(0, 0) =~= e);
    assert(o.subrange(0, o.len() as int) =~= o);
}

} // verus!
