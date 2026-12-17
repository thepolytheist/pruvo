//! The names of a tag, from its parts (decision 0018, step 6): a start tag's or empty-element
//! tag's element type and the names of the attributes it specifies, as
//! `defaults::tag_names_t` reads them (`lemma_tag_names_of`), so `interp::treetags::tag_nm` of the
//! tag is the list of those name spans (`lemma_tag_nm_of`).

#[cfg(verus_only)]
use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{att_name, atts_tile, bd, lemma_att_at, lemma_bd_mono, lemma_san_own};
#[cfg(verus_only)]
use crate::nametrace::{lemma_cat_in, lemma_star_in};
#[cfg(verus_only)]
use crate::tags::{cl_of, close_of, tag_parts};
#[cfg(verus_only)]
use pruvo_spec::common::p_att_value;
#[cfg(verus_only)]
use pruvo_spec::common::p_s;
#[cfg(verus_only)]
use pruvo_spec::defaults::{tag_names_t, whole};
#[cfg(verus_only)]
use pruvo_spec::expansion::nothing;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_spec::prolog::p_eq;
#[cfg(verus_only)]
use pruvo_spec::traced::*;
use vstd::prelude::*;

verus! {

/// The names of a tag from `i`, with name end `m` and attributes `v[lo..hi]`.
pub open spec fn tag_names_of(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int) -> Seq<Seq<u32>> {
    seq![t.subrange(i + 1, m)] + Seq::new((hi - lo) as nat, |z: int| att_name(t, v[lo + z]))
}

/// `S Name Eq AttValue`, traced with its name.
pub open spec fn piece_t() -> Traced<Seq<u32>> {
    t_cat(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing()))),
    )
}

/// The attribute `x`, from its boundary, traced with its name.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_piece(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
    ensures
        bd(v, lo, m, x) < v[x].end,
        piece_t()(t.subrange(bd(v, lo, m, x), v[x].end as int), seq![att_name(t, v[x])]),
{
    hide(atts_tile);
    let b = bd(v, lo, m, x);
    let a = v[x];
    lemma_att_at(t, v, lo, hi, m, x);
    lemma_san_own(t, v, lo, hi, m, x);
    let nm = att_name(t, a);
    let e = a.end as int;
    let ai = a.start as int;
    let ne = a.name_end as int;
    let rest = cat(p_eq(), p_att_value());
    // S, then the name, then Eq AttValue.
    let q1 = lemma_mid(p_s(), cat(lit(nm), rest), t, b, e);
    let q2 = lemma_mid(lit(nm), rest, t, q1, e);
    assert(t.subrange(q1, q2) == nm);
    let q3 = lemma_mid(p_eq(), p_att_value(), t, q2, e);
    let none = Seq::<Seq<u32>>::empty();
    assert(nothing::<Seq<u32>>()(t.subrange(q2, q3)) =~= none);
    assert(nothing::<Seq<u32>>()(t.subrange(q3, e)) =~= none);
    assert(nothing::<Seq<u32>>()(t.subrange(b, q1)) =~= none);
    assert(t_lang(p_eq(), nothing())(t.subrange(q2, q3), none));
    assert(t_lang(p_att_value(), nothing())(t.subrange(q3, e), none));
    lemma_cat_in(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing()), t.subrange(q2, q3), none, t.subrange(q3, e), none);
    assert(t.subrange(q2, q3) + t.subrange(q3, e) =~= t.subrange(q2, e));
    assert(none + none =~= none);
    assert(t_lang(p_name_grammar(), whole())(nm, seq![nm]));
    lemma_cat_in(
        t_lang(p_name_grammar(), whole()),
        t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing())),
        nm,
        seq![nm],
        t.subrange(q2, e),
        none,
    );
    assert(nm + t.subrange(q2, e) =~= t.subrange(q1, e));
    assert(seq![nm] + none =~= seq![nm]);
    assert(t_lang(p_s(), nothing())(t.subrange(b, q1), none));
    lemma_cat_in(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing()))),
        t.subrange(b, q1),
        none,
        t.subrange(q1, e),
        seq![nm],
    );
    assert(t.subrange(b, q1) + t.subrange(q1, e) =~= t.subrange(b, e));
    assert(none + seq![nm] =~= seq![nm]);
    assert(p_s()(t.subrange(b, q1)));
    assert(q1 > b) by {
        if q1 == b {
            pruvo_spec::interp::grammar::lemma_plus_class(pruvo_spec::common::space(), t.subrange(b, q1));
        }
    }
}

/// The attributes `v[x..hi]`, traced with their names.
pub proof fn lemma_pieces(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x <= hi,
    ensures
        bd(v, lo, m, x) <= bd(v, lo, m, hi),
        in_t_star(
            piece_t(),
            t.subrange(bd(v, lo, m, x), bd(v, lo, m, hi)),
            Seq::new((hi - x) as nat, |z: int| att_name(t, v[x + z])),
        ),
    decreases hi - x,
{
    hide(piece_t);
    hide(atts_tile);
    lemma_bd_mono(t, v, lo, hi, m, x, hi);
    let ns = Seq::new((hi - x) as nat, |z: int| att_name(t, v[x + z]));
    if x == hi {
        assert(t.subrange(bd(v, lo, m, x), bd(v, lo, m, hi)).len() == 0);
        assert(ns.len() == 0);
    } else {
        lemma_piece(t, v, lo, hi, m, x);
        lemma_att_at(t, v, lo, hi, m, x);
        lemma_pieces(t, v, lo, hi, m, x + 1);
        let b = bd(v, lo, m, x);
        let e = v[x].end as int;
        let k = bd(v, lo, m, hi);
        let ns2 = Seq::new((hi - x - 1) as nat, |z: int| att_name(t, v[x + 1 + z]));
        lemma_star_in(piece_t(), t.subrange(b, e), seq![att_name(t, v[x])], t.subrange(e, k), ns2);
        assert(t.subrange(b, e) + t.subrange(e, k) =~= t.subrange(b, k));
        assert forall|z: int| 0 <= z < ns.len() implies #[trigger] (seq![att_name(t, v[x])] + ns2)[z] == ns[z] by {
            if z > 0 {
                assert((seq![att_name(t, v[x])] + ns2)[z] == ns2[z - 1]);
            }
        }
        assert(seq![att_name(t, v[x])] + ns2 =~= ns);
    }
}

/// **The names of a tag**, from its parts: its name, then its attributes' names.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_tag_names_of(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, empty: bool, j: int)
    requires
        tag_parts(t, i, m, v, lo, hi, cl_of(empty), j),
    ensures
        tag_names_t()(t.subrange(i, j), tag_names_of(t, i, m, v, lo, hi)),
{
    hide(piece_t);
    hide(atts_tile);
    reveal_strlit("<");
    reveal_strlit(">");
    reveal_strlit("/>");
    let cl = cl_of(empty);
    let k = bd(v, lo, m, hi);
    let none = Seq::<Seq<u32>>::empty();
    let nm = t.subrange(i + 1, m);
    let ans = Seq::new((hi - lo) as nat, |z: int| att_name(t, v[lo + z]));
    assert(lo <= hi) by {
        reveal(atts_tile);
    }
    lemma_bd_mono(t, v, lo, hi, m, lo, hi);
    lemma_pieces(t, v, lo, hi, m, lo);
    assert(bd(v, lo, m, lo) == m);
    // The close: S? then `>` or `/>`.
    let q = lemma_mid(opt(p_s()), lit(cl), t, k, j);
    let gt = t_lang(lit(str(">")), nothing::<Seq<u32>>());
    let sgt = t_lang(lit(str("/>")), nothing::<Seq<u32>>());
    assert(str(">") =~= seq![0x3Eu32]);
    assert(str("/>") =~= seq![0x2Fu32, 0x3Eu32]);
    assert(nothing::<Seq<u32>>()(t.subrange(q, j)) =~= none);
    assert(t_alt(gt, sgt)(t.subrange(q, j), none));
    assert(nothing::<Seq<u32>>()(t.subrange(k, q)) =~= none);
    assert(t_opt(t_lang(p_s(), nothing::<Seq<u32>>()))(t.subrange(k, q), none));
    let close = t_cat(t_opt(t_lang(p_s(), nothing())), t_alt(gt, sgt));
    lemma_cat_in(t_opt(t_lang(p_s(), nothing())), t_alt(gt, sgt), t.subrange(k, q), none, t.subrange(q, j), none);
    assert(t.subrange(k, q) + t.subrange(q, j) =~= t.subrange(k, j));
    assert(none + none =~= none);
    lemma_cat_in(t_star(piece_t()), close, t.subrange(m, k), ans, t.subrange(k, j), none);
    assert(t.subrange(m, k) + t.subrange(k, j) =~= t.subrange(m, j));
    assert(ans + none =~= ans);
    assert(t_lang(p_name_grammar(), whole())(nm, seq![nm]));
    lemma_cat_in(t_lang(p_name_grammar(), whole()), t_cat(t_star(piece_t()), close), nm, seq![nm], t.subrange(m, j), ans);
    assert(nm + t.subrange(m, j) =~= t.subrange(i + 1, j));
    assert(t.subrange(i, i + 1) =~= str("<"));
    assert(nothing::<Seq<u32>>()(t.subrange(i, i + 1)) =~= none);
    lemma_cat_in(
        t_lang(lit(str("<")), nothing()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_star(piece_t()), close)),
        t.subrange(i, i + 1),
        none,
        t.subrange(i + 1, j),
        seq![nm] + ans,
    );
    assert(t.subrange(i, i + 1) + t.subrange(i + 1, j) =~= t.subrange(i, j));
    assert(none + (seq![nm] + ans) =~= tag_names_of(t, i, m, v, lo, hi));
    assert(piece_t() == t_cat(
        t_lang(p_s(), nothing::<Seq<u32>>()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_lang(p_eq(), nothing::<Seq<u32>>()), t_lang(p_att_value(), nothing::<Seq<u32>>()))),
    )) by {
        reveal(piece_t);
    }
}

/// `tag_nm` of a tag is its names from its parts.
pub proof fn lemma_tag_nm_of(t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, empty: bool, j: int)
    requires
        tag_parts(t, i, m, v, lo, hi, cl_of(empty), j),
    ensures
        pruvo_spec::interp::treetags::tag_nm(t.subrange(i, j)) == tag_names_of(t, i, m, v, lo, hi),
        tag_names_t()(t.subrange(i, j), tag_names_of(t, i, m, v, lo, hi)),
{
    let u = t.subrange(i, j);
    lemma_tag_names_of(t, i, m, v, lo, hi, empty, j);
    let n2 = pruvo_spec::interp::treetags::tag_nm(u);
    assert(tag_names_t()(u, n2));
    pruvo_spec::interp::treetags::lemma_tag_names_unique(u, n2, tag_names_of(t, i, m, v, lo, hi));
}

} // verus!
