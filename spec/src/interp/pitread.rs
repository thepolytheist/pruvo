//! A reader of the PIs of an element (the names-only pass of `document_result`): a trace of it as
//! PIs, `treepis::pi_element_t(ref_pis(pis_at(x, f)))`, references in content read through
//! references nested at most `f` deep. It is `tagread.rs` with [16] `PI`s as the items instead of
//! start tags, and builds no tree.
//!
//! Both directions are proven at one fuel: what it returns is a trace, and at fuel `f` it returns
//! one whenever there is a trace at `f` (`element_pis`). The fuel that covers the document's tree
//! (`treefuel::tree_fuels`) covers its PIs too, since a tree gives PIs at its own fuel
//! (`treepis::lemma_pis_exist`).

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::defaults::whole;
#[cfg(verus_only)]
use crate::element::element_at;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{nothing, ref_name, reference_t, rt_of};
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::build::table_ok;
use crate::interp::build::{first_end, text_run};
use crate::interp::cdata::w_cd_sect;
use crate::interp::chardata::is_char_data;
use crate::interp::comment::w_comment;
#[cfg(verus_only)]
use crate::interp::content::{
    elem_like, item_with, lemma_element_at_det, lemma_empty_vs_stag, lemma_item_starts,
    lemma_star_piece, lemma_tags_det, tl,
};
#[cfg(verus_only)]
use crate::interp::defaults::{eqr, lemma_eqr_ok, lemma_sub_sim, sub_t};
use crate::interp::element::{element_table, w_empty_elem_tag, w_etag, w_stag};
use crate::interp::entities::copy_slice;
#[cfg(verus_only)]
use crate::interp::normalize::ctx_ok;
use crate::interp::normalize::{EntityX, NormCtx, entity_of};
use crate::interp::pi::w_pi;
use crate::interp::references::{is_char_ref, is_entity_ref};
#[cfg(verus_only)]
use crate::interp::simtrace::*;
#[cfg(verus_only)]
use crate::interp::t4a::g_all;
#[cfg(verus_only)]
use crate::interp::tags::lemma_t_mid;
#[cfg(verus_only)]
use crate::interp::tags::vv;
#[cfg(verus_only)]
use crate::interp::traced::lemma_t_star_append;
#[cfg(verus_only)]
use crate::interp::treepis::*;
#[cfg(verus_only)]
use crate::interp::unique::anything;
use crate::interp::wends::Ends;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The item of [43] `content` with the inner `element` `el`, as PIs, and `CharData?` after it.
pub open spec fn pi_item(ec: Traced<Seq<u32>>, el: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    t_cat(pi_it(ec, el), t_opt(t_lang(p_char_data(), nothing())))
}

/// `pi_element_with` is monotone in its inner `element`.
proof fn lemma_pi_with_mono(ec: Traced<Seq<u32>>, el1: Traced<Seq<u32>>, el2: Traced<Seq<u32>>)
    requires
        sub_t(el1, el2),
    ensures
        sub_t(pi_element_with(ec, el1), pi_element_with(ec, el2)),
        sub_t(pi_content_with(ec, el1), pi_content_with(ec, el2)),
{
    let r = eqr();
    let g = g_all::<Seq<u32>>();
    let e = nothing::<Seq<u32>>();
    lemma_eqr_ok();
    lemma_sub_sim(el1, el2);
    assert(sub_t(ec, ec));
    lemma_sub_sim(ec, ec);
    let crt = t_lang(p_char_ref(), e);
    let cdt = t_lang(p_cd_sect(), e);
    let pit = t_lang(p_pi(), whole());
    let cmt = t_lang(p_comment(), e);
    let cd = t_lang(p_char_data(), e);
    lemma_sim_lang(p_char_ref(), e, e, r, g);
    lemma_sim_lang(p_cd_sect(), e, e, r, g);
    lemma_sim_lang(p_pi(), whole(), whole(), r, g);
    lemma_sim_lang(p_comment(), e, e, r, g);
    lemma_sim_lang(p_char_data(), e, e, r, g);
    lemma_sim_lang(p_empty_elem_tag(), e, e, r, g);
    lemma_sim_lang(p_stag(), e, e, r, g);
    lemma_sim_lang(p_etag(), e, e, r, g);
    lemma_sim_alt(ec, crt, ec, crt, r, g);
    assert(reference_t(nothing(), ec) == t_alt(ec, crt));
    lemma_sim_alt(pit, cmt, pit, cmt, r, g);
    lemma_sim_alt(cdt, t_alt(pit, cmt), cdt, t_alt(pit, cmt), r, g);
    lemma_sim_alt(t_alt(ec, crt), t_alt(cdt, t_alt(pit, cmt)), t_alt(ec, crt), t_alt(cdt, t_alt(pit, cmt)), r, g);
    lemma_sim_alt(el1, t_alt(t_alt(ec, crt), t_alt(cdt, t_alt(pit, cmt))), el2, t_alt(t_alt(ec, crt), t_alt(cdt, t_alt(pit, cmt))), r, g);
    lemma_sim_opt(cd, cd, r, g);
    lemma_sim_cat(pi_it(ec, el1), t_opt(cd), pi_it(ec, el2), t_opt(cd), r, g);
    lemma_sim_star(pi_item(ec, el1), pi_item(ec, el2), r, g);
    lemma_sim_cat(t_opt(cd), t_star(pi_item(ec, el1)), t_opt(cd), t_star(pi_item(ec, el2)), r, g);
    let c1 = pi_content_with(ec, el1);
    let c2 = pi_content_with(ec, el2);
    let st = t_lang(p_stag(), e);
    let et = t_lang(p_etag(), e);
    lemma_sim_cat(c1, et, c2, et, r, g);
    lemma_sim_cat(st, t_cat(c1, et), st, t_cat(c2, et), r, g);
    lemma_sim_alt(t_lang(p_empty_elem_tag(), e), t_cat(st, t_cat(c1, et)), t_lang(p_empty_elem_tag(), e), t_cat(st, t_cat(c2, et)), r, g);
    lemma_sub_sim(c1, c2);
    lemma_sub_sim(pi_element_with(ec, el1), pi_element_with(ec, el2));
}

/// Deeper nesting keeps every element.
proof fn lemma_pi_at_mono(ec: Traced<Seq<u32>>, d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        sub_t(pi_element_at(ec, d1), pi_element_at(ec, d2)),
    decreases d2,
{
    if d1 < d2 {
        let dm = (d2 - 1) as nat;
        lemma_pi_at_mono(ec, d1, dm);
        if dm == 0 {
            assert(sub_t(pi_element_at(ec, d1), pi_element_at(ec, d2))) by {
                assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] pi_element_at(ec, d1)(s, o) implies pi_element_at(ec, d2)(s, o) by {
                    assert(!pi_element_at(ec, 0)(s, o));
                }
            }
        } else {
            lemma_pi_at_mono(ec, (dm - 1) as nat, dm);
            lemma_pi_with_mono(ec, pi_element_at(ec, (dm - 1) as nat), pi_element_at(ec, dm));
            assert(pi_element_at(ec, dm) == pi_element_with(ec, pi_element_at(ec, (dm - 1) as nat)));
            assert(pi_element_at(ec, d2) == pi_element_with(ec, pi_element_at(ec, dm)));
        }
    }
}

/// References in content, read through references nested at most `f` deep over `x`.
pub open spec fn ecp(x: Seq<u32>, f: nat) -> Traced<Seq<u32>> {
    ref_pis(pis_at(x, f))
}

/// Elements nested at most `d` deep, with such references.
pub open spec fn elp(x: Seq<u32>, f: nat, d: nat) -> Traced<Seq<u32>> {
    pi_element_at(ecp(x, f), d)
}

/// [43] `content`, with such elements and references.
pub open spec fn cnp(x: Seq<u32>, f: nat, d: nat) -> Traced<Seq<u32>> {
    pi_content_with(ecp(x, f), elp(x, f, d))
}

/// An item of [43], with such elements and references.
pub open spec fn itp(x: Seq<u32>, f: nat, d: nat) -> Traced<Seq<u32>> {
    pi_it(ecp(x, f), elp(x, f, d))
}

/// Deeper nesting keeps every element, item and content.
proof fn lemma_lift_p(x: Seq<u32>, f: nat, d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        sub_t(elp(x, f, d1), elp(x, f, d2)),
        sub_t(itp(x, f, d1), itp(x, f, d2)),
        sub_t(cnp(x, f, d1), cnp(x, f, d2)),
{
    let ec = ecp(x, f);
    lemma_pi_at_mono(ec, d1, d2);
    lemma_pi_with_mono(ec, elp(x, f, d1), elp(x, f, d2));
    assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] itp(x, f, d1)(s, o) implies itp(x, f, d2)(s, o) by {
        if elp(x, f, d1)(s, o) {
            assert(elp(x, f, d2)(s, o));
        }
    }
}

// --- Completeness: what a reading of the PIs says about the string ------------------------------

/// The content `s[lo..hi]` has a reading as PIs, at some depth.
pub open spec fn cnp_has(x: Seq<u32>, f: nat, s: Seq<u32>, lo: int, hi: int) -> bool {
    exists|d: nat, o: Seq<Seq<u32>>| #[trigger] cnp(x, f, d)(s.subrange(lo, hi), o)
}

/// Items and text, after the text before the first item, at some depth.
pub open spec fn star_p_has(x: Seq<u32>, f: nat, s: Seq<u32>, i: int, hi: int) -> bool {
    exists|d: nat, t: Seq<Seq<u32>>| #[trigger] in_t_star(pi_item(ecp(x, f), elp(x, f, d)), s.subrange(i, hi), t)
}

/// An item of the PI grammar at `s[i..k2]`, before `hi`.
pub open spec fn item_p_hyp(x: Seq<u32>, f: nat, s: Seq<u32>, i: int, hi: int, k2: int, d: nat, o: Seq<Seq<u32>>) -> bool {
    i < k2 <= hi && itp(x, f, d)(s.subrange(i, k2), o)
}

/// The elements and items of the PI grammar have the languages of [39] and of the items of
/// [43].
proof fn lemma_p_langs(x: Seq<u32>, f: nat, d: nat)
    ensures
        tl(elp(x, f, d), element_at(d)),
        tl(itp(x, f, d), item_with(element_at(d))),
        elem_like(element_at(d)),
{
    assert(tl(ecp(x, f), p_entity_ref()));
    lemma_tl_pi_at(ecp(x, f), d);
    lemma_tl_pi_content(ecp(x, f), elp(x, f, d), element_at(d));
    lemma_element_at_det(d);
}

/// An item starts with `<` or `&` and has at least two characters.
proof fn lemma_p_item_first(x: Seq<u32>, f: nat, d: nat, t: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        itp(x, f, d)(t, o),
    ensures
        t.len() >= 2,
        t[0] == 0x3C || t[0] == 0x26,
{
    lemma_p_langs(x, f, d);
    lemma_item_starts(t);
}

/// What an item is, by its first characters.
proof fn lemma_p_item_kind(x: Seq<u32>, f: nat, d: nat, t: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        itp(x, f, d)(t, o),
    ensures
        t.len() >= 2,
        t[0] == 0x26 ==> p_char_ref()(t) || (p_entity_ref()(t) && pis_at(x, f)(ref_name(t), o)),
        t[0] == 0x3C && t[1] == 0x21 && t.len() > 2 && t[2] == 0x2D ==> p_comment()(t),
        t[0] == 0x3C && t[1] == 0x21 && !(t.len() > 2 && t[2] == 0x2D) ==> p_cd_sect()(t),
        t[0] == 0x3C && t[1] == 0x3F ==> p_pi()(t),
        t[0] == 0x3C && t[1] != 0x21 && t[1] != 0x3F ==> elp(x, f, d)(t, o),
{
    hide(pi_element_at);
    lemma_p_item_first(x, f, d, t, o);
    lemma_p_langs(x, f, d);
    lemma_item_starts(t);
    let el = elp(x, f, d);
    let ec = ecp(x, f);
    assert(reference_t(nothing(), ec) == t_alt(ec, t_lang(p_char_ref(), nothing::<Seq<u32>>())));
    if el(t, o) {
        assert(element_at(d)(t));
        assert(crate::names::name_start_char()(t[1]));
    }
}

/// What an item at `s[i..k2]` is, by the characters of `s`.
#[verifier::spinoff_prover]
proof fn lemma_p_item_hyp(x: Seq<u32>, f: nat, s: Seq<u32>, i: int, hi: int, k2: int, d: nat, o: Seq<Seq<u32>>)
    requires
        0 <= i,
        hi <= s.len(),
        item_p_hyp(x, f, s, i, hi, k2, d, o),
    ensures
        k2 >= i + 2,
        s[i] == 0x26 ==> p_char_ref()(s.subrange(i, k2)) || (p_entity_ref()(s.subrange(i, k2)) && pis_at(x, f)(ref_name(s.subrange(i, k2)), o)),
        s[i] == 0x26 ==> s[k2 - 1] == 0x3B && forall|q: int| i <= q < k2 - 1 ==> s[q] != 0x3B,
        s[i] == 0x3C || s[i] == 0x26,
        s[i] == 0x3C && s[i + 1] == 0x21 && k2 > i + 2 && s[i + 2] == 0x2D ==> p_comment()(s.subrange(i, k2)),
        s[i] == 0x3C && s[i + 1] == 0x21 && !(k2 > i + 2 && s[i + 2] == 0x2D) ==> p_cd_sect()(s.subrange(i, k2)),
        s[i] == 0x3C && s[i + 1] == 0x3F ==> p_pi()(s.subrange(i, k2)),
        s[i] == 0x3C && s[i + 1] != 0x21 && s[i + 1] != 0x3F ==> elp(x, f, d)(s.subrange(i, k2), o),
{
    let t = s.subrange(i, k2);
    lemma_p_item_kind(x, f, d, t, o);
    lemma_p_item_first(x, f, d, t, o);
    assert(t[0] == s[i] && t[1] == s[i + 1]);
    if t.len() > 2 {
        assert(t[2] == s[i + 2]);
    }
    if s[i] == 0x26 {
        crate::interp::build::lemma_ref_semi(s, i, k2);
    }
}

/// Items and text that start before `hi` start with `<` or `&`.
proof fn lemma_p_next_first(x: Seq<u32>, f: nat, d: nat, s: Seq<u32>, q: int, hi: int, t: Seq<Seq<u32>>)
    requires
        0 <= q < hi <= s.len(),
        in_t_star(pi_item(ecp(x, f), elp(x, f, d)), s.subrange(q, hi), t),
    ensures
        s[q] == 0x3C || s[q] == 0x26,
{
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let ti = pi_item(ecp(x, f), elp(x, f, d));
    assert(ti == t_cat(itp(x, f, d), cd));
    let (p, oo) = lemma_star_piece(ti, s, q, hi, t);
    let (k, j) = lemma_t_mid(itp(x, f, d), cd, s, q, p, oo);
    lemma_p_item_first(x, f, d, s.subrange(q, k), oo.subrange(0, j));
    assert(s.subrange(q, k)[0] == s[q]);
}

/// After the text before the first item come items and text; the text ends at the first `<` or `&`.
proof fn lemma_p_content_start(x: Seq<u32>, f: nat, s: Seq<u32>, lo: int, hi: int, j0: int)
    requires
        0 <= lo <= j0 <= hi <= s.len(),
        cnp_has(x, f, s, lo, hi),
        forall|q: int| lo <= q < j0 ==> s[q] != 0x3C && s[q] != 0x26,
        j0 == hi || s[j0] == 0x3C || s[j0] == 0x26,
    ensures
        p_char_data()(s.subrange(lo, j0)),
        star_p_has(x, f, s, j0, hi),
{
    let (d, o) = choose|d: nat, o: Seq<Seq<u32>>| #[trigger] cnp(x, f, d)(s.subrange(lo, hi), o);
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let ti = pi_item(ecp(x, f), elp(x, f, d));
    assert(cnp(x, f, d) == t_cat(cd, t_star(ti)));
    let (p, q) = lemma_t_mid(cd, t_star(ti), s, lo, hi, o);
    if p < hi {
        lemma_p_next_first(x, f, d, s, p, hi, o.subrange(q, o.len() as int));
    }
    assert(opt(p_char_data())(s.subrange(lo, p)));
    crate::interp::build::lemma_text_end(s, lo, p, j0, hi);
    if p == lo {
        crate::interp::build::lemma_char_data_empty();
        assert(s.subrange(lo, lo) =~= Seq::<u32>::empty());
    }
    assert(in_t_star(ti, s.subrange(j0, hi), o.subrange(q, o.len() as int)));
}

/// The next item, the text after it, and the rest.
proof fn lemma_p_content_next(x: Seq<u32>, f: nat, s: Seq<u32>, i: int, hi: int) -> (r: (int, int, nat, Seq<Seq<u32>>))
    requires
        0 <= i < hi <= s.len(),
        star_p_has(x, f, s, i, hi),
    ensures
        ({
            let (k2, q, d, o) = r;
            &&& i < k2 <= q <= hi
            &&& item_p_hyp(x, f, s, i, hi, k2, d, o)
            &&& opt(p_char_data())(s.subrange(k2, q))
            &&& star_p_has(x, f, s, q, hi)
            &&& (q == hi || s[q] == 0x3C || s[q] == 0x26)
        }),
{
    let (d, t) = choose|d: nat, t: Seq<Seq<u32>>| #[trigger] in_t_star(pi_item(ecp(x, f), elp(x, f, d)), s.subrange(i, hi), t);
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let ti = pi_item(ecp(x, f), elp(x, f, d));
    assert(ti == t_cat(itp(x, f, d), cd));
    let (q, oo) = lemma_star_piece(ti, s, i, hi, t);
    let (k2, j) = lemma_t_mid(itp(x, f, d), cd, s, i, q, oo);
    lemma_p_item_first(x, f, d, s.subrange(i, k2), oo.subrange(0, j));
    let rest = t.subrange(oo.len() as int, t.len() as int);
    assert(star_p_has(x, f, s, q, hi));
    if q < hi {
        lemma_p_next_first(x, f, d, s, q, hi, rest);
    }
    (k2, q, d, oo.subrange(0, j))
}

/// The two forms of an element.
proof fn lemma_p_element_cases(x: Seq<u32>, f: nat, d: nat, s: Seq<u32>, lo: int, hi: int, o: Seq<Seq<u32>>)
    requires
        0 <= lo <= hi <= s.len(),
        elp(x, f, d)(s.subrange(lo, hi), o),
    ensures
        p_empty_elem_tag()(s.subrange(lo, hi)) || (!p_empty_elem_tag()(s.subrange(lo, hi)) && exists|m: int, e: int|
            #![trigger s.subrange(lo, m), s.subrange(e, hi)]
            lo < m <= e < hi && p_stag()(s.subrange(lo, m)) && p_etag()(s.subrange(e, hi)) && cnp_has(x, f, s, m, e)),
{
    let ec = ecp(x, f);
    let w = s.subrange(lo, hi);
    assert(d > 0);
    let el1 = elp(x, f, (d - 1) as nat);
    assert(elp(x, f, d) == pi_element_with(ec, el1));
    let st = t_lang(p_stag(), nothing::<Seq<u32>>());
    let et = t_lang(p_etag(), nothing::<Seq<u32>>());
    let ct = cnp(x, f, (d - 1) as nat);
    if !t_lang(p_empty_elem_tag(), nothing::<Seq<u32>>())(w, o) {
        assert(t_cat(st, t_cat(ct, et))(w, o));
        let (m, q1) = lemma_t_mid(st, t_cat(ct, et), s, lo, hi, o);
        let (e, q2) = lemma_t_mid(ct, et, s, m, hi, o.subrange(q1, o.len() as int));
        crate::interp::build::lemma_etag_lt(s.subrange(e, hi));
        lemma_tags_det(anything());
        assert(p_stag()(s.subrange(lo, m)));
        if m == lo {
            reveal_strlit("<");
            assert(s.subrange(lo, lo) =~= Seq::<u32>::empty());
            crate::interp::grammar::lemma_cat_lit_left(str("<"), cat(crate::names::p_name_grammar(), cat(star(cat(crate::common::p_s(), crate::element::p_attribute())), cat(opt(crate::common::p_s()), lit(str(">"))))), s.subrange(lo, m));
        }
        assert(cnp_has(x, f, s, m, e));
        if p_empty_elem_tag()(w) {
            lemma_empty_vs_stag(anything());
            assert(w.subrange(0, m - lo) =~= s.subrange(lo, m));
            assert(cat(p_stag(), anything())(w));
            assert(w.subrange(0, w.len() as int) =~= w);
            crate::interp::unique::lemma_excl_use(p_empty_elem_tag(), cat(p_stag(), anything()), w, 0, w.len() as int, w.len() as int);
        }
    }
}

/// Executable: the PIs a reference to `n` reads, through references nested at most `f` deep
/// (`treepis::pis_at`).
pub fn pis_ref(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, n: &[u32], f: usize) -> (r: Option<Vec<Vec<u32>>>)
    requires
        ctx_ok(x, *c),
    ensures
        r.is_some() ==> pis_at(x, f as nat)(n@, vv(r.unwrap()@)),
        forall|ts: Seq<Seq<u32>>| #[trigger] pis_at(x, f as nat)(n@, ts) ==> r.is_some(),
    decreases f, 0usize, 0usize,
{
    if f == 0 {
        return None;
    }
    let ghost inner = pis_at(x, (f - 1) as nat);
    proof {
        assert(pis_at(x, f as nat) == pis_with(x, inner));
    }
    match entity_of(c, Ghost(x), n) {
        EntityX::Rt(r) => {
            let tab = element_table(r.as_slice());
            match pis_content(c, Ghost(x), r.as_slice(), &tab, 0, r.len(), f - 1) {
                Some(v) => {
                    proof {
                        assert(r@.subrange(0, r@.len() as int) =~= r@);
                        assert(cnp(x, (f - 1) as nat, r@.len())(r@, vv(v@)));
                        assert(pi_content_t(ref_pis(inner))(r@, vv(v@)));
                        assert(pis_with(x, inner)(n@, vv(v@)));
                    }
                    Some(v)
                },
                None => {
                    proof {
                        assert forall|ts: Seq<Seq<u32>>| !#[trigger] pis_at(x, f as nat)(n@, ts) by {
                            if pis_at(x, f as nat)(n@, ts) {
                                let r2 = choose|r2: Seq<u32>| rt_of(x, n@, r2) && pi_content_t(ref_pis(inner))(r2, ts);
                                crate::interp::entities::lemma_rt_of_unique(x, n@, r@, r2);
                                let d = choose|d: nat| #[trigger] pi_content_with(ref_pis(inner), pi_element_at(ref_pis(inner), d))(r@, ts);
                                assert(r@.subrange(0, r@.len() as int) =~= r@);
                                assert(cnp(x, (f - 1) as nat, d)(r@.subrange(0, r@.len() as int), ts));
                                assert(cnp_has(x, (f - 1) as nat, r@, 0, r@.len() as int));
                            }
                        }
                    }
                    None
                },
            }
        },
        _ => {
            let v: Vec<Vec<u32>> = Vec::new();
            proof {
                assert(vv(v@) =~= Seq::<Seq<u32>>::empty());
                assert(pis_with(x, inner)(n@, vv(v@)));
            }
            Some(v)
        },
    }
}

/// The text before the first item, then the items: the content.
proof fn lemma_pis_content_done(x: Seq<u32>, f: nat, s: Seq<u32>, lo: int, j0: int, hi: int, o: Seq<Seq<u32>>)
    requires
        0 <= lo <= j0 <= hi <= s.len(),
        t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()))(s.subrange(lo, j0), Seq::empty()),
        in_t_star(pi_item(ecp(x, f), elp(x, f, (hi - lo) as nat)), s.subrange(j0, hi), o),
    ensures
        cnp(x, f, (hi - lo) as nat)(s.subrange(lo, hi), o),
{
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let ict = pi_item(ecp(x, f), elp(x, f, (hi - lo) as nat));
    let w = s.subrange(lo, hi);
    assert(w.subrange(0, j0 - lo) =~= s.subrange(lo, j0));
    assert(w.subrange(j0 - lo, w.len() as int) =~= s.subrange(j0, hi));
    assert(o.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
    assert(o.subrange(0, o.len() as int) =~= o);
    assert(t_star(ict)(s.subrange(j0, hi), o));
    assert(cnp(x, f, (hi - lo) as nat) == t_cat(cd, t_star(ict)));
}

/// One more item, and the text after it.
#[verifier::spinoff_prover]
proof fn lemma_pis_content_step(x: Seq<u32>, f: nat, s: Seq<u32>, dd: nat, j0: int, i: int, k: int, j: int, ostar: Seq<Seq<u32>>, oi: Seq<Seq<u32>>)
    requires
        0 <= j0 <= i < k <= j <= s.len(),
        k - i <= dd,
        in_t_star(pi_item(ecp(x, f), elp(x, f, dd)), s.subrange(j0, i), ostar),
        itp(x, f, (k - i) as nat)(s.subrange(i, k), oi),
        p_char_data()(s.subrange(k, j)) || k == j,
    ensures
        in_t_star(pi_item(ecp(x, f), elp(x, f, dd)), s.subrange(j0, j), ostar + oi),
{
    hide(pi_element_at);
    hide(pis_at);
    hide(p_char_data);
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let ict = pi_item(ecp(x, f), elp(x, f, dd));
    lemma_lift_p(x, f, (k - i) as nat, dd);
    assert(itp(x, f, dd)(s.subrange(i, k), oi));
    let e: Seq<Seq<u32>> = Seq::empty();
    assert(cd(s.subrange(k, j), e));
    let piece = s.subrange(i, j);
    assert(piece.subrange(0, k - i) =~= s.subrange(i, k));
    assert(piece.subrange(k - i, piece.len() as int) =~= s.subrange(k, j));
    assert(oi.subrange(0, oi.len() as int) =~= oi);
    assert(oi.subrange(oi.len() as int, oi.len() as int) =~= e);
    assert(ict == t_cat(itp(x, f, dd), cd));
    assert(ict(piece, oi));
    lemma_t_star_append(ict, s.subrange(j0, i), ostar, piece, oi);
    assert(s.subrange(j0, i) + piece =~= s.subrange(j0, j));
}

/// Executable: the PIs of the content `s[lo..hi]`, elements nested at most `hi - lo` deep,
/// references read through references nested at most `f` deep.
pub fn pis_content(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, s: &[u32], tab: &Vec<Ends>, lo: usize, hi: usize, f: usize) -> (r: Option<
    Vec<Vec<u32>>,
>)
    requires
        ctx_ok(x, *c),
        lo <= hi <= s@.len(),
        table_ok(s@, tab@),
    ensures
        r.is_some() ==> cnp(x, f as nat, (hi - lo) as nat)(s@.subrange(lo as int, hi as int), vv(r.unwrap()@)),
        cnp_has(x, f as nat, s@, lo as int, hi as int) ==> r.is_some(),
    decreases f, hi - lo, 2usize,
{
    let ghost dd = (hi - lo) as nat;
    let ghost ict = pi_item(ecp(x, f as nat), elp(x, f as nat, dd));
    let ghost has = cnp_has(x, f as nat, s@, lo as int, hi as int);
    let j0 = text_run(s, lo, hi);
    proof {
        if has {
            lemma_p_content_start(x, f as nat, s@, lo as int, hi as int, j0 as int);
        }
    }
    if !is_char_data(slice_subrange(s, lo, j0)) {
        return None;
    }
    let mut out: Vec<Vec<u32>> = Vec::new();
    proof {
        assert(t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()))(s@.subrange(lo as int, j0 as int), Seq::empty()));
        assert(s@.subrange(j0 as int, j0 as int) =~= Seq::<u32>::empty());
        assert(vv(out@) =~= Seq::<Seq<u32>>::empty());
    }
    let mut i = j0;
    while i < hi
        invariant
            ctx_ok(x, *c),
            lo <= j0 <= i <= hi <= s@.len(),
            table_ok(s@, tab@),
            dd == hi - lo,
            ict == pi_item(ecp(x, f as nat), elp(x, f as nat, dd)),
            t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()))(s@.subrange(lo as int, j0 as int), Seq::empty()),
            in_t_star(ict, s@.subrange(j0 as int, i as int), vv(out@)),
            has == cnp_has(x, f as nat, s@, lo as int, hi as int),
            i == hi || s@[i as int] == 0x3C || s@[i as int] == 0x26,
            has ==> star_p_has(x, f as nat, s@, i as int, hi as int),
        decreases hi - i,
    {
        let ghost nx = if has {
            lemma_p_content_next(x, f as nat, s@, i as int, hi as int)
        } else {
            (0int, 0int, 0nat, Seq::<Seq<u32>>::empty())
        };
        let (k, mut vi) = match pis_item(c, Ghost(x), s, tab, i, hi, f) {
            Some(p) => p,
            None => {
                proof {
                    if has {
                        assert(item_p_hyp(x, f as nat, s@, i as int, hi as int, nx.0, nx.2, nx.3));
                    }
                }
                return None;
            },
        };
        let j = text_run(s, k, hi);
        proof {
            if has {
                assert(item_p_hyp(x, f as nat, s@, i as int, hi as int, nx.0, nx.2, nx.3));
                assert(k == nx.0);
                crate::interp::build::lemma_text_end(s@, k as int, nx.1, j as int, hi as int);
                if nx.1 == k {
                    crate::interp::build::lemma_char_data_empty();
                    assert(s@.subrange(k as int, k as int) =~= Seq::<u32>::empty());
                }
            }
        }
        if !is_char_data(slice_subrange(s, k, j)) {
            return None;
        }
        proof {
            lemma_pis_content_step(x, f as nat, s@, dd, j0 as int, i as int, k as int, j as int, vv(out@), vv(vi@));
        }
        let ghost o0 = vv(out@);
        let ghost oi = vv(vi@);
        out.append(&mut vi);
        proof {
            assert(vv(out@) =~= o0 + oi);
        }
        i = j;
    }
    proof {
        lemma_pis_content_done(x, f as nat, s@, lo as int, j0 as int, hi as int, vv(out@));
    }
    Some(out)
}

/// A leaf item of [43] that is not a PI: no PIs.
proof fn lemma_leaf_pis(x: Seq<u32>, f: nat, t: Seq<u32>)
    requires
        p_char_ref()(t) || p_cd_sect()(t) || p_comment()(t),
    ensures
        itp(x, f, t.len())(t, Seq::empty()),
{
    let e: Seq<Seq<u32>> = Seq::empty();
    assert(nothing::<Seq<u32>>()(t) == e);
    assert(reference_t(nothing(), ecp(x, f)) == t_alt(ecp(x, f), t_lang(p_char_ref(), nothing::<Seq<u32>>())));
}

/// A [16] `PI`: itself.
proof fn lemma_pi_item(x: Seq<u32>, f: nat, t: Seq<u32>)
    requires
        p_pi()(t),
    ensures
        itp(x, f, t.len())(t, seq![t]),
{
    assert(whole()(t) == seq![t]);
}

/// Executable: the [16] `PI` that ends first after `i`, before `hi` (`e` marks the ends of `PI`s),
/// as one item.
fn pi_leaf(Ghost(x): Ghost<Seq<u32>>, Ghost(f): Ghost<nat>, s: &[u32], e: &Ends, i: usize, hi: usize) -> (r: Option<(usize, Vec<Vec<u32>>)>)
    requires
        i < hi <= s@.len(),
        e.wf(),
        crate::interp::ends::is_ends(s@, i as int, p_pi(), e@),
        crate::interp::unique::det(p_pi(), anything()),
    ensures
        r.is_some() ==> i < r.unwrap().0 <= hi && itp(x, f, (r.unwrap().0 - i) as nat)(s@.subrange(i as int, r.unwrap().0 as int), vv(r.unwrap().1@)),
        forall|k2: int| i < k2 <= hi && #[trigger] p_pi()(s@.subrange(i as int, k2)) ==> r.is_some() && r.unwrap().0 == k2,
{
    match first_end(e, i, hi) {
        Some(k) => {
            let t = copy_slice(slice_subrange(s, i, k));
            let v = vec![t];
            proof {
                assert forall|k2: int| i < k2 <= hi && #[trigger] p_pi()(s@.subrange(i as int, k2)) implies k == k2 by {
                    crate::interp::build::lemma_first_is_only(p_pi(), s@, i as int, hi as int, e@, k as int, k2);
                }
                assert(p_pi()(s@.subrange(i as int, k as int)));
                lemma_pi_item(x, f, s@.subrange(i as int, k as int));
                assert(vv(v@) =~= seq![s@.subrange(i as int, k as int)]);
            }
            Some((k, v))
        },
        None => {
            proof {
                assert forall|k2: int| i < k2 <= hi && #[trigger] p_pi()(s@.subrange(i as int, k2)) implies false by {
                    assert(e@[k2]);
                }
            }
            None
        },
    }
}

/// Executable: a leaf item of the language `e` marks the ends of, from `i`, before `hi`.
fn leaf_item(Ghost(x): Ghost<Seq<u32>>, Ghost(f): Ghost<nat>, Ghost(l): Ghost<Lang>, Ghost(s): Ghost<Seq<u32>>, e: &Ends, i: usize, hi: usize) -> (r: Option<(usize, Vec<Vec<u32>>)>)
    requires
        i < hi <= s.len(),
        e.wf(),
        crate::interp::ends::is_ends(s, i as int, l, e@),
        forall|t: Seq<u32>| #[trigger] l(t) ==> p_cd_sect()(t) || p_comment()(t),
        crate::interp::unique::det(l, anything()),
    ensures
        r.is_some() ==> i < r.unwrap().0 <= hi && itp(x, f, (r.unwrap().0 - i) as nat)(s.subrange(i as int, r.unwrap().0 as int), vv(r.unwrap().1@)),
        forall|k2: int| i < k2 <= hi && #[trigger] l(s.subrange(i as int, k2)) ==> r.is_some() && r.unwrap().0 == k2,
{
    match first_end(e, i, hi) {
        Some(k) => {
            let v: Vec<Vec<u32>> = Vec::new();
            proof {
                assert forall|k2: int| i < k2 <= hi && #[trigger] l(s.subrange(i as int, k2)) implies k == k2 by {
                    crate::interp::build::lemma_first_is_only(l, s, i as int, hi as int, e@, k as int, k2);
                }
                assert(l(s.subrange(i as int, k as int)));
                lemma_leaf_pis(x, f, s.subrange(i as int, k as int));
                assert(vv(v@) =~= Seq::<Seq<u32>>::empty());
            }
            Some((k, v))
        },
        None => {
            proof {
                assert forall|k2: int| i < k2 <= hi && #[trigger] l(s.subrange(i as int, k2)) implies false by {
                    assert(e@[k2]);
                }
            }
            None
        },
    }
}

/// Executable: the end of the item of [43] that starts at `i`, before `hi`, and its PIs.
pub fn pis_item(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, s: &[u32], tab: &Vec<Ends>, i: usize, hi: usize, f: usize) -> (r: Option<
    (usize, Vec<Vec<u32>>),
>)
    requires
        ctx_ok(x, *c),
        i < hi <= s@.len(),
        table_ok(s@, tab@),
    ensures
        r.is_some() ==> i < r.unwrap().0 <= hi && itp(x, f as nat, (r.unwrap().0 - i) as nat)(
            s@.subrange(i as int, r.unwrap().0 as int),
            vv(r.unwrap().1@),
        ),
        forall|k2: int, d: nat, o: Seq<Seq<u32>>| #[trigger] item_p_hyp(x, f as nat, s@, i as int, hi as int, k2, d, o) ==> r.is_some()
            && r.unwrap().0 == k2,
    decreases f, hi - i, 1usize,
{
    hide(pi_element_at);
    hide(pis_at);
    let _tl = tab.len();
    let ghost fg = f as nat;
    let c0 = s[i];
    if c0 == 0x26 {
        // A reference: up to the first `;`.
        let mut k = i + 1;
        while k < hi && s[k] != 0x3B
            invariant
                i < k <= hi,
                hi <= s@.len(),
                forall|q: int| i < q < k ==> s@[q] != 0x3B,
            decreases hi - k,
        {
            k += 1;
        }
        // Any item here is a reference that ends at this `;`.
        proof {
            assert forall|k2: int, d: nat, o: Seq<Seq<u32>>| #[trigger] item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) implies k + 1
                == k2 by {
                lemma_p_item_hyp(x, fg, s@, i as int, hi as int, k2, d, o);
                if k < k2 - 1 {
                    assert(s@[k as int] != 0x3B);
                }
                if k > k2 - 1 {
                    assert(s@[k2 - 1] != 0x3B);
                }
            }
        }
        if k == hi {
            return None;
        }
        let k = k + 1;
        let t = slice_subrange(s, i, k);
        if is_char_ref(t) {
            let v: Vec<Vec<u32>> = Vec::new();
            proof {
                lemma_leaf_pis(x, fg, t@);
                assert(vv(v@) =~= Seq::<Seq<u32>>::empty());
            }
            Some((k, v))
        } else if is_entity_ref(t) {
            let name = slice_subrange(s, i + 1, k - 1);
            proof {
                assert(name@ =~= ref_name(t@));
            }
            match pis_ref(c, Ghost(x), name, f) {
                Some(v) => {
                    proof {
                        let ec = ecp(x, fg);
                        assert(ec(t@, vv(v@)));
                        assert(reference_t(nothing(), ec) == t_alt(ec, t_lang(p_char_ref(), nothing::<Seq<u32>>())));
                        assert(itp(x, fg, (k - i) as nat)(t@, vv(v@)));
                    }
                    Some((k, v))
                },
                None => {
                    proof {
                        assert forall|k2: int, d: nat, o: Seq<Seq<u32>>| !#[trigger] item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) by {
                            if item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) {
                                lemma_p_item_hyp(x, fg, s@, i as int, hi as int, k2, d, o);
                                assert(pis_at(x, fg)(name@, o));
                            }
                        }
                    }
                    None
                },
            }
        } else {
            proof {
                assert forall|k2: int, d: nat, o: Seq<Seq<u32>>| !#[trigger] item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) by {
                    if item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) {
                        lemma_p_item_hyp(x, fg, s@, i as int, hi as int, k2, d, o);
                    }
                }
            }
            None
        }
    } else if c0 == 0x3C && i + 1 < hi {
        let c1 = s[i + 1];
        if c1 == 0x21 && i + 2 < hi && s[i + 2] == 0x2D {
            let e = w_comment(s, i);
            proof {
                crate::interp::unique::lemma_comment_det(anything());
            }
            let rc = leaf_item(Ghost(x), Ghost(fg), Ghost(p_comment()), Ghost(s@), &e, i, hi);
            proof {
                assert forall|k2: int, d: nat, o: Seq<Seq<u32>>| #[trigger] item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) implies rc.is_some()
                    && rc.unwrap().0 == k2 by {
                    lemma_p_item_hyp(x, fg, s@, i as int, hi as int, k2, d, o);
                    if k2 == i + 2 {
                        lemma_item_starts(s@.subrange(i as int, k2));
                    }
                }
            }
            rc
        } else if c1 == 0x21 {
            let e = w_cd_sect(s, i);
            proof {
                crate::interp::content::lemma_cd_sect_det(anything());
            }
            let rc = leaf_item(Ghost(x), Ghost(fg), Ghost(p_cd_sect()), Ghost(s@), &e, i, hi);
            proof {
                assert forall|k2: int, d: nat, o: Seq<Seq<u32>>| #[trigger] item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) implies rc.is_some()
                    && rc.unwrap().0 == k2 by {
                    lemma_p_item_hyp(x, fg, s@, i as int, hi as int, k2, d, o);
                }
            }
            rc
        } else if c1 == 0x3F {
            let e = w_pi(s, i);
            proof {
                crate::interp::unique::lemma_pi_det(anything());
            }
            let rc = pi_leaf(Ghost(x), Ghost(fg), s, &e, i, hi);
            proof {
                assert forall|k2: int, d: nat, o: Seq<Seq<u32>>| #[trigger] item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) implies rc.is_some()
                    && rc.unwrap().0 == k2 by {
                    lemma_p_item_hyp(x, fg, s@, i as int, hi as int, k2, d, o);
                }
            }
            rc
        } else {
            match first_end(&tab[i], i, hi) {
                Some(k) => {
                    // Any element here ends at `k`.
                    proof {
                        assert forall|k2: int, d: nat, o: Seq<Seq<u32>>| #[trigger] item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) implies k
                            == k2 && elp(x, fg, d)(s@.subrange(i as int, k as int), o) by {
                            lemma_p_item_hyp(x, fg, s@, i as int, hi as int, k2, d, o);
                            lemma_p_langs(x, fg, d);
                            assert(element_at(d)(s@.subrange(i as int, k2)));
                            assert(tab@[i as int]@[k as int]);
                            let d2 = choose|d2: nat| #[trigger] element_at(d2)(s@.subrange(i as int, k as int));
                            crate::interp::build::lemma_element_end(d, d2, s@, i as int, k2, k as int);
                        }
                    }
                    match pis_element(c, Ghost(x), s, tab, i, k, f) {
                        Some(v) => {
                            proof {
                                assert(itp(x, fg, (k - i) as nat)(s@.subrange(i as int, k as int), vv(v@)));
                            }
                            Some((k, v))
                        },
                        None => None,
                    }
                },
                None => {
                    proof {
                        assert forall|k2: int, d: nat, o: Seq<Seq<u32>>| !#[trigger] item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) by {
                            if item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) {
                                lemma_p_item_hyp(x, fg, s@, i as int, hi as int, k2, d, o);
                                lemma_p_langs(x, fg, d);
                                assert(element_at(d)(s@.subrange(i as int, k2)));
                                assert(tab@[i as int]@[k2]);
                            }
                        }
                    }
                    None
                },
            }
        }
    } else {
        proof {
            assert forall|k2: int, d: nat, o: Seq<Seq<u32>>| !#[trigger] item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) by {
                if item_p_hyp(x, fg, s@, i as int, hi as int, k2, d, o) {
                    lemma_p_item_hyp(x, fg, s@, i as int, hi as int, k2, d, o);
                }
            }
        }
        None
    }
}

/// A start tag, content and an end tag: the start tag has no PIs; the content supplies them.
#[verifier::spinoff_prover]
proof fn lemma_full_pis(x: Seq<u32>, f: nat, s: Seq<u32>, lo: int, m: int, e: int, hi: int, o: Seq<Seq<u32>>)
    requires
        0 <= lo < m <= e < hi <= s.len(),
        p_stag()(s.subrange(lo, m)),
        p_etag()(s.subrange(e, hi)),
        cnp(x, f, (e - m) as nat)(s.subrange(m, e), o),
    ensures
        elp(x, f, (hi - lo) as nat)(s.subrange(lo, hi), o),
{
    let ec = ecp(x, f);
    let d = (hi - lo) as nat;
    let dm = (d - 1) as nat;
    lemma_lift_p(x, f, (e - m) as nat, dm);
    let ct = cnp(x, f, dm);
    assert(ct(s.subrange(m, e), o));
    let st = t_lang(p_stag(), nothing::<Seq<u32>>());
    let et = t_lang(p_etag(), nothing::<Seq<u32>>());
    let e0: Seq<Seq<u32>> = Seq::empty();
    assert(et(s.subrange(e, hi), e0));
    let tag = s.subrange(lo, m);
    assert(st(tag, e0));
    let r2 = s.subrange(m, hi);
    assert(r2.subrange(0, e - m) =~= s.subrange(m, e));
    assert(r2.subrange(e - m, r2.len() as int) =~= s.subrange(e, hi));
    assert(o.subrange(0, o.len() as int) =~= o);
    assert(o.subrange(o.len() as int, o.len() as int) =~= e0);
    assert(o.subrange(0, 0) =~= e0);
    assert(t_cat(ct, et)(r2, o));
    let w = s.subrange(lo, hi);
    assert(w.subrange(0, m - lo) =~= tag);
    assert(w.subrange(m - lo, w.len() as int) =~= r2);
    assert(t_cat(st, t_cat(ct, et))(w, o));
    assert(elp(x, f, d) == pi_element_with(ec, elp(x, f, dm)));
}

/// Any element at `s[lo..hi]` that is not an empty-element tag: where its start tag ends and its
/// end tag starts.
proof fn lemma_p_has_full(x: Seq<u32>, f: nat, s: Seq<u32>, lo: int, hi: int) -> (me: (int, int))
    requires
        0 <= lo <= hi <= s.len(),
        exists|d: nat, o: Seq<Seq<u32>>| #[trigger] elp(x, f, d)(s.subrange(lo, hi), o),
        !p_empty_elem_tag()(s.subrange(lo, hi)),
    ensures
        lo < me.0 <= me.1 < hi,
        p_stag()(s.subrange(lo, me.0)),
        p_etag()(s.subrange(me.1, hi)),
        cnp_has(x, f, s, me.0, me.1),
{
    let (d, o) = choose|d: nat, o: Seq<Seq<u32>>| #[trigger] elp(x, f, d)(s.subrange(lo, hi), o);
    lemma_p_element_cases(x, f, d, s, lo, hi, o);
    choose|m: int, e: int|
        #![trigger s.subrange(lo, m), s.subrange(e, hi)]
        lo < m <= e < hi && p_stag()(s.subrange(lo, m)) && p_etag()(s.subrange(e, hi)) && cnp_has(x, f, s, m, e)
}

/// Executable: the PIs of the element `s[lo..hi]`, elements nested at most `hi - lo` deep,
/// references read through references nested at most `f` deep.
#[verifier::spinoff_prover]
pub fn pis_element(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, s: &[u32], tab: &Vec<Ends>, lo: usize, hi: usize, f: usize) -> (r: Option<
    Vec<Vec<u32>>,
>)
    requires
        ctx_ok(x, *c),
        lo < hi <= s@.len(),
        table_ok(s@, tab@),
    ensures
        r.is_some() ==> elp(x, f as nat, (hi - lo) as nat)(s@.subrange(lo as int, hi as int), vv(r.unwrap()@)),
        forall|d: nat, o: Seq<Seq<u32>>| #[trigger] elp(x, f as nat, d)(s@.subrange(lo as int, hi as int), o) ==> r.is_some(),
    decreases f, hi - lo, 0usize,
{
    hide(pis_at);
    let ghost fg = f as nat;
    let ghost w = exists|d: nat, o: Seq<Seq<u32>>| #[trigger] elp(x, fg, d)(s@.subrange(lo as int, hi as int), o);
    let _tl = tab.len();
    let ee = w_empty_elem_tag(s, lo);
    if ee.get(hi) {
        let v: Vec<Vec<u32>> = Vec::new();
        proof {
            let w = s@.subrange(lo as int, hi as int);
            let d = (hi - lo) as nat;
            assert(vv(v@) =~= Seq::<Seq<u32>>::empty());
            assert(t_lang(p_empty_elem_tag(), nothing::<Seq<u32>>())(w, Seq::<Seq<u32>>::empty()));
            assert(elp(x, fg, d) == pi_element_with(ecp(x, fg), elp(x, fg, (d - 1) as nat)));
        }
        return Some(v);
    }
    let st = w_stag(s, lo);
    proof {
        lemma_tags_det(anything());
    }
    let m = match first_end(&st, lo, hi) {
        Some(m) => m,
        None => {
            proof {
                if w {
                    let me = lemma_p_has_full(x, fg, s@, lo as int, hi as int);
                    assert(st@[me.0]);
                }
            }
            return None;
        },
    };
    // Any element here has its start tag end at `m`.
    proof {
        if w {
            let me = lemma_p_has_full(x, fg, s@, lo as int, hi as int);
            crate::interp::build::lemma_first_is_only(p_stag(), s@, lo as int, hi as int, st@, m as int, me.0);
        }
    }
    if m >= hi {
        return None;
    }
    // The end tag starts at the last `<`.
    let mut e = hi - 1;
    while e > m && s[e] != 0x3C
        invariant
            m <= e < hi,
            hi <= s@.len(),
            forall|q: int| e < q < hi ==> s@[q] != 0x3C,
        decreases e,
    {
        e -= 1;
    }
    // Any element here has its end tag start at `e`.
    proof {
        if w {
            let me = lemma_p_has_full(x, fg, s@, lo as int, hi as int);
            crate::interp::build::lemma_first_is_only(p_stag(), s@, lo as int, hi as int, st@, m as int, me.0);
            crate::interp::build::lemma_etag_lt(s@.subrange(me.1, hi as int));
            assert(s@.subrange(me.1, hi as int)[0] == s@[me.1]);
            if e > me.1 {
                assert(s@.subrange(me.1, hi as int)[e - me.1] == s@[e as int]);
            }
            if e < me.1 {
                assert(s@[me.1] != 0x3C);
            }
            assert(e == me.1);
        }
    }
    if s[e] != 0x3C {
        return None;
    }
    let et = w_etag(s, e);
    if !et.get(hi) {
        proof {
            if w {
                let me = lemma_p_has_full(x, fg, s@, lo as int, hi as int);
                assert(et@[hi as int]);
            }
        }
        return None;
    }
    let vc = match pis_content(c, Ghost(x), s, tab, m, e, f) {
        Some(v) => v,
        None => {
            proof {
                if w {
                    let me = lemma_p_has_full(x, fg, s@, lo as int, hi as int);
                }
            }
            return None;
        },
    };
    proof {
        lemma_full_pis(x, fg, s@, lo as int, m as int, e as int, hi as int, vv(vc@));
    }
    Some(vc)
}

/// Executable: the PIs of the [39] `element` `s`, references read over `x` (`c`) through
/// references nested at most `f` deep.
pub fn element_pis(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, s: &[u32], f: usize) -> (r: Option<Vec<Vec<u32>>>)
    requires
        ctx_ok(x, *c),
    ensures
        r.is_some() ==> pi_element_t(ref_pis(pis_at(x, f as nat)))(s@, vv(r.unwrap()@)),
        forall|ts: Seq<Seq<u32>>| #[trigger] pi_element_t(ref_pis(pis_at(x, f as nat)))(s@, ts) ==> r.is_some(),
{
    let n = s.len();
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
        assert forall|ts: Seq<Seq<u32>>| #[trigger] pi_element_t(ref_pis(pis_at(x, f as nat)))(s@, ts) implies s@.len() > 0
            && elp(x, f as nat, choose|d: nat| #[trigger] pi_element_at(ref_pis(pis_at(x, f as nat)), d)(s@, ts))(s@.subrange(0, s@.len() as int), ts) by {
            let d = choose|d: nat| #[trigger] pi_element_at(ref_pis(pis_at(x, f as nat)), d)(s@, ts);
            lemma_p_langs(x, f as nat, d);
            assert(element_at(d)(s@));
        }
    }
    if n == 0 {
        return None;
    }
    let tab = element_table(s);
    match pis_element(c, Ghost(x), s, &tab, 0, s.len(), f) {
        Some(v) => {
            proof {
                assert(s@.subrange(0, s@.len() as int) =~= s@);
                assert(pi_element_at(ref_pis(pis_at(x, f as nat)), s@.len())(s@, vv(v@)));
            }
            Some(v)
        },
        None => None,
    }
}

// --- PI targets, and the document ------------------------------------------------------------------

/// Executable: `treepis::pi_ok` of the PI `p`: it has a target, and the target is a [4] `NCName`.
pub fn pi_ok_x(p: &[u32]) -> (r: bool)
    ensures
        r == pi_ok(p@),
{
    match crate::interp::tree::pi_parts_of(p) {
        Some((t, _c)) => {
            proof {
                assert(crate::tree::pi_parts(p@, t@, _c@));
                assert(has_target(p@, t@));
                let t2 = pt(p@);
                let c2 = choose|c2: Seq<u32>| #[trigger] crate::tree::pi_parts(p@, t2, c2);
                assert(t2 == t@);
            }
            crate::interp::namespaces::is_nc_name(t.as_slice())
        },
        None => {
            proof {
                let t2 = pt(p@);
                if has_target(p@, t2) {
                    let c2 = choose|c2: Seq<u32>| #[trigger] crate::tree::pi_parts(p@, t2, c2);
                }
            }
            false
        },
    }
}

/// Executable: `treepis::pis_ok` of the PIs `ps`.
pub fn pis_ok_x(ps: &[Vec<u32>]) -> (r: bool)
    ensures
        r == pis_ok(vv(ps@)),
{
    let ghost w = vv(ps@);
    let mut k: usize = 0;
    while k < ps.len()
        invariant
            k <= ps@.len(),
            w == vv(ps@),
            forall|q: int| 0 <= q < k ==> pi_ok(#[trigger] w[q]),
        decreases ps@.len() - k,
    {
        let ok = pi_ok_x(ps[k].as_slice());
        proof {
            assert(w[k as int] == ps@[k as int]@);
        }
        if !ok {
            return false;
        }
        k += 1;
    }
    true
}

/// Executable: rule `NS-P-4-NCNAME` over the tree (`namespaces::tree_pi_targets`), from the PIs of
/// the content, without building the tree. `t` is `le_norm(s)` and `x0`, `i`, `j` its one split.
/// When the document has a tree, it returns whether the tree's PI targets are all `NCName`s; `None`
/// only when there is no tree.
///
/// Call it only on a document within the expansion budget (`spec_expansion_result` passes):
/// `covering_len` bounds how deep references nest, not how much is read, so it is the budget that
/// bounds the work.
#[verifier::spinoff_prover]
pub fn tree_pis_x(Ghost(s): Ghost<Seq<u32>>, t: &[u32], x0: &[u32], i: usize, j: usize, sa: bool) -> (r: Option<bool>)
    requires
        t@ == crate::normalize::le_norm(s),
        i <= j <= t@.len(),
        crate::expansion::doc_split_raw(t@, x0@, i as int, j as int),
        crate::element::p_element()(t@.subrange(i as int, j as int)),
        sa == crate::params::doc_standalone(t@),
    ensures
        r.is_some() ==> forall|e: crate::tree::RawElement| #[trigger] crate::tree::doc_tree(s, e) ==> crate::namespaces::tree_pi_targets(e) == r.unwrap(),
        (exists|e: crate::tree::RawElement| #[trigger] crate::tree::doc_tree(s, e)) ==> r.is_some(),
{
    hide(crate::tree::doc_tree);
    hide(pi_element_t);
    hide(pis_ok);
    hide(crate::namespaces::tree_pi_targets);
    let x = crate::interp::entities::dtd_text_of(sa, x0, Ghost(t@));
    let c = crate::interp::normalize::norm_ctx_of(x.as_slice());
    let f = crate::interp::treefuel::covering_len(x.as_slice());
    let w = slice_subrange(t, i, j);
    let ghost ctx = crate::tree::tree_ctx(t@, x0@);
    proof {
        assert(ctx.x == x@);
        assert(w@ == t@.subrange(i as int, j as int));
    }
    let ps = match element_pis(&c, Ghost(x@), w, f) {
        Some(v) => v,
        None => {
            proof {
                assert forall|e: crate::tree::RawElement| !#[trigger] crate::tree::doc_tree(s, e) by {
                    if crate::tree::doc_tree(s, e) {
                        lemma_tree_pis_at_fuel(s, e, x0@, i as int, j as int, f as nat);
                    }
                }
            }
            return None;
        },
    };
    let r = pis_ok_x(ps.as_slice());
    proof {
        reveal(pis_read);
        assert(pis_read(t@, x0@, i as int, j as int, f as nat, vv(ps@)));
        assert forall|e: crate::tree::RawElement| #[trigger] crate::tree::doc_tree(s, e) implies crate::namespaces::tree_pi_targets(e) == r by {
            lemma_tree_pis(s, e);
        }
    }
    Some(r)
}

/// A document's tree gives a reading of its PIs at the fuel `covering_len` computes from the DTD as
/// read.
#[verifier::spinoff_prover]
proof fn lemma_tree_pis_at_fuel(s: Seq<u32>, e: crate::tree::RawElement, x0: Seq<u32>, i: int, j: int, f: nat)
    requires
        crate::tree::doc_tree(s, e),
        crate::expansion::doc_split_raw(crate::normalize::le_norm(s), x0, i, j),
        crate::element::p_element()(crate::normalize::le_norm(s).subrange(i, j)),
        exists|al: Seq<Seq<u32>>| crate::interp::treefuel::covers_x(crate::params::dtd_text(crate::normalize::le_norm(s), x0), al) && al.len() == f,
    ensures
        exists|ps: Seq<Seq<u32>>|
            #[trigger] pi_element_t(ref_pis(pis_at(crate::params::dtd_text(crate::normalize::le_norm(s), x0), f)))(
                crate::normalize::le_norm(s).subrange(i, j),
                ps,
            ),
{
    let t = crate::normalize::le_norm(s);
    let ctx = crate::tree::tree_ctx(t, x0);
    let al = choose|al: Seq<Seq<u32>>| crate::interp::treefuel::covers_x(ctx.x, al) && al.len() == f;
    assert(crate::interp::treefuel::covers(ctx, al)) by {
        assert forall|n: Seq<u32>| #[trigger] crate::interp::treefuel::can_read(ctx, n) implies al.contains(n) by {
            assert(crate::interp::treefuel::can_norm(ctx.x, n));
        }
    }
    crate::interp::treefuel::lemma_tree_at_bound(s, e, x0, i, j, al);
    let ps = lemma_pis_exist(ctx, f, t.subrange(i, j), seq![crate::tree::RawNode::Element(e)]);
}

} // verus!
