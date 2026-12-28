//! Checkers for entity expansion (`formats/xml/spec/src/expansion.rs`, decision 0006).
//!
//! So far: the replacement text of an entity value (§4.5), computed by a scanner and proven
//! to be the only one `replacement_text` relates the value to (`replacement_text_of`).

#[cfg(verus_only)]
use crate::attlist::p_att_type;
#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::common::p_entity_value;
#[cfg(verus_only)]
use crate::common::{att_value_char_dquote, att_value_char_squote, p_s};
#[cfg(verus_only)]
use crate::common::{entity_value_char_dquote, entity_value_char_squote};
#[cfg(verus_only)]
use crate::element_decl::p_cp;
#[cfg(verus_only)]
use crate::expansion::*;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attlist::w_att_type;
use crate::interp::chars::is_char;
use crate::interp::common::is_entity_value;
use crate::interp::common::{w_opt_s, w_s};
#[cfg(verus_only)]
use crate::interp::dtd::{int_subset_gen_a, markupdecl_gen_a};
use crate::interp::dtd::{is_ev_char_dquote, is_ev_char_squote, w_int_subset_gen_a};
use crate::interp::element_decl::cp_wtable;
#[cfg(verus_only)]
use crate::interp::element_decl::lemma_element_decl_with;
#[cfg(verus_only)]
use crate::interp::ends::{is_ends, lemma_starts_with_lit, starts_with};
#[cfg(verus_only)]
use crate::interp::grammar::lemma_delimited;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
use crate::interp::names::w_name;
use crate::interp::references::w_pe_reference;
use crate::interp::references::{is_entity_ref, legal_char_of_ref};
#[cfg(verus_only)]
use crate::interp::references::{lemma_reference_shape, ref_shape};
#[cfg(verus_only)]
use crate::interp::traced::{lemma_t_star_append, lemma_t_star_first};
use crate::interp::wends::{
    Ends, len_below_max, w_alt, w_cat, w_cat3, w_class, w_lit, w_matches, w_opt, w_star,
    w_whole_from,
};
#[cfg(verus_only)]
use crate::names::{p_name_grammar, p_name_start_char};
#[cfg(verus_only)]
use crate::prolog::digit;
#[cfg(verus_only)]
use crate::references::{char_ref_value, p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::references::{hex_digit, p_pe_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- The pieces of a replacement text --------------------------------------------------------

/// A [66] `CharRef` is not a [68] `EntityRef`: its `#` is not a `NameStartChar`.
proof fn lemma_char_ref_not_entity_ref(t: Seq<u32>)
    requires
        p_char_ref()(t),
    ensures
        !p_entity_ref()(t),
{
    reveal_strlit("&");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit(";");
    assert(str("&") =~= seq![0x26u32]);
    assert(str("&#") =~= seq![0x26u32, 0x23]);
    assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
    assert(str(";") =~= seq![0x3Bu32]);
    lemma_delimited(str("&#"), plus(class(crate::prolog::digit())), str(";"), t);
    lemma_delimited(str("&#x"), plus(class(crate::references::hex_digit())), str(";"), t);
    assert(t.subrange(0, 2)[1] == t[1]);
    assert(t[1] == 0x23) by {
        if t.len() >= 3 && t.subrange(0, 3) == str("&#x") {
            assert(t.subrange(0, 3)[1] == t[1]);
        }
    }
    if p_entity_ref()(t) {
        lemma_delimited(str("&"), p_name_grammar(), str(";"), t);
        let name = t.subrange(1, t.len() - 1);
        lemma_name_grammar(name);
        assert(name[0] == t[1]);
        assert(!p_name_start_char(0x23u32));
    }
}

/// A [66] `CharRef` is not a [68] `EntityRef` (for other modules).
pub proof fn lemma_char_ref_not_entity_ref_pub(t: Seq<u32>)
    requires
        p_char_ref()(t),
    ensures
        !p_entity_ref()(t),
{
    lemma_char_ref_not_entity_ref(t);
}

/// What a piece of a replacement text can be: a single character other than `&`, or a
/// reference ending at its first `;`, which is either a legal `CharRef` standing for its
/// character or an `EntityRef` standing for itself.
pub proof fn lemma_rt_piece(t: Seq<u32>, o: Seq<u32>)
    requires
        rt_item()(t, o),
    ensures
        t.len() > 0,
        t[0] != 0x26 ==> t.len() == 1 && ev_char()(t[0]) && o == t,
        t[0] == 0x26 ==> ref_shape(t, 0x26) && ((legal_char_ref()(t) && o == seq![char_ref_value(t) as u32])
            || (!p_char_ref()(t) && p_entity_ref()(t) && o == t)),
{
    let a1 = t_lang(class(ev_char()), copy());
    let a2 = t_lang(legal_char_ref(), char_of_ref());
    let a3 = t_lang(p_entity_ref(), copy());
    assert(rt_item() == t_alt(a1, t_alt(a2, a3)));
    if a1(t, o) {
        assert(o == t);
    } else if a2(t, o) {
        assert(p_reference()(t));
        lemma_reference_shape(t);
        assert(o == seq![char_ref_value(t) as u32]);
    } else {
        assert(a3(t, o));
        assert(o == t);
        assert(p_reference()(t));
        lemma_reference_shape(t);
        if p_char_ref()(t) {
            lemma_char_ref_not_entity_ref(t);
        }
    }
}

// --- The scanner -----------------------------------------------------------------------------

/// Every first piece of the rest of `u` from `i` ends at `k` and emits `o`.
pub open spec fn rt_first_is(u: Seq<u32>, i: int, k: int, o: Seq<u32>) -> bool {
    forall|kk: int, oo: Seq<u32>|
        i < kk <= u.len() && #[trigger] rt_item()(u.subrange(i, kk), oo) ==> kk == k && oo == o
}

/// What the scanner knows after `i` characters of `u`, having emitted `out`: that prefix gives
/// `out`, and every trace of `u` starts with `out` and continues with a trace of the rest.
pub open spec fn rt_scanned(u: Seq<u32>, i: int, out: Seq<u32>) -> bool {
    &&& 0 <= i <= u.len()
    &&& in_t_star(rt_item(), u.subrange(0, i), out)
    &&& forall|r: Seq<u32>|
        #[trigger] in_t_star(rt_item(), u, r) ==> out.len() <= r.len() && r.subrange(0, out.len() as int) == out
            && in_t_star(rt_item(), u.subrange(i, u.len() as int), r.subrange(out.len() as int, r.len() as int))
}

/// One step of the scanner, for one trace `r` of `u`.
proof fn lemma_rt_step_trace(u: Seq<u32>, i: int, k: int, out: Seq<u32>, o: Seq<u32>, r: Seq<u32>)
    requires
        rt_scanned(u, i, out),
        i < k <= u.len(),
        rt_first_is(u, i, k, o),
        in_t_star(rt_item(), u, r),
    ensures
        (out + o).len() <= r.len(),
        r.subrange(0, (out + o).len() as int) == out + o,
        in_t_star(rt_item(), u.subrange(k, u.len() as int), r.subrange((out + o).len() as int, r.len() as int)),
{
    let rr = r.subrange(out.len() as int, r.len() as int);
    let (kk, oo) = lemma_t_star_first(rt_item(), u, i, rr);
    assert(kk == k && oo == o);
    assert(r.subrange(0, (out + o).len() as int) =~= r.subrange(0, out.len() as int) + rr.subrange(0, o.len() as int));
    assert(rr.subrange(o.len() as int, rr.len() as int) =~= r.subrange((out + o).len() as int, r.len() as int));
}

/// One step of the scanner: the only piece at `i` ends at `k` and emits `o`.
pub proof fn lemma_rt_step(u: Seq<u32>, i: int, k: int, out: Seq<u32>, o: Seq<u32>)
    requires
        rt_scanned(u, i, out),
        i < k <= u.len(),
        rt_item()(u.subrange(i, k), o),
        rt_first_is(u, i, k, o),
    ensures
        rt_scanned(u, k, out + o),
{
    lemma_t_star_append(rt_item(), u.subrange(0, i), out, u.subrange(i, k), o);
    assert(u.subrange(0, i) + u.subrange(i, k) =~= u.subrange(0, k));
    assert forall|r: Seq<u32>| #[trigger] in_t_star(rt_item(), u, r) implies (out + o).len() <= r.len() && r.subrange(
        0,
        (out + o).len() as int,
    ) == out + o && in_t_star(
        rt_item(),
        u.subrange(k, u.len() as int),
        r.subrange((out + o).len() as int, r.len() as int),
    ) by {
        lemma_rt_step_trace(u, i, k, out, o, r);
    }
}

/// No trace of `u` exists when no piece starts at `i`.
pub proof fn lemma_rt_stuck(u: Seq<u32>, i: int, out: Seq<u32>)
    requires
        rt_scanned(u, i, out),
        i < u.len(),
        forall|kk: int, oo: Seq<u32>| i < kk <= u.len() ==> !#[trigger] rt_item()(u.subrange(i, kk), oo),
    ensures
        forall|r: Seq<u32>| !#[trigger] in_t_star(rt_item(), u, r),
{
    assert forall|r: Seq<u32>| !#[trigger] in_t_star(rt_item(), u, r) by {
        if in_t_star(rt_item(), u, r) {
            let rr = r.subrange(out.len() as int, r.len() as int);
            let (kk, oo) = lemma_t_star_first(rt_item(), u, i, rr);
        }
    }
}

/// `[^%&]`, a `Char`: `ev_char`.
fn is_ev_char(c: u32) -> (r: bool)
    ensures
        r == ev_char()(c),
{
    c != 0x25 && c != 0x26 && is_char(c)
}

/// Executable: the replacement text `u` (the inside of an entity value) stands for, item by
/// item (`rt_item`), if any. It is the only one.
pub fn rt_scan(u: &[u32]) -> (res: Option<Vec<u32>>)
    ensures
        forall|r: Seq<u32>| #[trigger] in_t_star(rt_item(), u@, r) <==> (res.is_some() && res.unwrap()@ == r),
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(u@.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(u@.subrange(0, u@.len() as int) =~= u@);
        assert forall|r: Seq<u32>| #[trigger] in_t_star(rt_item(), u@, r) implies r.subrange(0, 0) == out@ && in_t_star(
            rt_item(),
            u@.subrange(0, u@.len() as int),
            r.subrange(0, r.len() as int),
        ) by {
            assert(r.subrange(0, r.len() as int) =~= r);
        }
    }
    while i < u.len()
        invariant
            rt_scanned(u@, i as int, out@),
        decreases u@.len() - i,
    {
        let c = u[i];
        if c == 0x26 {
            let mut j: usize = i + 1;
            while j < u.len() && u[j] != 0x3B
                invariant
                    rt_scanned(u@, i as int, out@),
                    i < u@.len(),
                    u@[i as int] == 0x26,
                    i < j <= u@.len(),
                    forall|q: int| i < q < j ==> #[trigger] u@[q] != 0x3B,
                decreases u@.len() - j,
            {
                j += 1;
            }
            // Every piece at `i` is a reference ending at the first `;` after `i`.
            proof {
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] rt_item()(u@.subrange(i as int, kk), oo) implies kk == j + 1 && j < u@.len() by {
                    let t = u@.subrange(i as int, kk);
                    lemma_rt_piece(t, oo);
                    assert(t[0] == u@[i as int]);
                    assert(t[t.len() - 1] == u@[kk - 1]);
                    if kk - 1 < j {
                        assert(u@[kk - 1] != 0x3B);
                    }
                    if kk - 1 > j {
                        assert(t[j - i] == u@[j as int]);
                    }
                }
            }
            if j == u.len() {
                proof {
                    lemma_rt_stuck(u@, i as int, out@);
                }
                return None;
            }
            let p = slice_subrange(u, i, j + 1);
            let o: Vec<u32> = match legal_char_of_ref(p) {
                Some(ch) => vec![ch],
                None => {
                    if is_entity_ref(p) {
                        let mut o = Vec::new();
                        let mut q: usize = 0;
                        while q < p.len()
                            invariant
                                q <= p@.len(),
                                o@ == p@.subrange(0, q as int),
                            decreases p@.len() - q,
                        {
                            o.push(p[q]);
                            q += 1;
                        }
                        proof {
                            assert(p@.subrange(0, p@.len() as int) =~= p@);
                        }
                        o
                    } else {
                        proof {
                            assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() implies !#[trigger] rt_item()(u@.subrange(i as int, kk), oo) by {
                                if rt_item()(u@.subrange(i as int, kk), oo) {
                                    lemma_rt_piece(u@.subrange(i as int, kk), oo);
                                    assert(u@.subrange(i as int, kk) == p@);
                                }
                            }
                            lemma_rt_stuck(u@, i as int, out@);
                        }
                        return None;
                    }
                },
            };
            proof {
                let t = p@;
                assert(t == u@.subrange(i as int, j + 1));
                assert(t[0] == 0x26);
                if legal_char_ref()(t) {
                    lemma_char_ref_not_entity_ref(t);
                    assert(o@ =~= seq![char_ref_value(t) as u32]);
                    assert(rt_item()(t, o@));
                } else {
                    assert(o@ =~= t);
                    assert(rt_item()(t, o@));
                }
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] rt_item()(u@.subrange(i as int, kk), oo) implies kk == j + 1 && oo == o@ by {
                    lemma_rt_piece(u@.subrange(i as int, kk), oo);
                }
                lemma_rt_step(u@, i as int, j + 1, out@, o@);
            }
            let mut q: usize = 0;
            let ghost out0 = out@;
            while q < o.len()
                invariant
                    q <= o@.len(),
                    out@ == out0 + o@.subrange(0, q as int),
                decreases o@.len() - q,
            {
                out.push(o[q]);
                q += 1;
                proof {
                    assert(out0 + o@.subrange(0, q as int) =~= (out0 + o@.subrange(0, q - 1)).push(o@[q - 1]));
                }
            }
            proof {
                assert(o@.subrange(0, o@.len() as int) =~= o@);
            }
            i = j + 1;
        } else if is_ev_char(c) {
            proof {
                let t = u@.subrange(i as int, i + 1);
                assert(t =~= seq![c]);
                assert(class(ev_char())(t));
                assert(rt_item()(t, t));
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] rt_item()(u@.subrange(i as int, kk), oo) implies kk == i + 1 && oo == t by {
                    let tt = u@.subrange(i as int, kk);
                    lemma_rt_piece(tt, oo);
                    assert(tt[0] == c);
                }
                lemma_rt_step(u@, i as int, i + 1, out@, t);
                assert(out@.push(c) =~= out@ + t);
            }
            out.push(c);
            i += 1;
        } else {
            proof {
                assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() implies !#[trigger] rt_item()(u@.subrange(i as int, kk), oo) by {
                    if rt_item()(u@.subrange(i as int, kk), oo) {
                        let tt = u@.subrange(i as int, kk);
                        lemma_rt_piece(tt, oo);
                        assert(tt[0] == c);
                    }
                }
                lemma_rt_stuck(u@, i as int, out@);
            }
            return None;
        }
    }
    proof {
        assert(u@.subrange(0, u@.len() as int) =~= u@);
        assert forall|r: Seq<u32>| #[trigger] in_t_star(rt_item(), u@, r) implies r == out@ by {
            let rest = r.subrange(out@.len() as int, r.len() as int);
            assert(u@.subrange(u@.len() as int, u@.len() as int).len() == 0);
            assert(rest.len() == 0);
            assert(r =~= r.subrange(0, out@.len() as int));
        }
    }
    Some(out)
}

/// Executable: the replacement text of the entity value `v` (§4.5), if it has one, which is
/// then the only one.
pub fn replacement_text_of(v: &[u32]) -> (res: Option<Vec<u32>>)
    ensures
        forall|r: Seq<u32>| #[trigger] replacement_text(v@, r) <==> (res.is_some() && res.unwrap()@ == r),
{
    if v.len() < 2 || !is_entity_value(v) {
        return None;
    }
    let u = slice_subrange(v, 1, v.len() - 1);
    let res = rt_scan(u);
    proof {
        assert(u@ == v@.subrange(1, v@.len() - 1));
        assert forall|r: Seq<u32>| #[trigger] replacement_text(v@, r) <==> (res.is_some() && res.unwrap()@ == r) by {
            assert(replacement_text(v@, r) == in_t_star(rt_item(), u@, r));
        }
    }
    res
}

// --- Legal Character in the entity values of an internal subset (ledger 0011) ---------------

fn w_quote(s: &[u32], k: usize, q: u32) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        q == 0x22 || q == 0x27,
    ensures
        r.wf(),
        q == 0x22 ==> is_ends(s@, k as int, lit(str("\"")), r@),
        q == 0x27 ==> is_ends(s@, k as int, lit(str("'")), r@),
{
    let t: &[u32] = &[q];
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        if q == 0x22 {
            assert(t@ =~= str("\""));
        } else {
            assert(t@ =~= str("'"));
        }
    }
    w_lit(s, k, t)
}

fn is_legal_char_ref(s: &[u32]) -> (r: bool)
    ensures
        r == legal_char_ref()(s@),
{
    legal_char_of_ref(s).is_some()
}

fn w_reference_legal(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, reference_legal(), r@),
{
    proof {
        reveal_strlit("&");
        reveal_strlit("&#");
        reveal_strlit("&#x");
        lemma_starts_with_lit(str("&"), cat(p_name_grammar(), lit(str(";"))));
        lemma_starts_with_lit(str("&#"), cat(plus(class(digit())), lit(str(";"))));
        lemma_starts_with_lit(str("&#x"), cat(plus(class(hex_digit())), lit(str(";"))));
        assert(starts_with(p_entity_ref(), 0x26u32));
        assert(starts_with(legal_char_ref(), 0x26u32));
    }
    let er = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, p_entity_ref(), r@),
        { w_whole_from(s, k, &is_entity_ref, Ghost(p_entity_ref()), 0x26) };
    let cr = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, legal_char_ref(), r@),
        { w_whole_from(s, k, &is_legal_char_ref, Ghost(legal_char_ref()), 0x26) };
    w_alt(s, k, &er, &cr, Ghost(p_entity_ref()), Ghost(legal_char_ref()))
}

fn w_ev_legal_refs(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, alt(p_pe_reference(), reference_legal()), r@),
{
    w_alt(s, k, &w_pe_reference, &w_reference_legal, Ghost(p_pe_reference()), Ghost(reference_legal()))
}

fn w_entity_value_legal_dq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), reference_legal()))), lit(str("\"")))), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str("\"")), r@),
        { w_quote(s, k, 0x22) };
    let c = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, class(entity_value_char_dquote()), r@),
        { w_class(s, k, &is_ev_char_dquote, Ghost(entity_value_char_dquote())) };
    let piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(class(entity_value_char_dquote()), alt(p_pe_reference(), reference_legal())), r@),
        { w_alt(s, k, &c, &w_ev_legal_refs, Ghost(class(entity_value_char_dquote())), Ghost(alt(p_pe_reference(), reference_legal()))) };
    let body = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), reference_legal()))), r@),
        { w_star(s, k, &piece, Ghost(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), reference_legal())))) };
    w_cat3(
        s,
        k,
        &q,
        &body,
        &q,
        Ghost(lit(str("\""))),
        Ghost(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), reference_legal())))),
        Ghost(lit(str("\""))),
    )
}

fn w_entity_value_legal_sq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), reference_legal()))), lit(str("'")))), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str("'")), r@),
        { w_quote(s, k, 0x27) };
    let c = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, class(entity_value_char_squote()), r@),
        { w_class(s, k, &is_ev_char_squote, Ghost(entity_value_char_squote())) };
    let piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(class(entity_value_char_squote()), alt(p_pe_reference(), reference_legal())), r@),
        { w_alt(s, k, &c, &w_ev_legal_refs, Ghost(class(entity_value_char_squote())), Ghost(alt(p_pe_reference(), reference_legal()))) };
    let body = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), reference_legal()))), r@),
        { w_star(s, k, &piece, Ghost(alt(class(entity_value_char_squote()), alt(p_pe_reference(), reference_legal())))) };
    w_cat3(
        s,
        k,
        &q,
        &body,
        &q,
        Ghost(lit(str("'"))),
        Ghost(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), reference_legal())))),
        Ghost(lit(str("'"))),
    )
}

/// Ends of `entity_value_legal()`.
fn w_entity_value_legal(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, entity_value_legal(), r@),
{
    w_alt(
        s,
        k,
        &w_entity_value_legal_dq,
        &w_entity_value_legal_sq,
        Ghost(cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), reference_legal()))), lit(str("\""))))),
        Ghost(cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), reference_legal()))), lit(str("'"))))),
    )
}

/// Executable check for `int_subset_legal_chars` (ledgers 0011, 0021).
pub fn is_int_subset_legal_chars(s: &[u32]) -> (r: bool)
    ensures
        r == int_subset_legal_chars()(s@),
{
    let t = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, p_cp(), t@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { t[k2].copy() };
    proof {
        lemma_element_decl_with();
        assert(markupdecl_gen_a(p_cp(), entity_value_legal(), attlist_decl_legal()) == markupdecl_legal_chars());
        assert(int_subset_gen_a(p_cp(), entity_value_legal(), attlist_decl_legal()) == int_subset_legal_chars());
    }
    let e = w_int_subset_gen_a(
        s,
        0,
        &cp,
        Ghost(p_cp()),
        &w_entity_value_legal,
        Ghost(entity_value_legal()),
        &w_attlist_decl_legal,
        Ghost(attlist_decl_legal()),
    );
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e.get(s.len())
}

// --- Legal Character in default values (decision 0009) ----------------------------------------

/// Executable: a character `AttValue` allows between double quotes.
fn is_av_char_dq(c: u32) -> (r: bool)
    ensures
        r == att_value_char_dquote()(c),
{
    is_char(c) && c != 0x3C && c != 0x26 && c != 0x22
}

/// Executable: a character `AttValue` allows between single quotes.
fn is_av_char_sq(c: u32) -> (r: bool)
    ensures
        r == att_value_char_squote()(c),
{
    is_char(c) && c != 0x3C && c != 0x26 && c != 0x27
}

/// Ends of `att_value_legal()` between double quotes.
fn w_att_value_legal_dq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("\"")), cat(star(alt(class(att_value_char_dquote()), reference_legal())), lit(str("\"")))), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str("\"")), r@),
        { w_quote(s, k, 0x22) };
    let c = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, class(att_value_char_dquote()), r@),
        { w_class(s, k, &is_av_char_dq, Ghost(att_value_char_dquote())) };
    let piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(class(att_value_char_dquote()), reference_legal()), r@),
        { w_alt(s, k, &c, &w_reference_legal, Ghost(class(att_value_char_dquote())), Ghost(reference_legal())) };
    let body = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(alt(class(att_value_char_dquote()), reference_legal())), r@),
        { w_star(s, k, &piece, Ghost(alt(class(att_value_char_dquote()), reference_legal()))) };
    w_cat3(
        s,
        k,
        &q,
        &body,
        &q,
        Ghost(lit(str("\""))),
        Ghost(star(alt(class(att_value_char_dquote()), reference_legal()))),
        Ghost(lit(str("\""))),
    )
}

/// Ends of `att_value_legal()` between single quotes.
fn w_att_value_legal_sq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), reference_legal())), lit(str("'")))), r@),
{
    let q = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str("'")), r@),
        { w_quote(s, k, 0x27) };
    let c = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, class(att_value_char_squote()), r@),
        { w_class(s, k, &is_av_char_sq, Ghost(att_value_char_squote())) };
    let piece = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(class(att_value_char_squote()), reference_legal()), r@),
        { w_alt(s, k, &c, &w_reference_legal, Ghost(class(att_value_char_squote())), Ghost(reference_legal())) };
    let body = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(alt(class(att_value_char_squote()), reference_legal())), r@),
        { w_star(s, k, &piece, Ghost(alt(class(att_value_char_squote()), reference_legal()))) };
    w_cat3(
        s,
        k,
        &q,
        &body,
        &q,
        Ghost(lit(str("'"))),
        Ghost(star(alt(class(att_value_char_squote()), reference_legal()))),
        Ghost(lit(str("'"))),
    )
}

/// Ends of `att_value_legal()`.
fn w_att_value_legal(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, att_value_legal(), r@),
{
    w_alt(
        s,
        k,
        &w_att_value_legal_dq,
        &w_att_value_legal_sq,
        Ghost(cat(lit(str("\"")), cat(star(alt(class(att_value_char_dquote()), reference_legal())), lit(str("\""))))),
        Ghost(cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), reference_legal())), lit(str("'"))))),
    )
}

/// Ends of a literal keyword.
fn w_kw(s: &[u32], k: usize, t: &[u32], Ghost(w): Ghost<Seq<u32>>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        t@ == w,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(w), r@),
{
    w_lit(s, k, t)
}

/// Ends of `default_decl_legal()`.
fn w_default_decl_legal(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, default_decl_legal(), r@),
{
    proof {
        reveal_strlit("#REQUIRED");
        reveal_strlit("#IMPLIED");
        reveal_strlit("#FIXED");
    }
    let req = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str("#REQUIRED")), r@),
        {
            let t: &[u32] = &[0x23, 0x52, 0x45, 0x51, 0x55, 0x49, 0x52, 0x45, 0x44];
            proof {
                reveal_strlit("#REQUIRED");
                assert(t@ =~= str("#REQUIRED"));
            }
            w_kw(s, k, t, Ghost(str("#REQUIRED")))
        };
    let imp = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str("#IMPLIED")), r@),
        {
            let t: &[u32] = &[0x23, 0x49, 0x4D, 0x50, 0x4C, 0x49, 0x45, 0x44];
            proof {
                reveal_strlit("#IMPLIED");
                assert(t@ =~= str("#IMPLIED"));
            }
            w_kw(s, k, t, Ghost(str("#IMPLIED")))
        };
    let fix = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str("#FIXED")), r@),
        {
            let t: &[u32] = &[0x23, 0x46, 0x49, 0x58, 0x45, 0x44];
            proof {
                reveal_strlit("#FIXED");
                assert(t@ =~= str("#FIXED"));
            }
            w_kw(s, k, t, Ghost(str("#FIXED")))
        };
    let fs = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(str("#FIXED")), p_s()), r@),
        { w_cat(s, k, &fix, &w_s, Ghost(lit(str("#FIXED"))), Ghost(p_s())) };
    let ofs = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, opt(cat(lit(str("#FIXED")), p_s())), r@),
        { w_opt(s, k, &fs, Ghost(cat(lit(str("#FIXED")), p_s()))) };
    let val = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_legal()), r@),
        { w_cat(s, k, &ofs, &w_att_value_legal, Ghost(opt(cat(lit(str("#FIXED")), p_s()))), Ghost(att_value_legal())) };
    let iv = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_legal())), r@),
        { w_alt(s, k, &imp, &val, Ghost(lit(str("#IMPLIED"))), Ghost(cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_legal()))) };
    w_alt(
        s,
        k,
        &req,
        &iv,
        Ghost(lit(str("#REQUIRED"))),
        Ghost(alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_legal()))),
    )
}

/// Ends of `att_def_legal()`.
fn w_att_def_legal(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, att_def_legal(), r@),
{
    let a = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), default_decl_legal()), r@),
        { w_cat(s, k, &w_s, &w_default_decl_legal, Ghost(p_s()), Ghost(default_decl_legal())) };
    let b = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_att_type(), cat(p_s(), default_decl_legal())), r@),
        { w_cat(s, k, &w_att_type, &a, Ghost(p_att_type()), Ghost(cat(p_s(), default_decl_legal()))) };
    let c = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal()))), r@),
        { w_cat(s, k, &w_s, &b, Ghost(p_s()), Ghost(cat(p_att_type(), cat(p_s(), default_decl_legal())))) };
    let d = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal())))), r@),
        {
            w_cat(
                s,
                k,
                &w_name,
                &c,
                Ghost(p_name_grammar()),
                Ghost(cat(p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal())))),
            )
        };
    w_cat(
        s,
        k,
        &w_s,
        &d,
        Ghost(p_s()),
        Ghost(cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), default_decl_legal()))))),
    )
}

/// Ends of `attlist_decl_legal()`.
pub fn w_attlist_decl_legal(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, attlist_decl_legal(), r@),
{
    let open = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str("<!ATTLIST")), r@),
        {
            let t: &[u32] = &[0x3C, 0x21, 0x41, 0x54, 0x54, 0x4C, 0x49, 0x53, 0x54];
            proof {
                reveal_strlit("<!ATTLIST");
                assert(t@ =~= str("<!ATTLIST"));
            }
            w_kw(s, k, t, Ghost(str("<!ATTLIST")))
        };
    let gt = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str(">")), r@),
        {
            let t: &[u32] = &[0x3E];
            proof {
                reveal_strlit(">");
                assert(t@ =~= str(">"));
            }
            w_kw(s, k, t, Ghost(str(">")))
        };
    let defs = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(att_def_legal()), r@),
        { w_star(s, k, &w_att_def_legal, Ghost(att_def_legal())) };
    let tail = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(star(att_def_legal()), cat(opt(p_s()), lit(str(">")))), r@),
        { w_cat3(s, k, &defs, &w_opt_s, &gt, Ghost(star(att_def_legal())), Ghost(opt(p_s())), Ghost(lit(str(">")))) };
    let named = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_name_grammar(), cat(star(att_def_legal()), cat(opt(p_s()), lit(str(">"))))), r@),
        { w_cat(s, k, &w_name, &tail, Ghost(p_name_grammar()), Ghost(cat(star(att_def_legal()), cat(opt(p_s()), lit(str(">")))))) };
    w_cat3(
        s,
        k,
        &open,
        &w_s,
        &named,
        Ghost(lit(str("<!ATTLIST"))),
        Ghost(p_s()),
        Ghost(cat(p_name_grammar(), cat(star(att_def_legal()), cat(opt(p_s()), lit(str(">")))))),
    )
}

/// Executable check for `attlist_decl_legal` (decision 0009).
pub fn is_attlist_decl_legal(s: &[u32]) -> (r: bool)
    ensures
        r == attlist_decl_legal()(s@),
{
    len_below_max(s);
    w_matches(s, &w_attlist_decl_legal, Ghost(attlist_decl_legal()))
}

/// Executable check for an internal subset whose entity values are in `entity_value_legal`
/// and whose default values are in `att_value_legal` (decision 0009).
pub fn is_int_subset_legal_chars_a(s: &[u32]) -> (r: bool)
    ensures
        r == int_subset_gen_a(p_cp(), entity_value_legal(), attlist_decl_legal())(s@),
{
    let t = cp_wtable(s);
    let cp = |_s2: &[u32], k2: usize| -> (r: Ends)
        requires
            _s2@ == s@,
            k2 <= _s2@.len(),
            t@.len() == s@.len() + 1,
            forall|k: int| 0 <= k <= s@.len() ==> (#[trigger] t@[k]).wf() && is_ends(s@, k, p_cp(), t@[k]@),
        ensures
            r.wf(),
            is_ends(_s2@, k2 as int, p_cp(), r@),
        { t[k2].copy() };
    let e = w_int_subset_gen_a(
        s,
        0,
        &cp,
        Ghost(p_cp()),
        &w_entity_value_legal,
        Ghost(entity_value_legal()),
        &w_attlist_decl_legal,
        Ghost(attlist_decl_legal()),
    );
    assert(s@.subrange(0, s@.len() as int) =~= s@);
    e.get(s.len())
}

} // verus!
