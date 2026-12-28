//! WFC PEs in Internal Subset for the recognize stage (decision 0018, step 4): an [9]
//! `EntityValue` without [69] `PEReference`s (`dtd::entity_value_without_pe`) is exactly an
//! `EntityValue` with no `%` in it, since `%` occurs in an `EntityValue` only to start a
//! `PEReference`. The recognizers of entity declarations use this to tell, as they read a
//! declaration, whether it is also one of `dtd::markupdecl_without_pe`.

#[cfg(verus_only)]
use pruvo_xml_spec::common::{entity_value_char_dquote, entity_value_char_squote, p_entity_value};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::entity_value_without_pe;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::{lemma_cat_lit_left, lemma_cat_lit_right, lemma_plus_class};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::digit;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{
    hex_digit, p_char_ref, p_entity_ref, p_pe_reference, p_reference,
};
use vstd::prelude::*;

verus! {

/// No character of `w` is `%`.
pub open spec fn no_pct(w: Seq<u32>) -> bool {
    forall|q: int| 0 <= q < w.len() ==> w[q] != 0x25
}

/// A run of `l1` is a run of `l2` with no `%`, when each piece of `l1` is a piece of `l2` with no
/// `%`.
pub proof fn lemma_star_filter(l1: Lang, l2: Lang, s: Seq<u32>)
    requires
        forall|w: Seq<u32>| #[trigger] l1(w) == (l2(w) && no_pct(w)),
    ensures
        in_star(l1, s) == (in_star(l2, s) && no_pct(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        if in_star(l1, s) {
            let i = choose|i: int|
                1 <= i <= s.len() && #[trigger] l1(s.subrange(0, i)) && in_star(l1, s.subrange(i, s.len() as int));
            let a = s.subrange(0, i);
            let b = s.subrange(i, s.len() as int);
            lemma_star_filter(l1, l2, b);
            assert(l2(a));
            assert forall|q: int| 0 <= q < s.len() implies s[q] != 0x25 by {
                if q < i {
                    assert(a[q] == s[q]);
                } else {
                    assert(b[q - i] == s[q]);
                }
            }
        }
        if in_star(l2, s) && no_pct(s) {
            let i = choose|i: int|
                1 <= i <= s.len() && #[trigger] l2(s.subrange(0, i)) && in_star(l2, s.subrange(i, s.len() as int));
            let a = s.subrange(0, i);
            let b = s.subrange(i, s.len() as int);
            assert forall|q: int| 0 <= q < a.len() implies a[q] != 0x25 by {
                assert(a[q] == s[q]);
            }
            assert forall|q: int| 0 <= q < b.len() implies b[q] != 0x25 by {
                assert(b[q] == s[q + i]);
            }
            lemma_star_filter(l1, l2, b);
            assert(l1(a));
        }
    }
}

/// A [5] `Name` has no `%`.
proof fn lemma_name_no_pct(w: Seq<u32>)
    requires
        p_name_grammar()(w),
    ensures
        no_pct(w),
{
    lemma_name_grammar(w);
    assert forall|q: int| 0 <= q < w.len() implies w[q] != 0x25 by {
        assert(name_char()(w[q]));
    }
}

/// `'&' Name ';'` and the character references have no `%`: a [67] `Reference` has none.
proof fn lemma_reference_no_pct(w: Seq<u32>)
    requires
        p_reference()(w),
    ensures
        no_pct(w),
{
    reveal_strlit("&");
    reveal_strlit(";");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    let semi = lit(str(";"));
    if p_entity_ref()(w) {
        lemma_cat_lit_left(str("&"), cat(p_name_grammar(), semi), w);
        let r = w.subrange(1, w.len() as int);
        lemma_cat_lit_right(p_name_grammar(), str(";"), r);
        let nm = r.subrange(0, r.len() - 1);
        lemma_name_no_pct(nm);
        assert forall|q: int| 0 <= q < w.len() implies w[q] != 0x25 by {
            if q == 0 {
                assert(w.subrange(0, 1)[0] == w[0]);
            } else if q == w.len() - 1 {
                assert(r.subrange(r.len() - 1, r.len() as int)[0] == r[r.len() - 1]);
                assert(r[q - 1] == w[q]);
            } else {
                assert(nm[q - 1] == w[q]);
            }
        }
    } else {
        assert(p_char_ref()(w));
        let (h, c) = if cat(lit(str("&#")), cat(plus(class(digit())), semi))(w) {
            (str("&#"), digit())
        } else {
            (str("&#x"), hex_digit())
        };
        assert(cat(lit(h), cat(plus(class(c)), semi))(w));
        lemma_cat_lit_left(h, cat(plus(class(c)), semi), w);
        let r = w.subrange(h.len() as int, w.len() as int);
        lemma_cat_lit_right(plus(class(c)), str(";"), r);
        let ds = r.subrange(0, r.len() - 1);
        lemma_plus_class(c, ds);
        assert forall|q: int| 0 <= q < w.len() implies w[q] != 0x25 by {
            if q < h.len() {
                assert(w.subrange(0, h.len() as int)[q] == w[q]);
            } else if q == w.len() - 1 {
                assert(r.subrange(r.len() - 1, r.len() as int)[0] == r[r.len() - 1]);
                assert(r[q - h.len()] == w[q]);
            } else {
                assert(ds[q - h.len()] == w[q]);
                assert(c(ds[q - h.len()]));
            }
        }
    }
}

/// The pieces of an `EntityValue` quoted with `q`, without and with `PEReference`.
proof fn lemma_piece_filter(c: spec_fn(u32) -> bool)
    requires
        forall|x: u32| #[trigger] c(x) ==> x != 0x25,
    ensures
        forall|w: Seq<u32>| #[trigger] alt(class(c), p_reference())(w) == (alt(class(c), alt(p_pe_reference(), p_reference()))(
            w,
        ) && no_pct(w)),
{
    reveal_strlit("%");
    assert forall|w: Seq<u32>| #[trigger] alt(class(c), p_reference())(w) == (alt(class(c), alt(p_pe_reference(), p_reference()))(
        w,
    ) && no_pct(w)) by {
        if p_reference()(w) {
            lemma_reference_no_pct(w);
        }
        if p_pe_reference()(w) {
            lemma_cat_lit_left(str("%"), cat(p_name_grammar(), lit(str(";"))), w);
            assert(w.subrange(0, 1)[0] == w[0]);
        }
    }
}

/// One quoted form, without and with `PEReference`.
proof fn lemma_quoted_filter(qs: Seq<u32>, l1: Lang, l2: Lang, v: Seq<u32>)
    requires
        qs.len() == 1,
        qs[0] != 0x25,
        forall|w: Seq<u32>| #[trigger] l1(w) == (l2(w) && no_pct(w)),
    ensures
        cat(lit(qs), cat(star(l1), lit(qs)))(v) == (cat(lit(qs), cat(star(l2), lit(qs)))(v) && no_pct(v)),
{
    lemma_cat_lit_left(qs, cat(star(l1), lit(qs)), v);
    lemma_cat_lit_left(qs, cat(star(l2), lit(qs)), v);
    if v.len() >= 1 {
        let r = v.subrange(1, v.len() as int);
        lemma_cat_lit_right(star(l1), qs, r);
        lemma_cat_lit_right(star(l2), qs, r);
        if r.len() >= 1 {
            let body = r.subrange(0, r.len() - 1);
            lemma_star_filter(l1, l2, body);
            if v.subrange(0, 1) == qs && r.subrange(r.len() - 1, r.len() as int) == qs {
                assert(v.subrange(0, 1)[0] == v[0]);
                assert(r.subrange(r.len() - 1, r.len() as int)[0] == r[r.len() - 1]);
                assert(r[r.len() - 1] == v[v.len() - 1]);
                assert(no_pct(v) == no_pct(body)) by {
                    if no_pct(body) {
                        assert forall|q: int| 0 <= q < v.len() implies v[q] != 0x25 by {
                            if 0 < q < v.len() - 1 {
                                assert(body[q - 1] == v[q]);
                            }
                        }
                    }
                    if no_pct(v) {
                        assert forall|q: int| 0 <= q < body.len() implies body[q] != 0x25 by {
                            assert(body[q] == v[q + 1]);
                        }
                    }
                }
            }
        }
    }
}

/// An [9] `EntityValue` without `PEReference` is an `EntityValue` with no `%`.
pub proof fn lemma_ev_no_pe(v: Seq<u32>)
    ensures
        entity_value_without_pe()(v) == (p_entity_value()(v) && no_pct(v)),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    lemma_piece_filter(entity_value_char_dquote());
    lemma_piece_filter(entity_value_char_squote());
    let d1 = alt(class(entity_value_char_dquote()), p_reference());
    let d2 = alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()));
    let s1 = alt(class(entity_value_char_squote()), p_reference());
    let s2 = alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()));
    lemma_quoted_filter(str("\""), d1, d2, v);
    lemma_quoted_filter(str("'"), s1, s2, v);
}

/// An [9] `EntityValue` starts with a quote.
pub proof fn lemma_ev_head(v: Seq<u32>)
    requires
        p_entity_value()(v),
    ensures
        v.len() >= 1,
        v[0] == 0x22 || v[0] == 0x27,
{
    reveal_strlit("\"");
    reveal_strlit("'");
    let d = alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()));
    let s = alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()));
    lemma_cat_lit_left(str("\""), cat(star(d), lit(str("\""))), v);
    lemma_cat_lit_left(str("'"), cat(star(s), lit(str("'"))), v);
    assert(v.subrange(0, 1)[0] == v[0]);
}

/// Whether `t[i..j]` has a `%`. One step per character plus one.
pub fn has_pct(t: &[u32], i: usize, j: usize) -> (r: (bool, Ghost<nat>))
    requires
        i <= j <= t@.len(),
    ensures
        r.0 == !no_pct(t@.subrange(i as int, j as int)),
        r.1@ <= j - i + 1,
{
    let mut q = i;
    while q < j
        invariant
            i <= q <= j <= t@.len(),
            forall|p: int| i <= p < q ==> t@[p] != 0x25,
        decreases j - q,
    {
        if t[q] == 0x25 {
            proof {
                assert(t@.subrange(i as int, j as int)[q - i] == t@[q as int]);
            }
            return (true, Ghost((q - i + 1) as nat));
        }
        q += 1;
    }
    proof {
        assert forall|p: int| 0 <= p < j - i implies t@.subrange(i as int, j as int)[p] != 0x25 by {
            assert(t@.subrange(i as int, j as int)[p] == t@[i + p]);
        }
    }
    (false, Ghost((j - i + 1) as nat))
}

} // verus!
