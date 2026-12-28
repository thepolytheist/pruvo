//! The namespace name rules on an element type declaration (Namespaces in XML 1.0 (Third Edition)
//! §7, NS [17] to [19]; decision 0018, step 6b): given a declaration that matches XML 1.0's [45]
//! `elementdecl`, whether its element type name and every name in its content model is a [7]
//! `QName` (`nsnames::element_decl_n(QName)`). The children form is read by `elemdecl`'s scan with
//! the names checked as it reads them (`rec_children_close_m`); the `Mixed` form is a flat list
//! (`nsdecl::bar_list`).

#[cfg(verus_only)]
use crate::decls::{close_gt_l, ws_to};
use crate::elemdecl::rec_children_close_m;
#[cfg(verus_only)]
use crate::elemdecl::{
    group, lemma_children_at, lemma_cp_starts, lemma_cp_words, lemma_group_form, rem,
};
#[cfg(verus_only)]
use crate::elemdecl::{
    lemma_decl_words, lemma_mixed_words, lemma_pcdata_at, lemma_rpstar_at, mixed_b,
};
#[cfg(verus_only)]
use crate::lex::one_end;
use crate::lex::run_end;
#[cfg(verus_only)]
use crate::nsdecl::{bar_l, lemma_hsn, list_end};
use crate::nsdecl::{bar_list, head_name};
use crate::nsname::qname_at;
#[cfg(verus_only)]
use crate::nsname::{lemma_name_subs, lemma_nl_of, name_sub, nl_of};
#[cfg(verus_only)]
use crate::seq::*;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::element_decl::*;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::nsnames::{lemma_cp_name, lemma_reference_name};
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, p_name_grammar, p_name_start_char};
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::ns_p_qname;
#[cfg(verus_only)]
use pruvo_xml_spec::nsnames::{children_n, content_spec_n, cp_n, element_decl_n, mixed_n};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `contentspec S? '>'` with the names `q`.
pub open spec fn cs_n(q: Lang) -> Lang {
    cat(content_spec_n(q), close_gt_l())
}

/// What ends the first form of [51]: `')*' S? '>'`, after white space.
pub open spec fn mixed_z2() -> Lang {
    cat(lit(str(")*")), close_gt_l())
}

/// After `'(' S? '#PCDATA'`, the first form of [51] with the names `q`, and the close.
pub open spec fn mixed_a_n(q: Lang) -> Lang {
    star_then(bar_l(q), cat(opt(p_s()), mixed_z2()))
}

/// The four forms of `contentspec S? '>'` with the names `q`, and the two of [51].
pub proof fn lemma_cs_n_form(q: Lang)
    ensures
        cs_n(q) == alt(
            cat(lit(str("EMPTY")), close_gt_l()),
            alt(cat(lit(str("ANY")), close_gt_l()), alt(cat(mixed_n(q), close_gt_l()), cat(children_n(q), close_gt_l()))),
        ),
        cat(mixed_n(q), close_gt_l()) == cat(
            lit(str("(")),
            cat(opt(p_s()), cat(lit(str("#PCDATA")), alt(mixed_a_n(q), mixed_b()))),
        ),
{
    lemma_cat_alt_eq(lit(str("EMPTY")), alt(lit(str("ANY")), alt(mixed_n(q), children_n(q))), close_gt_l());
    lemma_cat_alt_eq(lit(str("ANY")), alt(mixed_n(q), children_n(q)), close_gt_l());
    lemma_cat_alt_eq(mixed_n(q), children_n(q), close_gt_l());
    let pc = lit(str("#PCDATA"));
    let c = close_gt_l();
    let rps = cat(opt(p_s()), lit(str(")*")));
    let fa = cat(lit(str("(")), cat(opt(p_s()), cat(pc, cat(star(bar_l(q)), rps))));
    let fb = cat(lit(str("(")), cat(opt(p_s()), cat(pc, cat(opt(p_s()), lit(str(")"))))));
    assert(mixed_n(q) == alt(fa, fb));
    lemma_cat_alt_eq(fa, fb, c);
    lemma_assoc(lit(str("(")), cat(opt(p_s()), cat(pc, cat(star(bar_l(q)), rps))), c);
    lemma_assoc(opt(p_s()), cat(pc, cat(star(bar_l(q)), rps)), c);
    lemma_assoc(pc, cat(star(bar_l(q)), rps), c);
    lemma_assoc(star(bar_l(q)), rps, c);
    lemma_assoc(opt(p_s()), lit(str(")*")), c);
    lemma_assoc(lit(str("(")), cat(opt(p_s()), cat(pc, cat(opt(p_s()), lit(str(")"))))), c);
    lemma_assoc(opt(p_s()), cat(pc, cat(opt(p_s()), lit(str(")")))), c);
    lemma_assoc(pc, cat(opt(p_s()), lit(str(")"))), c);
    assert(mixed_b() == cat(cat(opt(p_s()), lit(str(")"))), c));
    crate::elemdecl::lemma_cat_alt_right(pc, mixed_a_n(q), mixed_b());
    crate::elemdecl::lemma_cat_alt_right(opt(p_s()), cat(pc, mixed_a_n(q)), cat(pc, mixed_b()));
    crate::elemdecl::lemma_cat_alt_right(
        lit(str("(")),
        cat(opt(p_s()), cat(pc, mixed_a_n(q))),
        cat(opt(p_s()), cat(pc, mixed_b())),
    );
}

/// `contentspec S? '>'` with the names `q` from `m`: without `(` at `m`, only `EMPTY` and `ANY`
/// remain; with `(` and white space to `b0`, a `#` at `b0` is [51] and anything else [47].
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cs_n_at(q: Lang, t: Seq<u32>, m: int, b0: int, e: int)
    requires
        name_sub(q),
        0 <= m <= e <= t.len(),
        m < t.len() && t[m] == 0x28 ==> ws_to(t, m + 1, b0),
    ensures
        !(m < t.len() && t[m] == 0x28) ==> cs_n(q)(t.subrange(m, e)) == (cat(lit(str("EMPTY")), close_gt_l())(
            t.subrange(m, e),
        ) || cat(lit(str("ANY")), close_gt_l())(t.subrange(m, e))),
        m < t.len() && t[m] == 0x28 && b0 < t.len() && t[b0] == 0x23 ==> cs_n(q)(t.subrange(m, e)) == (b0 + 7 <= e
            && t.subrange(b0, b0 + 7) == str("#PCDATA") && alt(mixed_a_n(q), mixed_b())(t.subrange(b0 + 7, e))),
        m < t.len() && t[m] == 0x28 && !(b0 < t.len() && t[b0] == 0x23) ==> cs_n(q)(t.subrange(m, e)) == cat(
            children_n(q),
            close_gt_l(),
        )(t.subrange(m, e)),
        cs_n(q)(t.subrange(m, e)) ==> m < e && !space()(t[m]),
{
    lemma_cs_n_form(q);
    lemma_cp_words();
    lemma_mixed_words();
    lemma_decl_words();
    let both = alt(mixed_a_n(q), mixed_b());
    lemma_cat_lit(str("("), cat(opt(p_s()), cat(lit(str("#PCDATA")), both)), t, m, e);
    lemma_cat_lit(str("EMPTY"), close_gt_l(), t, m, e);
    lemma_cat_lit(str("ANY"), close_gt_l(), t, m, e);
    if m + 1 <= e {
        assert(t.subrange(m, m + 1)[0] == t[m]);
    }
    if m + 5 <= e {
        assert(t.subrange(m, m + 5)[0] == t[m]);
    }
    if m + 3 <= e {
        assert(t.subrange(m, m + 3)[0] == t[m]);
    }
    // [47] starts with `(`.
    if cat(children_n(q), close_gt_l())(t.subrange(m, e)) {
        lemma_group_form(q);
        let x = lemma_mid(children_n(q), close_gt_l(), t, m, e);
        let g = lemma_mid(group(q), opt(quantifier()), t, m, x);
        lemma_cat_lit(str("("), cat(opt(p_s()), cat(cp_n(q), crate::elemdecl::gt(q, 0))), t, m, g);
        assert(t.subrange(m, m + 1)[0] == t[m]);
    }
    if m < t.len() && t[m] == 0x28 {
        assert(t.subrange(m, m + 1) =~= seq![0x28u32]);
        lemma_pcdata_at(both, t, m, b0, e);
        if b0 < t.len() && t[b0] == 0x23 {
            // No particle starts with `#`.
            lemma_children_at(q, t, m, e);
            if m + 1 <= e && cat(opt(p_s()), cat(cp_n(q), rem(q, seq![0u8])))(t.subrange(m + 1, e)) {
                crate::decls::lemma_s_class();
                lemma_cp_starts(q);
                lemma_starts_cat(cp_n(q), rem(q, seq![0u8]), space());
                lemma_cat_run(opt(p_s()), cat(cp_n(q), rem(q, seq![0u8])), space(), t, m + 1, b0, e);
                let y = lemma_mid(cp_n(q), rem(q, seq![0u8]), t, b0, e);
                assert(t.subrange(b0, y)[0] == t[b0]);
                assert(!p_name_start_char(0x23)) by {
                    reveal(pruvo_xml_spec::names::p_name_start_char);
                }
            }
        } else if b0 + 7 <= e && t.subrange(b0, b0 + 7) == str("#PCDATA") {
            assert(t.subrange(b0, b0 + 7)[0] == t[b0]);
        }
    }
}

/// **The content spec of an element type declaration with its names [7] `QName`s**: given
/// `contentspec S? '>'` on all of `u` from `mm`, whether it holds with the names `QName`
/// (`cs_n(QName)`). At most `18 * (u.len() - mm) + 40` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn cs_names(u: &[u32], mm: usize) -> (r: (bool, Ghost<nat>))
    requires
        mm <= u@.len(),
        cs_n(p_name_grammar())(u@.subrange(mm as int, u@.len() as int)),
    ensures
        r.0 == cs_n(ns_p_qname())(u@.subrange(mm as int, u@.len() as int)),
        r.1@ <= 18 * (u@.len() - mm) + 40,
{
    let ghost nn = p_name_grammar();
    let ghost qq = ns_p_qname();
    let ghost b = u@.len() as int;
    proof {
        lemma_name_subs();
    }
    if !(mm < u.len() && u[mm] == 0x28) {
        proof {
            lemma_cs_n_at(nn, u@, mm as int, 0, b);
            lemma_cs_n_at(qq, u@, mm as int, 0, b);
        }
        return (true, Ghost(1));
    }
    let (b0, Ghost(c3)) = run_end(u, mm + 1, &is_space, Ghost(space()));
    proof {
        lemma_cs_n_at(nn, u@, mm as int, b0 as int, b);
        lemma_cs_n_at(qq, u@, mm as int, b0 as int, b);
    }
    if b0 < u.len() && u[b0] == 0x23 {
        proof {
            assert(b0 + 7 <= b);
        }
        let q0 = b0 + 7;
        let (a0, Ghost(c4)) = run_end(u, q0, &is_space, Ghost(space()));
        proof {
            lemma_mixed_words();
            assert(list_end(mixed_z2())) by {
                assert forall|w: Seq<u32>| #[trigger] mixed_z2()(w) implies w.len() >= 1 && !space()(w[0]) && w[0] != 0x7C
                    && !name_char()(w[0]) by {
                    assert(w.subrange(0, w.len() as int) =~= w);
                    lemma_cat_lit(str(")*"), close_gt_l(), w, 0, w.len() as int);
                    assert(w.subrange(0, 2)[0] == w[0]);
                    crate::decls::lemma_name_class();
                    assert(!pruvo_xml_spec::names::p_name_char(0x29)) by {
                        reveal(pruvo_xml_spec::names::p_name_char);
                        reveal(pruvo_xml_spec::names::p_name_start_char);
                    }
                }
            }
            // The second form needs `)` at `a0`.
            if mixed_b()(u@.subrange(q0 as int, b)) {
                let x = lemma_mid(crate::attlist::rparen(), close_gt_l(), u@, q0 as int, b);
                lemma_rpstar_at(u@, q0 as int, a0 as int, x);
            }
            if !(a0 < u@.len() && u@[a0 as int] == 0x7C) {
                crate::nsdecl::lemma_bar_list_at(nn, mixed_z2(), u@, q0 as int, a0 as int, 0, 0, b);
                crate::nsdecl::lemma_bar_list_at(qq, mixed_z2(), u@, q0 as int, a0 as int, 0, 0, b);
            }
        }
        if a0 < u.len() && u[a0] == 0x7C {
            proof {
                lemma_nl_of(1);
            }
            let (ok, Ghost(c5)) = bar_list(u, q0, u.len(), 1, Ghost(mixed_z2()));
            proof {
                assert(u@.subrange(q0 as int, u.len() as int) == u@.subrange(q0 as int, b));
            }
            return (ok, Ghost(c3 + c4 + c5 + 1));
        }
        return (true, Ghost(c3 + c4 + 1));
    }
    proof {
        lemma_nl_of(1);
        assert(nl_of(1) == qq);
    }
    let (rc, Ghost(c4)) = rec_children_close_m(u, mm, 1);
    let ok = match rc {
        Some(f) => f == u.len(),
        None => false,
    };
    (ok, Ghost(c3 + c4 + 1))
}

/// [45] and its form with the names `QName`, as `'<!ELEMENT' S name S cs_n`.
proof fn lemma_ed_forms()
    ensures
        str("<!ELEMENT").len() == 9,
        p_element_decl() == cat(
            lit(str("<!ELEMENT")),
            cat(p_s(), cat(p_name_grammar(), cat(p_s(), cs_n(p_name_grammar())))),
        ),
        element_decl_n(ns_p_qname()) == cat(
            lit(str("<!ELEMENT")),
            cat(p_s(), cat(ns_p_qname(), cat(p_s(), cs_n(ns_p_qname())))),
        ),
        crate::element::starts_outside(cat(p_s(), cs_n(p_name_grammar())), name_char()),
        crate::element::starts_outside(cat(p_s(), cs_n(ns_p_qname())), name_char()),
{
    lemma_decl_words();
    reveal_strlit("<!ELEMENT");
    lemma_cp_name();
    lemma_reference_name();
    crate::elemdecl::lemma_children_name();
    assert(content_spec_n(p_name_grammar()) == p_content_spec());
    crate::nsdecl::lemma_s_first(cs_n(p_name_grammar()));
    crate::nsdecl::lemma_s_first(cs_n(ns_p_qname()));
}

/// `contentspec S? '>'` starts outside white space.
proof fn lemma_cs_n_starts(q: Lang)
    requires
        name_sub(q),
    ensures
        crate::element::starts_outside(cs_n(q), space()),
{
    lemma_cs_n_form(q);
    lemma_cp_words();
    lemma_mixed_words();
    lemma_decl_words();
    lemma_group_form(q);
    let both = alt(mixed_a_n(q), mixed_b());
    assert forall|w: Seq<u32>| #[trigger] cs_n(q)(w) implies w.len() >= 1 && !space()(w[0]) by {
        let e = w.len() as int;
        assert(w.subrange(0, e) =~= w);
        lemma_cat_lit(str("("), cat(opt(p_s()), cat(lit(str("#PCDATA")), both)), w, 0, e);
        lemma_cat_lit(str("EMPTY"), close_gt_l(), w, 0, e);
        lemma_cat_lit(str("ANY"), close_gt_l(), w, 0, e);
        if 1 <= e {
            assert(w.subrange(0, 1)[0] == w[0]);
        }
        if 5 <= e {
            assert(w.subrange(0, 5)[0] == w[0]);
        }
        if 3 <= e {
            assert(w.subrange(0, 3)[0] == w[0]);
        }
        if cat(children_n(q), close_gt_l())(w) {
            let x = lemma_mid(children_n(q), close_gt_l(), w, 0, e);
            let g = lemma_mid(group(q), opt(quantifier()), w, 0, x);
            lemma_cat_lit(str("("), cat(opt(p_s()), cat(cp_n(q), crate::elemdecl::gt(q, 0))), w, 0, g);
            assert(w.subrange(0, 1)[0] == w[0]);
        }
    }
}

/// **The element type declaration `t[a..b]` with its names [7] `QName`s**
/// (`element_decl_n(QName)`): its name (`qname_at`) and its content spec (`cs_names`), read in
/// `t[..b]`. At most `20 * (b - a) + 60` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn element_names(t: &[u32], a: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        p_element_decl()(t@.subrange(a as int, b as int)),
    ensures
        r.0 == element_decl_n(ns_p_qname())(t@.subrange(a as int, b as int)),
        r.1@ <= 20 * (b - a) + 60,
{
    let u = slice_subrange(t, 0, b);
    let ghost h = str("<!ELEMENT");
    let ghost nn = p_name_grammar();
    let ghost qq = ns_p_qname();
    proof {
        assert(u@ =~= t@.subrange(0, b as int));
        assert(u@.subrange(a as int, b as int) =~= t@.subrange(a as int, b as int));
        lemma_ed_forms();
        lemma_name_subs();
    }
    let (s, n, Ghost(c0)) = head_name(u, a, 9);
    proof {
        lemma_hsn(h, nn, cat(p_s(), cs_n(nn)), u@, a as int, s as int, n as int, b as int);
        lemma_hsn(h, qq, cat(p_s(), cs_n(qq)), u@, a as int, s as int, n as int, b as int);
    }
    let (okq, Ghost(c1)) = qname_at(u, s, n);
    if !okq {
        return (false, Ghost(c0 + c1 + 1));
    }
    let (mm, Ghost(c2)) = run_end(u, n, &is_space, Ghost(space()));
    proof {
        lemma_cs_n_starts(nn);
        lemma_cs_n_starts(qq);
        crate::nsdecl::lemma_s_then(cs_n(nn), u@, n as int, mm as int, b as int);
        crate::nsdecl::lemma_s_then(cs_n(qq), u@, n as int, mm as int, b as int);
    }
    let (ok, Ghost(c3)) = cs_names(u, mm);
    proof {
        assert(c0 + c1 + c2 + c3 + 1 <= 20 * (b - a) + 60) by (nonlinear_arith)
            requires c0 <= 2 * (n - a) + 2, c1 <= n - s + 3, c2 <= 2 * (mm - n) + 1, c3 <= 18 * (b - mm) + 40, a <= s,
                s <= n, n <= mm, mm <= b;
    }
    (ok, Ghost(c0 + c1 + c2 + c3 + 1))
}

} // verus!
