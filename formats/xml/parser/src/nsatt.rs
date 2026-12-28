//! The namespace name rules on an attribute-list declaration (Namespaces in XML 1.0 (Third
//! Edition) §7, NS [20] and [21]; decision 0018, step 6b): given a declaration that matches XML
//! 1.0's [52] `AttlistDecl`, whether it holds with the names of a mode (`interp::nsnames::qm`,
//! `ncm`): with `QName` for the element and attribute names, or with `NCName` for the notation
//! names of a [58] `NotationType` and the entity references of a default value
//! (`nsnames::attlist_decl_n`).

#[cfg(verus_only)]
use crate::attlist::{
    kw_type, lemma_dd_form, lemma_dd_starts, lemma_dd_words, s_default, type_default,
};
#[cfg(verus_only)]
use crate::decls::{lemma_s_class, ws_to};
#[cfg(verus_only)]
use crate::element::starts_outside;
use crate::lex::is_name_char;
#[cfg(verus_only)]
use crate::lex::one_end;
use crate::lex::{has_at, run_end};
#[cfg(verus_only)]
use crate::nsdecl::{bar_l, lemma_hsn, list_end};
use crate::nsdecl::{bar_list, head_name, value_names};
#[cfg(verus_only)]
use crate::nsdecl::{
    lemma_end_split, lemma_star_sub_n, lemma_starts_amp_ref, lemma_wrapped, piece_n,
};
use crate::nsname::name_in;
#[cfg(verus_only)]
use crate::nsname::{lemma_name_subs, nl_of};
#[cfg(verus_only)]
use crate::seq::*;
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::*;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{
    att_value_char_dquote, att_value_char_squote, p_att_value, p_s, space,
};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{att_value_in, reference_in};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::common::value_piece;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::nsnames::{lemma_reference_name, ncm, qm};
#[cfg(verus_only)]
use pruvo_xml_spec::names::{name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::ns_p_nc_name;
#[cfg(verus_only)]
use pruvo_xml_spec::nsnames::{
    att_def_n, att_type_n, attlist_decl_n, default_decl_n, names_of, notation_type_more_n,
    notation_type_n,
};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_reference;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Attribute values ([10]) ------------------------------------------------------------------------

/// `AttValue` with its references' names `NCName`s is an `AttValue`.
pub proof fn lemma_av_sub()
    ensures
        sub_lang(att_value_in(names_of(ns_p_nc_name())), p_att_value()),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    lemma_starts_amp_ref();
    let avd = att_value_char_dquote();
    let avs = att_value_char_squote();
    assert forall|s: Seq<u32>| #[trigger] att_value_in(names_of(ns_p_nc_name()))(s) implies p_att_value()(s) by {
        let c = if s[0] == 0x22 { avd } else { avs };
        lemma_wrapped(0x22, 0x22, star(piece_n(avd)), s);
        lemma_wrapped(0x27, 0x27, star(piece_n(avs)), s);
        lemma_wrapped(0x22, 0x22, star(alt(class(avd), p_reference())), s);
        lemma_wrapped(0x27, 0x27, star(alt(class(avs), p_reference())), s);
        lemma_star_sub_n(c, s.subrange(1, s.len() - 1));
    }
}

/// An attribute value starts with a quote.
pub proof fn lemma_av_quote()
    ensures
        forall|w: Seq<u32>| #[trigger] p_att_value()(w) ==> w.len() >= 2 && (w[0] == 0x22 || w[0] == 0x27),
        starts_outside(p_att_value(), space()),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    assert forall|w: Seq<u32>| #[trigger] p_att_value()(w) implies w.len() >= 2 && (w[0] == 0x22 || w[0] == 0x27) by {
        lemma_wrapped(0x22, 0x22, star(alt(class(att_value_char_dquote()), p_reference())), w);
        lemma_wrapped(0x27, 0x27, star(alt(class(att_value_char_squote()), p_reference())), w);
    }
}

/// **The attribute value `t[p..e]` with its references' names [4] `NCName`s**
/// (`att_value_in(names_of(NCName))`). At most `5 * (e - p) + 2` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn av_names(t: &[u32], p: usize, e: usize) -> (r: (bool, Ghost<nat>))
    requires
        p <= e <= t@.len(),
        p_att_value()(t@.subrange(p as int, e as int)),
    ensures
        r.0 == att_value_in(names_of(ns_p_nc_name()))(t@.subrange(p as int, e as int)),
        r.1@ <= 5 * (e - p) + 2,
{
    let ghost w = t@.subrange(p as int, e as int);
    let ghost avd = att_value_char_dquote();
    let ghost avs = att_value_char_squote();
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        lemma_wrapped(0x22, 0x22, star(alt(class(avd), p_reference())), w);
        lemma_wrapped(0x27, 0x27, star(alt(class(avs), p_reference())), w);
        lemma_wrapped(0x22, 0x22, star(piece_n(avd)), w);
        lemma_wrapped(0x27, 0x27, star(piece_n(avs)), w);
        assert(w[0] == t@[p as int]);
        assert(w.subrange(1, w.len() - 1) =~= t@.subrange(p + 1, e - 1));
        assert(value_piece(false, avd) == alt(class(avd), p_reference()));
        assert(value_piece(false, avs) == alt(class(avs), p_reference()));
    }
    let q = t[p];
    let (ok, Ghost(c)) = if q == 0x22 {
        value_names(t, p + 1, e - 1, Ghost(avd))
    } else {
        value_names(t, p + 1, e - 1, Ghost(avs))
    };
    (ok, Ghost(c + 1))
}

// --- Default values ([60]) -----------------------------------------------------------------------

/// [60] with the names `NCName` is [60], as a choice of four like `lemma_dd_form`.
pub proof fn lemma_dd_n_form()
    ensures
        default_decl_n(ns_p_nc_name()) == alt(
            lit(str("#REQUIRED")),
            alt(
                lit(str("#IMPLIED")),
                alt(
                    att_value_in(names_of(ns_p_nc_name())),
                    cat(lit(str("#FIXED")), cat(p_s(), att_value_in(names_of(ns_p_nc_name())))),
                ),
            ),
        ),
        sub_lang(default_decl_n(ns_p_nc_name()), p_default_decl()),
{
    let av = att_value_in(names_of(ns_p_nc_name()));
    lemma_cat_opt_eq(cat(lit(str("#FIXED")), p_s()), av);
    lemma_assoc(lit(str("#FIXED")), p_s(), av);
    lemma_dd_form();
    lemma_av_sub();
    lemma_cat_sub(lit(str("#FIXED")), lit(str("#FIXED")), cat(p_s(), av), cat(p_s(), p_att_value()));
    lemma_cat_sub(p_s(), p_s(), av, p_att_value());
}

/// **`S DefaultDecl` from `j` with its references' names [4] `NCName`s**: given `S DefaultDecl`
/// on `t[j..p]`, whether `S default_decl_n(NCName)` holds on it. A quote starts the value, `#FIXED`
/// comes before it, and `#REQUIRED` and `#IMPLIED` have no names. At most `7 * (p - j) + 20` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn dd_names(t: &[u32], j: usize, p: usize) -> (r: (bool, Ghost<nat>))
    requires
        j <= p <= t@.len(),
        cat(p_s(), p_default_decl())(t@.subrange(j as int, p as int)),
    ensures
        r.0 == cat(p_s(), default_decl_n(ns_p_nc_name()))(t@.subrange(j as int, p as int)),
        r.1@ <= 7 * (p - j) + 20,
{
    let ghost av = att_value_in(names_of(ns_p_nc_name()));
    let ghost ddn = default_decl_n(ns_p_nc_name());
    let ghost fx = cat(lit(str("#FIXED")), cat(p_s(), p_att_value()));
    let ghost fxn = cat(lit(str("#FIXED")), cat(p_s(), av));
    proof {
        lemma_dd_n_form();
        lemma_dd_form();
        lemma_dd_words();
        lemma_dd_starts();
        lemma_av_sub();
        lemma_starts_sub(ddn, p_default_decl(), space());
        lemma_av_quote();
    }
    let (d, Ghost(c0)) = run_end(t, j, &is_space, Ghost(space()));
    proof {
        crate::decls::lemma_s_then(p_default_decl(), t@, j as int, d as int, p as int);
        crate::decls::lemma_s_then(ddn, t@, j as int, d as int, p as int);
        assert(d > j && d <= p && p_default_decl()(t@.subrange(d as int, p as int)));
        // What starts at `d`: a quote, or `#`.
        let y = t@.subrange(d as int, p as int);
        lemma_cat_lit(str("#FIXED"), cat(p_s(), p_att_value()), t@, d as int, p as int);
        lemma_cat_lit(str("#FIXED"), cat(p_s(), av), t@, d as int, p as int);
        if y.len() > 0 {
            assert(y[0] == t@[d as int]);
        }
        if d + 6 <= p {
            assert(t@.subrange(d as int, d + 6)[0] == t@[d as int]);
        }
    }
    if t[d] == 0x22 || t[d] == 0x27 {
        // Only the value starts with a quote.
        let (ok, Ghost(c1)) = av_names(t, d, p);
        return (ok, Ghost(c0 + c1 + 1));
    }
    let fix: [u32; 6] = [0x23, 0x46, 0x49, 0x58, 0x45, 0x44];
    proof {
        assert(fix@ =~= str("#FIXED"));
    }
    let (is_fix, Ghost(c1)) = has_at(t, d, fix.as_slice());
    if !is_fix {
        // `#REQUIRED` or `#IMPLIED`, the same in both.
        proof {
            if p_att_value()(t@.subrange(d as int, p as int)) {
                assert(t@.subrange(d as int, p as int)[0] == t@[d as int]);
            }
            assert(!av(t@.subrange(d as int, p as int)));
        }
        return (true, Ghost(c0 + c1 + 1));
    }
    let _n = t.len();
    proof {
        assert(d + 6 <= _n);
        let y = t@.subrange(d as int, p as int);
        // Neither `#REQUIRED` nor `#IMPLIED` starts with `#F`, nor does a value.
        if y.len() > 1 {
            assert(y[1] == t@[d + 1]);
            assert(t@.subrange(d as int, d + 6)[1] == t@[d + 1]);
        }
    }
    let f0 = d + 6;
    let (f, Ghost(c2)) = run_end(t, f0, &is_space, Ghost(space()));
    proof {
        lemma_starts_sub(av, p_att_value(), space());
        if f0 <= p {
            crate::decls::lemma_s_then(p_att_value(), t@, f0 as int, f as int, p as int);
            crate::decls::lemma_s_then(av, t@, f0 as int, f as int, p as int);
        }
        assert(f <= p);
    }
    let (ok, Ghost(c3)) = av_names(t, f, p);
    proof {
        assert(c0 + c1 + c2 + c3 + 1 <= 7 * (p - j) + 20) by (nonlinear_arith)
            requires c0 <= 2 * (d - j) + 1, c1 <= 7, c2 <= 2 * (f - f0) + 1, c3 <= 5 * (p - f) + 2, j <= d, d + 6 == f0,
                f0 <= f, f <= p;
    }
    (ok, Ghost(c0 + c1 + c2 + c3 + 1))
}

// --- Notation types ([58]) ----------------------------------------------------------------------

/// `S? ')'`, the end of [58]'s list.
pub open spec fn nt_end() -> Lang {
    cat(opt(p_s()), lit(str(")")))
}

/// [58] with the names `nc`: `'NOTATION' S '(' S? nc (S? '|' S? nc)* S? ')'`.
pub open spec fn nt_l(nc: Lang) -> Lang {
    cat(lit(str("NOTATION")), cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(nc, star_then(bar_l(nc), nt_end()))))))
}

/// `nt_l` is [58], with `Name` and with the names `nc`, and the second is part of the first.
pub proof fn lemma_nt_forms()
    ensures
        nt_l(p_name_grammar()) == p_notation_type(),
        nt_l(ns_p_nc_name()) == notation_type_n(ns_p_nc_name()),
        sub_lang(notation_type_n(ns_p_nc_name()), p_notation_type()),
{
    let nn = p_name_grammar();
    let nc = ns_p_nc_name();
    lemma_assoc(star(bar_l(nn)), opt(p_s()), lit(str(")")));
    lemma_assoc(star(bar_l(nc)), opt(p_s()), lit(str(")")));
    assert(star_then(bar_l(nn), nt_end()) == cat(star(notation_type_more()), cat(opt(p_s()), lit(str(")")))));
    assert(star_then(bar_l(nc), nt_end()) == cat(star(notation_type_more_n(nc)), cat(opt(p_s()), lit(str(")")))));
    lemma_name_subs();
    // The parts, one by one.
    assert(sub_lang(bar_l(nc), bar_l(nn))) by {
        lemma_cat_sub(opt(p_s()), opt(p_s()), nc, nn);
        lemma_cat_sub(lit(str("|")), lit(str("|")), cat(opt(p_s()), nc), cat(opt(p_s()), nn));
        lemma_cat_sub(opt(p_s()), opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), nc)), cat(lit(str("|")), cat(opt(p_s()), nn)));
    }
    assert(sub_lang(star(bar_l(nc)), star(bar_l(nn)))) by {
        assert forall|w: Seq<u32>| #[trigger] star(bar_l(nc))(w) implies star(bar_l(nn))(w) by {
            lemma_star_sub(bar_l(nc), bar_l(nn), w);
        }
    }
    lemma_cat_sub(star(bar_l(nc)), star(bar_l(nn)), nt_end(), nt_end());
    lemma_cat_sub(nc, nn, star_then(bar_l(nc), nt_end()), star_then(bar_l(nn), nt_end()));
    let x1 = cat(nc, star_then(bar_l(nc), nt_end()));
    let y1 = cat(nn, star_then(bar_l(nn), nt_end()));
    lemma_cat_sub(opt(p_s()), opt(p_s()), x1, y1);
    lemma_cat_sub(lit(str("(")), lit(str("(")), cat(opt(p_s()), x1), cat(opt(p_s()), y1));
    lemma_cat_sub(p_s(), p_s(), cat(lit(str("(")), cat(opt(p_s()), x1)), cat(lit(str("(")), cat(opt(p_s()), y1)));
    lemma_cat_sub(
        lit(str("NOTATION")),
        lit(str("NOTATION")),
        cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), x1))),
        cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), y1))),
    );
}

/// [58] with the names `nc` from `m1`, given the white space after `NOTATION` ending at `a`, the
/// white space after a `(` there ending at `b1`, and the name characters from `b1` ending at `n1`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_nt_at(nc: Lang, t: Seq<u32>, m1: int, a: int, b1: int, n1: int, j: int)
    requires
        crate::nsname::name_sub(nc),
        0 <= m1 <= j <= t.len(),
        m1 + 8 <= t.len(),
        ws_to(t, m1 + 8, a),
        a < t.len() && t[a] == 0x28 ==> ws_to(t, a + 1, b1) && crate::lex::longest_run(name_char(), t, b1, n1),
    ensures
        nt_l(nc)(t.subrange(m1, j)) == (t.subrange(m1, m1 + 8) == str("NOTATION") && a > m1 + 8 && a < t.len() && t[a]
            == 0x28 && n1 <= j && nc(t.subrange(b1, n1)) && star_then(bar_l(nc), nt_end())(t.subrange(n1, j))),
{
    reveal_strlit("NOTATION");
    reveal_strlit("(");
    reveal_strlit(")");
    reveal_strlit("|");
    assert(str("(") =~= seq![0x28u32]);
    assert(str(")") =~= seq![0x29u32]);
    assert(str("|") =~= seq![0x7Cu32]);
    lemma_s_class();
    crate::decls::lemma_name_class();
    let r = star_then(bar_l(nc), nt_end());
    let x = cat(lit(str("(")), cat(opt(p_s()), cat(nc, r)));
    lemma_cat_lit(str("NOTATION"), cat(p_s(), x), t, m1, j);
    lemma_lit_starts(str("("), cat(opt(p_s()), cat(nc, r)), space());
    if m1 + 8 <= j {
        crate::decls::lemma_s_then(x, t, m1 + 8, a, j);
        if a <= j {
            lemma_cat_lit(str("("), cat(opt(p_s()), cat(nc, r)), t, a, j);
            if a + 1 <= j {
                assert(t.subrange(a, a + 1)[0] == t[a]);
                if t[a] == 0x28 {
                    assert(t.subrange(a, a + 1) =~= str("("));
                    crate::nsname::lemma_name_sub_run(nc, r);
                    crate::decls::lemma_s_span(t, a + 1, b1);
                    lemma_cat_run(opt(p_s()), cat(nc, r), space(), t, a + 1, b1, j);
                    lemma_opt_s_lit_starts(str("|"), cat(opt(p_s()), nc), name_char());
                    lemma_close_lit_starts(str(")"), name_char());
                    lemma_star_then_starts(bar_l(nc), nt_end(), name_char());
                    assert(!name_char()(0x29)) by {
                        reveal(pruvo_xml_spec::names::p_name_char);
                        reveal(pruvo_xml_spec::names::p_name_start_char);
                    }
                    assert(!name_char()(0x7C)) by {
                        reveal(pruvo_xml_spec::names::p_name_char);
                        reveal(pruvo_xml_spec::names::p_name_start_char);
                    }
                    if b1 <= j {
                        lemma_cat_run(nc, r, name_char(), t, b1, n1, j);
                    }
                }
            }
        }
    }
}

/// **The notation type `t[m1..j]` with its names [4] `NCName`s** (`notation_type_n(NCName)`): the
/// first name after `(`, then the list (`bar_list`). At most `9 * (j - m1) + 10` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn nt_names(t: &[u32], m1: usize, j: usize) -> (r: (bool, Ghost<nat>))
    requires
        m1 <= j <= t@.len(),
        p_notation_type()(t@.subrange(m1 as int, j as int)),
    ensures
        r.0 == notation_type_n(ns_p_nc_name())(t@.subrange(m1 as int, j as int)),
        r.1@ <= 9 * (j - m1) + 10,
{
    let ghost nn = p_name_grammar();
    let ghost nc = ns_p_nc_name();
    proof {
        lemma_nt_forms();
        lemma_name_subs();
        crate::attlist::lemma_type_starts(t@, m1 as int, j as int);
    }
    let (a, Ghost(c0)) = run_end(t, m1 + 8, &is_space, Ghost(space()));
    if !(a < t.len() && t[a] == 0x28) {
        proof {
            lemma_nt_at(nn, t@, m1 as int, a as int, 0, 0, j as int);
        }
        return (false, Ghost(c0 + 1));
    }
    let (b1, Ghost(c1)) = run_end(t, a + 1, &is_space, Ghost(space()));
    let (n1, Ghost(c2)) = run_end(t, b1, &is_name_char, Ghost(name_char()));
    proof {
        lemma_nt_at(nn, t@, m1 as int, a as int, b1 as int, n1 as int, j as int);
        lemma_nt_at(nc, t@, m1 as int, a as int, b1 as int, n1 as int, j as int);
        reveal_strlit(")");
        assert(str(")") =~= seq![0x29u32]);
        assert(list_end(lit(str(")")))) by {
            assert forall|w: Seq<u32>| #[trigger] lit(str(")"))(w) implies w.len() >= 1 && !space()(w[0]) && w[0] != 0x7C
                && !name_char()(w[0]) by {
                assert(w == str(")"));
                assert(!name_char()(0x29)) by {
                    reveal(pruvo_xml_spec::names::p_name_char);
                    reveal(pruvo_xml_spec::names::p_name_start_char);
                }
            }
        }
        assert(nt_end() == cat(opt(p_s()), lit(str(")"))));
    }
    let (ok1, Ghost(c3)) = name_in(t, b1, n1, 2);
    let (ok2, Ghost(c4)) = bar_list(t, n1, j, 2, Ghost(lit(str(")"))));
    proof {
        assert(nl_of(2) == nc);
        assert(c0 + c1 + c2 + c3 + c4 + 1 <= 9 * (j - m1) + 10) by (nonlinear_arith)
            requires c0 <= 2 * (a - m1 - 8) + 1, c1 <= 2 * (b1 - a - 1) + 1, c2 <= 2 * (n1 - b1) + 1, c3 <= n1 - b1 + 3,
                c4 <= 6 * (j - n1) + 1, m1 + 8 <= a, a < b1 + 1, b1 <= n1, n1 <= j;
    }
    (ok1 && ok2, Ghost(c0 + c1 + c2 + c3 + c4 + 1))
}

// --- `AttType S DefaultDecl` --------------------------------------------------------------------------

/// `S DefaultDecl` with the names `NCName`.
pub open spec fn sd_n() -> Lang {
    cat(p_s(), default_decl_n(ns_p_nc_name()))
}

/// `AttType S DefaultDecl` with the names `NCName`.
pub open spec fn td_n() -> Lang {
    cat(att_type_n(ns_p_nc_name()), sd_n())
}

/// `td_n` as a choice of three, each part of `type_default`'s.
pub proof fn lemma_td_n_form()
    ensures
        td_n() == alt(
            cat(kw_type(), sd_n()),
            alt(cat(notation_type_n(ns_p_nc_name()), sd_n()), cat(p_enumeration(), sd_n())),
        ),
        sub_lang(sd_n(), s_default()),
        sub_lang(cat(kw_type(), sd_n()), cat(kw_type(), s_default())),
        sub_lang(cat(notation_type_n(ns_p_nc_name()), sd_n()), cat(p_notation_type(), s_default())),
        sub_lang(cat(p_enumeration(), sd_n()), cat(p_enumeration(), s_default())),
{
    let nc = ns_p_nc_name();
    assert(att_type_n(nc) =~= alt(kw_type(), alt(notation_type_n(nc), p_enumeration())));
    lemma_cat_alt_eq(kw_type(), alt(notation_type_n(nc), p_enumeration()), sd_n());
    lemma_cat_alt_eq(notation_type_n(nc), p_enumeration(), sd_n());
    lemma_dd_n_form();
    lemma_nt_forms();
    lemma_cat_sub(p_s(), p_s(), default_decl_n(nc), p_default_decl());
    lemma_cat_sub(kw_type(), kw_type(), sd_n(), s_default());
    lemma_cat_sub(notation_type_n(nc), p_notation_type(), sd_n(), s_default());
    lemma_cat_sub(p_enumeration(), p_enumeration(), sd_n(), s_default());
}

/// **`AttType S DefaultDecl` on `t[m1..p]` with its names [4] `NCName`s** (`td_n`): a `(` starts
/// an enumeration, a keyword type is a run of capitals, and anything else is a notation type
/// (`nt_names`); then the default (`dd_names`). At most `20 * (p - m1) + 150` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn td_names(t: &[u32], m1: usize, p: usize) -> (r: (bool, Ghost<nat>))
    requires
        m1 <= p <= t@.len(),
        type_default()(t@.subrange(m1 as int, p as int)),
    ensures
        r.0 == td_n()(t@.subrange(m1 as int, p as int)),
        r.1@ <= 20 * (p - m1) + 150,
{
    let ghost sd = s_default();
    let ghost nc = ns_p_nc_name();
    let ghost kd = cat(kw_type(), sd);
    let ghost nd = cat(p_notation_type(), sd);
    let ghost ed = cat(p_enumeration(), sd);
    let ghost kdn = cat(kw_type(), sd_n());
    let ghost ndn = cat(notation_type_n(nc), sd_n());
    let ghost edn = cat(p_enumeration(), sd_n());
    let ghost w = t@.subrange(m1 as int, p as int);
    proof {
        crate::attlist::lemma_type_default_form();
        lemma_td_n_form();
        crate::attlist::lemma_td_starts(t@, m1 as int);
        crate::attlist::lemma_list_forms();
        crate::attlist::lemma_kw_facts();
        lemma_nt_forms();
        lemma_dd_n_form();
        assert(kdn(w) ==> kd(w));
        assert(ndn(w) ==> nd(w));
        assert(edn(w) ==> ed(w));
        crate::attlist::lemma_type_words();
        if nd(w) {
            assert(t@.subrange(m1 as int, m1 + 8)[0] == t@[m1 as int]);
        }
    }
    if m1 < t.len() && t[m1] == 0x28 {
        let (re, Ghost(c0)) = crate::attlist::rec_paren_list(t, m1, false);
        let j = match re {
            Some(j) => j,
            None => {
                proof {
                    assert(!kd(w) && !nd(w));
                    let x = lemma_mid(p_enumeration(), sd, t@, m1 as int, p as int);
                }
                return (false, Ghost(c0 + 1));
            },
        };
        proof {
            assert(!kd(w) && !nd(w));
            lemma_end_split(p_enumeration(), p_enumeration(), sd, t@, m1 as int, j, p as int);
            lemma_end_split(p_enumeration(), p_enumeration(), sd_n(), t@, m1 as int, j, p as int);
        }
        let (ok, Ghost(c1)) = dd_names(t, j, p);
        return (ok, Ghost(c0 + c1 + 1));
    }
    let (ok, Ghost(c)) = td_word(t, m1, p);
    (ok, Ghost(c))
}

/// The forms of `AttType S DefaultDecl` from `m1` without `(` there, with the capitals from `m1`
/// ending at `r`: a keyword type when `t[m1..r]` is one, a notation type otherwise.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_word_forms(t: Seq<u32>, m1: int, r: int, p: int)
    requires
        0 <= m1 <= p <= t.len(),
        type_default()(t.subrange(m1, p)),
        !(m1 < t.len() && t[m1] == 0x28),
        crate::lex::longest_run(crate::attlist::upper(), t, m1, r),
    ensures
        kw_type()(t.subrange(m1, r)) ==> r <= p && s_default()(t.subrange(r, p)) && td_n()(t.subrange(m1, p)) == sd_n()(
            t.subrange(r, p),
        ),
        !kw_type()(t.subrange(m1, r)) ==> cat(p_notation_type(), s_default())(t.subrange(m1, p)) && td_n()(
            t.subrange(m1, p),
        ) == cat(notation_type_n(ns_p_nc_name()), sd_n())(t.subrange(m1, p)),
{
    let sd = s_default();
    let nc = ns_p_nc_name();
    let kd = cat(kw_type(), sd);
    let nd = cat(p_notation_type(), sd);
    let ed = cat(p_enumeration(), sd);
    let w = t.subrange(m1, p);
    crate::attlist::lemma_type_default_form();
    lemma_td_n_form();
    crate::attlist::lemma_td_starts(t, m1);
    crate::attlist::lemma_kw_facts();
    assert(cat(kw_type(), sd_n())(w) ==> kd(w));
    assert(cat(notation_type_n(nc), sd_n())(w) ==> nd(w));
    assert(cat(p_enumeration(), sd_n())(w) ==> ed(w));
    lemma_s_class();
    assert forall|v: Seq<u32>| #[trigger] p_s()(v) implies v.len() >= 1 && !crate::attlist::upper()(v[0]) by {
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), v);
    }
    lemma_starts_cat(p_s(), p_default_decl(), crate::attlist::upper());
    lemma_starts_cat(p_s(), default_decl_n(nc), crate::attlist::upper());
    lemma_cat_run(kw_type(), sd, crate::attlist::upper(), t, m1, r, p);
    lemma_cat_run(kw_type(), sd_n(), crate::attlist::upper(), t, m1, r, p);
    assert(!ed(w));
    if kw_type()(t.subrange(m1, r)) {
        lemma_kw_not_nt(t, m1, r, p);
    }
}

/// A run of capitals that is a keyword type does not start a notation type.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_kw_not_nt(t: Seq<u32>, m1: int, r: int, p: int)
    requires
        0 <= m1 <= p <= t.len(),
        kw_type()(t.subrange(m1, r)),
        crate::lex::longest_run(crate::attlist::upper(), t, m1, r),
    ensures
        !cat(p_notation_type(), s_default())(t.subrange(m1, p)),
{
    crate::attlist::lemma_td_starts(t, m1);
    crate::attlist::lemma_kw_facts();
    crate::attlist::lemma_type_words();
    if cat(p_notation_type(), s_default())(t.subrange(m1, p)) {
        assert forall|q: int| m1 <= q < m1 + 8 implies crate::attlist::upper()(#[trigger] t[q]) by {
            assert(t.subrange(m1, m1 + 8)[q - m1] == t[q]);
        }
        if r < m1 + 8 {
            assert(crate::attlist::upper()(t[r]));
        }
        if r > m1 + 8 {
            assert(crate::attlist::upper()(t[m1 + 8]));
        }
        assert(t.subrange(m1, r) == str("NOTATION"));
    }
}

/// The capitals of a notation type are `NOTATION`.
proof fn lemma_nt_run(t: Seq<u32>, m1: int, r: int, j: int)
    requires
        0 <= m1 <= j <= t.len(),
        p_notation_type()(t.subrange(m1, j)),
        crate::lex::longest_run(crate::attlist::upper(), t, m1, r),
    ensures
        r == m1 + 8,
        r <= j,
{
    crate::attlist::lemma_type_starts(t, m1, j);
    crate::attlist::lemma_type_words();
    assert forall|q: int| m1 <= q < m1 + 8 implies crate::attlist::upper()(#[trigger] t[q]) by {
        assert(t.subrange(m1, m1 + 8)[q - m1] == t[q]);
    }
    if r < m1 + 8 {
        assert(crate::attlist::upper()(t[r]));
    }
}

/// `td_names` without `(` at `m1`: a keyword type is the run of capitals from `m1`; anything else
/// is a notation type.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn td_word(t: &[u32], m1: usize, p: usize) -> (r: (bool, Ghost<nat>))
    requires
        m1 <= p <= t@.len(),
        type_default()(t@.subrange(m1 as int, p as int)),
        !(m1 < t@.len() && t@[m1 as int] == 0x28),
    ensures
        r.0 == td_n()(t@.subrange(m1 as int, p as int)),
        r.1@ <= 20 * (p - m1) + 150,
{
    let (r, Ghost(c0)) = run_end(t, m1, &crate::attlist::is_upper, Ghost(crate::attlist::upper()));
    let (k_ok, Ghost(c1)) = crate::attlist::is_kw(t, m1, r);
    proof {
        lemma_word_forms(t@, m1 as int, r as int, p as int);
    }
    if k_ok {
        let (ok, Ghost(c2)) = dd_names(t, r, p);
        proof {
            assert(c0 + c1 + c2 + 1 <= 20 * (p - m1) + 150) by (nonlinear_arith)
                requires c0 <= 2 * (r - m1) + 1, c1 <= 90, c2 <= 7 * (p - r) + 20, m1 <= r, r <= p;
        }
        return (ok, Ghost(c0 + c1 + c2 + 1));
    }
    let (rn, Ghost(c2)) = crate::attlist::rec_notation_type(t, m1);
    let j = match rn {
        Some(j) => j,
        None => {
            proof {
                let x = lemma_mid(p_notation_type(), s_default(), t@, m1 as int, p as int);
            }
            return (false, Ghost(c0 + c1 + c2 + 1));
        },
    };
    proof {
        lemma_td_n_form();
        lemma_nt_forms();
        lemma_end_split(p_notation_type(), p_notation_type(), s_default(), t@, m1 as int, j, p as int);
        lemma_end_split(p_notation_type(), notation_type_n(ns_p_nc_name()), sd_n(), t@, m1 as int, j, p as int);
        lemma_nt_run(t@, m1 as int, r as int, j as int);
    }
    let (ok1, Ghost(c3)) = nt_names(t, m1, j);
    let (ok2, Ghost(c4)) = dd_names(t, j, p);
    proof {
        assert(c0 + c1 + c2 + c3 + c4 + 1 <= 20 * (p - m1) + 150) by (nonlinear_arith)
            requires c0 <= 2 * (r - m1) + 1, c1 <= 90, c2 <= 6 * (j - m1) + 20, c3 <= 9 * (j - m1) + 10,
                c4 <= 7 * (p - j) + 20, m1 <= j, j <= p, r <= j, m1 <= r;
    }
    (ok1 && ok2, Ghost(c0 + c1 + c2 + c3 + c4 + 1))
}

// --- AttDef ([53]) and AttlistDecl ([52]) --------------------------------------------------------

/// `AttType S DefaultDecl` with the names `nc`.
pub open spec fn td_l(nc: Lang) -> Lang {
    cat(att_type_n(nc), cat(p_s(), default_decl_n(nc)))
}

/// With `Name`, the productions with names are XML 1.0's; with the names of either mode, they are
/// parts of XML 1.0's.
pub proof fn lemma_att_forms(m: bool)
    ensures
        td_l(p_name_grammar()) == type_default(),
        td_l(ns_p_nc_name()) == td_n(),
        sub_lang(td_l(ncm(m)), type_default()),
        att_def_n(p_name_grammar(), p_name_grammar()) == p_att_def(),
        att_def_n(qm(m), ncm(m)) == cat(p_s(), cat(qm(m), cat(p_s(), td_l(ncm(m))))),
        sub_lang(att_def_n(qm(m), ncm(m)), p_att_def()),
        attlist_decl_n(p_name_grammar(), p_name_grammar()) == p_attlist_decl(),
        attlist_decl_n(qm(m), ncm(m)) == cat(
            lit(str("<!ATTLIST")),
            cat(p_s(), cat(qm(m), star_then(att_def_n(qm(m), ncm(m)), crate::decls::close_gt_l()))),
        ),
{
    lemma_reference_name();
    lemma_nt_forms();
    lemma_td_n_form();
    lemma_name_subs();
    let nn = p_name_grammar();
    assert(att_type_n(nn) =~= p_att_type());
    assert(default_decl_n(nn) == p_default_decl());
    assert(td_l(nn) == type_default());
    crate::attlist::lemma_type_default_form();
    assert(sub_lang(td_n(), type_default()));
    let q = qm(m);
    let tl = td_l(ncm(m));
    assert(sub_lang(q, nn));
    lemma_cat_sub(p_s(), p_s(), tl, type_default());
    lemma_cat_sub(q, nn, cat(p_s(), tl), cat(p_s(), type_default()));
    lemma_cat_sub(p_s(), p_s(), cat(q, cat(p_s(), tl)), cat(nn, cat(p_s(), type_default())));
}

/// **The attribute definition `t[k..p]` with the names of mode `m`** (`att_def_n(qm(m), ncm(m))`):
/// its name (`name_in`) and, without `m`, its type and default (`td_names`). At most
/// `25 * (p - k) + 160` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn ad_names(t: &[u32], k: usize, p: usize, m: bool) -> (r: (bool, Ghost<nat>))
    requires
        k <= p <= t@.len(),
        p_att_def()(t@.subrange(k as int, p as int)),
    ensures
        r.0 == att_def_n(qm(m), ncm(m))(t@.subrange(k as int, p as int)),
        r.1@ <= 25 * (p - k) + 160,
{
    let ghost nn = p_name_grammar();
    let ghost q = qm(m);
    let ghost tl = td_l(ncm(m));
    proof {
        lemma_att_forms(m);
        lemma_name_subs();
        crate::attlist::lemma_def_starts();
        lemma_starts_sub(tl, type_default(), space());
        crate::nsdecl::lemma_s_first(type_default());
        crate::nsdecl::lemma_s_first(tl);
        crate::nsname::lemma_name_sub_run(nn, cat(p_s(), type_default()));
        crate::nsname::lemma_name_sub_run(q, cat(p_s(), tl));
    }
    let (a1, Ghost(c0)) = run_end(t, k, &is_space, Ghost(space()));
    let (n1, Ghost(c1)) = run_end(t, a1, &is_name_char, Ghost(name_char()));
    proof {
        crate::nsdecl::lemma_s_then(cat(nn, cat(p_s(), type_default())), t@, k as int, a1 as int, p as int);
        crate::nsdecl::lemma_s_then(cat(q, cat(p_s(), tl)), t@, k as int, a1 as int, p as int);
        lemma_cat_run(nn, cat(p_s(), type_default()), name_char(), t@, a1 as int, n1 as int, p as int);
        lemma_cat_run(q, cat(p_s(), tl), name_char(), t@, a1 as int, n1 as int, p as int);
    }
    let (ok1, Ghost(c2)) = name_in(t, a1, n1, if m { 1 } else { 0 });
    proof {
        assert(nl_of(if m { 1u8 } else { 0u8 }) == q);
    }
    if !ok1 {
        return (false, Ghost(c0 + c1 + c2 + 1));
    }
    let (m2, Ghost(c3)) = run_end(t, n1, &is_space, Ghost(space()));
    proof {
        crate::nsdecl::lemma_s_then(type_default(), t@, n1 as int, m2 as int, p as int);
        crate::nsdecl::lemma_s_then(tl, t@, n1 as int, m2 as int, p as int);
    }
    if m {
        return (true, Ghost(c0 + c1 + c2 + c3 + 1));
    }
    let (ok2, Ghost(c4)) = td_names(t, m2, p);
    proof {
        assert(c0 + c1 + c2 + c3 + c4 + 1 <= 25 * (p - k) + 160) by (nonlinear_arith)
            requires c0 <= 2 * (a1 - k) + 1, c1 <= 2 * (n1 - a1) + 1, c2 <= n1 - a1 + 3, c3 <= 2 * (m2 - n1) + 1,
                c4 <= 20 * (p - m2) + 150, k <= a1, a1 <= n1, n1 <= m2, m2 <= p;
    }
    (ok2, Ghost(c0 + c1 + c2 + c3 + c4 + 1))
}

/// No definition from `k` has `>` after its white space.
proof fn lemma_defs_gt(m: bool, t: Seq<u32>, k: int, w: int, b: int)
    requires
        ws_to(t, k, w),
        k <= b <= t.len(),
        w < t.len() && t[w] == 0x3E,
        star_then(p_att_def(), crate::decls::close_gt_l())(t.subrange(k, b)),
    ensures
        star_then(att_def_n(qm(m), ncm(m)), crate::decls::close_gt_l())(t.subrange(k, b)),
{
    let cl = crate::decls::close_gt_l();
    let ad = p_att_def();
    let adx = att_def_n(qm(m), ncm(m));
    crate::elemdecl::lemma_star_then_unfold(ad, cl);
    crate::elemdecl::lemma_star_then_unfold(adx, cl);
    if cat(ad, star_then(ad, cl))(t.subrange(k, b)) {
        let x = lemma_mid(ad, star_then(ad, cl), t, k, b);
        lemma_def_not_gt(t, k, w, x);
    }
}

/// A definition does not have `>` after its white space.
proof fn lemma_def_not_gt(t: Seq<u32>, k: int, w: int, x: int)
    requires
        ws_to(t, k, w),
        w < t.len() && t[w] == 0x3E,
        k <= x <= t.len(),
    ensures
        !p_att_def()(t.subrange(k, x)),
{
    crate::attlist::lemma_def_starts();
    if p_att_def()(t.subrange(k, x)) {
        crate::nsdecl::lemma_s_then(cat(p_name_grammar(), cat(p_s(), type_default())), t, k, w, x);
        let z = lemma_mid(p_name_grammar(), cat(p_s(), type_default()), t, w, x);
        pruvo_xml_spec::interp::names::lemma_name_grammar(t.subrange(w, z));
        assert(t.subrange(w, z)[0] == t[w]);
        assert(!pruvo_xml_spec::names::p_name_start_char(0x3E)) by {
            reveal(pruvo_xml_spec::names::p_name_start_char);
        }
    }
}

/// One round of `AttDef* S? '>'` from `k`, with the white space ending at `w` and no `>` there:
/// the definition from `k` ends at `p`, its one end as [53] (`rec_att_def`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_defs_at(m: bool, t: Seq<u32>, k: int, w: int, p: Option<usize>, b: int)
    requires
        ws_to(t, k, w),
        k <= b <= t.len(),
        !(w < t.len() && t[w] == 0x3E),
        one_end(p_att_def(), t, k, p),
        star_then(p_att_def(), crate::decls::close_gt_l())(t.subrange(k, b)),
    ensures
        p is Some,
        k < p->Some_0 <= b,
        p_att_def()(t.subrange(k, p->Some_0 as int)),
        star_then(p_att_def(), crate::decls::close_gt_l())(t.subrange(p->Some_0 as int, b)),
        star_then(att_def_n(qm(m), ncm(m)), crate::decls::close_gt_l())(t.subrange(k, b)) == (att_def_n(qm(m), ncm(m))(
            t.subrange(k, p->Some_0 as int),
        ) && star_then(att_def_n(qm(m), ncm(m)), crate::decls::close_gt_l())(t.subrange(p->Some_0 as int, b))),
{
    let cl = crate::decls::close_gt_l();
    let ad = p_att_def();
    let adx = att_def_n(qm(m), ncm(m));
    lemma_att_forms(m);
    crate::elemdecl::lemma_star_then_unfold(ad, cl);
    crate::elemdecl::lemma_star_then_unfold(adx, cl);
    crate::decls::lemma_close_gt_at(t, k, w, b);
    crate::attlist::lemma_def_starts();
    assert(cat(ad, star_then(ad, cl))(t.subrange(k, b)));
    let x = lemma_mid(ad, star_then(ad, cl), t, k, b);
    assert(ad(t.subrange(k, x)));
    let pp = p->Some_0;
    assert(x == pp);
    if k == pp {
        assert(t.subrange(k, k).len() == 0);
    }
    lemma_end_split(ad, adx, star_then(adx, cl), t, k, pp, b);
}

/// **The attribute-list declaration `t[a..b]` with the names of mode `m`**
/// (`attlist_decl_n(qm(m), ncm(m))`): its element name (`name_in`), then each definition
/// (`ad_names`), read in `t[..b]`. At most `400 * (b - a) + 60` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn attlist_names(t: &[u32], a: usize, b: usize, m: bool) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        p_attlist_decl()(t@.subrange(a as int, b as int)),
    ensures
        r.0 == attlist_decl_n(qm(m), ncm(m))(t@.subrange(a as int, b as int)),
        r.1@ <= 400 * (b - a) + 60,
{
    let u = slice_subrange(t, 0, b);
    let ghost h = str("<!ATTLIST");
    let ghost nn = p_name_grammar();
    let ghost q = qm(m);
    let ghost cl = crate::decls::close_gt_l();
    let ghost dn = star_then(p_att_def(), cl);
    let ghost dx = star_then(att_def_n(q, ncm(m)), cl);
    proof {
        assert(u@ =~= t@.subrange(0, b as int));
        assert(u@.subrange(a as int, b as int) =~= t@.subrange(a as int, b as int));
        lemma_att_forms(m);
        lemma_name_subs();
        crate::attlist::lemma_attlist_open();
        reveal_strlit("<!ATTLIST");
        assert(h.len() == 9);
        // Both rests start outside the name characters.
        crate::attlist::lemma_def_starts();
        crate::decls::lemma_starts_not_name();
        lemma_star_then_starts(p_att_def(), cl, name_char());
        crate::nsdecl::lemma_s_first(cat(q, cat(p_s(), td_l(ncm(m)))));
        lemma_star_then_starts(att_def_n(q, ncm(m)), cl, name_char());
    }
    let (s, n, Ghost(c0)) = head_name(u, a, 9);
    proof {
        lemma_hsn(h, nn, dn, u@, a as int, s as int, n as int, b as int);
        lemma_hsn(h, q, dx, u@, a as int, s as int, n as int, b as int);
    }
    let (ok0, Ghost(c1)) = name_in(u, s, n, if m { 1 } else { 0 });
    proof {
        assert(nl_of(if m { 1u8 } else { 0u8 }) == q);
    }
    let mut ok = ok0;
    let mut k = n;
    let ghost mut cost: nat = c0 + c1 + 1;
    loop
        invariant
            a < n <= k <= b,
            b == u@.len(),
            cl == crate::decls::close_gt_l(),
            dn == star_then(p_att_def(), cl),
            dx == star_then(att_def_n(qm(m), ncm(m)), cl),
            dn(u@.subrange(k as int, b as int)),
            attlist_decl_n(qm(m), ncm(m))(u@.subrange(a as int, b as int)) == (ok && dx(u@.subrange(k as int, b as int))),
            u@.subrange(a as int, b as int) == t@.subrange(a as int, b as int),
            cost <= 400 * (k - a) + 30,
        decreases b - k,
    {
        let (w, Ghost(c2)) = run_end(u, k, &is_space, Ghost(space()));
        let (rp, Ghost(c3)) = crate::attlist::rec_att_def(u, k);
        if w < u.len() && u[w] == 0x3E {
            proof {
                lemma_defs_gt(m, u@, k as int, w as int, b as int);
            }
            return (ok, Ghost(cost + c2 + c3 + 1));
        }
        proof {
            lemma_defs_at(m, u@, k as int, w as int, rp, b as int);
        }
        let p = match rp {
            Some(p) => p,
            None => {
                return (false, Ghost(cost + c2 + c3 + 1));
            },
        };
        let (okd, Ghost(c4)) = ad_names(u, k, p, m);
        ok = ok && okd;
        proof {
            assert(c2 + c3 + c4 + 1 <= 400 * (p - k)) by (nonlinear_arith)
                requires c2 <= 2 * (w - k) + 1, c3 <= 8 * (p - k) + 160, c4 <= 25 * (p - k) + 160, k < p, w <= p;
            cost = cost + c2 + c3 + c4 + 1;
        }
        k = p;
    }
}

} // verus!
