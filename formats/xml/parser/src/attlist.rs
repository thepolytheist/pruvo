//! Attribute-list declarations for the recognize stage (decision 0018, step 3c-2): [52]
//! `AttlistDecl` with [53] `AttDef`, [54]-[59] the attribute types and [60] `DefaultDecl`, each
//! read from a position with the one-end contract of `lex`.

#[cfg(verus_only)]
use crate::decls::{
    close_gt_l, lemma_close_gt_at, lemma_name_starts, lemma_name_then, lemma_s_then,
    lemma_starts_not_name, ws_to,
};
#[cfg(verus_only)]
use crate::decls::{lemma_name_class, lemma_s_class, lemma_s_span};
#[cfg(verus_only)]
use crate::element::all_in_class;
#[cfg(verus_only)]
use crate::element::starts_outside;
use crate::lex::is_name_char;
#[cfg(verus_only)]
use crate::lex::longest_run;
#[cfg(verus_only)]
use crate::lex::{cost_ok, one_end};
use crate::lex::{has_at, rec_att_value, rec_name, run_end};
#[cfg(verus_only)]
use crate::seq::*;
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::*;
#[cfg(verus_only)]
use pruvo_xml_spec::common::p_nmtoken;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_att_value, p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
use pruvo_xml_spec::interp::names::is_name_start_char;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{anything, firsts, lemma_literals_det, quote_c};
#[cfg(verus_only)]
use pruvo_xml_spec::names::*;
use vstd::prelude::*;

verus! {

// --- DefaultDecl ([60]) -------------------------------------------------------------------------

/// The keywords of [60], as sequences.
pub proof fn lemma_dd_words()
    ensures
        str("#REQUIRED") == seq![0x23u32, 0x52, 0x45, 0x51, 0x55, 0x49, 0x52, 0x45, 0x44],
        str("#IMPLIED") == seq![0x23u32, 0x49, 0x4D, 0x50, 0x4C, 0x49, 0x45, 0x44],
        str("#FIXED") == seq![0x23u32, 0x46, 0x49, 0x58, 0x45, 0x44],
{
    reveal_strlit("#REQUIRED");
    reveal_strlit("#IMPLIED");
    reveal_strlit("#FIXED");
    assert(str("#REQUIRED") =~= seq![0x23u32, 0x52, 0x45, 0x51, 0x55, 0x49, 0x52, 0x45, 0x44]);
    assert(str("#IMPLIED") =~= seq![0x23u32, 0x49, 0x4D, 0x50, 0x4C, 0x49, 0x45, 0x44]);
    assert(str("#FIXED") =~= seq![0x23u32, 0x46, 0x49, 0x58, 0x45, 0x44]);
}

/// [60] as a choice of four: `#REQUIRED`, `#IMPLIED`, `AttValue`, `#FIXED S AttValue`.
pub proof fn lemma_dd_form()
    ensures
        p_default_decl() == alt(
            lit(str("#REQUIRED")),
            alt(lit(str("#IMPLIED")), alt(p_att_value(), cat(lit(str("#FIXED")), cat(p_s(), p_att_value())))),
        ),
{
    lemma_cat_opt_eq(cat(lit(str("#FIXED")), p_s()), p_att_value());
    lemma_assoc(lit(str("#FIXED")), p_s(), p_att_value());
}

/// [60] starts with `#` or a quote, so not with white space.
pub proof fn lemma_dd_starts()
    ensures
        starts_outside(p_default_decl(), space()),
{
    lemma_dd_words();
    lemma_dd_form();
    lemma_literals_det(anything());
    assert forall|w: Seq<u32>| #[trigger] p_default_decl()(w) implies w.len() >= 1 && !space()(w[0]) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        lemma_cat_lit(str("#FIXED"), cat(p_s(), p_att_value()), w, 0, w.len() as int);
        if cat(lit(str("#FIXED")), cat(p_s(), p_att_value()))(w) {
            assert(w.subrange(0, 6)[0] == w[0]);
        }
    }
}

/// Production [60] `DefaultDecl` from `p`.
#[verifier::spinoff_prover]
pub fn rec_default_decl(t: &[u32], p: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        p <= t@.len(),
    ensures
        one_end(p_default_decl(), t@, p as int, r.0),
        cost_ok(r.0, r.1@, t@, p as int, 7, 30),
{
    let req: [u32; 9] = [0x23, 0x52, 0x45, 0x51, 0x55, 0x49, 0x52, 0x45, 0x44];
    let imp: [u32; 8] = [0x23, 0x49, 0x4D, 0x50, 0x4C, 0x49, 0x45, 0x44];
    let fix: [u32; 6] = [0x23, 0x46, 0x49, 0x58, 0x45, 0x44];
    let ghost fx = cat(lit(str("#FIXED")), cat(p_s(), p_att_value()));
    proof {
        lemma_dd_words();
        lemma_dd_form();
        lemma_literals_det(anything());
        assert(req@ =~= str("#REQUIRED"));
        assert(imp@ =~= str("#IMPLIED"));
        assert(fix@ =~= str("#FIXED"));
    }
    if p < t.len() && (t[p] == 0x22 || t[p] == 0x27) {
        let (rv, Ghost(c0)) = rec_att_value(t, p);
        proof {
            assert forall|e: int| p <= e <= t@.len() implies #[trigger] p_default_decl()(t@.subrange(p as int, e))
                == p_att_value()(t@.subrange(p as int, e)) by {
                let y = t@.subrange(p as int, e);
                if y.len() > 0 {
                    assert(y[0] == t@[p as int]);
                }
                lemma_cat_lit(str("#FIXED"), cat(p_s(), p_att_value()), t@, p as int, e);
                if p + 6 <= e {
                    assert(t@.subrange(p as int, p + 6)[0] == t@[p as int]);
                }
            }
        }
        return (rv, Ghost(c0 + 1));
    }
    let (is_req, Ghost(c1)) = has_at(t, p, req.as_slice());
    if is_req {
        proof {
            assert forall|e: int| p <= e <= t@.len() implies #[trigger] p_default_decl()(t@.subrange(p as int, e))
                == (e == p + 9) by {
                let y = t@.subrange(p as int, e);
                assert(t@.subrange(p as int, p + 9)[0] == t@[p as int]);
                assert(t@.subrange(p as int, p + 9)[1] == t@[p + 1]);
                if y.len() > 1 {
                    assert(y[0] == t@[p as int]);
                    assert(y[1] == t@[p + 1]);
                }
                if e == p + 9 {
                    assert(y =~= str("#REQUIRED"));
                }
                lemma_cat_lit(str("#FIXED"), cat(p_s(), p_att_value()), t@, p as int, e);
                if p + 6 <= e {
                    assert(t@.subrange(p as int, p + 6)[1] == t@[p + 1]);
                }
            }
        }
        return (Some(p + 9), Ghost(c1 + 1));
    }
    let (is_imp, Ghost(c2)) = has_at(t, p, imp.as_slice());
    if is_imp {
        proof {
            assert forall|e: int| p <= e <= t@.len() implies #[trigger] p_default_decl()(t@.subrange(p as int, e))
                == (e == p + 8) by {
                let y = t@.subrange(p as int, e);
                assert(t@.subrange(p as int, p + 8)[0] == t@[p as int]);
                assert(t@.subrange(p as int, p + 8)[1] == t@[p + 1]);
                if y.len() > 1 {
                    assert(y[0] == t@[p as int]);
                    assert(y[1] == t@[p + 1]);
                }
                if e == p + 8 {
                    assert(y =~= str("#IMPLIED"));
                }
                lemma_cat_lit(str("#FIXED"), cat(p_s(), p_att_value()), t@, p as int, e);
                if p + 6 <= e {
                    assert(t@.subrange(p as int, p + 6)[1] == t@[p + 1]);
                }
            }
        }
        return (Some(p + 8), Ghost(c1 + c2 + 1));
    }
    let (is_fix, Ghost(c3)) = has_at(t, p, fix.as_slice());
    if !is_fix {
        proof {
            assert forall|e: int| p <= e <= t@.len() implies !#[trigger] p_default_decl()(t@.subrange(p as int, e)) by {
                let y = t@.subrange(p as int, e);
                if y.len() > 0 {
                    assert(y[0] == t@[p as int]);
                }
                lemma_cat_lit(str("#FIXED"), cat(p_s(), p_att_value()), t@, p as int, e);
            }
        }
        return (None, Ghost(c1 + c2 + c3 + 1));
    }
    let _n = t.len();
    proof {
        assert(p + 6 <= _n);
    }
    let k = p + 6;
    let (a, Ghost(c4)) = run_end(t, k, &is_space, Ghost(space()));
    let (rv, Ghost(c5)) = if a == k {
        (None, Ghost(0nat))
    } else {
        rec_att_value(t, a)
    };
    proof {
        assert(starts_outside(p_att_value(), space())) by {
            assert forall|w: Seq<u32>| #[trigger] p_att_value()(w) implies w.len() >= 1 && !space()(w[0]) by {
            }
        }
        assert forall|e: int| p <= e <= t@.len() implies #[trigger] p_default_decl()(t@.subrange(p as int, e)) == (
        match rv {
            Some(j) => e == j,
            None => false,
        }) by {
            let y = t@.subrange(p as int, e);
            assert(t@.subrange(p as int, p + 6)[0] == t@[p as int]);
            assert(t@.subrange(p as int, p + 6)[1] == t@[p + 1]);
            if y.len() > 1 {
                assert(y[0] == t@[p as int]);
                assert(y[1] == t@[p + 1]);
            }
            lemma_cat_lit(str("#FIXED"), cat(p_s(), p_att_value()), t@, p as int, e);
            if k <= e {
                lemma_s_then(p_att_value(), t@, k as int, a as int, e);
            }
        }
        if let Some(j) = rv {
            assert(p_default_decl()(t@.subrange(p as int, j as int)));
        }
    }
    (rv, Ghost(c1 + c2 + c3 + c4 + c5 + 1))
}

/// `S DefaultDecl` from `j`.
pub fn rec_s_default(t: &[u32], j: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        j <= t@.len(),
    ensures
        one_end(cat(p_s(), p_default_decl()), t@, j as int, r.0),
        cost_ok(r.0, r.1@, t@, j as int, 7, 32),
{
    let (a, Ghost(c0)) = run_end(t, j, &is_space, Ghost(space()));
    let (r, Ghost(c1)) = if a == j {
        (None, Ghost(0nat))
    } else {
        rec_default_decl(t, a)
    };
    proof {
        lemma_dd_starts();
        assert forall|e: int| j <= e <= t@.len() implies #[trigger] cat(p_s(), p_default_decl())(t@.subrange(j as int, e))
            == (match r {
            Some(f) => e == f,
            None => false,
        }) by {
            lemma_s_then(p_default_decl(), t@, j as int, a as int, e);
        }
        if let Some(f) = r {
            lemma_s_then(p_default_decl(), t@, j as int, a as int, f as int);
        }
    }
    (r, Ghost(c0 + c1))
}

// --- The parenthesized lists of [58] and [59] ------------------------------------------------------

/// The items of a list: names ([58]) or name tokens ([59]).
pub open spec fn item(names: bool) -> Lang {
    if names {
        p_name_grammar()
    } else {
        p_nmtoken()
    }
}

/// `S? '|' S? item`.
pub open spec fn more(names: bool) -> Lang {
    cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), item(names))))
}

/// `S? ')'`.
pub open spec fn rparen() -> Lang {
    cat(opt(p_s()), lit(str(")")))
}

/// `(S? '|' S? item)* S? ')'`: the list after its first item.
pub open spec fn list_rest(names: bool) -> Lang {
    star_then(more(names), rparen())
}

/// `'(' S? item (S? '|' S? item)* S? ')'`.
pub open spec fn paren_list(names: bool) -> Lang {
    cat(lit(str("(")), cat(opt(p_s()), cat(item(names), list_rest(names))))
}

/// The punctuation of the lists, as sequences.
pub proof fn lemma_list_words()
    ensures
        str("(") == seq![0x28u32],
        str(")") == seq![0x29u32],
        str("|") == seq![0x7Cu32],
{
    reveal_strlit("(");
    reveal_strlit(")");
    reveal_strlit("|");
    assert(str("(") =~= seq![0x28u32]);
    assert(str(")") =~= seq![0x29u32]);
    assert(str("|") =~= seq![0x7Cu32]);
}

/// [59] and the list of [58] are `paren_list`.
pub proof fn lemma_list_forms()
    ensures
        p_enumeration() == paren_list(false),
        p_notation_type() == cat(lit(str("NOTATION")), cat(p_s(), paren_list(true))),
{
}

/// An item is name characters, starting with a name start character for a name.
pub open spec fn item_ok(t: Seq<u32>, b: int, n: int, names: bool) -> bool {
    n > b && (names ==> p_name_start_char(t[b]))
}

/// Items are runs of name characters, and the rest of a list starts outside them.
pub proof fn lemma_item_facts(names: bool)
    ensures
        all_in_class(item(names), name_char()),
        starts_outside(item(names), space()),
        starts_outside(list_rest(names), name_char()),
        starts_outside(cat(item(names), list_rest(names)), space()),
{
    lemma_name_class();
    lemma_list_words();
    assert forall|w: Seq<u32>, q: int| item(names)(w) && 0 <= q < w.len() implies name_char()(#[trigger] w[q]) by {
        lemma_name_grammar(w);
        lemma_plus_class(name_char(), w);
    }
    assert forall|w: Seq<u32>| #[trigger] item(names)(w) implies w.len() >= 1 && !space()(w[0]) by {
        lemma_name_grammar(w);
        lemma_plus_class(name_char(), w);
    }
    lemma_opt_s_lit_starts(str("|"), cat(opt(p_s()), item(names)), name_char());
    lemma_close_lit_starts(str(")"), name_char());
    lemma_star_then_starts(more(names), rparen(), name_char());
    lemma_starts_cat(item(names), list_rest(names), space());
}

/// An item from `b`, where the name characters from `b` run to `n`.
pub proof fn lemma_item_at(names: bool, t: Seq<u32>, b: int, n: int, p: int)
    requires
        0 <= b <= p <= t.len(),
        longest_run(name_char(), t, b, n),
    ensures
        item(names)(t.subrange(b, p)) ==> p <= n && item_ok(t, b, n, names),
        item_ok(t, b, n, names) ==> item(names)(t.subrange(b, n)),
{
    lemma_item_facts(names);
    let w = t.subrange(b, p);
    if item(names)(w) {
        if p > n {
            assert(w[n - b] == t[n]);
        }
        assert(w[0] == t[b]);
        lemma_name_grammar(w);
    }
    if item_ok(t, b, n, names) {
        let v = t.subrange(b, n);
        assert forall|q: int| 0 <= q < v.len() implies name_char()(#[trigger] v[q]) by {
            assert(v[q] == t[b + q]);
        }
        lemma_plus_class(name_char(), v);
        lemma_name_grammar(v);
        assert(v[0] == t[b]);
        assert forall|q: int| 1 <= q < v.len() implies #[trigger] p_name_char(v[q]) by {
            assert(name_char()(v[q]));
        }
    }
}

/// `S? '|' S? item` from `k`, with the white space ending at `a`: it needs `|` at `a`.
pub proof fn lemma_more_bar(names: bool, t: Seq<u32>, k: int, a: int, p: int)
    requires
        ws_to(t, k, a),
        k <= p <= t.len(),
        more(names)(t.subrange(k, p)),
    ensures
        a < p,
        t[a] == 0x7C,
{
    lemma_s_class();
    lemma_list_words();
    lemma_lit_starts(str("|"), cat(opt(p_s()), item(names)), space());
    lemma_cat_run(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), item(names))), space(), t, k, a, p);
    if a <= p {
        lemma_cat_lit(str("|"), cat(opt(p_s()), item(names)), t, a, p);
        assert(t.subrange(a, a + 1)[0] == t[a]);
    }
}

/// `S? '|' S? item` from `k`: white space to `a`, `|` at `a`, white space to `b`, then the item
/// from `b`.
pub proof fn lemma_more_at(names: bool, t: Seq<u32>, k: int, a: int, b: int, p: int)
    requires
        ws_to(t, k, a),
        a < t.len(),
        t[a] == 0x7C,
        ws_to(t, a + 1, b),
        k <= p <= t.len(),
    ensures
        more(names)(t.subrange(k, p)) == (b <= p && item(names)(t.subrange(b, p))),
{
    lemma_s_class();
    lemma_list_words();
    lemma_item_facts(names);
    lemma_lit_starts(str("|"), cat(opt(p_s()), item(names)), space());
    lemma_cat_run(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), item(names))), space(), t, k, a, p);
    lemma_s_span(t, k, a);
    if a <= p {
        lemma_cat_lit(str("|"), cat(opt(p_s()), item(names)), t, a, p);
    }
    if a + 1 <= p {
        assert(t.subrange(a, a + 1) =~= seq![0x7Cu32]);
        lemma_cat_run(opt(p_s()), item(names), space(), t, a + 1, b, p);
        lemma_s_span(t, a + 1, b);
    }
}

/// [58]'s and [59]'s list from `i`: `'(' S? item (S? '|' S? item)* S? ')'`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn rec_paren_list(t: &[u32], i: usize, names: bool) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(paren_list(names), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 6, 8),
{
    proof {
        lemma_list_words();
        lemma_item_facts(names);
        lemma_s_class();
    }
    if i >= t.len() || t[i] != 0x28 {
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] paren_list(names)(t@.subrange(i as int, e)) by {
                lemma_cat_lit(str("("), cat(opt(p_s()), cat(item(names), list_rest(names))), t@, i as int, e);
                if i + 1 <= e {
                    assert(t@.subrange(i as int, i + 1)[0] == t@[i as int]);
                }
            }
        }
        return (None, Ghost(1));
    }
    let (b, Ghost(c0)) = run_end(t, i + 1, &is_space, Ghost(space()));
    let (n, Ghost(c1)) = run_end(t, b, &is_name_char, Ghost(name_char()));
    proof {
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] paren_list(names)(t@.subrange(i as int, e)) == (n
            <= e && item_ok(t@, b as int, n as int, names) && list_rest(names)(t@.subrange(n as int, e))) by {
            lemma_cat_lit(str("("), cat(opt(p_s()), cat(item(names), list_rest(names))), t@, i as int, e);
            if i + 1 <= e {
                assert(t@.subrange(i as int, i + 1) =~= seq![0x28u32]);
                lemma_cat_run(opt(p_s()), cat(item(names), list_rest(names)), space(), t@, i + 1, b as int, e);
                lemma_s_span(t@, i + 1, b as int);
                if b <= e {
                    lemma_cat_run(item(names), list_rest(names), name_char(), t@, b as int, n as int, e);
                    lemma_item_at(names, t@, b as int, n as int, n as int);
                    if n <= e {
                        lemma_item_at(names, t@, b as int, n as int, n as int);
                    }
                }
            }
        }
    }
    if !(n > b && (!names || is_name_start_char(t[b]))) {
        return (None, Ghost(c0 + c1 + 2));
    }
    let mut k = n;
    let ghost mut cost: nat = c0 + c1 + 2;
    proof {
        lemma_star_start(more(names), rparen(), t@, n as int);
    }
    loop
        invariant
            i < n <= k <= t@.len(),
            item_ok(t@, b as int, n as int, names),
            star_inv(more(names), rparen(), t@, n as int, k as int),
            forall|e: int| i <= e <= t@.len() ==> #[trigger] paren_list(names)(t@.subrange(i as int, e)) == (n <= e
                && list_rest(names)(t@.subrange(n as int, e))),
            cost <= 6 * (k - i) + 2,
        decreases t@.len() - k,
    {
        let (a, Ghost(c2)) = run_end(t, k, &is_space, Ghost(space()));
        proof {
            lemma_list_words();
            lemma_item_facts(names);
            lemma_s_class();
            assert forall|e: int| k <= e <= t@.len() implies #[trigger] rparen()(t@.subrange(k as int, e)) == (e == a + 1
                && a < t@.len() && t@[a as int] == 0x29) by {
                lemma_close_lit_at(seq![0x29u32], t@, k as int, a as int, e);
                if e == a + 1 && a < t@.len() {
                    assert(t@.subrange(a as int, e)[0] == t@[a as int]);
                    if t@[a as int] == 0x29 {
                        assert(t@.subrange(a as int, e) =~= seq![0x29u32]);
                    }
                }
            }
        }
        if a < t.len() && t[a] == 0x29 {
            proof {
                assert forall|p: int| k <= p <= t@.len() implies !#[trigger] more(names)(t@.subrange(k as int, p)) by {
                    if more(names)(t@.subrange(k as int, p)) {
                        lemma_more_bar(names, t@, k as int, a as int, p);
                    }
                }
                lemma_star_close(more(names), rparen(), t@, n as int, k as int, Some((a + 1) as usize));
                lemma_one_end_from(paren_list(names), list_rest(names), t@, i as int, n as int, Some((a + 1) as usize));
            }
            return (Some(a + 1), Ghost(cost + c2 + 1));
        }
        if !(a < t.len() && t[a] == 0x7C) {
            proof {
                assert forall|p: int| k <= p <= t@.len() implies !#[trigger] more(names)(t@.subrange(k as int, p)) by {
                    if more(names)(t@.subrange(k as int, p)) {
                        lemma_more_bar(names, t@, k as int, a as int, p);
                    }
                }
                lemma_star_close(more(names), rparen(), t@, n as int, k as int, None);
                lemma_one_end_from(paren_list(names), list_rest(names), t@, i as int, n as int, None);
            }
            return (None, Ghost(cost + c2 + 2));
        }
        let (b2, Ghost(c3)) = run_end(t, a + 1, &is_space, Ghost(space()));
        let (n2, Ghost(c4)) = run_end(t, b2, &is_name_char, Ghost(name_char()));
        let ok = n2 > b2 && (!names || is_name_start_char(t[b2]));
        proof {
            assert forall|p: int| k <= p <= t@.len() implies #[trigger] more(names)(t@.subrange(k as int, p)) == (b2
                <= p && item(names)(t@.subrange(b2 as int, p))) by {
                lemma_more_at(names, t@, k as int, a as int, b2 as int, p);
            }
        }
        if !ok {
            proof {
                assert forall|p: int| k <= p <= t@.len() implies !#[trigger] more(names)(t@.subrange(k as int, p)) by {
                    if b2 <= p {
                        lemma_item_at(names, t@, b2 as int, n2 as int, p);
                    }
                }
                lemma_star_close(more(names), rparen(), t@, n as int, k as int, None);
                lemma_one_end_from(paren_list(names), list_rest(names), t@, i as int, n as int, None);
            }
            return (None, Ghost(cost + c2 + c3 + c4 + 3));
        }
        proof {
            lemma_item_at(names, t@, b2 as int, n2 as int, n2 as int);
            assert forall|p2: int, e: int|
                #![trigger more(names)(t@.subrange(k as int, p2)), list_rest(names)(t@.subrange(p2, e))]
                k < p2 <= e <= t@.len() && more(names)(t@.subrange(k as int, p2)) && list_rest(names)(t@.subrange(p2, e))
                implies p2 == n2 by {
                lemma_item_at(names, t@, b2 as int, n2 as int, p2);
                assert(t@.subrange(p2, e)[0] == t@[p2]);
                if p2 < n2 {
                    assert(name_char()(t@[p2]));
                }
            }
            assert(star_then(more(names), rparen()) == list_rest(names));
            lemma_star_advance(more(names), rparen(), t@, n as int, k as int, n2 as int);
        }
        k = n2;
        proof {
            cost = cost + c2 + c3 + c4 + 3;
        }
    }
}

// --- AttType ([54]-[57]) and `AttType S DefaultDecl` --------------------------------------------

/// Capital letters: the keywords of [55], [56] and [58] are made of them.
pub open spec fn upper() -> spec_fn(u32) -> bool {
    |x: u32| 0x41 <= x && x <= 0x5A
}

/// Whether `x` is a capital letter.
pub fn is_upper(x: u32) -> (r: bool)
    ensures
        r == upper()(x),
{
    0x41 <= x && x <= 0x5A
}

/// The keywords of [55], [56] and [58], as sequences.
pub proof fn lemma_type_words()
    ensures
        str("CDATA") == seq![0x43u32, 0x44, 0x41, 0x54, 0x41],
        str("ID") == seq![0x49u32, 0x44],
        str("IDREF") == seq![0x49u32, 0x44, 0x52, 0x45, 0x46],
        str("IDREFS") == seq![0x49u32, 0x44, 0x52, 0x45, 0x46, 0x53],
        str("ENTITY") == seq![0x45u32, 0x4E, 0x54, 0x49, 0x54, 0x59],
        str("ENTITIES") == seq![0x45u32, 0x4E, 0x54, 0x49, 0x54, 0x49, 0x45, 0x53],
        str("NMTOKEN") == seq![0x4Eu32, 0x4D, 0x54, 0x4F, 0x4B, 0x45, 0x4E],
        str("NMTOKENS") == seq![0x4Eu32, 0x4D, 0x54, 0x4F, 0x4B, 0x45, 0x4E, 0x53],
        str("NOTATION") == seq![0x4Eu32, 0x4F, 0x54, 0x41, 0x54, 0x49, 0x4F, 0x4E],
{
    reveal_strlit("CDATA");
    reveal_strlit("ID");
    reveal_strlit("IDREF");
    reveal_strlit("IDREFS");
    reveal_strlit("ENTITY");
    reveal_strlit("ENTITIES");
    reveal_strlit("NMTOKEN");
    reveal_strlit("NMTOKENS");
    reveal_strlit("NOTATION");
    assert(str("CDATA") =~= seq![0x43u32, 0x44, 0x41, 0x54, 0x41]);
    assert(str("ID") =~= seq![0x49u32, 0x44]);
    assert(str("IDREF") =~= seq![0x49u32, 0x44, 0x52, 0x45, 0x46]);
    assert(str("IDREFS") =~= seq![0x49u32, 0x44, 0x52, 0x45, 0x46, 0x53]);
    assert(str("ENTITY") =~= seq![0x45u32, 0x4E, 0x54, 0x49, 0x54, 0x59]);
    assert(str("ENTITIES") =~= seq![0x45u32, 0x4E, 0x54, 0x49, 0x54, 0x49, 0x45, 0x53]);
    assert(str("NMTOKEN") =~= seq![0x4Eu32, 0x4D, 0x54, 0x4F, 0x4B, 0x45, 0x4E]);
    assert(str("NMTOKENS") =~= seq![0x4Eu32, 0x4D, 0x54, 0x4F, 0x4B, 0x45, 0x4E, 0x53]);
    assert(str("NOTATION") =~= seq![0x4Eu32, 0x4F, 0x54, 0x41, 0x54, 0x49, 0x4F, 0x4E]);
}

/// The keyword types, [55] and [56].
pub open spec fn kw_type() -> Lang {
    alt(p_string_type(), p_tokenized_type())
}

/// `S DefaultDecl`, what follows a type.
pub open spec fn s_default() -> Lang {
    cat(p_s(), p_default_decl())
}

/// `AttType S DefaultDecl`.
pub open spec fn type_default() -> Lang {
    cat(p_att_type(), s_default())
}

/// The keyword types are runs of capitals, and `NOTATION` is not one of them.
pub proof fn lemma_kw_facts()
    ensures
        all_in_class(kw_type(), upper()),
        forall|w: Seq<u32>| #[trigger] kw_type()(w) ==> w.len() >= 1,
        !kw_type()(str("NOTATION")),
        forall|x: u32| #[trigger] space()(x) ==> !upper()(x),
{
    lemma_type_words();
}

/// `AttType S DefaultDecl` as a choice of three.
pub proof fn lemma_type_default_form()
    ensures
        type_default() == alt(
            cat(kw_type(), s_default()),
            alt(cat(p_notation_type(), s_default()), cat(p_enumeration(), s_default())),
        ),
{
    assert(p_att_type() =~= alt(kw_type(), p_enumerated_type()));
    lemma_cat_alt_eq(kw_type(), p_enumerated_type(), s_default());
    lemma_cat_alt_eq(p_notation_type(), p_enumeration(), s_default());
}

/// [54] starts with a capital or `(`, so not with white space; [58] starts with `NOTATION` and
/// white space.
pub proof fn lemma_type_starts(t: Seq<u32>, b: int, e: int)
    requires
        0 <= b <= e <= t.len(),
    ensures
        starts_outside(p_att_type(), space()),
        p_notation_type()(t.subrange(b, e)) ==> b + 8 < e && t.subrange(b, b + 8) == str("NOTATION") && space()(
            t[b + 8],
        ),
        kw_type()(t.subrange(b, e)) ==> b < e && upper()(t[b]),
        p_enumeration()(t.subrange(b, e)) ==> b < e && t[b] == 0x28,
{
    lemma_type_words();
    lemma_list_words();
    lemma_kw_facts();
    lemma_list_forms();
    assert forall|w: Seq<u32>| #[trigger] p_att_type()(w) implies w.len() >= 1 && !space()(w[0]) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        lemma_cat_lit(str("NOTATION"), cat(p_s(), paren_list(true)), w, 0, w.len() as int);
        lemma_cat_lit(str("("), cat(opt(p_s()), cat(item(false), list_rest(false))), w, 0, w.len() as int);
        if kw_type()(w) {
            assert(upper()(w[0]));
        }
        if p_notation_type()(w) {
            assert(w.subrange(0, 8)[0] == w[0]);
        }
        if p_enumeration()(w) {
            assert(w.subrange(0, 1)[0] == w[0]);
        }
    }
    let y = t.subrange(b, e);
    lemma_cat_lit(str("NOTATION"), cat(p_s(), paren_list(true)), t, b, e);
    if p_notation_type()(y) {
        let q = lemma_mid(p_s(), paren_list(true), t, b + 8, e);
        lemma_plus_class(space(), t.subrange(b + 8, q));
        assert(t.subrange(b + 8, q)[0] == t[b + 8]);
    }
    if kw_type()(y) {
        assert(y[0] == t[b]);
    }
    lemma_cat_lit(str("("), cat(opt(p_s()), cat(item(false), list_rest(false))), t, b, e);
    if p_enumeration()(y) {
        assert(t.subrange(b, b + 1)[0] == t[b]);
    }
}

/// `t[b..r] == u`.
fn eq_at(t: &[u32], b: usize, r: usize, u: &[u32]) -> (res: (bool, Ghost<nat>))
    requires
        b <= r <= t@.len(),
    ensures
        res.0 == (t@.subrange(b as int, r as int) == u@),
        res.1@ <= u@.len() + 2,
{
    if r - b != u.len() {
        proof {
            assert(t@.subrange(b as int, r as int).len() != u@.len());
        }
        return (false, Ghost(1));
    }
    let (h, Ghost(c)) = has_at(t, b, u);
    (h, Ghost(c + 1))
}

/// `t[b..r]` is one of the keyword types.
pub fn is_kw(t: &[u32], b: usize, r: usize) -> (res: (bool, Ghost<nat>))
    requires
        b <= r <= t@.len(),
    ensures
        res.0 == kw_type()(t@.subrange(b as int, r as int)),
        res.1@ <= 90,
{
    let w1: [u32; 5] = [0x43, 0x44, 0x41, 0x54, 0x41];
    let w2: [u32; 2] = [0x49, 0x44];
    let w3: [u32; 5] = [0x49, 0x44, 0x52, 0x45, 0x46];
    let w4: [u32; 6] = [0x49, 0x44, 0x52, 0x45, 0x46, 0x53];
    let w5: [u32; 6] = [0x45, 0x4E, 0x54, 0x49, 0x54, 0x59];
    let w6: [u32; 8] = [0x45, 0x4E, 0x54, 0x49, 0x54, 0x49, 0x45, 0x53];
    let w7: [u32; 7] = [0x4E, 0x4D, 0x54, 0x4F, 0x4B, 0x45, 0x4E];
    let w8: [u32; 8] = [0x4E, 0x4D, 0x54, 0x4F, 0x4B, 0x45, 0x4E, 0x53];
    proof {
        lemma_type_words();
        assert(w1@ =~= str("CDATA"));
        assert(w2@ =~= str("ID"));
        assert(w3@ =~= str("IDREF"));
        assert(w4@ =~= str("IDREFS"));
        assert(w5@ =~= str("ENTITY"));
        assert(w6@ =~= str("ENTITIES"));
        assert(w7@ =~= str("NMTOKEN"));
        assert(w8@ =~= str("NMTOKENS"));
    }
    let (a1, Ghost(c1)) = eq_at(t, b, r, w1.as_slice());
    let (a2, Ghost(c2)) = eq_at(t, b, r, w2.as_slice());
    let (a3, Ghost(c3)) = eq_at(t, b, r, w3.as_slice());
    let (a4, Ghost(c4)) = eq_at(t, b, r, w4.as_slice());
    let (a5, Ghost(c5)) = eq_at(t, b, r, w5.as_slice());
    let (a6, Ghost(c6)) = eq_at(t, b, r, w6.as_slice());
    let (a7, Ghost(c7)) = eq_at(t, b, r, w7.as_slice());
    let (a8, Ghost(c8)) = eq_at(t, b, r, w8.as_slice());
    (a1 || a2 || a3 || a4 || a5 || a6 || a7 || a8, Ghost(c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8))
}

/// [58] `NotationType` from `b`.
pub fn rec_notation_type(t: &[u32], b: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        b <= t@.len(),
    ensures
        one_end(p_notation_type(), t@, b as int, r.0),
        cost_ok(r.0, r.1@, t@, b as int, 6, 20),
{
    let kw: [u32; 8] = [0x4E, 0x4F, 0x54, 0x41, 0x54, 0x49, 0x4F, 0x4E];
    proof {
        lemma_type_words();
        lemma_list_words();
        lemma_list_forms();
        assert(kw@ =~= str("NOTATION"));
        lemma_lit_starts(str("("), cat(opt(p_s()), cat(item(true), list_rest(true))), space());
    }
    let (h, Ghost(c0)) = has_at(t, b, kw.as_slice());
    if !h {
        proof {
            assert forall|e: int| b <= e <= t@.len() implies !#[trigger] p_notation_type()(t@.subrange(b as int, e)) by {
                lemma_cat_lit(str("NOTATION"), cat(p_s(), paren_list(true)), t@, b as int, e);
            }
        }
        return (None, Ghost(c0));
    }
    let _n = t.len();
    proof {
        assert(b + 8 <= _n);
    }
    let k = b + 8;
    let (a, Ghost(c1)) = run_end(t, k, &is_space, Ghost(space()));
    let (r, Ghost(c2)) = if a == k {
        (None, Ghost(0nat))
    } else {
        rec_paren_list(t, a, true)
    };
    proof {
        assert forall|e: int| b <= e <= t@.len() implies #[trigger] p_notation_type()(t@.subrange(b as int, e)) == (match r {
            Some(f) => e == f,
            None => false,
        }) by {
            lemma_cat_lit(str("NOTATION"), cat(p_s(), paren_list(true)), t@, b as int, e);
            if k <= e {
                lemma_s_then(paren_list(true), t@, k as int, a as int, e);
            }
        }
        if let Some(f) = r {
            assert(p_notation_type()(t@.subrange(b as int, f as int)));
        }
    }
    (r, Ghost(c0 + c1 + c2))
}

/// Where each of the three forms of `AttType S DefaultDecl` can start.
pub proof fn lemma_td_starts(t: Seq<u32>, b: int)
    requires
        0 <= b <= t.len(),
    ensures
        forall|e: int| b <= e <= t.len() && #[trigger] cat(kw_type(), s_default())(t.subrange(b, e)) ==> b < e && upper()(
            t[b],
        ),
        forall|e: int| b <= e <= t.len() && #[trigger] cat(p_notation_type(), s_default())(t.subrange(b, e)) ==> b + 8
            < e && t.subrange(b, b + 8) == str("NOTATION") && space()(t[b + 8]),
        forall|e: int| b <= e <= t.len() && #[trigger] cat(p_enumeration(), s_default())(t.subrange(b, e)) ==> b < e
            && t[b] == 0x28,
{
    assert forall|e: int| b <= e <= t.len() && #[trigger] cat(kw_type(), s_default())(t.subrange(b, e)) implies b < e
        && upper()(t[b]) by {
        let q = lemma_mid(kw_type(), s_default(), t, b, e);
        lemma_type_starts(t, b, q);
    }
    assert forall|e: int| b <= e <= t.len() && #[trigger] cat(p_notation_type(), s_default())(t.subrange(b, e)) implies b
        + 8 < e && t.subrange(b, b + 8) == str("NOTATION") && space()(t[b + 8]) by {
        let q = lemma_mid(p_notation_type(), s_default(), t, b, e);
        lemma_type_starts(t, b, q);
    }
    assert forall|e: int| b <= e <= t.len() && #[trigger] cat(p_enumeration(), s_default())(t.subrange(b, e)) implies b
        < e && t[b] == 0x28 by {
        let q = lemma_mid(p_enumeration(), s_default(), t, b, e);
        lemma_type_starts(t, b, q);
    }
}

/// `AttType S DefaultDecl` from `b`, where no `(` is at `b`: the run of capitals from `b` is a
/// keyword type, or else it must be `NOTATION`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
fn rec_word_type(t: &[u32], b: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        b <= t@.len(),
        !(b < t@.len() && t@[b as int] == 0x28),
    ensures
        one_end(type_default(), t@, b as int, r.0),
        cost_ok(r.0, r.1@, t@, b as int, 8, 145),
{
    let ghost kd = cat(kw_type(), s_default());
    let ghost nd = cat(p_notation_type(), s_default());
    let ghost ed = cat(p_enumeration(), s_default());
    proof {
        lemma_type_default_form();
        lemma_kw_facts();
        lemma_td_starts(t@, b as int);
    }
    let (r, Ghost(c0)) = run_end(t, b, &is_upper, Ghost(upper()));
    let (k_ok, Ghost(c1)) = is_kw(t, b, r);
    proof {
        lemma_s_class();
        assert forall|w: Seq<u32>| #[trigger] p_s()(w) implies w.len() >= 1 && !upper()(w[0]) by {
            lemma_plus_class(space(), w);
        }
        lemma_starts_cat(p_s(), p_default_decl(), upper());
        assert forall|e: int| b <= e <= t@.len() implies #[trigger] kd(t@.subrange(b as int, e)) == (r <= e && k_ok
            && s_default()(t@.subrange(r as int, e))) by {
            lemma_cat_run(kw_type(), s_default(), upper(), t@, b as int, r as int, e);
        }
        assert forall|e: int| b <= e <= t@.len() implies !#[trigger] ed(t@.subrange(b as int, e)) by {
        }
    }
    if k_ok {
        let (rf, Ghost(c2)) = rec_s_default(t, r);
        proof {
            lemma_type_words();
            assert forall|e: int| b <= e <= t@.len() implies !#[trigger] nd(t@.subrange(b as int, e)) by {
                if nd(t@.subrange(b as int, e)) {
                    assert forall|q: int| b <= q < b + 8 implies upper()(#[trigger] t@[q]) by {
                        assert(t@.subrange(b as int, b + 8)[q - b] == t@[q]);
                    }
                    if r < b + 8 {
                        assert(upper()(t@[r as int]));
                    }
                    if r > b + 8 {
                        assert(upper()(t@[b + 8]));
                    }
                    assert(t@.subrange(b as int, r as int) == str("NOTATION"));
                }
            }
            lemma_one_end_from(kd, s_default(), t@, b as int, r as int, rf);
            lemma_alt_ends(nd, ed, t@, b as int, None, None);
            lemma_alt_ends(kd, alt(nd, ed), t@, b as int, rf, None);
        }
        return (rf, Ghost(c0 + c1 + c2 + 1));
    }
    let (rn, Ghost(c2)) = rec_notation_type(t, b);
    let (rf, Ghost(c3)) = match rn {
        Some(j) => rec_s_default(t, j),
        None => (None, Ghost(0nat)),
    };
    proof {
        if let Some(j) = rn {
            // The run of capitals is `NOTATION`, which ends before the white space after it.
            lemma_type_starts(t@, b as int, j as int);
            lemma_type_words();
            assert forall|q: int| b <= q < b + 8 implies upper()(#[trigger] t@[q]) by {
                assert(t@.subrange(b as int, b + 8)[q - b] == t@[q]);
            }
            if r < b + 8 {
                assert(upper()(t@[r as int]));
            }
            assert(r <= j);
        }
        lemma_cat_ends(p_notation_type(), s_default(), t@, b as int, rn, rf);
        lemma_alt_ends(nd, ed, t@, b as int, rf, None);
        lemma_alt_ends(kd, alt(nd, ed), t@, b as int, None, rf);
    }
    (rf, Ghost(c0 + c1 + c2 + c3 + 1))
}

/// `AttType S DefaultDecl` from `b`: a `(` starts an enumeration; anything else a keyword type or
/// [58].
#[verifier::spinoff_prover]
pub fn rec_type_default(t: &[u32], b: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        b <= t@.len(),
    ensures
        one_end(type_default(), t@, b as int, r.0),
        cost_ok(r.0, r.1@, t@, b as int, 8, 146),
{
    if !(b < t.len() && t[b] == 0x28) {
        let (r, Ghost(c)) = rec_word_type(t, b);
        return (r, Ghost(c + 1));
    }
    let ghost kd = cat(kw_type(), s_default());
    let ghost nd = cat(p_notation_type(), s_default());
    let ghost ed = cat(p_enumeration(), s_default());
    proof {
        lemma_type_default_form();
        lemma_list_forms();
        lemma_kw_facts();
        lemma_td_starts(t@, b as int);
    }
    let (re, Ghost(c0)) = rec_paren_list(t, b, false);
    let (rf, Ghost(c1)) = match re {
        Some(j) => rec_s_default(t, j),
        None => (None, Ghost(0nat)),
    };
    proof {
        lemma_cat_ends(p_enumeration(), s_default(), t@, b as int, re, rf);
        lemma_type_words();
        assert forall|e: int| b <= e <= t@.len() implies !#[trigger] kd(t@.subrange(b as int, e)) && !nd(
            t@.subrange(b as int, e),
        ) by {
            if nd(t@.subrange(b as int, e)) {
                assert(t@.subrange(b as int, b + 8)[0] == t@[b as int]);
            }
        }
        lemma_alt_ends(nd, ed, t@, b as int, None, rf);
        lemma_alt_ends(kd, alt(nd, ed), t@, b as int, None, rf);
    }
    (rf, Ghost(c0 + c1 + 1))
}

// --- AttDef ([53]) and AttlistDecl ([52]) --------------------------------------------------------

/// [53] starts with white space; `AttType S DefaultDecl` does not.
pub proof fn lemma_def_starts()
    ensures
        starts_outside(type_default(), space()),
        starts_outside(p_att_def(), name_char()),
        starts_outside(cat(p_name_grammar(), cat(p_s(), type_default())), space()),
        starts_outside(cat(p_s(), type_default()), name_char()),
{
    lemma_type_starts(Seq::<u32>::empty(), 0, 0);
    lemma_starts_cat(p_att_type(), s_default(), space());
    lemma_starts_not_name();
    lemma_starts_cat(p_s(), cat(p_name_grammar(), cat(p_s(), type_default())), name_char());
    lemma_starts_cat(p_s(), type_default(), name_char());
    lemma_name_starts();
    lemma_starts_cat(p_name_grammar(), cat(p_s(), type_default()), space());
}

/// Production [53] `AttDef` from `k`: `S Name S AttType S DefaultDecl`.
#[verifier::spinoff_prover]
pub fn rec_att_def(t: &[u32], k: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        k <= t@.len(),
    ensures
        one_end(p_att_def(), t@, k as int, r.0),
        cost_ok(r.0, r.1@, t@, k as int, 8, 160),
{
    let ghost rest = cat(p_s(), type_default());
    let ghost named = cat(p_name_grammar(), rest);
    proof {
        lemma_def_starts();
        assert(p_att_def() == cat(p_s(), named));
    }
    let (a, Ghost(c0)) = run_end(t, k, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| k <= e <= t@.len() implies #[trigger] p_att_def()(t@.subrange(k as int, e)) == (a > k && a
            <= e && named(t@.subrange(a as int, e))) by {
            lemma_s_then(named, t@, k as int, a as int, e);
        }
    }
    if a == k {
        return (None, Ghost(c0 + 1));
    }
    let (nm, Ghost(c1)) = rec_name(t, a);
    let n = match nm {
        Some(n) => n,
        None => {
            proof {
                assert forall|e: int| k <= e <= t@.len() implies !#[trigger] p_att_def()(t@.subrange(k as int, e)) by {
                    if a <= e && named(t@.subrange(a as int, e)) {
                        let z = lemma_mid(p_name_grammar(), rest, t@, a as int, e);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + 1));
        },
    };
    let (m, Ghost(c2)) = run_end(t, n, &is_space, Ghost(space()));
    let (r, Ghost(c3)) = if m == n {
        (None, Ghost(0nat))
    } else {
        rec_type_default(t, m)
    };
    proof {
        assert forall|e: int| k <= e <= t@.len() implies #[trigger] p_att_def()(t@.subrange(k as int, e)) == (match r {
            Some(f) => e == f,
            None => false,
        }) by {
            if a <= e {
                lemma_name_then(rest, t@, a as int, n as int, e);
                if n <= e {
                    lemma_s_then(type_default(), t@, n as int, m as int, e);
                }
            }
        }
        if let Some(f) = r {
            assert(p_att_def()(t@.subrange(k as int, f as int)));
        }
    }
    (r, Ghost(c0 + c1 + c2 + c3 + 1))
}

/// `AttDef* S? '>'`.
pub open spec fn defs_close() -> Lang {
    star_then(p_att_def(), close_gt_l())
}

/// `<!ATTLIST`, as a sequence.
pub proof fn lemma_attlist_open()
    ensures
        str("<!ATTLIST") == seq![0x3Cu32, 0x21, 0x41, 0x54, 0x54, 0x4C, 0x49, 0x53, 0x54],
{
    reveal_strlit("<!ATTLIST");
    assert(str("<!ATTLIST") =~= seq![0x3Cu32, 0x21, 0x41, 0x54, 0x54, 0x4C, 0x49, 0x53, 0x54]);
}

/// Production [52] `AttlistDecl` from `i`: `'<!ATTLIST' S Name AttDef* S? '>'`. Each round reads
/// the white space; a `>` after it closes, anything else must be an `AttDef`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn rec_attlist_decl(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_attlist_decl(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 175, 200),
{
    let open: [u32; 9] = [0x3C, 0x21, 0x41, 0x54, 0x54, 0x4C, 0x49, 0x53, 0x54];
    let ghost named = cat(p_name_grammar(), defs_close());
    proof {
        lemma_attlist_open();
        assert(open@ =~= str("<!ATTLIST"));
        assert(p_attlist_decl() == cat(lit(str("<!ATTLIST")), cat(p_s(), named)));
        lemma_def_starts();
        lemma_starts_not_name();
        lemma_star_then_starts(p_att_def(), close_gt_l(), name_char());
        lemma_name_starts();
        lemma_starts_cat(p_name_grammar(), defs_close(), space());
    }
    let (h, Ghost(c0)) = has_at(t, i, open.as_slice());
    if !h {
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_attlist_decl()(t@.subrange(i as int, e)) by {
                lemma_cat_lit(str("<!ATTLIST"), cat(p_s(), named), t@, i as int, e);
            }
        }
        return (None, Ghost(c0));
    }
    let _n = t.len();
    proof {
        assert(i + 9 <= _n);
    }
    let k0 = i + 9;
    let (a, Ghost(c1)) = run_end(t, k0, &is_space, Ghost(space()));
    let (nm, Ghost(c2)) = if a == k0 {
        (None, Ghost(0nat))
    } else {
        rec_name(t, a)
    };
    proof {
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_attlist_decl()(t@.subrange(i as int, e)) == (a
            > k0 && a <= e && named(t@.subrange(a as int, e))) by {
            lemma_cat_lit(str("<!ATTLIST"), cat(p_s(), named), t@, i as int, e);
            if k0 <= e {
                lemma_s_then(named, t@, k0 as int, a as int, e);
            }
        }
    }
    let n = match nm {
        Some(n) => n,
        None => {
            proof {
                assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_attlist_decl()(t@.subrange(i as int, e)) by {
                    if a > k0 && a <= e && named(t@.subrange(a as int, e)) {
                        let z = lemma_mid(p_name_grammar(), defs_close(), t@, a as int, e);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + c2 + 1));
        },
    };
    proof {
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_attlist_decl()(t@.subrange(i as int, e)) == (n
            <= e && defs_close()(t@.subrange(n as int, e))) by {
            if a <= e {
                lemma_name_then(defs_close(), t@, a as int, n as int, e);
            }
        }
        lemma_star_start(p_att_def(), close_gt_l(), t@, n as int);
    }
    let mut k = n;
    let ghost mut cost: nat = c0 + c1 + c2 + 1;
    loop
        invariant
            i < n <= k <= t@.len(),
            star_inv(p_att_def(), close_gt_l(), t@, n as int, k as int),
            forall|e: int| i <= e <= t@.len() ==> #[trigger] p_attlist_decl()(t@.subrange(i as int, e)) == (n <= e
                && defs_close()(t@.subrange(n as int, e))),
            cost <= 175 * (k - i) + 30,
        decreases t@.len() - k,
    {
        let (w, Ghost(c3)) = run_end(t, k, &is_space, Ghost(space()));
        proof {
            lemma_def_starts();
            assert forall|e: int| k <= e <= t@.len() implies #[trigger] close_gt_l()(t@.subrange(k as int, e)) == (w
                < t@.len() && t@[w as int] == 0x3E && e == w + 1) by {
                lemma_close_gt_at(t@, k as int, w as int, e);
            }
        }
        if w < t.len() && t[w] == 0x3E {
            proof {
                assert forall|p: int| k <= p <= t@.len() implies !#[trigger] p_att_def()(t@.subrange(k as int, p)) by {
                    if p_att_def()(t@.subrange(k as int, p)) {
                        lemma_s_then(cat(p_name_grammar(), cat(p_s(), type_default())), t@, k as int, w as int, p);
                        let z = lemma_mid(p_name_grammar(), cat(p_s(), type_default()), t@, w as int, p);
                        lemma_name_grammar(t@.subrange(w as int, z));
                        assert(t@.subrange(w as int, z)[0] == t@[w as int]);
                    }
                }
                lemma_star_close(p_att_def(), close_gt_l(), t@, n as int, k as int, Some((w + 1) as usize));
                lemma_one_end_from(p_attlist_decl(), defs_close(), t@, i as int, n as int, Some((w + 1) as usize));
            }
            return (Some(w + 1), Ghost(cost + c3 + 1));
        }
        let (ra, Ghost(c4)) = rec_att_def(t, k);
        match ra {
            Some(p) => {
                proof {
                    assert(t@.subrange(k as int, p as int).len() >= 1);
                    lemma_star_advance(p_att_def(), close_gt_l(), t@, n as int, k as int, p as int);
                    cost = cost + c3 + c4 + 1;
                }
                k = p;
            },
            None => {
                proof {
                    lemma_star_close(p_att_def(), close_gt_l(), t@, n as int, k as int, None);
                    lemma_one_end_from(p_attlist_decl(), defs_close(), t@, i as int, n as int, None);
                }
                return (None, Ghost(cost + c3 + c4 + 1));
            },
        }
    }
}

} // verus!
