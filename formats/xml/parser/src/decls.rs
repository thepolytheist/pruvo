//! Declarations of the internal subset for the recognize stage (decision 0018, step 3c): [75]
//! `ExternalID`, [82] `NotationDecl` (with [83] `PublicID` inside it) and [70] `EntityDecl`, each
//! read from a position with the one-end contract of `lex`, by the composition lemmas of `seq`.

#[cfg(verus_only)]
use crate::element::{all_in_class, starts_outside};
#[cfg(verus_only)]
use crate::lex::longest_run;
#[cfg(verus_only)]
use crate::lex::{cost_ok, one_end};
use crate::lex::{
    has_at, rec_entity_value, rec_name, rec_pubid_literal, rec_system_literal, run_end,
};
use crate::pes::has_pct;
#[cfg(verus_only)]
use crate::pes::{lemma_ev_head, lemma_ev_no_pe, no_pct};
#[cfg(verus_only)]
use crate::seq::*;
#[cfg(verus_only)]
use crate::tags::{close_of, closer, lemma_close_at};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_entity_value, p_pubid_literal, p_s, p_system_literal, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::entity_value_without_pe;
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::{
    entity_decl_with, entity_def_with, ge_decl_with, p_entity_decl, p_entity_def, p_external_id,
    p_ge_decl, p_ndata_decl, p_pe_decl, p_pe_def, pe_decl_with, pe_def_with,
};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::entity_value_legal;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::{lemma_cat_lit_right, lemma_plus_class};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{anything, firsts, lemma_literals_det, quote_c};
#[cfg(verus_only)]
use pruvo_xml_spec::names::*;
#[cfg(verus_only)]
use pruvo_xml_spec::notation::{p_notation_decl, p_public_id};
use vstd::prelude::*;

verus! {

// --- General facts ------------------------------------------------------------------------------

/// `S` is white space only.
pub proof fn lemma_s_class()
    ensures
        all_in_class(p_s(), space()),
        all_in_class(opt(p_s()), space()),
{
    assert forall|w: Seq<u32>, q: int| p_s()(w) && 0 <= q < w.len() implies space()(#[trigger] w[q]) by {
        lemma_plus_class(space(), w);
    }
    assert forall|w: Seq<u32>, q: int| opt(p_s())(w) && 0 <= q < w.len() implies space()(#[trigger] w[q]) by {
        lemma_plus_class(space(), w);
    }
}

/// `S` spans `t[i..m]` exactly when it is a non-empty run of white space.
pub proof fn lemma_s_span(t: Seq<u32>, i: int, m: int)
    requires
        0 <= i <= m <= t.len(),
        forall|q: int| i <= q < m ==> space()(#[trigger] t[q]),
    ensures
        p_s()(t.subrange(i, m)) == (m > i),
        opt(p_s())(t.subrange(i, m)),
{
    let w = t.subrange(i, m);
    lemma_plus_class(space(), w);
    assert forall|q: int| 0 <= q < w.len() implies space()(#[trigger] w[q]) by {
        assert(w[q] == t[i + q]);
    }
}

/// The quoted literals start with a quote, so not with white space.
pub proof fn lemma_literals_start()
    ensures
        starts_outside(p_system_literal(), space()),
        starts_outside(p_pubid_literal(), space()),
{
    lemma_literals_det(anything());
    assert(firsts(p_system_literal(), quote_c()));
    assert(firsts(p_pubid_literal(), quote_c()));
}

/// A one-end recognizer's result, as the `seq` facts.
pub proof fn lemma_one_end_seq(a: Lang, t: Seq<u32>, i: int, r: Option<usize>)
    requires
        0 <= i <= t.len(),
        one_end(a, t, i, r),
    ensures
        match r {
            Some(j) => ends_only(a, t, i, j as int),
            None => ends_none(a, t, i),
        },
{
}

// --- ExternalID ([75]) --------------------------------------------------------------------------

/// The two keywords of [75], as sequences.
pub proof fn lemma_id_keywords()
    ensures
        str("SYSTEM") == seq![0x53u32, 0x59, 0x53, 0x54, 0x45, 0x4D],
        str("PUBLIC") == seq![0x50u32, 0x55, 0x42, 0x4C, 0x49, 0x43],
{
    reveal_strlit("SYSTEM");
    reveal_strlit("PUBLIC");
    assert(str("SYSTEM") =~= seq![0x53u32, 0x59, 0x53, 0x54, 0x45, 0x4D]);
    assert(str("PUBLIC") =~= seq![0x50u32, 0x55, 0x42, 0x4C, 0x49, 0x43]);
}

/// `S SystemLiteral` from `k`, where the white space ends at `m`, ends where the literal does.
pub proof fn lemma_s_then(b: Lang, t: Seq<u32>, k: int, m: int, e: int)
    requires
        starts_outside(b, space()),
        0 <= k <= m <= t.len(),
        forall|q: int| k <= q < m ==> space()(#[trigger] t[q]),
        m < t.len() ==> !space()(t[m]),
        k <= e <= t.len(),
    ensures
        cat(p_s(), b)(t.subrange(k, e)) == (m > k && m <= e && b(t.subrange(m, e))),
{
    lemma_s_class();
    lemma_cat_run(p_s(), b, space(), t, k, m, e);
    lemma_s_span(t, k, m);
}

/// Production [75] `ExternalID` from `i`: `SYSTEM S SystemLiteral` or
/// `PUBLIC S PubidLiteral S SystemLiteral`.
pub fn rec_external_id(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_external_id(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 5, 20),
{
    let sys: [u32; 6] = [0x53, 0x59, 0x53, 0x54, 0x45, 0x4D];
    let pubk: [u32; 6] = [0x50, 0x55, 0x42, 0x4C, 0x49, 0x43];
    let ghost a = cat(lit(str("SYSTEM")), cat(p_s(), p_system_literal()));
    let ghost b = cat(lit(str("PUBLIC")), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))));
    proof {
        lemma_id_keywords();
        lemma_literals_start();
        assert(sys@ =~= str("SYSTEM"));
        assert(pubk@ =~= str("PUBLIC"));
        assert(p_external_id() == alt(a, b));
    }
    let (is_sys, Ghost(c0)) = has_at(t, i, sys.as_slice());
    let (is_pub, Ghost(c1)) = has_at(t, i, pubk.as_slice());
    let ghost c01 = c0 + c1;
    proof {
        // At most one keyword is at `i`, and each rules out the other branch.
        assert forall|e: int| i <= e <= t@.len() implies (#[trigger] a(t@.subrange(i as int, e)) ==> is_sys)
            && (b(t@.subrange(i as int, e)) ==> is_pub) by {
            lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), t@, i as int, e);
            lemma_cat_lit(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))), t@, i as int, e);
        }
        if is_sys && is_pub {
            assert(t@.subrange(i as int, i + 6)[0] == t@[i as int]);
        }
    }
    if is_sys {
        let _n = t.len();
        proof {
            assert(i + 6 <= _n);
        }
        let k = i + 6;
        let (m, Ghost(c2)) = run_end(t, k, &is_space, Ghost(space()));
        if m == k {
            proof {
                assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_external_id()(t@.subrange(i as int, e)) by {
                    lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), t@, i as int, e);
                    lemma_cat_lit(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))), t@, i as int, e);
                    if e >= k {
                        lemma_s_then(p_system_literal(), t@, k as int, m as int, e);
                    }
                    if is_pub {
                        assert(t@.subrange(i as int, i + 6)[0] == t@[i as int]);
                    }
                }
            }
            return (None, Ghost(c01 + c2));
        }
        let (r, Ghost(c3)) = rec_system_literal(t, m);
        proof {
            lemma_one_end_seq(p_system_literal(), t@, m as int, r);
            assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_external_id()(t@.subrange(i as int, e)) == (match r {
                Some(j) => e == j,
                None => false,
            }) by {
                lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), t@, i as int, e);
                lemma_cat_lit(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))), t@, i as int, e);
                if is_pub {
                    assert(t@.subrange(i as int, i + 6)[0] == t@[i as int]);
                }
                if e >= k {
                    lemma_s_then(p_system_literal(), t@, k as int, m as int, e);
                }
            }
        }
        return (r, Ghost(c01 + c2 + c3));
    }
    if !is_pub {
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_external_id()(t@.subrange(i as int, e)) by {
                lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), t@, i as int, e);
                lemma_cat_lit(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))), t@, i as int, e);
            }
        }
        return (None, Ghost(c01));
    }
    let _n = t.len();
    proof {
        assert(i + 6 <= _n);
    }
    let k = i + 6;
    let (m1, Ghost(c2)) = run_end(t, k, &is_space, Ghost(space()));
    let ghost tail = cat(p_s(), p_system_literal());
    proof {
        lemma_starts_cat(p_pubid_literal(), tail, space());
    }
    if m1 == k {
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_external_id()(t@.subrange(i as int, e)) by {
                lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), t@, i as int, e);
                lemma_cat_lit(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), tail)), t@, i as int, e);
                if e >= k {
                    lemma_s_then(cat(p_pubid_literal(), tail), t@, k as int, m1 as int, e);
                }
            }
        }
        return (None, Ghost(c01 + c2));
    }
    let (rq, Ghost(c3)) = rec_pubid_literal(t, m1);
    let q = match rq {
        Some(q) => q,
        None => {
            proof {
                lemma_one_end_seq(p_pubid_literal(), t@, m1 as int, rq);
                assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_external_id()(t@.subrange(i as int, e)) by {
                    lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), t@, i as int, e);
                    lemma_cat_lit(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), tail)), t@, i as int, e);
                    if e >= k {
                        lemma_s_then(cat(p_pubid_literal(), tail), t@, k as int, m1 as int, e);
                        if e >= m1 {
                            lemma_cat_none(p_pubid_literal(), tail, t@, m1 as int, e);
                        }
                    }
                }
            }
            return (None, Ghost(c01 + c2 + c3));
        },
    };
    let (m2, Ghost(c4)) = run_end(t, q, &is_space, Ghost(space()));
    let (r, Ghost(c5)) = if m2 == q {
        (None, Ghost(0nat))
    } else {
        rec_system_literal(t, m2)
    };
    proof {
        lemma_one_end_seq(p_pubid_literal(), t@, m1 as int, rq);
        if m2 > q {
            lemma_one_end_seq(p_system_literal(), t@, m2 as int, r);
        }
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_external_id()(t@.subrange(i as int, e)) == (match r {
            Some(j) => e == j,
            None => false,
        }) by {
            lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), t@, i as int, e);
            lemma_cat_lit(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), tail)), t@, i as int, e);
            if e >= k {
                lemma_s_then(cat(p_pubid_literal(), tail), t@, k as int, m1 as int, e);
                if e >= m1 {
                    lemma_cat_one(p_pubid_literal(), tail, t@, m1 as int, q as int, e);
                    if e >= q {
                        lemma_s_then(p_system_literal(), t@, q as int, m2 as int, e);
                    }
                }
            }
        }
    }
    (r, Ghost(c01 + c2 + c3 + c4 + c5))
}

// --- Names and closes ---------------------------------------------------------------------------

/// A `Name` is a run of name characters, and white space is not one.
pub proof fn lemma_name_class()
    ensures
        all_in_class(p_name_grammar(), name_char()),
        forall|x: u32| #[trigger] space()(x) ==> !name_char()(x),
{
    assert forall|w: Seq<u32>, q: int| p_name_grammar()(w) && 0 <= q < w.len() implies name_char()(#[trigger] w[q]) by {
        lemma_name_grammar(w);
    }
}

/// A name found from `k` to `j`, followed by something that starts outside the name characters:
/// the rest starts at `j`.
pub proof fn lemma_name_then(b: Lang, t: Seq<u32>, k: int, j: int, e: int)
    requires
        starts_outside(b, name_char()),
        0 <= k < j <= t.len(),
        longest_run(name_char(), t, k + 1, j),
        p_name_grammar()(t.subrange(k, j)),
        k <= e <= t.len(),
    ensures
        cat(p_name_grammar(), b)(t.subrange(k, e)) == (j <= e && b(t.subrange(j, e))),
{
    lemma_name_class();
    lemma_name_grammar(t.subrange(k, j));
    assert(t.subrange(k, j)[0] == t[k]);
    lemma_cat_run(p_name_grammar(), b, name_char(), t, k, j, e);
}

/// `S? '>'` as the closer `>` of `tags`.
pub proof fn lemma_close_gt()
    ensures
        cat(opt(p_s()), lit(str(">"))) == close_of(seq![0x3Eu32]),
        closer(seq![0x3Eu32]),
{
    reveal_strlit(">");
    assert(str(">") =~= seq![0x3Eu32]);
}

/// `cat` distributes over `alt` on the left.
pub proof fn lemma_cat_alt(x: Lang, y: Lang, z: Lang, w: Seq<u32>)
    ensures
        cat(alt(x, y), z)(w) == (cat(x, z)(w) || cat(y, z)(w)),
{
    lemma_cat_alt_eq(x, y, z);
}

/// The white space from `k` ends at `a`.
pub open spec fn ws_to(t: Seq<u32>, k: int, a: int) -> bool {
    &&& 0 <= k <= a <= t.len()
    &&& forall|q: int| k <= q < a ==> space()(#[trigger] t[q])
    &&& a < t.len() ==> !space()(t[a])
}

/// `S? '>'`.
pub open spec fn close_gt_l() -> Lang {
    cat(opt(p_s()), lit(str(">")))
}

/// `S? '>'` from `k`, with the white space ending at `a`: it ends just after a `>` at `a`.
pub proof fn lemma_close_gt_at(t: Seq<u32>, k: int, a: int, e: int)
    requires
        ws_to(t, k, a),
        k <= e <= t.len(),
    ensures
        close_gt_l()(t.subrange(k, e)) == (a < t.len() && t[a] == 0x3E && e == a + 1),
{
    lemma_close_gt();
    lemma_close_at(seq![0x3Eu32], t, k, a, e);
    if e == a + 1 && a < t.len() {
        assert(t.subrange(a, e)[0] == t[a]);
        if t[a] == 0x3E {
            assert(t.subrange(a, e) =~= seq![0x3Eu32]);
        }
    }
}

/// `S? '>'` from `k`: white space, then `>`.
pub fn rec_close_gt(t: &[u32], k: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        k <= t@.len(),
    ensures
        one_end(close_gt_l(), t@, k as int, r.0),
        cost_ok(r.0, r.1@, t@, k as int, 2, 2),
{
    let (a, Ghost(c)) = run_end(t, k, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| k <= e <= t@.len() implies #[trigger] close_gt_l()(t@.subrange(k as int, e)) == (a
            < t@.len() && t@[a as int] == 0x3E && e == a + 1) by {
            lemma_close_gt_at(t@, k as int, a as int, e);
        }
        if a < t@.len() && t@[a as int] == 0x3E {
            lemma_close_gt_at(t@, k as int, a as int, a + 1);
        }
    }
    if a < t.len() && t[a] == 0x3E {
        (Some(a + 1), Ghost(c))
    } else {
        (None, Ghost(c))
    }
}

// --- NotationDecl ([82]) and PublicID ([83]) ----------------------------------------------------

/// A `SystemLiteral` starts with a quote, so not at a `>`.
proof fn lemma_sys_not_gt(t: Seq<u32>, a: int, e: int)
    requires
        0 <= a < t.len(),
        t[a] == 0x3E,
        a <= e <= t.len(),
    ensures
        !p_system_literal()(t.subrange(a, e)),
{
    lemma_literals_det(anything());
    if p_system_literal()(t.subrange(a, e)) {
        assert(t.subrange(a, e)[0] == t[a]);
    }
}

/// With `PUBLIC` at `p` and white space from `p + 6` to `m`: what [75] and [83] need after it.
proof fn lemma_public_at(t: Seq<u32>, p: int, m: int, e: int)
    requires
        0 <= p,
        p + 6 <= t.len(),
        t.subrange(p, p + 6) == str("PUBLIC"),
        ws_to(t, p + 6, m),
        p <= e <= t.len(),
    ensures
        p_external_id()(t.subrange(p, e)) == (m > p + 6 && m <= e && cat(
            p_pubid_literal(),
            cat(p_s(), p_system_literal()),
        )(t.subrange(m, e))),
        p_public_id()(t.subrange(p, e)) == (m > p + 6 && m <= e && p_pubid_literal()(t.subrange(m, e))),
{
    lemma_id_keywords();
    lemma_literals_start();
    let tail = cat(p_s(), p_system_literal());
    lemma_starts_cat(p_pubid_literal(), tail, space());
    lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), t, p, e);
    lemma_cat_lit(str("PUBLIC"), cat(p_s(), cat(p_pubid_literal(), tail)), t, p, e);
    lemma_cat_lit(str("PUBLIC"), cat(p_s(), p_pubid_literal()), t, p, e);
    assert(t.subrange(p, p + 6)[0] == t[p]);
    if e >= p + 6 {
        lemma_s_then(cat(p_pubid_literal(), tail), t, p + 6, m, e);
        lemma_s_then(p_pubid_literal(), t, p + 6, m, e);
    }
}

/// With neither keyword at `p`, neither [75] nor [83] starts there.
proof fn lemma_no_keyword(t: Seq<u32>, p: int, e: int)
    requires
        !(p + 6 <= t.len() && t.subrange(p, p + 6) == str("SYSTEM")),
        !(p + 6 <= t.len() && t.subrange(p, p + 6) == str("PUBLIC")),
        0 <= p <= e <= t.len(),
    ensures
        !p_external_id()(t.subrange(p, e)),
        !p_public_id()(t.subrange(p, e)),
{
    lemma_id_keywords();
    lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), t, p, e);
    lemma_cat_lit(
        str("PUBLIC"),
        cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))),
        t,
        p,
        e,
    );
    lemma_cat_lit(str("PUBLIC"), cat(p_s(), p_pubid_literal()), t, p, e);
}

/// The end of a notation declaration from `p`: `(ExternalID | PublicID) S? '>'`.
pub open spec fn notation_tail() -> Lang {
    cat(alt(p_external_id(), p_public_id()), close_gt_l())
}

/// The two ways to end a notation declaration, combined.
proof fn lemma_tail_ends(t: Seq<u32>, p: int, rx: Option<usize>, rp: Option<usize>)
    requires
        0 <= p <= t.len(),
        one_end(cat(p_external_id(), close_gt_l()), t, p, rx),
        one_end(cat(p_public_id(), close_gt_l()), t, p, rp),
        rx is None || rp is None,
    ensures
        one_end(notation_tail(), t, p, if rx is Some { rx } else { rp }),
{
    let x = cat(p_external_id(), close_gt_l());
    let y = cat(p_public_id(), close_gt_l());
    lemma_alt_ends(x, y, t, p, rx, rp);
    assert forall|k: int| p <= k <= t.len() implies #[trigger] notation_tail()(t.subrange(p, k)) == alt(x, y)(
        t.subrange(p, k),
    ) by {
        lemma_cat_alt(p_external_id(), p_public_id(), close_gt_l(), t.subrange(p, k));
    }
}

/// `(ExternalID | PublicID) S? '>'` from `p`. After `PUBLIC S PubidLiteral` and white space, a
/// `>` ends a `PublicID`; anything else must be the `SystemLiteral` of an `ExternalID`.
pub fn rec_notation_tail(t: &[u32], p: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        p <= t@.len(),
    ensures
        one_end(notation_tail(), t@, p as int, r.0),
        cost_ok(r.0, r.1@, t@, p as int, 8, 40),
{
    let sys: [u32; 6] = [0x53, 0x59, 0x53, 0x54, 0x45, 0x4D];
    let pubk: [u32; 6] = [0x50, 0x55, 0x42, 0x4C, 0x49, 0x43];
    proof {
        lemma_id_keywords();
        assert(sys@ =~= str("SYSTEM"));
        assert(pubk@ =~= str("PUBLIC"));
    }
    let (is_sys, Ghost(c0)) = has_at(t, p, sys.as_slice());
    if is_sys {
        let (rx, Ghost(c1)) = rec_external_id(t, p);
        let (rf, Ghost(c2)) = match rx {
            Some(je) => rec_close_gt(t, je),
            None => (None, Ghost(0nat)),
        };
        proof {
            lemma_cat_ends(p_external_id(), close_gt_l(), t@, p as int, rx, rf);
            assert forall|k: int| p <= k <= t@.len() implies !#[trigger] cat(p_public_id(), close_gt_l())(
                t@.subrange(p as int, k),
            ) by {
                if cat(p_public_id(), close_gt_l())(t@.subrange(p as int, k)) {
                    let m = lemma_mid(p_public_id(), close_gt_l(), t@, p as int, k);
                    lemma_cat_lit(str("PUBLIC"), cat(p_s(), p_pubid_literal()), t@, p as int, m);
                    assert(t@.subrange(p as int, p + 6)[0] == t@[p as int]);
                }
            }
            lemma_tail_ends(t@, p as int, rf, None);
        }
        return (rf, Ghost(c0 + c1 + c2));
    }
    let (is_pub, Ghost(c1)) = has_at(t, p, pubk.as_slice());
    if !is_pub {
        proof {
            assert forall|k: int| p <= k <= t@.len() implies !#[trigger] notation_tail()(t@.subrange(p as int, k)) by {
                lemma_cat_alt(p_external_id(), p_public_id(), close_gt_l(), t@.subrange(p as int, k));
                if cat(p_external_id(), close_gt_l())(t@.subrange(p as int, k)) {
                    let m = lemma_mid(p_external_id(), close_gt_l(), t@, p as int, k);
                    lemma_no_keyword(t@, p as int, m);
                }
                if cat(p_public_id(), close_gt_l())(t@.subrange(p as int, k)) {
                    let m = lemma_mid(p_public_id(), close_gt_l(), t@, p as int, k);
                    lemma_no_keyword(t@, p as int, m);
                }
            }
        }
        return (None, Ghost(c0 + c1));
    }
    let (r, Ghost(c2)) = rec_public_tail(t, p);
    (r, Ghost(c0 + c1 + c2))
}

/// `(ExternalID | PublicID) S? '>'` from `p`, where `PUBLIC` is at `p`.
#[verifier::spinoff_prover]
fn rec_public_tail(t: &[u32], p: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        p + 6 <= t@.len(),
        t@.subrange(p as int, p + 6) == str("PUBLIC"),
    ensures
        one_end(notation_tail(), t@, p as int, r.0),
        cost_ok(r.0, r.1@, t@, p as int, 8, 24),
{
    let _n = t.len();
    proof {
        assert(p + 6 <= _n);
    }
    let k = p + 6;
    let (m, Ghost(c2)) = run_end(t, k, &is_space, Ghost(space()));
    let ghost tail = cat(p_s(), p_system_literal());
    let (rq, Ghost(c3)) = if m == k {
        (None, Ghost(0nat))
    } else {
        rec_pubid_literal(t, m)
    };
    proof {
        // From `p`, [83] ends where the public literal does, and [75] reads on from there.
        assert forall|e: int| p <= e <= t@.len() implies #[trigger] p_public_id()(t@.subrange(p as int, e))
            == (match rq {
            Some(q) => e == q,
            None => false,
        }) && (p_external_id()(t@.subrange(p as int, e)) == (m > k && m <= e && cat(p_pubid_literal(), tail)(
            t@.subrange(m as int, e),
        ))) by {
            lemma_public_at(t@, p as int, m as int, e);
        }
        if let Some(q) = rq {
            lemma_public_at(t@, p as int, m as int, q as int);
        }
    }
    let q = match rq {
        Some(q) => q,
        None => {
            proof {
                assert forall|kk: int| p <= kk <= t@.len() implies !#[trigger] notation_tail()(
                    t@.subrange(p as int, kk),
                ) by {
                    lemma_cat_alt(p_external_id(), p_public_id(), close_gt_l(), t@.subrange(p as int, kk));
                    if cat(p_external_id(), close_gt_l())(t@.subrange(p as int, kk)) {
                        let e = lemma_mid(p_external_id(), close_gt_l(), t@, p as int, kk);
                        lemma_public_at(t@, p as int, m as int, e);
                        let z = lemma_mid(p_pubid_literal(), tail, t@, m as int, e);
                    }
                    if cat(p_public_id(), close_gt_l())(t@.subrange(p as int, kk)) {
                        let e = lemma_mid(p_public_id(), close_gt_l(), t@, p as int, kk);
                    }
                }
            }
            return (None, Ghost(c2 + c3));
        },
    };
    let (a, Ghost(c4)) = run_end(t, q, &is_space, Ghost(space()));
    proof {
        lemma_literals_start();
        assert(ends_only(p_pubid_literal(), t@, m as int, q as int));
        // From `q`: `S SystemLiteral` and `S? '>'`.
        assert forall|e: int| q <= e <= t@.len() implies (#[trigger] tail(t@.subrange(q as int, e)) == (a > q && a
            <= e && p_system_literal()(t@.subrange(a as int, e)))) && (close_gt_l()(t@.subrange(q as int, e)) == (a
            < t@.len() && t@[a as int] == 0x3E && e == a + 1)) by {
            lemma_s_then(p_system_literal(), t@, q as int, a as int, e);
            lemma_close_gt_at(t@, q as int, a as int, e);
        }
        // [75] from `p` is `PubidLiteral S SystemLiteral` from `m`.
        assert forall|e: int| p <= e <= t@.len() implies #[trigger] p_external_id()(t@.subrange(p as int, e)) == (q
            <= e && tail(t@.subrange(q as int, e))) by {
            lemma_public_at(t@, p as int, m as int, e);
            if e >= m {
                lemma_cat_one(p_pubid_literal(), tail, t@, m as int, q as int, e);
            }
        }
    }
    if a < t.len() && t[a] == 0x3E {
        proof {
            assert forall|e: int| q <= e <= t@.len() implies #[trigger] close_gt_l()(t@.subrange(q as int, e)) == (e
                == a + 1) by {
                lemma_close_gt_at(t@, q as int, a as int, e);
            }
            lemma_close_gt_at(t@, q as int, a as int, a + 1);
            lemma_cat_ends(p_public_id(), close_gt_l(), t@, p as int, rq, Some((a + 1) as usize));
            assert forall|e: int| p <= e <= t@.len() implies !#[trigger] p_external_id()(t@.subrange(p as int, e)) by {
                if e >= q {
                    if a <= e {
                        lemma_sys_not_gt(t@, a as int, e);
                    }
                }
            }
            lemma_cat_ends(p_external_id(), close_gt_l(), t@, p as int, None, None);
            lemma_tail_ends(t@, p as int, None, Some((a + 1) as usize));
        }
        return (Some(a + 1), Ghost(c2 + c3 + c4 + 1));
    }
    let (rs, Ghost(c5)) = if a == q {
        (None, Ghost(0nat))
    } else {
        rec_system_literal(t, a)
    };
    let (rf, Ghost(c6)) = match rs {
        Some(je) => rec_close_gt(t, je),
        None => (None, Ghost(0nat)),
    };
    proof {
        if a > q {
            lemma_one_end_seq(p_system_literal(), t@, a as int, rs);
        }
        assert forall|e: int| p <= e <= t@.len() implies #[trigger] p_external_id()(t@.subrange(p as int, e)) == (match rs {
            Some(j) => e == j,
            None => false,
        }) by {
        }
        if let Some(j) = rs {
            assert(p_external_id()(t@.subrange(p as int, j as int)));
        }
        lemma_cat_ends(p_external_id(), close_gt_l(), t@, p as int, rs, rf);
        lemma_close_gt_at(t@, q as int, a as int, q as int);
        assert forall|e: int| q <= e <= t@.len() implies !#[trigger] close_gt_l()(t@.subrange(q as int, e)) by {
            lemma_close_gt_at(t@, q as int, a as int, e);
        }
        lemma_cat_ends(p_public_id(), close_gt_l(), t@, p as int, rq, None);
        lemma_tail_ends(t@, p as int, rf, None);
    }
    (rf, Ghost(c2 + c3 + c4 + c5 + c6 + 1))
}

/// Production [82] `NotationDecl` from `i`: `'<!NOTATION' S Name S (ExternalID | PublicID) S? '>'`.
pub fn rec_notation_decl(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_notation_decl(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 8, 60),
{
    let open: [u32; 10] = [0x3C, 0x21, 0x4E, 0x4F, 0x54, 0x41, 0x54, 0x49, 0x4F, 0x4E];
    let ghost after_name = cat(p_s(), notation_tail());
    let ghost after_s = cat(p_name_grammar(), after_name);
    proof {
        lemma_notation_open();
        assert(open@ =~= str("<!NOTATION"));
        assert(p_notation_decl() == cat(lit(str("<!NOTATION")), cat(p_s(), after_s)));
        lemma_name_class();
        lemma_name_starts();
    }
    let (here, Ghost(c0)) = has_at(t, i, open.as_slice());
    if !here {
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_notation_decl()(t@.subrange(i as int, e)) by {
                lemma_cat_lit(str("<!NOTATION"), cat(p_s(), after_s), t@, i as int, e);
            }
        }
        return (None, Ghost(c0));
    }
    let _n = t.len();
    proof {
        assert(i + 10 <= _n);
    }
    let k = i + 10;
    let (m1, Ghost(c1)) = run_end(t, k, &is_space, Ghost(space()));
    let (nm, Ghost(c2)) = if m1 == k {
        (None, Ghost(0nat))
    } else {
        rec_name(t, m1)
    };
    proof {
        lemma_starts_cat(p_name_grammar(), after_name, space());
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_notation_decl()(t@.subrange(i as int, e)) == (
        k <= e && m1 > k && m1 <= e && after_s(t@.subrange(m1 as int, e))) by {
            lemma_cat_lit(str("<!NOTATION"), cat(p_s(), after_s), t@, i as int, e);
            if e >= k {
                lemma_s_then(after_s, t@, k as int, m1 as int, e);
            }
        }
    }
    let n = match nm {
        Some(n) => n,
        None => {
            proof {
                assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_notation_decl()(t@.subrange(i as int, e)) by {
                    if m1 > k && m1 <= e && after_s(t@.subrange(m1 as int, e)) {
                        let z = lemma_mid(p_name_grammar(), after_name, t@, m1 as int, e);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + c2));
        },
    };
    let (m2, Ghost(c3)) = run_end(t, n, &is_space, Ghost(space()));
    let (rt, Ghost(c4)) = if m2 == n {
        (None, Ghost(0nat))
    } else {
        rec_notation_tail(t, m2)
    };
    proof {
        lemma_starts_tail();
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_notation_decl()(t@.subrange(i as int, e)) == (
        match rt {
            Some(j) => e == j,
            None => false,
        }) by {
            if e >= m1 && m1 > k {
                lemma_name_then(after_name, t@, m1 as int, n as int, e);
                if e >= n {
                    lemma_s_then(notation_tail(), t@, n as int, m2 as int, e);
                }
            }
        }
        if let Some(j) = rt {
            assert(p_notation_decl()(t@.subrange(i as int, j as int)));
        }
    }
    (rt, Ghost(c0 + c1 + c2 + c3 + c4))
}

/// `<!NOTATION`, as a sequence.
pub proof fn lemma_notation_open()
    ensures
        str("<!NOTATION") == seq![0x3Cu32, 0x21, 0x4E, 0x4F, 0x54, 0x41, 0x54, 0x49, 0x4F, 0x4E],
{
    reveal_strlit("<!NOTATION");
    assert(str("<!NOTATION") =~= seq![0x3Cu32, 0x21, 0x4E, 0x4F, 0x54, 0x41, 0x54, 0x49, 0x4F, 0x4E]);
}

/// A `Name` starts outside white space.
pub proof fn lemma_name_starts()
    ensures
        starts_outside(p_name_grammar(), space()),
{
    lemma_name_class();
    assert forall|w: Seq<u32>| #[trigger] p_name_grammar()(w) implies w.len() >= 1 && !space()(w[0]) by {
        lemma_name_grammar(w);
    }
}

/// The end of a notation declaration starts with a keyword, so not with white space.
proof fn lemma_starts_tail()
    ensures
        starts_outside(notation_tail(), space()),
{
    lemma_id_keywords();
    assert forall|w: Seq<u32>| #[trigger] notation_tail()(w) implies w.len() >= 1 && !space()(w[0]) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        let m = lemma_mid(alt(p_external_id(), p_public_id()), close_gt_l(), w, 0, w.len() as int);
        let v = w.subrange(0, m);
        assert(v.subrange(0, v.len() as int) =~= v);
        lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), v, 0, v.len() as int);
        lemma_cat_lit(
            str("PUBLIC"),
            cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))),
            v,
            0,
            v.len() as int,
        );
        lemma_cat_lit(str("PUBLIC"), cat(p_s(), p_pubid_literal()), v, 0, v.len() as int);
        assert(v.subrange(0, 6)[0] == v[0]);
        assert(v[0] == w[0]);
    }
}

// --- EntityDecl ([70]-[76]) ---------------------------------------------------------------------

/// The keywords of an entity declaration, as sequences.
pub proof fn lemma_entity_words()
    ensures
        str("NDATA") == seq![0x4Eu32, 0x44, 0x41, 0x54, 0x41],
        str("<!ENTITY") == seq![0x3Cu32, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59],
        str("%") == seq![0x25u32],
{
    reveal_strlit("NDATA");
    reveal_strlit("<!ENTITY");
    reveal_strlit("%");
    assert(str("NDATA") =~= seq![0x4Eu32, 0x44, 0x41, 0x54, 0x41]);
    assert(str("<!ENTITY") =~= seq![0x3Cu32, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59]);
    assert(str("%") =~= seq![0x25u32]);
}

/// White space, and `S? '>'`, start outside the name characters.
pub proof fn lemma_starts_not_name()
    ensures
        starts_outside(p_s(), name_char()),
        starts_outside(close_gt_l(), name_char()),
{
    lemma_name_class();
    assert forall|w: Seq<u32>| #[trigger] p_s()(w) implies w.len() >= 1 && !name_char()(w[0]) by {
        lemma_plus_class(space(), w);
    }
    lemma_close_gt();
    assert forall|w: Seq<u32>| #[trigger] close_gt_l()(w) implies w.len() >= 1 && !name_char()(w[0]) by {
        lemma_cat_lit_right(opt(p_s()), seq![0x3Eu32], w);
        let u = w.subrange(0, w.len() - 1);
        lemma_plus_class(space(), u);
        if u.len() > 0 {
            assert(u[0] == w[0]);
        } else {
            assert(w.subrange(w.len() - 1, w.len() as int)[0] == w[0]);
        }
    }
}

/// An `ExternalID` starts with `S` or `P`.
pub proof fn lemma_ext_starts()
    ensures
        forall|w: Seq<u32>| #[trigger] p_external_id()(w) ==> w.len() >= 1 && (w[0] == 0x53 || w[0] == 0x50),
{
    lemma_id_keywords();
    assert forall|w: Seq<u32>| #[trigger] p_external_id()(w) implies w.len() >= 1 && (w[0] == 0x53 || w[0] == 0x50) by {
        assert(w.subrange(0, w.len() as int) =~= w);
        lemma_cat_lit(str("SYSTEM"), cat(p_s(), p_system_literal()), w, 0, w.len() as int);
        lemma_cat_lit(
            str("PUBLIC"),
            cat(p_s(), cat(p_pubid_literal(), cat(p_s(), p_system_literal()))),
            w,
            0,
            w.len() as int,
        );
        assert(w.subrange(0, 6)[0] == w[0]);
    }
}

/// What follows the name of a general entity: `EntityDef S? '>'`.
pub open spec fn ge_tail() -> Lang {
    cat(p_entity_def(), close_gt_l())
}

/// What follows the name of a parameter entity: `PEDef S? '>'`.
pub open spec fn pe_tail() -> Lang {
    cat(p_pe_def(), close_gt_l())
}

/// The tail for a general (`ge`) or a parameter entity.
pub open spec fn def_tail(ge: bool) -> Lang {
    if ge {
        ge_tail()
    } else {
        pe_tail()
    }
}

/// `Name S` and the tail.
pub open spec fn named(ge: bool) -> Lang {
    cat(p_name_grammar(), cat(p_s(), def_tail(ge)))
}

/// [9] `EntityValue` without `PEReference` (`dtd::entity_value_without_pe`), for WFC PEs in
/// Internal Subset.
pub open spec fn evp() -> Lang {
    entity_value_without_pe()
}

/// `def_tail(ge)` with its `EntityValue` free of `PEReference`.
pub open spec fn def_tail_w(ge: bool) -> Lang {
    if ge {
        cat(entity_def_with(evp()), close_gt_l())
    } else {
        cat(pe_def_with(evp()), close_gt_l())
    }
}

/// `named(ge)` with its `EntityValue` free of `PEReference`.
pub open spec fn named_w(ge: bool) -> Lang {
    cat(p_name_grammar(), cat(p_s(), def_tail_w(ge)))
}

/// The forms free of `PEReference` are parts of the plain ones.
pub proof fn lemma_w_sub(ge: bool)
    ensures
        sub_lang(def_tail_w(ge), def_tail(ge)),
        sub_lang(named_w(ge), named(ge)),
{
    assert forall|w: Seq<u32>| #[trigger] evp()(w) implies p_entity_value()(w) by {
        lemma_ev_no_pe(w);
    }
    let d1 = if ge { entity_def_with(evp()) } else { pe_def_with(evp()) };
    let d2 = if ge { p_entity_def() } else { p_pe_def() };
    assert(sub_lang(d1, d2));
    assert(sub_lang(close_gt_l(), close_gt_l()));
    lemma_cat_sub(d1, d2, close_gt_l(), close_gt_l());
    assert(def_tail_w(ge) == cat(d1, close_gt_l()));
    assert(def_tail(ge) == cat(d2, close_gt_l()));
    assert(sub_lang(p_s(), p_s()));
    assert(sub_lang(p_name_grammar(), p_name_grammar()));
    lemma_cat_sub(p_s(), p_s(), def_tail_w(ge), def_tail(ge));
    lemma_cat_sub(p_name_grammar(), p_name_grammar(), cat(p_s(), def_tail_w(ge)), cat(p_s(), def_tail(ge)));
}

/// The tail with an `ExternalID` is free of `PEReference` whenever it matches.
proof fn lemma_dtw_ext(ge: bool, t: Seq<u32>, p: int, f: int)
    requires
        0 <= p <= f <= t.len(),
        def_tail(ge)(t.subrange(p, f)),
        p < t.len() ==> t[p] != 0x22 && t[p] != 0x27,
    ensures
        def_tail_w(ge)(t.subrange(p, f)),
{
    let d1 = if ge { entity_def_with(evp()) } else { pe_def_with(evp()) };
    let d2 = if ge { p_entity_def() } else { p_pe_def() };
    assert(def_tail(ge) == cat(d2, close_gt_l()));
    let q = lemma_mid(d2, close_gt_l(), t, p, f);
    if p_entity_value()(t.subrange(p, q)) {
        lemma_ev_head(t.subrange(p, q));
        assert(t.subrange(p, q)[0] == t[p]);
    }
    assert(d1(t.subrange(p, q)));
    lemma_cat_at(d1, close_gt_l(), t, p, q, f);
}

/// The tail with an `EntityValue` ending at `j` is free of `PEReference` when the value has no `%`.
proof fn lemma_dtw_ev(ge: bool, t: Seq<u32>, p: int, j: int, f: int)
    requires
        ends_only(p_entity_value(), t, p, j),
        j <= f <= t.len(),
        close_gt_l()(t.subrange(j, f)),
    ensures
        def_tail_w(ge)(t.subrange(p, f)) == no_pct(t.subrange(p, j)),
{
    lemma_ext_starts();
    let d1 = if ge { entity_def_with(evp()) } else { pe_def_with(evp()) };
    lemma_ev_head(t.subrange(p, j));
    assert(t.subrange(p, j)[0] == t[p]);
    lemma_ev_no_pe(t.subrange(p, j));
    if def_tail_w(ge)(t.subrange(p, f)) {
        let q = lemma_mid(d1, close_gt_l(), t, p, f);
        if evp()(t.subrange(p, q)) {
            lemma_ev_no_pe(t.subrange(p, q));
        } else if ge {
            let z = lemma_mid(p_external_id(), opt(p_ndata_decl()), t, p, q);
            assert(t.subrange(p, z)[0] == t[p]);
        } else {
            assert(t.subrange(p, q)[0] == t[p]);
        }
    }
    if no_pct(t.subrange(p, j)) {
        assert(d1(t.subrange(p, j)));
        lemma_cat_at(d1, close_gt_l(), t, p, j, f);
    }
}

/// `def_tail(ge)` with its `EntityValue` in `ev`.
pub open spec fn def_tail_x(ge: bool, ev: Lang) -> Lang {
    if ge {
        cat(entity_def_with(ev), close_gt_l())
    } else {
        cat(pe_def_with(ev), close_gt_l())
    }
}

/// `named(ge)` with its `EntityValue` in `ev`.
pub open spec fn named_x(ge: bool, ev: Lang) -> Lang {
    cat(p_name_grammar(), cat(p_s(), def_tail_x(ge, ev)))
}

/// [9] `EntityValue` with every `CharRef` to a legal character (`expansion::entity_value_legal`).
pub open spec fn evl() -> Lang {
    entity_value_legal()
}

/// A legal `EntityValue` is an `EntityValue`.
pub proof fn lemma_evl_sub()
    ensures
        sub_lang(evl(), p_entity_value()),
{
    pruvo_xml_spec::interp::dfltlegal::lemma_sub_entity_value_legal();
}

/// The tail with an `EntityValue` ending at `j` has it in `ev` exactly when the value is in `ev`.
proof fn lemma_dtx_ev(ge: bool, ev: Lang, t: Seq<u32>, p: int, j: int, f: int)
    requires
        sub_lang(ev, p_entity_value()),
        ends_only(p_entity_value(), t, p, j),
        j <= f <= t.len(),
        close_gt_l()(t.subrange(j, f)),
    ensures
        def_tail_x(ge, ev)(t.subrange(p, f)) == ev(t.subrange(p, j)),
{
    lemma_ext_starts();
    let d1 = if ge { entity_def_with(ev) } else { pe_def_with(ev) };
    lemma_ev_head(t.subrange(p, j));
    assert(t.subrange(p, j)[0] == t[p]);
    if def_tail_x(ge, ev)(t.subrange(p, f)) {
        let q = lemma_mid(d1, close_gt_l(), t, p, f);
        if ev(t.subrange(p, q)) {
            assert(p_entity_value()(t.subrange(p, q)));
        } else if ge {
            let z = lemma_mid(p_external_id(), opt(p_ndata_decl()), t, p, q);
            assert(t.subrange(p, z)[0] == t[p]);
        } else {
            assert(t.subrange(p, q)[0] == t[p]);
        }
    }
    if ev(t.subrange(p, j)) {
        assert(d1(t.subrange(p, j)));
        lemma_cat_at(d1, close_gt_l(), t, p, j, f);
    }
}

/// The forms with their `EntityValue` in `ev`, a part of `EntityValue`, are parts of the plain ones.
pub proof fn lemma_x_sub(ge: bool, ev: Lang)
    requires
        sub_lang(ev, p_entity_value()),
    ensures
        sub_lang(def_tail_x(ge, ev), def_tail(ge)),
        sub_lang(named_x(ge, ev), named(ge)),
{
    let d1 = if ge { entity_def_with(ev) } else { pe_def_with(ev) };
    let d2 = if ge { p_entity_def() } else { p_pe_def() };
    assert(sub_lang(d1, d2));
    assert(sub_lang(close_gt_l(), close_gt_l()));
    lemma_cat_sub(d1, d2, close_gt_l(), close_gt_l());
    assert(def_tail_x(ge, ev) == cat(d1, close_gt_l()));
    assert(def_tail(ge) == cat(d2, close_gt_l()));
    assert(sub_lang(p_s(), p_s()));
    assert(sub_lang(p_name_grammar(), p_name_grammar()));
    lemma_cat_sub(p_s(), p_s(), def_tail_x(ge, ev), def_tail(ge));
    lemma_cat_sub(p_name_grammar(), p_name_grammar(), cat(p_s(), def_tail_x(ge, ev)), cat(p_s(), def_tail(ge)));
}

/// The tail with an `ExternalID` has its `EntityValue` in `ev` whenever it matches: it has none.
proof fn lemma_dtx_ext(ge: bool, ev: Lang, t: Seq<u32>, p: int, f: int)
    requires
        0 <= p <= f <= t.len(),
        def_tail(ge)(t.subrange(p, f)),
        p < t.len() ==> t[p] != 0x22 && t[p] != 0x27,
    ensures
        def_tail_x(ge, ev)(t.subrange(p, f)),
{
    let d1 = if ge { entity_def_with(ev) } else { pe_def_with(ev) };
    let d2 = if ge { p_entity_def() } else { p_pe_def() };
    assert(def_tail(ge) == cat(d2, close_gt_l()));
    let q = lemma_mid(d2, close_gt_l(), t, p, f);
    if p_entity_value()(t.subrange(p, q)) {
        lemma_ev_head(t.subrange(p, q));
        assert(t.subrange(p, q)[0] == t[p]);
    }
    assert(d1(t.subrange(p, q)));
    lemma_cat_at(d1, close_gt_l(), t, p, q, f);
}

/// `NDataDecl? S? '>'`.
pub open spec fn nd_close() -> Lang {
    cat(opt(p_ndata_decl()), close_gt_l())
}

/// The tails start with a quote or a keyword, so not with white space.
proof fn lemma_tails_start()
    ensures
        starts_outside(ge_tail(), space()),
        starts_outside(pe_tail(), space()),
{
    lemma_ext_starts();
    lemma_literals_det(anything());
    assert forall|w: Seq<u32>| #[trigger] p_entity_def()(w) implies w.len() >= 1 && !space()(w[0]) by {
        if !p_entity_value()(w) {
            assert(w.subrange(0, w.len() as int) =~= w);
            let m = lemma_mid(p_external_id(), opt(p_ndata_decl()), w, 0, w.len() as int);
            assert(w.subrange(0, m)[0] == w[0]);
        }
    }
    assert forall|w: Seq<u32>| #[trigger] p_pe_def()(w) implies w.len() >= 1 && !space()(w[0]) by {
    }
    lemma_starts_cat(p_entity_def(), close_gt_l(), space());
    lemma_starts_cat(p_pe_def(), close_gt_l(), space());
}

/// `NDataDecl? S? '>'` from `j`, with the white space ending at `a`.
proof fn lemma_nd_at(t: Seq<u32>, j: int, a: int, e: int)
    requires
        ws_to(t, j, a),
        j <= e <= t.len(),
    ensures
        nd_close()(t.subrange(j, e)) == (close_gt_l()(t.subrange(j, e)) || (a > j && a <= e && cat(
            lit(str("NDATA")),
            cat(p_s(), cat(p_name_grammar(), close_gt_l())),
        )(t.subrange(a, e)))),
{
    let after = cat(p_s(), cat(p_name_grammar(), close_gt_l()));
    lemma_entity_words();
    lemma_cat_opt_eq(p_ndata_decl(), close_gt_l());
    lemma_assoc(p_s(), cat(lit(str("NDATA")), cat(p_s(), p_name_grammar())), close_gt_l());
    lemma_assoc(lit(str("NDATA")), cat(p_s(), p_name_grammar()), close_gt_l());
    lemma_assoc(p_s(), p_name_grammar(), close_gt_l());
    assert(nd_close() == alt(close_gt_l(), cat(p_s(), cat(lit(str("NDATA")), after))));
    lemma_lit_starts(str("NDATA"), after, space());
    lemma_s_then(cat(lit(str("NDATA")), after), t, j, a, e);
}

/// `NDataDecl? S? '>'` from `j`: after an `ExternalID` in a general entity.
#[verifier::spinoff_prover]
fn rec_ndata_close(t: &[u32], j: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        j <= t@.len(),
    ensures
        one_end(nd_close(), t@, j as int, r.0),
        cost_ok(r.0, r.1@, t@, j as int, 4, 16),
{
    let ndk: [u32; 5] = [0x4E, 0x44, 0x41, 0x54, 0x41];
    let ghost nc = cat(p_name_grammar(), close_gt_l());
    let ghost after = cat(p_s(), nc);
    proof {
        lemma_entity_words();
        assert(ndk@ =~= str("NDATA"));
        lemma_starts_not_name();
        lemma_name_starts();
        lemma_starts_cat(p_name_grammar(), close_gt_l(), space());
    }
    let (a, Ghost(c0)) = run_end(t, j, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| j <= e <= t@.len() implies #[trigger] nd_close()(t@.subrange(j as int, e)) == ((a
            < t@.len() && t@[a as int] == 0x3E && e == a + 1) || (a > j && a <= e && cat(lit(str("NDATA")), after)(
            t@.subrange(a as int, e),
        ))) by {
            lemma_nd_at(t@, j as int, a as int, e);
            lemma_close_gt_at(t@, j as int, a as int, e);
        }
    }
    if a < t.len() && t[a] == 0x3E {
        proof {
            assert forall|e: int| a <= e <= t@.len() implies !#[trigger] cat(lit(str("NDATA")), after)(
                t@.subrange(a as int, e),
            ) by {
                lemma_cat_lit(str("NDATA"), after, t@, a as int, e);
                if a + 5 <= e {
                    assert(t@.subrange(a as int, a + 5)[0] == t@[a as int]);
                }
            }
            assert(nd_close()(t@.subrange(j as int, a + 1)));
        }
        return (Some(a + 1), Ghost(c0 + 1));
    }
    if a == j {
        return (None, Ghost(c0 + 1));
    }
    let (here, Ghost(c1)) = has_at(t, a, ndk.as_slice());
    if !here {
        proof {
            assert forall|e: int| j <= e <= t@.len() implies !#[trigger] nd_close()(t@.subrange(j as int, e)) by {
                if a <= e {
                    lemma_cat_lit(str("NDATA"), after, t@, a as int, e);
                }
            }
        }
        return (None, Ghost(c0 + c1 + 1));
    }
    let _n = t.len();
    proof {
        assert(a + 5 <= _n);
    }
    let b0 = a + 5;
    let (b, Ghost(c2)) = run_end(t, b0, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| j <= e <= t@.len() implies #[trigger] nd_close()(t@.subrange(j as int, e)) == (b > b0
            && b <= e && nc(t@.subrange(b as int, e))) by {
            if a <= e {
                lemma_cat_lit(str("NDATA"), after, t@, a as int, e);
                if b0 <= e {
                    lemma_s_then(nc, t@, b0 as int, b as int, e);
                }
            }
        }
    }
    if b == b0 {
        return (None, Ghost(c0 + c1 + c2 + 1));
    }
    let (nm, Ghost(c3)) = rec_name(t, b);
    let n = match nm {
        Some(n) => n,
        None => {
            proof {
                assert forall|e: int| j <= e <= t@.len() implies !#[trigger] nd_close()(t@.subrange(j as int, e)) by {
                    if b <= e && nc(t@.subrange(b as int, e)) {
                        let z = lemma_mid(p_name_grammar(), close_gt_l(), t@, b as int, e);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + c2 + c3 + 1));
        },
    };
    let (rf, Ghost(c4)) = rec_close_gt(t, n);
    proof {
        assert forall|e: int| j <= e <= t@.len() implies #[trigger] nd_close()(t@.subrange(j as int, e)) == (match rf {
            Some(f) => e == f,
            None => false,
        }) by {
            if b <= e {
                lemma_name_then(close_gt_l(), t@, b as int, n as int, e);
            }
        }
        if let Some(f) = rf {
            assert(nd_close()(t@.subrange(j as int, f as int)));
        }
    }
    (rf, Ghost(c0 + c1 + c2 + c3 + c4 + 1))
}

/// `EntityDef S? '>'` (`ge`) or `PEDef S? '>'` from `p`: a quote starts an `EntityValue`,
/// anything else an `ExternalID`.
#[verifier::spinoff_prover]
pub(crate) fn rec_def_tail(t: &[u32], p: usize, ge: bool, lg: bool) -> (r: (Option<usize>, bool, bool, Ghost<nat>))
    requires
        p <= t@.len(),
    ensures
        one_end(def_tail(ge), t@, p as int, r.0),
        r.0 matches Some(f) ==> r.1 == def_tail_w(ge)(t@.subrange(p as int, f as int)),
        lg ==> (r.0 matches Some(f) ==> r.2 == def_tail_x(ge, evl())(t@.subrange(p as int, f as int))),
        cost_ok(r.0, r.3@, t@, p as int, if lg { 18 } else { 11 }, if lg { 46 } else { 42 }),
{
    let ghost ev_c = cat(p_entity_value(), close_gt_l());
    let ghost ex_c = if ge {
        cat(p_external_id(), nd_close())
    } else {
        cat(p_external_id(), close_gt_l())
    };
    proof {
        lemma_cat_alt_eq(p_entity_value(), cat(p_external_id(), opt(p_ndata_decl())), close_gt_l());
        lemma_assoc(p_external_id(), opt(p_ndata_decl()), close_gt_l());
        lemma_cat_alt_eq(p_entity_value(), p_external_id(), close_gt_l());
        if ge {
            assert(def_tail(ge) == alt(ev_c, ex_c));
        } else {
            assert(def_tail(ge) == alt(ev_c, ex_c));
        }
        lemma_ext_starts();
        lemma_literals_det(anything());
    }
    if p < t.len() && (t[p] == 0x22 || t[p] == 0x27) {
        let (rv, Ghost(c0)) = rec_entity_value(t, p);
        let (rf, Ghost(c1)) = match rv {
            Some(j) => rec_close_gt(t, j),
            None => (None, Ghost(0nat)),
        };
        proof {
            lemma_cat_ends(p_entity_value(), close_gt_l(), t@, p as int, rv, rf);
            assert forall|k: int| p <= k <= t@.len() implies !#[trigger] p_external_id()(t@.subrange(p as int, k)) by {
                if p_external_id()(t@.subrange(p as int, k)) {
                    assert(t@.subrange(p as int, k)[0] == t@[p as int]);
                }
            }
            if ge {
                lemma_cat_ends(p_external_id(), nd_close(), t@, p as int, None, None);
            } else {
                lemma_cat_ends(p_external_id(), close_gt_l(), t@, p as int, None, None);
            }
            lemma_alt_ends(ev_c, ex_c, t@, p as int, rf, None);
        }
        if let (Some(j), Some(_f)) = (rv, rf) {
            let (pc, Ghost(c2)) = has_pct(t, p, j);
            proof {
                lemma_dtw_ev(ge, t@, p as int, j as int, _f as int);
            }
            if lg {
                let (ok_l, Ghost(c3)) = crate::lex::ev_legal(t, p, j);
                proof {
                    lemma_evl_sub();
                    lemma_dtx_ev(ge, evl(), t@, p as int, j as int, _f as int);
                }
                return (rf, !pc, ok_l, Ghost(c0 + c1 + c2 + c3 + 1));
            }
            return (rf, !pc, true, Ghost(c0 + c1 + c2 + 1));
        }
        return (rf, true, true, Ghost(c0 + c1 + 1));
    }
    let (rx, Ghost(c0)) = rec_external_id(t, p);
    let (rf, Ghost(c1)) = match rx {
        Some(je) => if ge {
            rec_ndata_close(t, je)
        } else {
            rec_close_gt(t, je)
        },
        None => (None, Ghost(0nat)),
    };
    proof {
        assert forall|k: int| p <= k <= t@.len() implies !#[trigger] p_entity_value()(t@.subrange(p as int, k)) by {
            if p_entity_value()(t@.subrange(p as int, k)) {
                assert(t@.subrange(p as int, k)[0] == t@[p as int]);
            }
        }
        lemma_cat_ends(p_entity_value(), close_gt_l(), t@, p as int, None, None);
        if ge {
            lemma_cat_ends(p_external_id(), nd_close(), t@, p as int, rx, rf);
        } else {
            lemma_cat_ends(p_external_id(), close_gt_l(), t@, p as int, rx, rf);
        }
        lemma_alt_ends(ev_c, ex_c, t@, p as int, None, rf);
        if let Some(f) = rf {
            lemma_dtw_ext(ge, t@, p as int, f as int);
            lemma_dtx_ext(ge, evl(), t@, p as int, f as int);
        }
    }
    (rf, true, true, Ghost(c0 + c1 + 1))
}

/// `Name S` and the tail from `m`.
#[verifier::spinoff_prover]
fn rec_named(t: &[u32], m: usize, ge: bool, lg: bool) -> (r: (Option<usize>, bool, bool, Ghost<nat>))
    requires
        m <= t@.len(),
    ensures
        one_end(named(ge), t@, m as int, r.0),
        r.0 matches Some(f) ==> r.1 == named_w(ge)(t@.subrange(m as int, f as int)),
        lg ==> (r.0 matches Some(f) ==> r.2 == named_x(ge, evl())(t@.subrange(m as int, f as int))),
        cost_ok(r.0, r.3@, t@, m as int, if lg { 18 } else { 11 }, if lg { 50 } else { 46 }),
{
    let ghost rest = cat(p_s(), def_tail(ge));
    proof {
        lemma_starts_not_name();
        lemma_tails_start();
        lemma_starts_cat(p_s(), def_tail(ge), name_char());
        lemma_w_sub(ge);
        assert(starts_outside(def_tail(ge), space()));
        lemma_starts_sub(def_tail_w(ge), def_tail(ge), space());
        lemma_starts_cat(p_s(), def_tail_w(ge), name_char());
    }
    let (nm, Ghost(c0)) = rec_name(t, m);
    let n = match nm {
        Some(n) => n,
        None => {
            proof {
                assert forall|e: int| m <= e <= t@.len() implies !#[trigger] named(ge)(t@.subrange(m as int, e)) by {
                    if named(ge)(t@.subrange(m as int, e)) {
                        let z = lemma_mid(p_name_grammar(), rest, t@, m as int, e);
                    }
                }
            }
            return (None, false, false, Ghost(c0));
        },
    };
    let (a, Ghost(c1)) = run_end(t, n, &is_space, Ghost(space()));
    let (rt, ok, okl, Ghost(c2)) = if a == n {
        (None, false, false, Ghost(0nat))
    } else {
        rec_def_tail(t, a, ge, lg)
    };
    proof {
        assert forall|e: int| m <= e <= t@.len() implies #[trigger] named(ge)(t@.subrange(m as int, e)) == (match rt {
            Some(f) => e == f,
            None => false,
        }) by {
            lemma_name_then(rest, t@, m as int, n as int, e);
            if n <= e {
                lemma_s_then(def_tail(ge), t@, n as int, a as int, e);
            }
        }
        if let Some(f) = rt {
            assert(named(ge)(t@.subrange(m as int, f as int)));
            lemma_name_then(cat(p_s(), def_tail_w(ge)), t@, m as int, n as int, f as int);
            lemma_s_then(def_tail_w(ge), t@, n as int, a as int, f as int);
            if lg {
                lemma_evl_sub();
                lemma_x_sub(ge, evl());
                lemma_starts_sub(def_tail_x(ge, evl()), def_tail(ge), space());
                lemma_starts_cat(p_s(), def_tail_x(ge, evl()), name_char());
                lemma_name_then(cat(p_s(), def_tail_x(ge, evl())), t@, m as int, n as int, f as int);
                lemma_s_then(def_tail_x(ge, evl()), t@, n as int, a as int, f as int);
            }
        }
    }
    (rt, ok, okl, Ghost(c0 + c1 + c2))
}

/// Production [70] `EntityDecl` from `i`: [71] `GEDecl` or [72] `PEDecl`, told apart by the `%`
/// after `<!ENTITY S`.
#[verifier::spinoff_prover]
pub fn rec_entity_decl(t: &[u32], i: usize, lg: bool) -> (r: (Option<usize>, bool, bool, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_entity_decl(), t@, i as int, r.0),
        r.0 matches Some(f) ==> r.1 == entity_decl_with(evp())(t@.subrange(i as int, f as int)),
        lg ==> (r.0 matches Some(f) ==> r.2 == entity_decl_with(evl())(t@.subrange(i as int, f as int))),
        cost_ok(r.0, r.3@, t@, i as int, if lg { 18 } else { 11 }, if lg { 70 } else { 66 }),
{
    let open: [u32; 8] = [0x3C, 0x21, 0x45, 0x4E, 0x54, 0x49, 0x54, 0x59];
    let ghost pct = cat(lit(str("%")), cat(p_s(), named(false)));
    let ghost pct_w = cat(lit(str("%")), cat(p_s(), named_w(false)));
    proof {
        lemma_entity_decl_w();
        lemma_entity_words();
        assert(open@ =~= str("<!ENTITY"));
        assert(p_ge_decl() == cat(lit(str("<!ENTITY")), cat(p_s(), named(true))));
        assert(p_pe_decl() == cat(lit(str("<!ENTITY")), cat(p_s(), pct)));
        lemma_name_starts();
        lemma_starts_cat(p_name_grammar(), cat(p_s(), def_tail(true)), space());
        lemma_lit_starts(str("%"), cat(p_s(), named(false)), space());
        lemma_starts_cat(p_name_grammar(), cat(p_s(), def_tail(false)), space());
    }
    let (here, Ghost(c0)) = has_at(t, i, open.as_slice());
    if !here {
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_ge_decl()(t@.subrange(i as int, e))
                && !p_pe_decl()(t@.subrange(i as int, e)) by {
                lemma_cat_lit(str("<!ENTITY"), cat(p_s(), named(true)), t@, i as int, e);
                lemma_cat_lit(str("<!ENTITY"), cat(p_s(), pct), t@, i as int, e);
            }
        }
        return (None, false, false, Ghost(c0));
    }
    let _n = t.len();
    proof {
        assert(i + 8 <= _n);
    }
    let k = i + 8;
    let (m, Ghost(c1)) = run_end(t, k, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_ge_decl()(t@.subrange(i as int, e)) == (m > k
            && m <= e && named(true)(t@.subrange(m as int, e))) by {
            lemma_cat_lit(str("<!ENTITY"), cat(p_s(), named(true)), t@, i as int, e);
            if k <= e {
                lemma_s_then(named(true), t@, k as int, m as int, e);
            }
        }
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_pe_decl()(t@.subrange(i as int, e)) == (m > k
            && m <= e && pct(t@.subrange(m as int, e))) by {
            lemma_cat_lit(str("<!ENTITY"), cat(p_s(), pct), t@, i as int, e);
            if k <= e {
                lemma_s_then(pct, t@, k as int, m as int, e);
            }
        }
    }
    if m == k {
        return (None, false, false, Ghost(c0 + c1 + 1));
    }
    if m < t.len() && t[m] == 0x25 {
        let m1 = m + 1;
        let (m2, Ghost(c2)) = run_end(t, m1, &is_space, Ghost(space()));
        let (rt, ok, okl, Ghost(c3)) = if m2 == m1 {
            (None, false, false, Ghost(0nat))
        } else {
            rec_named(t, m2, false, lg)
        };
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_ge_decl()(t@.subrange(i as int, e)) by {
                if m <= e && named(true)(t@.subrange(m as int, e)) {
                    let z = lemma_mid(p_name_grammar(), cat(p_s(), def_tail(true)), t@, m as int, e);
                    lemma_name_grammar(t@.subrange(m as int, z));
                    assert(t@.subrange(m as int, z)[0] == t@[m as int]);
                }
            }
            assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_pe_decl()(t@.subrange(i as int, e)) == (
            match rt {
                Some(f) => e == f,
                None => false,
            }) by {
                if m <= e {
                    lemma_cat_lit(str("%"), cat(p_s(), named(false)), t@, m as int, e);
                    if m1 <= e {
                        assert(t@.subrange(m as int, m + 1) =~= seq![0x25u32]);
                        lemma_s_then(named(false), t@, m1 as int, m2 as int, e);
                    }
                }
            }
            if let Some(f) = rt {
                assert(p_pe_decl()(t@.subrange(i as int, f as int)));
                let e = f as int;
                assert(!p_ge_decl()(t@.subrange(i as int, e)));
                lemma_cat_lit(str("<!ENTITY"), cat(p_s(), pct_w), t@, i as int, e);
                lemma_s_then(pct_w, t@, k as int, m as int, e);
                lemma_cat_lit(str("%"), cat(p_s(), named_w(false)), t@, m as int, e);
                assert(t@.subrange(m as int, m + 1) =~= seq![0x25u32]);
                lemma_s_then(named_w(false), t@, m1 as int, m2 as int, e);
                if lg {
                    lemma_evl_sub();
                    lemma_entity_decl_x(evl());
                    let pct_x = cat(lit(str("%")), cat(p_s(), named_x(false, evl())));
                    lemma_cat_lit(str("<!ENTITY"), cat(p_s(), pct_x), t@, i as int, e);
                    lemma_s_then(pct_x, t@, k as int, m as int, e);
                    lemma_cat_lit(str("%"), cat(p_s(), named_x(false, evl())), t@, m as int, e);
                    lemma_s_then(named_x(false, evl()), t@, m1 as int, m2 as int, e);
                    if ge_decl_with(evl())(t@.subrange(i as int, e)) {
                        assert(p_ge_decl()(t@.subrange(i as int, e)));
                    }
                }
            }
            lemma_alt_ends(p_ge_decl(), p_pe_decl(), t@, i as int, None, rt);
        }
        return (rt, ok, okl, Ghost(c0 + c1 + c2 + c3 + 1));
    }
    let (rt, ok, okl, Ghost(c2)) = rec_named(t, m, true, lg);
    proof {
        assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_pe_decl()(t@.subrange(i as int, e)) by {
            if m <= e {
                lemma_cat_lit(str("%"), cat(p_s(), named(false)), t@, m as int, e);
                if m + 1 <= e {
                    assert(t@.subrange(m as int, m + 1)[0] == t@[m as int]);
                }
            }
        }
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_ge_decl()(t@.subrange(i as int, e)) == (match rt {
            Some(f) => e == f,
            None => false,
        }) by {
        }
        if let Some(f) = rt {
            assert(p_ge_decl()(t@.subrange(i as int, f as int)));
            let e = f as int;
            assert(!p_pe_decl()(t@.subrange(i as int, e)));
            lemma_cat_lit(str("<!ENTITY"), cat(p_s(), named_w(true)), t@, i as int, e);
            lemma_s_then(named_w(true), t@, k as int, m as int, e);
            if lg {
                lemma_evl_sub();
                lemma_entity_decl_x(evl());
                lemma_cat_lit(str("<!ENTITY"), cat(p_s(), named_x(true, evl())), t@, i as int, e);
                lemma_s_then(named_x(true, evl()), t@, k as int, m as int, e);
                if pe_decl_with(evl())(t@.subrange(i as int, e)) {
                    assert(p_pe_decl()(t@.subrange(i as int, e)));
                }
            }
        }
        lemma_alt_ends(p_ge_decl(), p_pe_decl(), t@, i as int, rt, None);
    }
    (rt, ok, okl, Ghost(c0 + c1 + c2 + 1))
}

/// An entity declaration free of `PEReference` is an entity declaration.
pub proof fn lemma_entity_decl_sub()
    ensures
        sub_lang(entity_decl_with(evp()), p_entity_decl()),
{
    lemma_entity_decl_w();
}

/// The entity declarations free of `PEReference`, in the form `rec_entity_decl` reads, and the
/// facts it needs about them.
pub(crate) proof fn lemma_entity_decl_w()
    ensures
        ge_decl_with(evp()) == cat(lit(str("<!ENTITY")), cat(p_s(), named_w(true))),
        pe_decl_with(evp()) == cat(lit(str("<!ENTITY")), cat(p_s(), cat(lit(str("%")), cat(p_s(), named_w(false))))),
        sub_lang(ge_decl_with(evp()), p_ge_decl()),
        sub_lang(pe_decl_with(evp()), p_pe_decl()),
        starts_outside(named_w(true), space()),
        starts_outside(named_w(false), space()),
        starts_outside(cat(lit(str("%")), cat(p_s(), named_w(false))), space()),
{
    lemma_entity_words();
    lemma_w_sub(true);
    lemma_w_sub(false);
    lemma_name_starts();
    lemma_starts_cat(p_name_grammar(), cat(p_s(), def_tail(true)), space());
    lemma_starts_cat(p_name_grammar(), cat(p_s(), def_tail(false)), space());
    lemma_starts_sub(named_w(true), named(true), space());
    lemma_starts_sub(named_w(false), named(false), space());
    lemma_lit_starts(str("%"), cat(p_s(), named_w(false)), space());
    let lt = lit(str("<!ENTITY"));
    let pc = lit(str("%"));
    assert(sub_lang(lt, lt));
    assert(sub_lang(pc, pc));
    assert(sub_lang(p_s(), p_s()));
    lemma_cat_sub(p_s(), p_s(), named_w(true), named(true));
    lemma_cat_sub(lt, lt, cat(p_s(), named_w(true)), cat(p_s(), named(true)));
    lemma_cat_sub(p_s(), p_s(), named_w(false), named(false));
    lemma_cat_sub(pc, pc, cat(p_s(), named_w(false)), cat(p_s(), named(false)));
    lemma_cat_sub(p_s(), p_s(), cat(pc, cat(p_s(), named_w(false))), cat(pc, cat(p_s(), named(false))));
    lemma_cat_sub(
        lt,
        lt,
        cat(p_s(), cat(pc, cat(p_s(), named_w(false)))),
        cat(p_s(), cat(pc, cat(p_s(), named(false)))),
    );
    assert(p_ge_decl() == cat(lt, cat(p_s(), named(true))));
    assert(p_pe_decl() == cat(lt, cat(p_s(), cat(pc, cat(p_s(), named(false))))));
}

/// `lemma_entity_decl_w` for entity values in `ev`, a part of `EntityValue`.
pub(crate) proof fn lemma_entity_decl_x(ev: Lang)
    requires
        sub_lang(ev, p_entity_value()),
    ensures
        ge_decl_with(ev) == cat(lit(str("<!ENTITY")), cat(p_s(), named_x(true, ev))),
        pe_decl_with(ev) == cat(lit(str("<!ENTITY")), cat(p_s(), cat(lit(str("%")), cat(p_s(), named_x(false, ev))))),
        sub_lang(ge_decl_with(ev), p_ge_decl()),
        sub_lang(pe_decl_with(ev), p_pe_decl()),
        starts_outside(named_x(true, ev), space()),
        starts_outside(named_x(false, ev), space()),
        starts_outside(cat(lit(str("%")), cat(p_s(), named_x(false, ev))), space()),
{
    lemma_entity_words();
    lemma_x_sub(true, ev);
    lemma_x_sub(false, ev);
    lemma_name_starts();
    lemma_starts_cat(p_name_grammar(), cat(p_s(), def_tail(true)), space());
    lemma_starts_cat(p_name_grammar(), cat(p_s(), def_tail(false)), space());
    lemma_starts_sub(named_x(true, ev), named(true), space());
    lemma_starts_sub(named_x(false, ev), named(false), space());
    lemma_lit_starts(str("%"), cat(p_s(), named_x(false, ev)), space());
    let lt = lit(str("<!ENTITY"));
    let pc = lit(str("%"));
    assert(sub_lang(lt, lt));
    assert(sub_lang(pc, pc));
    assert(sub_lang(p_s(), p_s()));
    lemma_cat_sub(p_s(), p_s(), named_x(true, ev), named(true));
    lemma_cat_sub(lt, lt, cat(p_s(), named_x(true, ev)), cat(p_s(), named(true)));
    lemma_cat_sub(p_s(), p_s(), named_x(false, ev), named(false));
    lemma_cat_sub(pc, pc, cat(p_s(), named_x(false, ev)), cat(p_s(), named(false)));
    lemma_cat_sub(p_s(), p_s(), cat(pc, cat(p_s(), named_x(false, ev))), cat(pc, cat(p_s(), named(false))));
    lemma_cat_sub(
        lt,
        lt,
        cat(p_s(), cat(pc, cat(p_s(), named_x(false, ev)))),
        cat(p_s(), cat(pc, cat(p_s(), named(false)))),
    );
    assert(p_ge_decl() == cat(lt, cat(p_s(), named(true))));
    assert(p_pe_decl() == cat(lt, cat(p_s(), cat(pc, cat(p_s(), named(false))))));
}

} // verus!
