//! The whole document for the recognize stage (decision 0018, step 3d): [1] `document`, read as
//! `XMLDecl?`, a run of `Misc`, then `doctypedecl` and another run if `<!D` comes next, the
//! document element, and a last run of `Misc` that must reach the end of the text.
//! `rec_document` returns the document's skeleton exactly when the text matches [1].

#[cfg(verus_only)]
use crate::decls::lemma_name_class;
#[cfg(verus_only)]
use crate::doctype::lemma_md_heads;
#[cfg(verus_only)]
use crate::doctype::lemma_tail_forms;
use crate::doctype::rec_doctypedecl;
use crate::element::rec_element;
#[cfg(verus_only)]
use crate::element::tags_atts;
#[cfg(verus_only)]
use crate::lex::cost_ok;
#[cfg(verus_only)]
use crate::lex::one_end;
#[cfg(verus_only)]
use crate::prolog::after_misc;
use crate::prolog::rec_misc_run;
#[cfg(verus_only)]
use crate::seq::*;
use crate::skeleton::{Body, Doctype, Item, Skeleton};
#[cfg(verus_only)]
use crate::skeleton::{
    body_ok, doctype_ok, items_tile, misc_kind, skel_subset, skeleton_ok, sub_x,
};
use crate::xmldecl::rec_xml_decl;
#[cfg(verus_only)]
use crate::xmldecl::{lemma_kv_head, lemma_xml_words, val};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::document::p_document;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_doctypedecl;
#[cfg(verus_only)]
use pruvo_xml_spec::element::*;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{doctypedecl_with, empty_when_empty, prolog_with};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::doc_split_raw;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::element::lemma_element_fixpoint;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_cat_lit_right;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::pi::lemma_xml_any_case;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::prolog_layout::kv;
#[cfg(verus_only)]
use pruvo_xml_spec::names::*;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::{p_pi, p_pi_target, pi_content, xml_any_case};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{p_misc, p_prolog, p_version_info, p_xml_decl};
use vstd::prelude::*;

verus! {

// --- How the parts start ------------------------------------------------------------------------

/// A tag `'<' Name ... u` starts with `<` and a name start character, and has at least three
/// characters.
proof fn lemma_tag_head(u: Seq<u32>, w: Seq<u32>)
    requires
        u.len() >= 1,
        cat(
            lit(str("<")),
            cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(u)))),
        )(w),
    ensures
        w.len() >= 3,
        w[0] == 0x3C,
        p_name_start_char(w[1]),
{
    reveal_strlit("<");
    assert(str("<") =~= seq![0x3Cu32]);
    let c = cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(u)));
    let b = cat(p_name_grammar(), c);
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    lemma_cat_lit(str("<"), b, w, 0, n);
    assert(w.subrange(0, 1)[0] == w[0]);
    let q = lemma_mid(p_name_grammar(), c, w, 1, n);
    lemma_name_grammar(w.subrange(1, q));
    assert(w.subrange(1, q)[0] == w[1]);
    let r = lemma_mid(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(u)), w, q, n);
    lemma_cat_lit_right(opt(p_s()), u, w.subrange(r, n));
}

/// [39] `element` starts with `<` and a name start character, and has at least three characters.
pub proof fn lemma_element_head(w: Seq<u32>)
    requires
        p_element()(w),
    ensures
        w.len() >= 3,
        w[0] == 0x3C,
        p_name_start_char(w[1]),
{
    reveal_strlit(">");
    reveal_strlit("/>");
    assert(str(">") =~= seq![0x3Eu32]);
    assert(str("/>") =~= seq![0x2Fu32, 0x3E]);
    lemma_element_fixpoint(w);
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    if p_empty_elem_tag()(w) {
        lemma_tag_head(str("/>"), w);
    } else {
        let q = lemma_mid(p_stag(), cat(p_content(), p_etag()), w, 0, n);
        lemma_tag_head(str(">"), w.subrange(0, q));
        assert(w.subrange(0, q)[0] == w[0]);
        assert(w.subrange(0, q)[1] == w[1]);
    }
}

/// `element Misc*`, what ends the document.
pub open spec fn tail_y() -> Lang {
    cat(p_element(), star(p_misc()))
}

/// `(doctypedecl Misc*)? element Misc*`, what follows the first run of `Misc`.
pub open spec fn tail_w() -> Lang {
    cat(opt(cat(p_doctypedecl(), star(p_misc()))), tail_y())
}

/// [1] as `XMLDecl?`, a run of `Misc` and `tail_w`; and `tail_w` as its two forms.
pub proof fn lemma_document_form()
    ensures
        p_document() == cat(opt(p_xml_decl()), star_then(p_misc(), tail_w())),
        tail_w() == alt(tail_y(), cat(p_doctypedecl(), star_then(p_misc(), tail_y()))),
{
    let m = star(p_misc());
    let c = opt(cat(p_doctypedecl(), m));
    lemma_assoc(opt(p_xml_decl()), cat(m, c), tail_y());
    lemma_assoc(m, c, tail_y());
    lemma_cat_opt_eq(cat(p_doctypedecl(), m), tail_y());
    lemma_assoc(p_doctypedecl(), m, tail_y());
}

/// Neither tail starts like a `Misc`.
pub proof fn lemma_tails_after_misc()
    ensures
        after_misc(tail_y()),
        after_misc(tail_w()),
{
    assert forall|w: Seq<u32>| #[trigger] tail_y()(w) implies w.len() >= 3 && w[0] == 0x3C && w[1] != 0x3F && !(w[1]
        == 0x21 && w[2] == 0x2D) by {
        let n = w.len() as int;
        assert(w.subrange(0, n) =~= w);
        let q = lemma_mid(p_element(), star(p_misc()), w, 0, n);
        lemma_element_head(w.subrange(0, q));
        assert(w.subrange(0, q)[0] == w[0]);
        assert(w.subrange(0, q)[1] == w[1]);
    }
    lemma_document_form();
    lemma_tail_forms();
    reveal_strlit("<!DOCTYPE");
    assert(str("<!DOCTYPE") =~= seq![0x3Cu32, 0x21, 0x44, 0x4F, 0x43, 0x54, 0x59, 0x50, 0x45]);
    assert forall|w: Seq<u32>| #[trigger] tail_w()(w) implies w.len() >= 3 && w[0] == 0x3C && w[1] != 0x3F && !(w[1]
        == 0x21 && w[2] == 0x2D) by {
        if !tail_y()(w) {
            let n = w.len() as int;
            assert(w.subrange(0, n) =~= w);
            let q = lemma_mid(p_doctypedecl(), star_then(p_misc(), tail_y()), w, 0, n);
            let b = choose|b: Lang| p_doctypedecl() == cat(lit(str("<!DOCTYPE")), b);
            lemma_lit_char(str("<!DOCTYPE"), b, w, 0, q, 0);
            lemma_lit_char(str("<!DOCTYPE"), b, w, 0, q, 1);
            lemma_lit_char(str("<!DOCTYPE"), b, w, 0, q, 2);
            lemma_cat_lit(str("<!DOCTYPE"), b, w, 0, q);
        }
    }
}

// --- The XML declaration at the start -----------------------------------------------------------

/// An XML declaration at the start opens with `<?xml` and white space.
#[verifier::spinoff_prover]
proof fn lemma_xd_head(t: Seq<u32>, x: int)
    requires
        0 <= x <= t.len(),
        p_xml_decl()(t.subrange(0, x)),
    ensures
        6 <= t.len(),
        t[0] == 0x3C && t[1] == 0x3F && t[2] == 0x78 && t[3] == 0x6D && t[4] == 0x6C,
        space()(t[5]),
{
    lemma_xml_words();
    let rest = cat(p_version_info(), crate::xmldecl::ed_rest());
    lemma_cat_lit(str("<?xml"), rest, t, 0, x);
    assert(t.subrange(0, 5)[0] == t[0]);
    assert(t.subrange(0, 5)[1] == t[1]);
    assert(t.subrange(0, 5)[2] == t[2]);
    assert(t.subrange(0, 5)[3] == t[3]);
    assert(t.subrange(0, 5)[4] == t[4]);
    let q0 = lemma_mid(p_version_info(), crate::xmldecl::ed_rest(), t, 5, x);
    let kvr = cat(
        lit(str("version")),
        cat(pruvo_xml_spec::prolog::p_eq(), pruvo_xml_spec::interp::prolog_layout::quoted(val(0))),
    );
    let s1 = lemma_mid(p_s(), kvr, t, 5, q0);
    lemma_plus_class(space(), t.subrange(5, s1));
    assert(t.subrange(5, s1)[0] == t[5]);
}

/// `<?xml` and white space open no PI: its target would be `xml`.
#[verifier::spinoff_prover]
proof fn lemma_xml_no_pi(t: Seq<u32>, e: int)
    requires
        6 <= t.len(),
        t[0] == 0x3C && t[1] == 0x3F && t[2] == 0x78 && t[3] == 0x6D && t[4] == 0x6C,
        space()(t[5]),
        0 <= e <= t.len(),
    ensures
        !p_pi()(t.subrange(0, e)),
{
    lemma_name_class();
    if p_pi()(t.subrange(0, e)) {
        reveal_strlit("<?");
        reveal_strlit("?>");
        assert(str("<?") =~= seq![0x3Cu32, 0x3F]);
        assert(str("?>") =~= seq![0x3Fu32, 0x3E]);
        let osc = opt(cat(p_s(), pi_content()));
        let x2 = cat(cat(p_pi_target(), osc), lit(str("?>")));
        lemma_cat_lit(str("<?"), x2, t, 0, e);
        let r = lemma_mid(cat(p_pi_target(), osc), lit(str("?>")), t, 2, e);
        let q = lemma_mid(p_pi_target(), osc, t, 2, r);
        let nm = t.subrange(2, q);
        lemma_name_grammar(nm);
        if q > 5 {
            assert(nm[3] == t[5]);
            assert(p_name_char(nm[3]));
            assert(name_char()(t[5]));
        } else if q == 5 {
            lemma_xml_any_case(nm);
            assert(nm[0] == t[2]);
            assert(nm[1] == t[3]);
            assert(nm[2] == t[4]);
        } else {
            if r == q {
                assert(t.subrange(r, e)[0] == t[q]);
            } else {
                let s2 = lemma_mid(p_s(), pi_content(), t, q, r);
                lemma_plus_class(space(), t.subrange(q, s2));
                assert(t.subrange(q, s2)[0] == t[q]);
            }
        }
    }
}

/// With an XML declaration at the start, nothing else of [1] starts there.
pub proof fn lemma_xd_alone(t: Seq<u32>, x: int, e: int)
    requires
        0 <= x <= t.len(),
        p_xml_decl()(t.subrange(0, x)),
        0 <= e <= t.len(),
    ensures
        !p_misc()(t.subrange(0, e)),
        !tail_w()(t.subrange(0, e)),
{
    lemma_xd_head(t, x);
    lemma_xml_no_pi(t, e);
    lemma_md_heads(t, 0, e);
    if p_s()(t.subrange(0, e)) {
        lemma_plus_class(space(), t.subrange(0, e));
        assert(t.subrange(0, e)[0] == t[0]);
    }
    lemma_tails_after_misc();
    if tail_w()(t.subrange(0, e)) {
        assert(t.subrange(0, e)[1] == t[1]);
    }
}

/// `tail_w` from `m`: with `<!D` there it is the `doctypedecl` form, otherwise `tail_y`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_w_at(t: Seq<u32>, m: int, e: int)
    requires
        0 <= m <= e <= t.len(),
    ensures
        (m + 3 <= t.len() && t[m] == 0x3C && t[m + 1] == 0x21 && t[m + 2] == 0x44) ==> tail_w()(t.subrange(m, e)) == cat(
            p_doctypedecl(),
            star_then(p_misc(), tail_y()),
        )(t.subrange(m, e)),
        !(m + 3 <= t.len() && t[m] == 0x3C && t[m + 1] == 0x21 && t[m + 2] == 0x44) ==> tail_w()(t.subrange(m, e))
            == tail_y()(t.subrange(m, e)),
{
    let dt = cat(p_doctypedecl(), star_then(p_misc(), tail_y()));
    lemma_document_form();
    lemma_tails_after_misc();
    reveal_strlit("<!DOCTYPE");
    assert(str("<!DOCTYPE") =~= seq![0x3Cu32, 0x21, 0x44, 0x4F, 0x43, 0x54, 0x59, 0x50, 0x45]);
    if tail_y()(t.subrange(m, e)) {
        let q = lemma_mid(p_element(), star(p_misc()), t, m, e);
        lemma_element_head(t.subrange(m, q));
        assert(t.subrange(m, q)[1] == t[m + 1]);
    }
    if dt(t.subrange(m, e)) {
        let q = lemma_mid(p_doctypedecl(), star_then(p_misc(), tail_y()), t, m, e);
        let b = choose|b: Lang| p_doctypedecl() == cat(lit(str("<!DOCTYPE")), b);
        lemma_lit_char(str("<!DOCTYPE"), b, t, m, q, 0);
        lemma_lit_char(str("<!DOCTYPE"), b, t, m, q, 1);
        lemma_lit_char(str("<!DOCTYPE"), b, t, m, q, 2);
    }
}

// --- The recognizer -----------------------------------------------------------------------------

/// `element Misc*` from `p` to the end of the text, with its body.
#[verifier::spinoff_prover]
pub fn rec_tail_y(t: &[u32], p: usize) -> (r: (Option<Body>, Ghost<nat>))
    requires
        p <= t@.len(),
    ensures
        r.0 is Some == tail_y()(t@.subrange(p as int, t@.len() as int)),
        r.0 matches Some(b) ==> b.el_start == p && body_ok(t@, b),
        r.1@ <= 57 * (t@.len() - p) + 70,
{
    let n = t.len();
    let (re, evs, atts, Ghost(c0)) = rec_element(t, p);
    match re {
        None => {
            proof {
                if tail_y()(t@.subrange(p as int, n as int)) {
                    let q = lemma_mid(p_element(), star(p_misc()), t@, p as int, n as int);
                }
            }
            (None, Ghost(c0 + 1))
        },
        Some(f) => {
            let (m, v, Ghost(c1)) = rec_misc_run(t, f);
            proof {
                assert(ends_only(p_element(), t@, p as int, f as int));
                lemma_cat_one(p_element(), star(p_misc()), t@, p as int, f as int, n as int);
            }
            if m == n {
                (Some(Body { el_start: p, el_end: f, events: evs, atts, misc: v }), Ghost(c0 + c1 + 1))
            } else {
                (None, Ghost(c0 + c1 + 1))
            }
        },
    }
}

/// What comes between `m` and the document element at `i`: the declaration `d` and the `Misc`
/// after it, which the items `v` cover, or nothing.
pub open spec fn before_body(t: Seq<u32>, d: Option<Doctype>, v: Seq<Item>, m: int, i: int) -> bool {
    match d {
        Some(d) => {
            &&& d.start == m && d.end <= i
            &&& doctype_ok(t, d)
            &&& star(p_misc())(t.subrange(d.end as int, i))
            &&& items_tile(t, v, d.end as int, i, misc_kind())
        },
        None => i == m && v.len() == 0,
    }
}

/// `(doctypedecl Misc*)? element Misc*` from `m` to the end of the text: `<!D` starts the
/// `doctypedecl`. On a match, the declaration if any, the `Misc` after it, and the body.
#[verifier::spinoff_prover]
pub fn rec_tail_w(t: &[u32], m: usize) -> (r: (Option<Doctype>, Vec<Item>, Option<Body>, Ghost<nat>))
    requires
        m <= t@.len(),
    ensures
        r.2 is Some == tail_w()(t@.subrange(m as int, t@.len() as int)),
        r.2 matches Some(b) ==> body_ok(t@, b) && before_body(t@, r.0, r.1@, m as int, b.el_start as int),
        r.3@ <= 480 * (t@.len() - m) + 190,
{
    let n = t.len();
    let ghost rest = star_then(p_misc(), tail_y());
    proof {
        lemma_w_at(t@, m as int, n as int);
        lemma_tails_after_misc();
    }
    if m < n && n - m >= 3 && t[m] == 0x3C && t[m + 1] == 0x21 && t[m + 2] == 0x44 {
        let (rd, od, Ghost(c0)) = rec_doctypedecl(t, m);
        match rd {
            None => {
                proof {
                    lemma_cat_none(p_doctypedecl(), rest, t@, m as int, n as int);
                }
                return (None, Vec::new(), None, Ghost(c0 + 1));
            },
            Some(d) => {
                let (m2, v, Ghost(c1)) = rec_misc_run(t, d);
                let (ob, Ghost(c2)) = rec_tail_y(t, m2);
                proof {
                    assert(ends_only(p_doctypedecl(), t@, m as int, d as int));
                    lemma_cat_one(p_doctypedecl(), rest, t@, m as int, d as int, n as int);
                }
                return (od, v, ob, Ghost(c0 + c1 + c2 + 1));
            },
        }
    }
    let (ob, Ghost(c0)) = rec_tail_y(t, m);
    (None, Vec::new(), ob, Ghost(c0 + 1))
}

/// The prolog before the document element, with the internal subset `x`, from the parts the
/// skeleton records.
proof fn lemma_prolog_with(t: Seq<u32>, x0: int, d: Option<Doctype>, i: int)
    requires
        0 <= x0 <= i <= t.len(),
        opt(p_xml_decl())(t.subrange(0, x0)),
        match d {
            Some(d) => {
                &&& x0 <= d.start <= d.end <= i
                &&& star(p_misc())(t.subrange(x0, d.start as int))
                &&& doctypedecl_with(sub_x(t, d.subset))(t.subrange(d.start as int, d.end as int))
                &&& star(p_misc())(t.subrange(d.end as int, i))
            },
            None => star(p_misc())(t.subrange(x0, i)),
        },
    ensures
        prolog_with(sub_x(t, match d { Some(d) => d.subset, None => None }))(t.subrange(0, i)),
{
    let x = sub_x(t, match d { Some(d) => d.subset, None => None });
    let m = star(p_misc());
    let tail = alt(cat(doctypedecl_with(x), m), empty_when_empty(x));
    match d {
        Some(d) => {
            lemma_cat_at(doctypedecl_with(x), m, t, d.start as int, d.end as int, i);
            lemma_cat_at(m, tail, t, x0, d.start as int, i);
        },
        None => {
            assert(t.subrange(i, i).len() == 0);
            assert(tail(t.subrange(i, i)));
            lemma_cat_at(m, tail, t, x0, i, i);
        },
    }
    lemma_cat_at(opt(p_xml_decl()), cat(m, tail), t, 0, x0, i);
}

/// Production [1] `document`: the skeleton of the text when it is one, and nothing otherwise.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn rec_document(t: &[u32]) -> (r: (Option<Skeleton>, Ghost<nat>))
    ensures
        r.0 is Some == p_document()(t@),
        r.0 matches Some(s) ==> skeleton_ok(t@, s),
        r.1@ <= 510 * t@.len() + 320,
{
    hide(tags_atts);
    hide(crate::element::tiles);
    let _n = t.len();
    let ghost rest = star_then(p_misc(), tail_w());
    proof {
        lemma_document_form();
        lemma_tails_after_misc();
        assert(t@.subrange(0, _n as int) =~= t@);
        lemma_cat_opt_eq(p_xml_decl(), rest);
    }
    let (rx, Ghost(c0)) = rec_xml_decl(t, 0);
    let x0 = rx.unwrap_or(0);
    proof {
        // With a declaration, only the reading after it is left; without, only the reading from 0.
        match rx {
            Some(x) => {
                assert(ends_only(p_xml_decl(), t@, 0, x as int));
                lemma_cat_one(p_xml_decl(), rest, t@, 0, x as int, _n as int);
                if rest(t@.subrange(0, _n as int)) {
                    let p2 = lemma_star_split(p_misc(), tail_w(), t@, 0, _n as int);
                    lemma_xd_alone(t@, x as int, _n as int);
                    if !tail_w()(t@.subrange(0, _n as int)) {
                        lemma_xd_alone(t@, x as int, p2);
                    }
                }
            },
            None => {
                if cat(p_xml_decl(), rest)(t@.subrange(0, _n as int)) {
                    let q = lemma_mid(p_xml_decl(), rest, t@, 0, _n as int);
                }
                assert(t@.subrange(0, 0).len() == 0);
            },
        }
        assert(p_document()(t@) == rest(t@.subrange(x0 as int, _n as int)));
        assert(opt(p_xml_decl())(t@.subrange(0, x0 as int)));
    }
    let (m1, v1, Ghost(c1)) = rec_misc_run(t, x0);
    let (od, v2, ob, Ghost(c2)) = rec_tail_w(t, m1);
    proof {
        assert(rest(t@.subrange(x0 as int, _n as int)) == (m1 <= _n && tail_w()(t@.subrange(m1 as int, _n as int))));
    }
    match ob {
        None => (None, Ghost(c0 + c1 + c2 + 1)),
        Some(b) => {
            let s = Skeleton { xml_end: x0, misc1: v1, doctype: od, misc2: v2, body: b };
            proof {
                let i = s.body.el_start as int;
                let j = s.body.el_end as int;
                lemma_prolog_with(t@, x0 as int, od, i);
                assert(skel_subset(s) == match od { Some(d) => d.subset, None => None });
                assert(t@.subrange(0, _n as int) =~= t@);
                assert(doc_split_raw(t@, sub_x(t@, skel_subset(s)), i, j));
            }
            (Some(s), Ghost(c0 + c1 + c2 + 1))
        },
    }
}

} // verus!
