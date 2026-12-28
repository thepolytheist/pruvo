//! The document type declaration for the recognize stage (decision 0018, step 3c-4): [29]
//! `markupdecl`, [28b] `intSubset` with [28a] `DeclSep`, and [28] `doctypedecl`, each read from
//! a position with the one-end contract of `lex`.

#[cfg(verus_only)]
use crate::attlist::lemma_attlist_open;
use crate::attlist::rec_attlist_decl;
#[cfg(verus_only)]
use crate::decls::{
    close_gt_l, lemma_close_gt_at, lemma_entity_words, lemma_ext_starts, lemma_name_starts,
    lemma_name_then, lemma_notation_open, lemma_s_class, lemma_s_span, lemma_s_then,
    lemma_starts_not_name, ws_to,
};
#[cfg(verus_only)]
use crate::decls::{evp, lemma_entity_decl_sub};
use crate::decls::{rec_close_gt, rec_entity_decl, rec_external_id, rec_notation_decl};
#[cfg(verus_only)]
use crate::elemdecl::lemma_decl_words;
use crate::elemdecl::rec_element_decl;
#[cfg(verus_only)]
use crate::element::starts_outside;
#[cfg(verus_only)]
use crate::lex::{cost_ok, one_end};
use crate::lex::{has_at, rec_comment, rec_name, rec_pe_reference, rec_pi, run_end};
#[cfg(verus_only)]
use crate::seq::*;
use crate::skeleton::{Doctype, Item, Part, Subset};
#[cfg(verus_only)]
use crate::skeleton::{
    doctype_ok, item_ok, items_tile, lemma_items_push, part_lang, sub_x, subset_kind, subset_ok,
};
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::*;
#[cfg(verus_only)]
use pruvo_xml_spec::element_decl::p_element_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{doctypedecl_with, exactly, subset_part};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::entity_decl_with;
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::{p_entity_decl, p_external_id, p_ge_decl, p_pe_decl};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    attlist_decl_legal, entity_value_legal, int_subset_legal_chars, markupdecl_legal_chars,
};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::names::*;
#[cfg(verus_only)]
use pruvo_xml_spec::notation::p_notation_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::p_pi;
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

// --- markupdecl ([29]) ----------------------------------------------------------------------------

/// The heads of [16] `PI` and [15] `Comment`, as sequences.
pub proof fn lemma_pi_comment_words()
    ensures
        str("<?") == seq![0x3Cu32, 0x3F],
        str("<!--") == seq![0x3Cu32, 0x21, 0x2D, 0x2D],
        str("%") == seq![0x25u32],
        str("]") == seq![0x5Du32],
        str("[") == seq![0x5Bu32],
{
    reveal_strlit("<?");
    reveal_strlit("<!--");
    reveal_strlit("%");
    reveal_strlit("]");
    reveal_strlit("[");
    assert(str("<?") =~= seq![0x3Cu32, 0x3F]);
    assert(str("<!--") =~= seq![0x3Cu32, 0x21, 0x2D, 0x2D]);
    assert(str("%") =~= seq![0x25u32]);
    assert(str("]") =~= seq![0x5Du32]);
    assert(str("[") =~= seq![0x5Bu32]);
}

/// Each declaration starts with its own literal; its first characters tell it from the others.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_md_heads(t: Seq<u32>, k: int, e: int)
    requires
        0 <= k <= e <= t.len(),
    ensures
        p_element_decl()(t.subrange(k, e)) ==> k + 3 < t.len() && t[k] == 0x3C && t[k + 1] == 0x21 && t[k + 2] == 0x45
            && t[k + 3] == 0x4C,
        p_entity_decl()(t.subrange(k, e)) ==> k + 3 < t.len() && t[k] == 0x3C && t[k + 1] == 0x21 && t[k + 2] == 0x45
            && t[k + 3] == 0x4E,
        p_attlist_decl()(t.subrange(k, e)) ==> k + 2 < t.len() && t[k] == 0x3C && t[k + 1] == 0x21 && t[k + 2]
            == 0x41,
        p_notation_decl()(t.subrange(k, e)) ==> k + 2 < t.len() && t[k] == 0x3C && t[k + 1] == 0x21 && t[k + 2]
            == 0x4E,
        p_comment()(t.subrange(k, e)) ==> k + 2 < t.len() && t[k] == 0x3C && t[k + 1] == 0x21 && t[k + 2] == 0x2D,
        p_pi()(t.subrange(k, e)) ==> k + 1 < t.len() && t[k] == 0x3C && t[k + 1] == 0x3F,
{
    lemma_decl_words();
    lemma_entity_words();
    lemma_attlist_open();
    lemma_notation_open();
    lemma_pi_comment_words();
    let y = t.subrange(k, e);
    if p_element_decl()(y) {
        let b = choose|b: Lang| p_element_decl() == cat(lit(str("<!ELEMENT")), b);
        lemma_lit_char(str("<!ELEMENT"), b, t, k, e, 0);
        lemma_lit_char(str("<!ELEMENT"), b, t, k, e, 1);
        lemma_lit_char(str("<!ELEMENT"), b, t, k, e, 2);
        lemma_lit_char(str("<!ELEMENT"), b, t, k, e, 3);
    }
    if p_ge_decl()(y) {
        let b = choose|b: Lang| p_ge_decl() == cat(lit(str("<!ENTITY")), b);
        lemma_lit_char(str("<!ENTITY"), b, t, k, e, 0);
        lemma_lit_char(str("<!ENTITY"), b, t, k, e, 1);
        lemma_lit_char(str("<!ENTITY"), b, t, k, e, 2);
        lemma_lit_char(str("<!ENTITY"), b, t, k, e, 3);
    }
    if p_pe_decl()(y) {
        let b = choose|b: Lang| p_pe_decl() == cat(lit(str("<!ENTITY")), b);
        lemma_lit_char(str("<!ENTITY"), b, t, k, e, 0);
        lemma_lit_char(str("<!ENTITY"), b, t, k, e, 1);
        lemma_lit_char(str("<!ENTITY"), b, t, k, e, 2);
        lemma_lit_char(str("<!ENTITY"), b, t, k, e, 3);
    }
    if p_attlist_decl()(y) {
        let b = choose|b: Lang| p_attlist_decl() == cat(lit(str("<!ATTLIST")), b);
        lemma_lit_char(str("<!ATTLIST"), b, t, k, e, 0);
        lemma_lit_char(str("<!ATTLIST"), b, t, k, e, 1);
        lemma_lit_char(str("<!ATTLIST"), b, t, k, e, 2);
    }
    if p_notation_decl()(y) {
        let b = choose|b: Lang| p_notation_decl() == cat(lit(str("<!NOTATION")), b);
        lemma_lit_char(str("<!NOTATION"), b, t, k, e, 0);
        lemma_lit_char(str("<!NOTATION"), b, t, k, e, 1);
        lemma_lit_char(str("<!NOTATION"), b, t, k, e, 2);
    }
    if p_comment()(y) {
        let b = choose|b: Lang| p_comment() == cat(lit(str("<!--")), b);
        lemma_lit_char(str("<!--"), b, t, k, e, 0);
        lemma_lit_char(str("<!--"), b, t, k, e, 1);
        lemma_lit_char(str("<!--"), b, t, k, e, 2);
    }
    if p_pi()(y) {
        let b = choose|b: Lang| p_pi() == cat(lit(str("<?")), b);
        lemma_lit_char(str("<?"), b, t, k, e, 0);
        lemma_lit_char(str("<?"), b, t, k, e, 1);
    }
}

/// Production [29] `markupdecl` from `k`: `<?` starts a PI; `<!` then `E` `L`, `E` `N`, `A`, `N`
/// or `-` starts an element, entity, attribute-list or notation declaration, or a comment.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn rec_markupdecl(t: &[u32], k: usize, lg: bool) -> (r: (Option<usize>, bool, bool, Ghost<nat>))
    requires
        k <= t@.len(),
    ensures
        one_end(p_markupdecl(), t@, k as int, r.0),
        r.0 matches Some(f) ==> r.1 == markupdecl_without_pe()(t@.subrange(k as int, f as int)),
        lg ==> (r.0 matches Some(f) ==> r.2 == markupdecl_legal_chars()(t@.subrange(k as int, f as int))),
        cost_ok(r.0, r.3@, t@, k as int, if lg { 183 } else { 175 }, if lg { 212 } else { 210 }),
{
    proof {
        assert forall|e: int| k <= e <= t@.len() implies #[trigger] p_markupdecl()(t@.subrange(k as int, e)) == (
        p_element_decl()(t@.subrange(k as int, e)) || p_attlist_decl()(t@.subrange(k as int, e)) || p_entity_decl()(
            t@.subrange(k as int, e),
        ) || p_notation_decl()(t@.subrange(k as int, e)) || p_pi()(t@.subrange(k as int, e)) || p_comment()(
            t@.subrange(k as int, e),
        )) by {
            lemma_md_heads(t@, k as int, e);
        }
    }
    let n = t.len();
    if k >= n || n - k <= 2 || t[k] != 0x3C {
        proof {
            assert forall|e: int| k <= e <= t@.len() implies !#[trigger] p_markupdecl()(t@.subrange(k as int, e)) by {
                lemma_md_heads(t@, k as int, e);
            }
        }
        return (None, false, false, Ghost(1));
    }
    let c1 = t[k + 1];
    let c2 = t[k + 2];
    let c3 = if k + 3 < n {
        t[k + 3]
    } else {
        0
    };
    // Which of the six can start here; at most one.
    let mut w = true;
    let mut wl = true;
    let (r, Ghost(c)) = if c1 == 0x3F {
        rec_pi(t, k)
    } else if c1 != 0x21 {
        (None, Ghost(0nat))
    } else if c2 == 0x45 && k + 3 < n && c3 == 0x4C {
        rec_element_decl(t, k)
    } else if c2 == 0x45 {
        let (r, we, wle, c) = rec_entity_decl(t, k, lg);
        w = we;
        wl = wle;
        (r, c)
    } else if c2 == 0x41 {
        let (ra, Ghost(ca)) = rec_attlist_decl(t, k);
        match ra {
            Some(f) if lg => {
                let (a, Ghost(cl)) = crate::legal::attlist_legal(t, k, f);
                wl = a;
                (ra, Ghost(ca + cl))
            },
            _ => (ra, Ghost(ca)),
        }
    } else if c2 == 0x4E {
        rec_notation_decl(t, k)
    } else if c2 == 0x2D {
        rec_comment(t, k)
    } else {
        (None, Ghost(0nat))
    };
    proof {
        let ghost l = if c1 == 0x3F {
            p_pi()
        } else if c1 != 0x21 {
            |w: Seq<u32>| false
        } else if c2 == 0x45 && k + 3 < n && c3 == 0x4C {
            p_element_decl()
        } else if c2 == 0x45 {
            p_entity_decl()
        } else if c2 == 0x41 {
            p_attlist_decl()
        } else if c2 == 0x4E {
            p_notation_decl()
        } else if c2 == 0x2D {
            p_comment()
        } else {
            |w: Seq<u32>| false
        };
        assert(one_end(l, t@, k as int, r));
        assert forall|e: int| k <= e <= t@.len() implies #[trigger] p_markupdecl()(t@.subrange(k as int, e)) == (k <= e
            && l(t@.subrange(k as int, e))) by {
            lemma_md_heads(t@, k as int, e);
        }
        lemma_one_end_from(p_markupdecl(), l, t@, k as int, k as int, r);
        if let Some(f) = r {
            lemma_md_heads(t@, k as int, f as int);
            lemma_mdw(t@, k as int, f as int, w);
            if lg {
                lemma_mdl(t@, k as int, f as int, wl);
            }
        }
    }
    (r, w, wl, Ghost(c + 1))
}

/// A declaration free of `PEReference` is a declaration whose entity value, if it is an entity
/// declaration, is free of them.
proof fn lemma_mdw(t: Seq<u32>, k: int, f: int, w: bool)
    requires
        0 <= k <= f <= t.len(),
        p_markupdecl()(t.subrange(k, f)),
        p_entity_decl()(t.subrange(k, f)) ==> w == entity_decl_with(evp())(t.subrange(k, f)),
        !p_entity_decl()(t.subrange(k, f)) ==> w,
    ensures
        w == markupdecl_without_pe()(t.subrange(k, f)),
{
    let y = t.subrange(k, f);
    lemma_md_heads(t, k, f);
    lemma_entity_decl_sub();
    if p_entity_decl()(y) {
        assert(!p_element_decl()(y));
        assert(!p_attlist_decl()(y));
        assert(!p_notation_decl()(y));
        assert(!p_pi()(y));
        assert(!p_comment()(y));
    } else {
        if entity_decl_with(evp())(y) {
            assert(p_entity_decl()(y));
        }
    }
}

/// A legal declaration is a declaration whose entity value, if it is an entity declaration, and
/// whose default values, if it is an attribute-list declaration, are legal.
proof fn lemma_mdl(t: Seq<u32>, k: int, f: int, wl: bool)
    requires
        0 <= k <= f <= t.len(),
        p_markupdecl()(t.subrange(k, f)),
        p_entity_decl()(t.subrange(k, f)) ==> wl == entity_decl_with(entity_value_legal())(t.subrange(k, f)),
        p_attlist_decl()(t.subrange(k, f)) ==> wl == attlist_decl_legal()(t.subrange(k, f)),
        !p_entity_decl()(t.subrange(k, f)) && !p_attlist_decl()(t.subrange(k, f)) ==> wl,
    ensures
        wl == markupdecl_legal_chars()(t.subrange(k, f)),
{
    let y = t.subrange(k, f);
    lemma_md_heads(t, k, f);
    pruvo_xml_spec::interp::dfltlegal::lemma_sub_attlist();
    crate::decls::lemma_evl_sub();
    crate::decls::lemma_entity_decl_x(crate::decls::evl());
    if entity_decl_with(entity_value_legal())(y) {
        assert(p_entity_decl()(y));
    }
    if attlist_decl_legal()(y) {
        assert(p_attlist_decl()(y));
    }
}

// --- intSubset ([28b]) and its close --------------------------------------------------------------

/// One piece of [28b]: `markupdecl | DeclSep`.
pub open spec fn piece() -> Lang {
    alt(p_markupdecl(), p_decl_sep())
}

/// One piece of [28b] free of `PEReference` inside declarations: `markupdecl` with its entity
/// values free of them, or `DeclSep` (`dtd::wfc_pes_in_internal_subset`).
pub open spec fn pw() -> Lang {
    alt(markupdecl_without_pe(), p_decl_sep())
}

/// A piece free of `PEReference` is a piece.
pub proof fn lemma_pw_sub()
    ensures
        sub_lang(pw(), piece()),
        wfc_pes_in_internal_subset() == star(pw()),
{
    lemma_entity_decl_sub();
    assert forall|w: Seq<u32>| #[trigger] pw()(w) implies piece()(w) by {
        if entity_decl_with(evp())(w) {
            assert(p_entity_decl()(w));
        }
    }
}

/// `']' S? '>'`, what follows the internal subset.
pub open spec fn sub_close() -> Lang {
    cat(lit(str("]")), close_gt_l())
}

/// `intSubset ']' S? '>'`.
pub open spec fn subset_close() -> Lang {
    star_then(piece(), sub_close())
}

/// Where a piece starts: `<` for a declaration, `%` for a reference, white space for `S`, which
/// then is all white space.
pub proof fn lemma_piece_at(t: Seq<u32>, j: int, x: int)
    requires
        0 <= j <= x <= t.len(),
        piece()(t.subrange(j, x)),
    ensures
        j < x,
        t[j] == 0x3C ==> p_markupdecl()(t.subrange(j, x)),
        t[j] == 0x25 ==> p_pe_reference()(t.subrange(j, x)),
        space()(t[j]) ==> forall|q: int| j <= q < x ==> space()(#[trigger] t[q]),
        t[j] == 0x3C || t[j] == 0x25 || space()(t[j]),
{
    lemma_md_heads(t, j, x);
    lemma_pi_comment_words();
    let y = t.subrange(j, x);
    if p_pe_reference()(y) {
        lemma_lit_char(str("%"), cat(p_name_grammar(), lit(str(";"))), t, j, x, 0);
    }
    if p_s()(y) {
        lemma_plus_class(space(), y);
        assert forall|q: int| j <= q < x implies space()(#[trigger] t[q]) by {
            assert(y[q - j] == t[q]);
        }
        assert(y[0] == t[j]);
    }
}

/// The subset read from `k`, closed by `']' S? '>'` ending at `f`: it is the text from `k` to its
/// `]`, a [28b] `intSubset` that its items cover.
pub open spec fn subset_closed(t: Seq<u32>, s: Subset, k: int, f: int) -> bool {
    &&& s.start == k
    &&& k <= s.end < f <= t.len()
    &&& t[s.end as int] == 0x5D
    &&& p_int_subset()(t.subrange(k, s.end as int))
    &&& items_tile(t, s.items@, k, s.end as int, subset_kind())
    &&& close_gt_l()(t.subrange(s.end + 1, f))
    &&& s.pes_ok == wfc_pes_in_internal_subset()(t.subrange(k, s.end as int))
}

/// A piece found from `j` to `p`: it is free of `PEReference` exactly when `wd` says so, and
/// nothing else free of them starts at `j`.
proof fn lemma_pw_at(t: Seq<u32>, j: int, p: int, wd: bool)
    requires
        0 <= j < p <= t.len(),
        ends_only(piece(), t, j, p),
        t[j] == 0x25 ==> wd,
        t[j] != 0x25 ==> p_markupdecl()(t.subrange(j, p)) && wd == markupdecl_without_pe()(t.subrange(j, p)),
        t[j] == 0x3C || t[j] == 0x25,
    ensures
        wd ==> pw()(t.subrange(j, p)),
        wd ==> forall|x: int| j <= x <= t.len() && #[trigger] pw()(t.subrange(j, x)) ==> x == p,
        !wd ==> ends_none(pw(), t, j),
{
    lemma_pw_sub();
    lemma_pi_comment_words();
    lemma_piece_at(t, j, p);
    if wd && t[j] == 0x25 {
        assert(p_pe_reference()(t.subrange(j, p)));
    }
    assert forall|x: int| j <= x <= t.len() && #[trigger] pw()(t.subrange(j, x)) implies x == p && (t[j] != 0x25
        ==> markupdecl_without_pe()(t.subrange(j, x))) by {
        assert(piece()(t.subrange(j, x)));
        if t[j] != 0x25 && p_decl_sep()(t.subrange(j, x)) {
            lemma_piece_at(t, j, x);
            if p_pe_reference()(t.subrange(j, x)) {
                lemma_lit_char(str("%"), cat(p_name_grammar(), lit(str(";"))), t, j, x, 0);
            }
            if p_s()(t.subrange(j, x)) {
                lemma_plus_class(space(), t.subrange(j, x));
                assert(t.subrange(j, x)[0] == t[j]);
            }
        }
    }
}

/// One piece of [28b] with its entity values and default values legal (§4.1, WFC: Legal
/// Character): `markupdecl` in `markupdecl_legal_chars`, or `DeclSep`
/// (`expansion::int_subset_legal_chars`).
pub open spec fn pl() -> Lang {
    alt(markupdecl_legal_chars(), p_decl_sep())
}

/// A legal piece is a piece.
pub proof fn lemma_pl_sub()
    ensures
        sub_lang(pl(), piece()),
        int_subset_legal_chars() == star(pl()),
{
    pruvo_xml_spec::interp::dfltlegal::lemma_sub_markupdecl();
}

/// A piece found from `j` to `p`: it is legal exactly when `wd` says so, and nothing else legal
/// starts at `j`.
proof fn lemma_pl_at(t: Seq<u32>, j: int, p: int, wd: bool)
    requires
        0 <= j < p <= t.len(),
        ends_only(piece(), t, j, p),
        t[j] == 0x25 ==> wd,
        t[j] != 0x25 ==> p_markupdecl()(t.subrange(j, p)) && wd == markupdecl_legal_chars()(t.subrange(j, p)),
        t[j] == 0x3C || t[j] == 0x25,
    ensures
        wd ==> pl()(t.subrange(j, p)),
        wd ==> forall|x: int| j <= x <= t.len() && #[trigger] pl()(t.subrange(j, x)) ==> x == p,
        !wd ==> ends_none(pl(), t, j),
{
    lemma_pl_sub();
    lemma_pi_comment_words();
    lemma_piece_at(t, j, p);
    if wd && t[j] == 0x25 {
        assert(p_pe_reference()(t.subrange(j, p)));
    }
    assert forall|x: int| j <= x <= t.len() && #[trigger] pl()(t.subrange(j, x)) implies x == p && (t[j] != 0x25
        ==> markupdecl_legal_chars()(t.subrange(j, x))) by {
        assert(piece()(t.subrange(j, x)));
        if t[j] != 0x25 && p_decl_sep()(t.subrange(j, x)) {
            lemma_piece_at(t, j, x);
            if p_pe_reference()(t.subrange(j, x)) {
                lemma_lit_char(str("%"), cat(p_name_grammar(), lit(str(";"))), t, j, x, 0);
            }
            if p_s()(t.subrange(j, x)) {
                lemma_plus_class(space(), t.subrange(j, x));
                assert(t.subrange(j, x)[0] == t[j]);
            }
        }
    }
}

/// `intSubset ']' S? '>'` from `k`. Each round: white space is one piece of `S`; `%` a reference;
/// `<` a declaration; `]` closes.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn rec_subset_close(t: &[u32], k: usize, lg: bool) -> (r: (Option<usize>, Subset, bool, Ghost<nat>))
    requires
        k <= t@.len(),
    ensures
        one_end(subset_close(), t@, k as int, r.0),
        match r.0 {
            Some(f) => subset_closed(t@, r.1, k as int, f as int),
            None => true,
        },
        lg ==> (r.0 is Some ==> r.2 == int_subset_legal_chars()(t@.subrange(k as int, r.1.end as int))),
        cost_ok(r.0, r.3@, t@, k as int, if lg { 412 } else { 404 }, 26),
{
    let mut j = k;
    let mut v: Vec<Item> = Vec::new();
    // Whether the pieces so far are free of `PEReference` inside declarations.
    let mut ok = true;
    // Whether the pieces so far are legal, when `lg`.
    let mut okl = true;
    // The vector's growth: 16 up front, and 4 for each push.
    let ghost mut cost: nat = 16;
    proof {
        lemma_star_start(piece(), sub_close(), t@, k as int);
        lemma_star_start(pw(), sub_close(), t@, k as int);
        lemma_star_start(pl(), sub_close(), t@, k as int);
    }
    loop
        invariant
            k <= j <= t@.len(),
            star_inv(piece(), sub_close(), t@, k as int, j as int),
            ok ==> star_inv(pw(), sub_close(), t@, k as int, j as int),
            !ok ==> forall|e: int| k <= e <= t@.len() ==> !#[trigger] star_then(pw(), sub_close())(t@.subrange(k as int, e)),
            lg && okl ==> star_inv(pl(), sub_close(), t@, k as int, j as int),
            lg && !okl ==> forall|e: int| k <= e <= t@.len() ==> !#[trigger] star_then(pl(), sub_close())(t@.subrange(k as int, e)),
            items_tile(t@, v@, k as int, j as int, subset_kind()),
            cost <= (if lg { 412int } else { 404int }) * (j - k) + 16,
        decreases t@.len() - j,
    {
        proof {
            lemma_pw_sub();
            lemma_pl_sub();
            lemma_pi_comment_words();
            lemma_lit_starts(str("]"), close_gt_l(), space());
            assert forall|x: int| j <= x <= t@.len() implies (#[trigger] sub_close()(t@.subrange(j as int, x))) ==> j
                < t@.len() && t@[j as int] == 0x5D by {
                if sub_close()(t@.subrange(j as int, x)) {
                    lemma_lit_char(str("]"), close_gt_l(), t@, j as int, x, 0);
                }
            }
        }
        // Each round charges one step for itself and one for the `is_space` test.
        if j < t.len() && is_space(t[j]) {
            let (a, Ghost(ca)) = run_end(t, j, &is_space, Ghost(space()));
            proof {
                lemma_s_span(t@, j as int, a as int);
                assert(piece()(t@.subrange(j as int, a as int)));
                assert forall|r: int, x: int| j <= r < a && r <= x <= t@.len() && #[trigger] piece()(
                    t@.subrange(r, x),
                ) implies x <= a by {
                    lemma_piece_at(t@, r, x);
                    if x > a {
                        assert(space()(t@[a as int]));
                    }
                }
                lemma_star_advance_run(piece(), sub_close(), space(), t@, k as int, j as int, a as int);
                if ok {
                    assert(pw()(t@.subrange(j as int, a as int)));
                    assert forall|r: int, x: int| j <= r < a && r <= x <= t@.len() && #[trigger] pw()(
                        t@.subrange(r, x),
                    ) implies x <= a by {
                        assert(piece()(t@.subrange(r, x)));
                    }
                    lemma_star_advance_run(pw(), sub_close(), space(), t@, k as int, j as int, a as int);
                }
                if lg && okl {
                    assert(pl()(t@.subrange(j as int, a as int)));
                    assert forall|r: int, x: int| j <= r < a && r <= x <= t@.len() && #[trigger] pl()(
                        t@.subrange(r, x),
                    ) implies x <= a by {
                        assert(piece()(t@.subrange(r, x)));
                    }
                    lemma_star_advance_run(pl(), sub_close(), space(), t@, k as int, j as int, a as int);
                }
                let it = Item { kind: Part::S, start: j, end: a };
                assert(part_lang(it.kind) == p_s());
                lemma_items_push(t@, v@, k as int, j as int, it, subset_kind());
                cost = cost + ca + 6;
            }
            v.push(Item { kind: Part::S, start: j, end: a });
            j = a;
        } else if j < t.len() && t[j] == 0x5D {
            let (rf, Ghost(cf)) = rec_close_gt(t, j + 1);
            proof {
                assert forall|x: int| j <= x <= t@.len() implies #[trigger] sub_close()(t@.subrange(j as int, x)) == (j
                    + 1 <= x && close_gt_l()(t@.subrange(j + 1, x))) by {
                    lemma_cat_lit(str("]"), close_gt_l(), t@, j as int, x);
                    if j + 1 <= x {
                        assert(t@.subrange(j as int, j + 1) =~= seq![0x5Du32]);
                    }
                }
                lemma_one_end_from(sub_close(), close_gt_l(), t@, j as int, j + 1, rf);
                assert forall|x: int| j <= x <= t@.len() implies !#[trigger] piece()(t@.subrange(j as int, x)) by {
                    if piece()(t@.subrange(j as int, x)) {
                        lemma_piece_at(t@, j as int, x);
                    }
                }
                lemma_star_close(piece(), sub_close(), t@, k as int, j as int, rf);
                assert(p_int_subset() == star(piece()));
                if let Some(f) = rf {
                    lemma_cat_lit(str("]"), close_gt_l(), t@, j as int, f as int);
                    lemma_pw_sub();
                    if ok {
                        assert(in_star(pw(), t@.subrange(k as int, j as int)));
                        assert(star(pw())(t@.subrange(k as int, j as int)));
                    } else if star(pw())(t@.subrange(k as int, j as int)) {
                        assert(sub_close()(t@.subrange(j as int, f as int)));
                        lemma_cat_at(star(pw()), sub_close(), t@, k as int, j as int, f as int);
                        assert(star_then(pw(), sub_close())(t@.subrange(k as int, f as int)));
                    }
                    assert(ok == wfc_pes_in_internal_subset()(t@.subrange(k as int, j as int)));
                    lemma_pl_sub();
                    if lg {
                        if okl {
                            assert(in_star(pl(), t@.subrange(k as int, j as int)));
                            assert(star(pl())(t@.subrange(k as int, j as int)));
                        } else if star(pl())(t@.subrange(k as int, j as int)) {
                            assert(sub_close()(t@.subrange(j as int, f as int)));
                            lemma_cat_at(star(pl()), sub_close(), t@, k as int, j as int, f as int);
                            assert(star_then(pl(), sub_close())(t@.subrange(k as int, f as int)));
                        }
                        assert(okl == int_subset_legal_chars()(t@.subrange(k as int, j as int)));
                    }
                }
            }
            return (rf, Subset { start: k, end: j, items: v, pes_ok: ok }, okl, Ghost(cost + cf + 2));
        } else if j < t.len() && (t[j] == 0x25 || t[j] == 0x3C) {
            let (rp, wd, wl, Ghost(cp)) = if t[j] == 0x25 {
                let (rp, cp) = rec_pe_reference(t, j);
                (rp, true, true, cp)
            } else {
                rec_markupdecl(t, j, lg)
            };
            proof {
                assert forall|x: int| j <= x <= t@.len() implies #[trigger] piece()(t@.subrange(j as int, x)) == (if t@[j
                    as int] == 0x25 {
                    p_pe_reference()(t@.subrange(j as int, x))
                } else {
                    p_markupdecl()(t@.subrange(j as int, x))
                }) by {
                    if piece()(t@.subrange(j as int, x)) {
                        lemma_piece_at(t@, j as int, x);
                    }
                    if t@[j as int] == 0x3C && p_pe_reference()(t@.subrange(j as int, x)) {
                        lemma_lit_char(str("%"), cat(p_name_grammar(), lit(str(";"))), t@, j as int, x, 0);
                    }
                    if t@[j as int] == 0x25 && p_markupdecl()(t@.subrange(j as int, x)) {
                        lemma_md_heads(t@, j as int, x);
                    }
                }
            }
            match rp {
                Some(p) => {
                    proof {
                        assert(piece()(t@.subrange(j as int, p as int)));
                        lemma_piece_at(t@, j as int, p as int);
                        lemma_star_advance(piece(), sub_close(), t@, k as int, j as int, p as int);
                        if ok {
                            lemma_pw_at(t@, j as int, p as int, wd);
                            if wd {
                                lemma_star_advance(pw(), sub_close(), t@, k as int, j as int, p as int);
                            } else {
                                lemma_star_close(pw(), sub_close(), t@, k as int, j as int, None);
                            }
                        }
                        if okl && lg {
                            lemma_pl_at(t@, j as int, p as int, wl);
                            if wl {
                                lemma_star_advance(pl(), sub_close(), t@, k as int, j as int, p as int);
                            } else {
                                lemma_star_close(pl(), sub_close(), t@, k as int, j as int, None);
                            }
                        }
                        let it = Item { kind: if t@[j as int] == 0x25 { Part::PERef } else { Part::Decl }, start: j, end: p };
                        assert(item_ok(t@, it));
                        lemma_items_push(t@, v@, k as int, j as int, it, subset_kind());
                        cost = cost + cp + 6;
                    }
                    v.push(Item { kind: if t[j] == 0x25 { Part::PERef } else { Part::Decl }, start: j, end: p });
                    ok = ok && wd;
                    okl = okl && (!lg || wl);
                    j = p;
                },
                None => {
                    proof {
                        lemma_star_close(piece(), sub_close(), t@, k as int, j as int, None);
                    }
                    return (None, Subset { start: k, end: j, items: v, pes_ok: false }, false, Ghost(cost + cp + 2));
                },
            }
        } else {
            proof {
                assert forall|x: int| j <= x <= t@.len() implies !#[trigger] piece()(t@.subrange(j as int, x)) by {
                    if piece()(t@.subrange(j as int, x)) {
                        lemma_piece_at(t@, j as int, x);
                    }
                }
                lemma_star_close(piece(), sub_close(), t@, k as int, j as int, None);
            }
            return (None, Subset { start: k, end: j, items: v, pes_ok: false }, false, Ghost(cost + 2));
        }
    }
}

// --- doctypedecl ([28]) ---------------------------------------------------------------------------

/// `'[' intSubset ']' S?`.
pub open spec fn sub() -> Lang {
    cat(lit(str("[")), cat(p_int_subset(), cat(lit(str("]")), opt(p_s()))))
}

/// `S? ('[' intSubset ']' S?)? '>'`: after the name and the external identifier, if any.
pub open spec fn tail2() -> Lang {
    cat(opt(p_s()), cat(opt(sub()), lit(str(">"))))
}

/// `(S ExternalID)? S? ('[' intSubset ']' S?)? '>'`: after the name.
pub open spec fn tail1() -> Lang {
    cat(opt(cat(p_s(), p_external_id())), tail2())
}

/// `S? ('[' intSubset ']' S?)? '>'` with the internal subset `x` (empty when there is none), as
/// in `entities::doctypedecl_with`.
pub open spec fn tail2_with(x: Seq<u32>) -> Lang {
    cat(opt(p_s()), cat(subset_part(x, p_int_subset()), lit(str(">"))))
}

/// `(S ExternalID)? S? ('[' intSubset ']' S?)? '>'` with the internal subset `x`.
pub open spec fn tail1_with(x: Seq<u32>) -> Lang {
    cat(opt(cat(p_s(), p_external_id())), tail2_with(x))
}

/// The tail without a subset: white space from `x` to `b`, then `>`.
proof fn lemma_tail2_gt(t: Seq<u32>, x: int, b: int)
    requires
        0 <= x <= b < t.len(),
        opt(p_s())(t.subrange(x, b)),
        t[b] == 0x3E,
    ensures
        tail2_with(Seq::empty())(t.subrange(x, b + 1)),
{
    lemma_doctype_open();
    assert(t.subrange(b, b + 1) =~= seq![0x3Eu32]);
    assert(t.subrange(b, b).len() == 0);
    let sp = subset_part(Seq::empty(), p_int_subset());
    assert(sp(t.subrange(b, b)));
    lemma_cat_at(sp, lit(str(">")), t, b, b, b + 1);
    lemma_cat_at(opt(p_s()), cat(sp, lit(str(">"))), t, x, b, b + 1);
}

/// The tail with a subset: white space from `x` to `b`, then `[`, the subset `s` and its close.
proof fn lemma_tail2_sub(t: Seq<u32>, x: int, b: int, f: int, s: Subset)
    requires
        0 <= x <= b < t.len(),
        opt(p_s())(t.subrange(x, b)),
        t[b] == 0x5B,
        subset_closed(t, s, b + 1, f),
    ensures
        tail2_with(t.subrange(b + 1, s.end as int))(t.subrange(x, f)),
{
    lemma_doctype_open();
    reveal_strlit("[");
    reveal_strlit("]");
    assert(str("[") =~= seq![0x5Bu32]);
    assert(str("]") =~= seq![0x5Du32]);
    let se = s.end as int;
    let xs = t.subrange(b + 1, se);
    let g = lemma_mid(opt(p_s()), lit(str(">")), t, se + 1, f);
    assert(t.subrange(se, se + 1) =~= seq![0x5Du32]);
    assert(t.subrange(b, b + 1) =~= seq![0x5Bu32]);
    let close = cat(lit(str("]")), opt(p_s()));
    lemma_cat_at(lit(str("]")), opt(p_s()), t, se, se + 1, g);
    let ex = exactly(xs, p_int_subset());
    assert(ex(t.subrange(b + 1, se)));
    lemma_cat_at(ex, close, t, b + 1, se, g);
    lemma_cat_at(lit(str("[")), cat(ex, close), t, b, b + 1, g);
    let sp = subset_part(xs, p_int_subset());
    assert(sp(t.subrange(b, g)));
    lemma_cat_at(sp, lit(str(">")), t, b, g, f);
    lemma_cat_at(opt(p_s()), cat(sp, lit(str(">"))), t, x, b, f);
}

/// `<!DOCTYPE`, as a sequence.
pub proof fn lemma_doctype_open()
    ensures
        str("<!DOCTYPE") == seq![0x3Cu32, 0x21, 0x44, 0x4F, 0x43, 0x54, 0x59, 0x50, 0x45],
        str(">") == seq![0x3Eu32],
{
    reveal_strlit("<!DOCTYPE");
    reveal_strlit(">");
    assert(str("<!DOCTYPE") =~= seq![0x3Cu32, 0x21, 0x44, 0x4F, 0x43, 0x54, 0x59, 0x50, 0x45]);
    assert(str(">") =~= seq![0x3Eu32]);
}

/// The forms of the tails: `(']' ...)? '>'` is `>` or `[` and the subset with its close; the
/// external identifier is there or not.
pub proof fn lemma_tail_forms()
    ensures
        cat(opt(sub()), lit(str(">"))) == alt(lit(str(">")), cat(lit(str("[")), subset_close())),
        tail1() == alt(tail2(), cat(p_s(), cat(p_external_id(), tail2()))),
        p_doctypedecl() == cat(lit(str("<!DOCTYPE")), cat(p_s(), cat(p_name_grammar(), tail1()))),
{
    let gt = lit(str(">"));
    let is = p_int_subset();
    lemma_cat_opt_eq(sub(), gt);
    lemma_assoc(lit(str("[")), cat(is, cat(lit(str("]")), opt(p_s()))), gt);
    lemma_assoc(is, cat(lit(str("]")), opt(p_s())), gt);
    lemma_assoc(lit(str("]")), opt(p_s()), gt);
    assert(is == star(piece()));
    lemma_cat_opt_eq(cat(p_s(), p_external_id()), tail2());
    lemma_assoc(p_s(), p_external_id(), tail2());
}

/// The tails start with white space, `[` or `>`.
pub proof fn lemma_tail_starts(c: spec_fn(u32) -> bool)
    requires
        forall|x: u32| #[trigger] space()(x) ==> !c(x),
        !c(0x5B),
        !c(0x3E),
    ensures
        starts_outside(cat(opt(sub()), lit(str(">"))), c),
        starts_outside(tail2(), c),
        starts_outside(tail1(), c),
{
    lemma_tail_forms();
    lemma_doctype_open();
    lemma_pi_comment_words();
    lemma_lit_starts(str("["), subset_close(), c);
    assert forall|w: Seq<u32>| #[trigger] lit(str(">"))(w) implies w.len() >= 1 && !c(w[0]) by {
    }
    let x = cat(opt(sub()), lit(str(">")));
    assert forall|w: Seq<u32>| #[trigger] p_s()(w) implies w.len() >= 1 && !c(w[0]) by {
        lemma_plus_class(space(), w);
    }
    lemma_cat_opt_eq(p_s(), x);
    lemma_starts_cat(p_s(), x, c);
    lemma_starts_cat(p_s(), cat(p_external_id(), tail2()), c);
}

/// `S? ('[' intSubset ']' S?)? '>'` from `x`, with the white space ending at `b`: it needs `>` or
/// `[` at `b`, and ends after it.
pub proof fn lemma_tail2_at(t: Seq<u32>, x: int, b: int, e: int)
    requires
        ws_to(t, x, b),
        x <= e <= t.len(),
        tail2()(t.subrange(x, e)),
    ensures
        b < e,
        t[b] == 0x3E || t[b] == 0x5B,
{
    let after = cat(opt(sub()), lit(str(">")));
    lemma_tail_forms();
    lemma_doctype_open();
    lemma_pi_comment_words();
    lemma_s_class();
    lemma_lit_starts(str("["), subset_close(), space());
    assert forall|w: Seq<u32>| #[trigger] after(w) implies w.len() >= 1 && !space()(w[0]) by {
    }
    lemma_cat_run(opt(p_s()), after, space(), t, x, b, e);
    if after(t.subrange(b, e)) {
        assert(t.subrange(b, e)[0] == t[b]);
        if cat(lit(str("[")), subset_close())(t.subrange(b, e)) {
            lemma_lit_char(str("["), subset_close(), t, b, e, 0);
        }
    }
}

/// `S? ('[' intSubset ']' S?)? '>'` from `x`.
#[verifier::spinoff_prover]
pub fn rec_tail2(t: &[u32], x: usize) -> (r: (Option<usize>, Option<Subset>, Ghost<nat>))
    requires
        x <= t@.len(),
    ensures
        one_end(tail2(), t@, x as int, r.0),
        match r.0 {
            Some(f) => tail2_with(sub_x(t@, r.1))(t@.subrange(x as int, f as int)) && subset_ok(t@, r.1, x as int, f as int),
            None => true,
        },
        cost_ok(r.0, r.2@, t@, x as int, 404, 36),
{
    let ghost after = cat(opt(sub()), lit(str(">")));
    proof {
        lemma_tail_forms();
        lemma_doctype_open();
        lemma_pi_comment_words();
        lemma_s_class();
        lemma_lit_starts(str("["), subset_close(), space());
        assert forall|w: Seq<u32>| #[trigger] after(w) implies w.len() >= 1 && !space()(w[0]) by {
        }
    }
    let (b, Ghost(c0)) = run_end(t, x, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| x <= e <= t@.len() implies #[trigger] tail2()(t@.subrange(x as int, e)) == (b <= e && after(
            t@.subrange(b as int, e),
        )) by {
            lemma_cat_run(opt(p_s()), after, space(), t@, x as int, b as int, e);
            lemma_s_span(t@, x as int, b as int);
        }
        assert forall|e: int| b <= e <= t@.len() implies #[trigger] after(t@.subrange(b as int, e)) == ((b < t@.len()
            && t@[b as int] == 0x3E && e == b + 1) || (b < t@.len() && t@[b as int] == 0x5B && b + 1 <= e
            && subset_close()(t@.subrange(b + 1, e)))) by {
            lemma_cat_lit(str("["), subset_close(), t@, b as int, e);
            if b + 1 <= e {
                assert(t@.subrange(b as int, b + 1)[0] == t@[b as int]);
                if t@[b as int] == 0x5B {
                    assert(t@.subrange(b as int, b + 1) =~= seq![0x5Bu32]);
                }
            }
            if e == b + 1 && b < t@.len() {
                assert(t@.subrange(b as int, e)[0] == t@[b as int]);
                if t@[b as int] == 0x3E {
                    assert(t@.subrange(b as int, e) =~= seq![0x3Eu32]);
                }
            }
            if lit(str(">"))(t@.subrange(b as int, e)) {
                assert(t@.subrange(b as int, e)[0] == t@[b as int]);
            }
        }
    }
    if b < t.len() && t[b] == 0x3E {
        proof {
            assert forall|e: int| x <= e <= t@.len() implies #[trigger] tail2()(t@.subrange(x as int, e)) == (e == b + 1) by {
                if b <= e {
                    assert(after(t@.subrange(b as int, e)) == after(t@.subrange(b as int, e)));
                }
            }
            assert(tail2()(t@.subrange(x as int, b + 1)));
            lemma_s_span(t@, x as int, b as int);
            lemma_tail2_gt(t@, x as int, b as int);
        }
        return (Some(b + 1), None, Ghost(c0 + 1));
    }
    if !(b < t.len() && t[b] == 0x5B) {
        return (None, None, Ghost(c0 + 1));
    }
    let (rs, sub, _sl, Ghost(c1)) = rec_subset_close(t, b + 1, false);
    proof {
        lemma_one_end_from(tail2(), subset_close(), t@, x as int, b + 1, rs);
        if let Some(f) = rs {
            lemma_s_span(t@, x as int, b as int);
            lemma_tail2_sub(t@, x as int, b as int, f as int, sub);
        }
    }
    match rs {
        Some(_) => (rs, Some(sub), Ghost(c0 + c1 + 1)),
        None => (rs, None, Ghost(c0 + c1 + 1)),
    }
}

/// `(S ExternalID)? S? ('[' intSubset ']' S?)? '>'` from `n`: after the white space, `S` or `P`
/// starts the external identifier; anything else is the rest.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn rec_tail1(t: &[u32], n: usize) -> (r: (Option<usize>, Option<Subset>, Ghost<nat>))
    requires
        n <= t@.len(),
    ensures
        one_end(tail1(), t@, n as int, r.0),
        match r.0 {
            Some(f) => tail1_with(sub_x(t@, r.1))(t@.subrange(n as int, f as int)) && subset_ok(t@, r.1, n as int, f as int),
            None => true,
        },
        cost_ok(r.0, r.2@, t@, n as int, 409, 66),
{
    let ghost ext = cat(p_external_id(), tail2());
    let ghost with = cat(p_s(), ext);
    proof {
        lemma_tail_forms();
        lemma_ext_starts();
        assert forall|w: Seq<u32>| #[trigger] p_external_id()(w) implies w.len() >= 1 && !space()(w[0]) by {
        }
        lemma_starts_cat(p_external_id(), tail2(), space());
    }
    let (a, Ghost(c0)) = run_end(t, n, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| n <= e <= t@.len() implies #[trigger] with(t@.subrange(n as int, e)) == (a > n && a <= e
            && ext(t@.subrange(a as int, e))) by {
            lemma_s_then(ext, t@, n as int, a as int, e);
        }
    }
    if a > n && a < t.len() && (t[a] == 0x53 || t[a] == 0x50) {
        let (rx, Ghost(c1)) = rec_external_id(t, a);
        let (r2, sub, Ghost(c2)) = match rx {
            Some(je) => rec_tail2(t, je),
            None => (None, None, Ghost(0nat)),
        };
        proof {
            if let Some(f) = r2 {
                if let Some(je) = rx {
                    lemma_s_span(t@, n as int, a as int);
                    lemma_cat_at(p_s(), p_external_id(), t@, n as int, a as int, je as int);
                    lemma_cat_at(opt(cat(p_s(), p_external_id())), tail2_with(sub_x(t@, sub)), t@, n as int, je as int, f as int);
                }
            }
            lemma_cat_ends(p_external_id(), tail2(), t@, a as int, rx, r2);
            lemma_one_end_from(with, ext, t@, n as int, a as int, r2);
            // Without the identifier, `S? '>'` or `S? '['` would need `>` or `[` at `a`.
            assert forall|e: int| n <= e <= t@.len() implies !#[trigger] tail2()(t@.subrange(n as int, e)) by {
                if tail2()(t@.subrange(n as int, e)) {
                    lemma_tail2_at(t@, n as int, a as int, e);
                }
            }
            lemma_alt_ends(tail2(), with, t@, n as int, None, r2);
        }
        return (r2, sub, Ghost(c0 + c1 + c2 + 1));
    }
    let (r2, sub, Ghost(c1)) = rec_tail2(t, n);
    proof {
        if let Some(f) = r2 {
            assert(t@.subrange(n as int, n as int).len() == 0);
            lemma_cat_at(opt(cat(p_s(), p_external_id())), tail2_with(sub_x(t@, sub)), t@, n as int, n as int, f as int);
        }
        if let Some(f) = r2 {
            lemma_tail2_at(t@, n as int, a as int, f as int);
        }
        assert forall|e: int| n <= e <= t@.len() implies !#[trigger] with(t@.subrange(n as int, e)) by {
            if a > n && a <= e && ext(t@.subrange(a as int, e)) {
                let q = lemma_mid(p_external_id(), tail2(), t@, a as int, e);
                assert(t@.subrange(a as int, q)[0] == t@[a as int]);
            }
        }
        lemma_alt_ends(tail2(), with, t@, n as int, r2, None);
    }
    (r2, sub, Ghost(c0 + c1 + 1))
}

/// Production [28] `doctypedecl` from `i`: `'<!DOCTYPE' S Name (S ExternalID)? S? ('['
/// intSubset ']' S?)? '>'`.
#[verifier::spinoff_prover]
pub fn rec_doctypedecl(t: &[u32], i: usize) -> (r: (Option<usize>, Option<Doctype>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_doctypedecl(), t@, i as int, r.0),
        match r.0 {
            Some(f) => r.1 matches Some(d) && d.start == i && d.end == f && doctype_ok(t@, d),
            None => r.1 is None,
        },
        cost_ok(r.0, r.2@, t@, i as int, 409, 86),
{
    let open: [u32; 9] = [0x3C, 0x21, 0x44, 0x4F, 0x43, 0x54, 0x59, 0x50, 0x45];
    let ghost named = cat(p_name_grammar(), tail1());
    proof {
        lemma_doctype_open();
        lemma_tail_forms();
        assert(open@ =~= str("<!DOCTYPE"));
        lemma_name_starts();
        lemma_starts_cat(p_name_grammar(), tail1(), space());
        lemma_starts_not_name();
        crate::decls::lemma_name_class();
        lemma_tail_starts(name_char());
    }
    let (h, Ghost(c0)) = has_at(t, i, open.as_slice());
    if !h {
        proof {
            assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_doctypedecl()(t@.subrange(i as int, e)) by {
                lemma_cat_lit(str("<!DOCTYPE"), cat(p_s(), named), t@, i as int, e);
            }
        }
        return (None, None, Ghost(c0));
    }
    let _n = t.len();
    proof {
        assert(i + 9 <= _n);
    }
    let k0 = i + 9;
    let (a, Ghost(c1)) = run_end(t, k0, &is_space, Ghost(space()));
    proof {
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_doctypedecl()(t@.subrange(i as int, e)) == (a > k0
            && a <= e && named(t@.subrange(a as int, e))) by {
            lemma_cat_lit(str("<!DOCTYPE"), cat(p_s(), named), t@, i as int, e);
            if k0 <= e {
                lemma_s_then(named, t@, k0 as int, a as int, e);
            }
        }
    }
    if a == k0 {
        return (None, None, Ghost(c0 + c1 + 1));
    }
    let (nm, Ghost(c2)) = rec_name(t, a);
    let n = match nm {
        Some(n) => n,
        None => {
            proof {
                assert forall|e: int| i <= e <= t@.len() implies !#[trigger] p_doctypedecl()(t@.subrange(i as int, e)) by {
                    if a <= e && named(t@.subrange(a as int, e)) {
                        let z = lemma_mid(p_name_grammar(), tail1(), t@, a as int, e);
                    }
                }
            }
            return (None, None, Ghost(c0 + c1 + c2 + 1));
        },
    };
    let (r, sub, Ghost(c3)) = rec_tail1(t, n);
    proof {
        assert forall|e: int| i <= e <= t@.len() implies #[trigger] p_doctypedecl()(t@.subrange(i as int, e)) == (n <= e
            && tail1()(t@.subrange(n as int, e))) by {
            if a <= e {
                lemma_name_then(tail1(), t@, a as int, n as int, e);
            }
        }
        lemma_one_end_from(p_doctypedecl(), tail1(), t@, i as int, n as int, r);
        if let Some(f) = r {
            let x = sub_x(t@, sub);
            lemma_s_span(t@, k0 as int, a as int);
            lemma_cat_at(p_name_grammar(), tail1_with(x), t@, a as int, n as int, f as int);
            lemma_cat_at(p_s(), cat(p_name_grammar(), tail1_with(x)), t@, k0 as int, a as int, f as int);
            lemma_cat_at(
                lit(str("<!DOCTYPE")),
                cat(p_s(), cat(p_name_grammar(), tail1_with(x))),
                t@,
                i as int,
                k0 as int,
                f as int,
            );
            assert(doctypedecl_with(x) == cat(
                lit(str("<!DOCTYPE")),
                cat(p_s(), cat(p_name_grammar(), tail1_with(x))),
            ));
        }
    }
    match r {
        Some(f) => (r, Some(Doctype { start: i, name_start: a, name_end: n, end: f, subset: sub }), Ghost(c0 + c1 + c2 + c3 + 1)),
        None => (r, None, Ghost(c0 + c1 + c2 + c3 + 1)),
    }
}

} // verus!
