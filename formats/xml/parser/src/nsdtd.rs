//! The namespace name rules on the declarations of a DTD (Namespaces in XML 1.0 (Third Edition)
//! §7; decision 0018, step 6b): on each markup declaration, with the names of a mode
//! (`interp::nsnames::qm`, `ncm`), and on a run of them (`nsnames::decls_n`), given the items the
//! run splits into.

#[cfg(verus_only)]
use crate::entnames::{
    aligned, at_bd, ipos, lemma_after, lemma_aligned_item, lemma_ipos_bounds, lemma_item_of,
    lemma_piece_aligned, lemma_starts_mono, lemma_tile_at, lemma_tile_nonempty, sub_piece,
};
#[cfg(verus_only)]
use crate::seq::*;
use crate::skeleton::{Item, Part};
#[cfg(verus_only)]
use crate::skeleton::{items_tile, part_lang, subset_kind};
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::{p_att_def, p_attlist_decl};
#[cfg(verus_only)]
use pruvo_xml_spec::comment::p_comment;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{entity_value_without_pe, markupdecl_without_pe};
#[cfg(verus_only)]
use pruvo_xml_spec::element_decl::*;
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::{
    entity_decl_with, entity_def_with, ge_decl_with, p_external_id, p_ndata_decl, pe_decl_with,
    pe_def_with,
};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::nsnames::{lemma_cp_name, lemma_reference_name, ncm, qm};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::references::lemma_pe_reference_shape;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{
    anything, char_at, det2, lemma_markupdecl_det, lemma_markupdecl_prefixes, starts,
};
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{ns_p_nc_name, ns_p_qname};
#[cfg(verus_only)]
use pruvo_xml_spec::notation::{p_notation_decl, p_public_id};
#[cfg(verus_only)]
use pruvo_xml_spec::nsnames::*;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::{p_pi, pi_content, xml_any_case};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

// --- Inclusions of languages ------------------------------------------------------------------------

/// A choice keeps inclusion.
pub proof fn lemma_alt_sub(a1: Lang, a2: Lang, b1: Lang, b2: Lang)
    requires
        sub_lang(a1, a2),
        sub_lang(b1, b2),
    ensures
        sub_lang(alt(a1, b1), alt(a2, b2)),
{
}

/// An option keeps inclusion.
pub proof fn lemma_opt_sub(a1: Lang, a2: Lang)
    requires
        sub_lang(a1, a2),
    ensures
        sub_lang(opt(a1), opt(a2)),
{
}

/// A repetition keeps inclusion.
pub proof fn lemma_star_sub_l(a1: Lang, a2: Lang)
    requires
        sub_lang(a1, a2),
    ensures
        sub_lang(star(a1), star(a2)),
        sub_lang(plus(a1), plus(a2)),
{
    assert forall|w: Seq<u32>| #[trigger] star(a1)(w) implies star(a2)(w) by {
        lemma_star_sub(a1, a2, w);
    }
    lemma_cat_sub(a1, a2, star(a1), star(a2));
}

/// `S? sep S? x` keeps inclusion in `x`.
proof fn lemma_sep_sub(u: Seq<u32>, a1: Lang, a2: Lang)
    requires
        sub_lang(a1, a2),
    ensures
        sub_lang(cat(opt(p_s()), cat(lit(u), cat(opt(p_s()), a1))), cat(opt(p_s()), cat(lit(u), cat(opt(p_s()), a2)))),
{
    lemma_cat_sub(opt(p_s()), opt(p_s()), a1, a2);
    lemma_cat_sub(lit(u), lit(u), cat(opt(p_s()), a1), cat(opt(p_s()), a2));
    lemma_cat_sub(opt(p_s()), opt(p_s()), cat(lit(u), cat(opt(p_s()), a1)), cat(lit(u), cat(opt(p_s()), a2)));
}

/// [49] and [50] keep inclusion in their inner `cp`.
proof fn lemma_groups_sub(c1: Lang, c2: Lang)
    requires
        sub_lang(c1, c2),
    ensures
        sub_lang(choice_with(c1), choice_with(c2)),
        sub_lang(seq_with(c1), seq_with(c2)),
{
    let close = cat(opt(p_s()), lit(str(")")));
    lemma_sep_sub(str("|"), c1, c2);
    lemma_sep_sub(str(","), c1, c2);
    let b1 = cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), c1)));
    let b2 = cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), c2)));
    let s1 = cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), c1)));
    let s2 = cat(opt(p_s()), cat(lit(str(",")), cat(opt(p_s()), c2)));
    lemma_star_sub_l(b1, b2);
    lemma_star_sub_l(s1, s2);
    lemma_cat_sub(plus(b1), plus(b2), close, close);
    lemma_cat_sub(star(s1), star(s2), close, close);
    lemma_cat_sub(c1, c2, cat(plus(b1), close), cat(plus(b2), close));
    lemma_cat_sub(c1, c2, cat(star(s1), close), cat(star(s2), close));
    lemma_cat_sub(opt(p_s()), opt(p_s()), cat(c1, cat(plus(b1), close)), cat(c2, cat(plus(b2), close)));
    lemma_cat_sub(opt(p_s()), opt(p_s()), cat(c1, cat(star(s1), close)), cat(c2, cat(star(s2), close)));
    lemma_cat_sub(
        lit(str("(")),
        lit(str("(")),
        cat(opt(p_s()), cat(c1, cat(plus(b1), close))),
        cat(opt(p_s()), cat(c2, cat(plus(b2), close))),
    );
    lemma_cat_sub(
        lit(str("(")),
        lit(str("(")),
        cat(opt(p_s()), cat(c1, cat(star(s1), close))),
        cat(opt(p_s()), cat(c2, cat(star(s2), close))),
    );
}

/// The content particles of depth `d` with the names `q` are those with `Name`.
proof fn lemma_cp_at_sub(q: Lang, d: nat)
    requires
        crate::nsname::name_sub(q),
    ensures
        sub_lang(cp_at_n(q, d), cp_at_n(p_name_grammar(), d)),
    decreases d,
{
    if d > 0 {
        let d1 = (d - 1) as nat;
        lemma_cp_at_sub(q, d1);
        let c1 = cp_at_n(q, d1);
        let c2 = cp_at_n(p_name_grammar(), d1);
        lemma_groups_sub(c1, c2);
        lemma_alt_sub(choice_with(c1), choice_with(c2), seq_with(c1), seq_with(c2));
        lemma_alt_sub(q, p_name_grammar(), alt(choice_with(c1), seq_with(c1)), alt(choice_with(c2), seq_with(c2)));
        lemma_cat_sub(
            alt(q, alt(choice_with(c1), seq_with(c1))),
            alt(p_name_grammar(), alt(choice_with(c2), seq_with(c2))),
            opt(quantifier()),
            opt(quantifier()),
        );
    }
}

/// [45] with the names `q` is [45].
pub proof fn lemma_element_sub(q: Lang)
    requires
        crate::nsname::name_sub(q),
    ensures
        sub_lang(element_decl_n(q), p_element_decl()),
{
    let nn = p_name_grammar();
    lemma_cp_name();
    lemma_reference_name();
    crate::elemdecl::lemma_children_name();
    assert(sub_lang(cp_n(q), cp_n(nn))) by {
        assert forall|w: Seq<u32>| #[trigger] cp_n(q)(w) implies cp_n(nn)(w) by {
            let d = choose|d: nat| #[trigger] cp_at_n(q, d)(w);
            lemma_cp_at_sub(q, d);
            assert(cp_at_n(nn, d)(w));
        }
    }
    lemma_groups_sub(cp_n(q), cp_n(nn));
    lemma_alt_sub(choice_with(cp_n(q)), choice_with(cp_n(nn)), seq_with(cp_n(q)), seq_with(cp_n(nn)));
    lemma_cat_sub(
        alt(choice_with(cp_n(q)), seq_with(cp_n(q))),
        alt(choice_with(cp_n(nn)), seq_with(cp_n(nn))),
        opt(quantifier()),
        opt(quantifier()),
    );
    // [51].
    lemma_sep_sub(str("|"), q, nn);
    lemma_star_sub_l(mixed_more_n(q), mixed_more_n(nn));
    let tl = cat(opt(p_s()), lit(str(")*")));
    lemma_cat_sub(star(mixed_more_n(q)), star(mixed_more_n(nn)), tl, tl);
    let pc = lit(str("#PCDATA"));
    lemma_cat_sub(pc, pc, cat(star(mixed_more_n(q)), tl), cat(star(mixed_more_n(nn)), tl));
    lemma_cat_sub(opt(p_s()), opt(p_s()), cat(pc, cat(star(mixed_more_n(q)), tl)), cat(pc, cat(star(mixed_more_n(nn)), tl)));
    lemma_cat_sub(
        lit(str("(")),
        lit(str("(")),
        cat(opt(p_s()), cat(pc, cat(star(mixed_more_n(q)), tl))),
        cat(opt(p_s()), cat(pc, cat(star(mixed_more_n(nn)), tl))),
    );
    assert(sub_lang(mixed_n(q), mixed_n(nn)));
    assert(sub_lang(content_spec_n(q), content_spec_n(nn)));
    let close = cat(opt(p_s()), lit(str(">")));
    lemma_cat_sub(content_spec_n(q), content_spec_n(nn), close, close);
    lemma_cat_sub(p_s(), p_s(), cat(content_spec_n(q), close), cat(content_spec_n(nn), close));
    lemma_cat_sub(q, nn, cat(p_s(), cat(content_spec_n(q), close)), cat(p_s(), cat(content_spec_n(nn), close)));
    lemma_cat_sub(
        p_s(),
        p_s(),
        cat(q, cat(p_s(), cat(content_spec_n(q), close))),
        cat(nn, cat(p_s(), cat(content_spec_n(nn), close))),
    );
    lemma_cat_sub(
        lit(str("<!ELEMENT")),
        lit(str("<!ELEMENT")),
        cat(p_s(), cat(q, cat(p_s(), cat(content_spec_n(q), close)))),
        cat(p_s(), cat(nn, cat(p_s(), cat(content_spec_n(nn), close)))),
    );
    assert(element_decl_n(nn) == p_element_decl());
}

/// [52] with the names of mode `m` is [52].
pub proof fn lemma_attlist_sub(m: bool)
    ensures
        sub_lang(attlist_decl_n(qm(m), ncm(m)), p_attlist_decl()),
{
    let nn = p_name_grammar();
    let q = qm(m);
    let ad = att_def_n(q, ncm(m));
    crate::nsatt::lemma_att_forms(m);
    crate::nsname::lemma_name_subs();
    assert(sub_lang(q, nn));
    lemma_star_sub_l(ad, p_att_def());
    let close = cat(opt(p_s()), lit(str(">")));
    lemma_cat_sub(star(ad), star(p_att_def()), close, close);
    lemma_cat_sub(q, nn, cat(star(ad), close), cat(star(p_att_def()), close));
    lemma_cat_sub(p_s(), p_s(), cat(q, cat(star(ad), close)), cat(nn, cat(star(p_att_def()), close)));
    lemma_cat_sub(
        lit(str("<!ATTLIST")),
        lit(str("<!ATTLIST")),
        cat(p_s(), cat(q, cat(star(ad), close))),
        cat(p_s(), cat(nn, cat(star(p_att_def()), close))),
    );
}

/// The entity, notation and PI declarations and the references with the names `nc` are those of
/// the internal subset.
pub proof fn lemma_nc_subs(nc: Lang)
    requires
        crate::nsname::name_sub(nc),
        sub_lang(entity_value_n(nc), entity_value_without_pe()),
    ensures
        sub_lang(entity_decl_n(nc), entity_decl_with(entity_value_without_pe())),
        sub_lang(notation_decl_n(nc), p_notation_decl()),
        sub_lang(pi_n(nc), p_pi()),
        sub_lang(pe_reference_n(nc), p_pe_reference()),
{
    let nn = p_name_grammar();
    let evw = entity_value_without_pe();
    let tl = cat(opt(p_s()), lit(str(">")));
    // `EntityDef` and `PEDef`.
    lemma_cat_sub(lit(str("NDATA")), lit(str("NDATA")), cat(p_s(), nc), cat(p_s(), nn));
    lemma_cat_sub(p_s(), p_s(), cat(lit(str("NDATA")), cat(p_s(), nc)), cat(lit(str("NDATA")), cat(p_s(), nn)));
    lemma_cat_sub(p_s(), p_s(), nc, nn);
    assert(sub_lang(ndata_decl_n(nc), p_ndata_decl()));
    lemma_opt_sub(ndata_decl_n(nc), p_ndata_decl());
    lemma_cat_sub(p_external_id(), p_external_id(), opt(ndata_decl_n(nc)), opt(p_ndata_decl()));
    lemma_alt_sub(entity_value_n(nc), evw, cat(p_external_id(), opt(ndata_decl_n(nc))), cat(p_external_id(), opt(p_ndata_decl())));
    assert(sub_lang(entity_def_n(nc), entity_def_with(evw)));
    lemma_alt_sub(entity_value_n(nc), evw, p_external_id(), p_external_id());
    assert(sub_lang(pe_def_n(nc), pe_def_with(evw)));
    // The declarations.
    lemma_cat_sub(entity_def_n(nc), entity_def_with(evw), tl, tl);
    lemma_cat_sub(p_s(), p_s(), cat(entity_def_n(nc), tl), cat(entity_def_with(evw), tl));
    lemma_cat_sub(nc, nn, cat(p_s(), cat(entity_def_n(nc), tl)), cat(p_s(), cat(entity_def_with(evw), tl)));
    lemma_cat_sub(p_s(), p_s(), cat(nc, cat(p_s(), cat(entity_def_n(nc), tl))), cat(nn, cat(p_s(), cat(entity_def_with(evw), tl))));
    lemma_cat_sub(
        lit(str("<!ENTITY")),
        lit(str("<!ENTITY")),
        cat(p_s(), cat(nc, cat(p_s(), cat(entity_def_n(nc), tl)))),
        cat(p_s(), cat(nn, cat(p_s(), cat(entity_def_with(evw), tl)))),
    );
    assert(sub_lang(ge_decl_n(nc), ge_decl_with(evw)));
    lemma_cat_sub(pe_def_n(nc), pe_def_with(evw), tl, tl);
    lemma_cat_sub(p_s(), p_s(), cat(pe_def_n(nc), tl), cat(pe_def_with(evw), tl));
    lemma_cat_sub(nc, nn, cat(p_s(), cat(pe_def_n(nc), tl)), cat(p_s(), cat(pe_def_with(evw), tl)));
    let x1 = cat(nc, cat(p_s(), cat(pe_def_n(nc), tl)));
    let y1 = cat(nn, cat(p_s(), cat(pe_def_with(evw), tl)));
    lemma_cat_sub(p_s(), p_s(), x1, y1);
    lemma_cat_sub(lit(str("%")), lit(str("%")), cat(p_s(), x1), cat(p_s(), y1));
    lemma_cat_sub(p_s(), p_s(), cat(lit(str("%")), cat(p_s(), x1)), cat(lit(str("%")), cat(p_s(), y1)));
    lemma_cat_sub(
        lit(str("<!ENTITY")),
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(str("%")), cat(p_s(), x1))),
        cat(p_s(), cat(lit(str("%")), cat(p_s(), y1))),
    );
    assert(sub_lang(pe_decl_n(nc), pe_decl_with(evw)));
    lemma_alt_sub(ge_decl_n(nc), ge_decl_with(evw), pe_decl_n(nc), pe_decl_with(evw));
    // `NotationDecl`.
    let nr = cat(alt(p_external_id(), p_public_id()), tl);
    lemma_cat_sub(p_s(), p_s(), nr, nr);
    lemma_cat_sub(nc, nn, cat(p_s(), nr), cat(p_s(), nr));
    lemma_cat_sub(p_s(), p_s(), cat(nc, cat(p_s(), nr)), cat(nn, cat(p_s(), nr)));
    lemma_cat_sub(lit(str("<!NOTATION")), lit(str("<!NOTATION")), cat(p_s(), cat(nc, cat(p_s(), nr))), cat(p_s(), cat(nn, cat(p_s(), nr))));
    // `PI`.
    let pc = opt(cat(p_s(), pi_content()));
    assert(sub_lang(minus(nc, xml_any_case()), minus(nn, xml_any_case())));
    lemma_cat_sub(minus(nc, xml_any_case()), minus(nn, xml_any_case()), pc, pc);
    lemma_cat_sub(cat(minus(nc, xml_any_case()), pc), cat(minus(nn, xml_any_case()), pc), lit(str("?>")), lit(str("?>")));
    lemma_cat_sub(
        lit(str("<?")),
        lit(str("<?")),
        cat(cat(minus(nc, xml_any_case()), pc), lit(str("?>"))),
        cat(cat(minus(nn, xml_any_case()), pc), lit(str("?>"))),
    );
    // `PEReference`.
    lemma_cat_sub(nc, nn, lit(str(";")), lit(str(";")));
    lemma_cat_sub(lit(str("%")), lit(str("%")), cat(nc, lit(str(";"))), cat(nn, lit(str(";"))));
}

/// The markup declarations with the names of mode `m` are those of the internal subset, and the
/// references with them are references.
pub proof fn lemma_md_sub(m: bool)
    ensures
        sub_lang(markupdecl_n(qm(m), ncm(m)), markupdecl_without_pe()),
        sub_lang(pe_reference_n(ncm(m)), p_pe_reference()),
        markupdecl_n(p_name_grammar(), p_name_grammar()) == markupdecl_without_pe(),
        pe_reference_n(p_name_grammar()) == p_pe_reference(),
{
    let q = qm(m);
    let nc = ncm(m);
    crate::nsname::lemma_name_subs();
    pruvo_xml_spec::interp::nsnames::lemma_decls_name();
    lemma_element_sub(q);
    lemma_attlist_sub(m);
    crate::nsdecl::lemma_ev_subs();
    lemma_reference_name();
    assert(entity_value_n(p_name_grammar()) == entity_value_without_pe());
    lemma_nc_subs(nc);
    lemma_alt_sub(pi_n(nc), p_pi(), p_comment(), p_comment());
    lemma_alt_sub(notation_decl_n(nc), p_notation_decl(), alt(pi_n(nc), p_comment()), alt(p_pi(), p_comment()));
    lemma_alt_sub(
        entity_decl_n(nc),
        entity_decl_with(entity_value_without_pe()),
        alt(notation_decl_n(nc), alt(pi_n(nc), p_comment())),
        alt(p_notation_decl(), alt(p_pi(), p_comment())),
    );
    lemma_alt_sub(
        attlist_decl_n(q, nc),
        p_attlist_decl(),
        alt(entity_decl_n(nc), alt(notation_decl_n(nc), alt(pi_n(nc), p_comment()))),
        alt(entity_decl_with(entity_value_without_pe()), alt(p_notation_decl(), alt(p_pi(), p_comment()))),
    );
    lemma_alt_sub(
        element_decl_n(q),
        p_element_decl(),
        alt(attlist_decl_n(q, nc), alt(entity_decl_n(nc), alt(notation_decl_n(nc), alt(pi_n(nc), p_comment())))),
        alt(p_attlist_decl(), alt(entity_decl_with(entity_value_without_pe()), alt(p_notation_decl(), alt(p_pi(), p_comment())))),
    );
}

// --- One markup declaration --------------------------------------------------------------------------

/// A literal's characters start every string of `cat(lit(h), r)`.
proof fn lemma_lit_prefix(h: Seq<u32>, r: Lang, w: Seq<u32>)
    requires
        cat(lit(h), r)(w),
    ensures
        w.len() >= h.len(),
        forall|k: int| 0 <= k < h.len() ==> w[k] == #[trigger] h[k],
{
    let n = w.len() as int;
    assert(w.subrange(0, n) =~= w);
    let x = pruvo_xml_spec::interp::entities::lemma_mid(lit(h), r, w, 0, n);
    assert(w.subrange(0, x) == h);
    assert forall|k: int| 0 <= k < h.len() implies w[k] == #[trigger] h[k] by {
        assert(w.subrange(0, x)[k] == w[k]);
    }
}

/// How each kind of declaration with the names `q` and `nc` starts.
pub proof fn lemma_md_prefixes(q: Lang, nc: Lang, w: Seq<u32>)
    ensures
        element_decl_n(q)(w) ==> w.len() > 3 && w[1] == 0x21 && w[2] == 0x45 && w[3] == 0x4C,
        attlist_decl_n(q, nc)(w) ==> w.len() > 2 && w[1] == 0x21 && w[2] == 0x41,
        entity_decl_n(nc)(w) ==> w.len() > 3 && w[1] == 0x21 && w[2] == 0x45 && w[3] == 0x4E,
        notation_decl_n(nc)(w) ==> w.len() > 2 && w[1] == 0x21 && w[2] == 0x4E,
        pi_n(nc)(w) ==> w.len() > 1 && w[1] == 0x3F,
        p_comment()(w) ==> w.len() > 2 && w[1] == 0x21 && w[2] == 0x2D,
{
    reveal_strlit("<!ELEMENT");
    reveal_strlit("<!ATTLIST");
    reveal_strlit("<!ENTITY");
    reveal_strlit("<!NOTATION");
    reveal_strlit("<?");
    reveal_strlit("<!--");
    if element_decl_n(q)(w) {
        lemma_lit_prefix(str("<!ELEMENT"), cat(p_s(), cat(q, cat(p_s(), cat(content_spec_n(q), cat(opt(p_s()), lit(str(">"))))))), w);
        assert(str("<!ELEMENT")[1] == 0x21 && str("<!ELEMENT")[2] == 0x45 && str("<!ELEMENT")[3] == 0x4C);
    }
    if attlist_decl_n(q, nc)(w) {
        lemma_lit_prefix(str("<!ATTLIST"), cat(p_s(), cat(q, cat(star(att_def_n(q, nc)), cat(opt(p_s()), lit(str(">")))))), w);
        assert(str("<!ATTLIST")[1] == 0x21 && str("<!ATTLIST")[2] == 0x41);
    }
    if ge_decl_n(nc)(w) {
        lemma_lit_prefix(str("<!ENTITY"), cat(p_s(), cat(nc, cat(p_s(), cat(entity_def_n(nc), cat(opt(p_s()), lit(str(">"))))))), w);
        assert(str("<!ENTITY")[1] == 0x21 && str("<!ENTITY")[2] == 0x45 && str("<!ENTITY")[3] == 0x4E);
    }
    if pe_decl_n(nc)(w) {
        lemma_lit_prefix(
            str("<!ENTITY"),
            cat(p_s(), cat(lit(str("%")), cat(p_s(), cat(nc, cat(p_s(), cat(pe_def_n(nc), cat(opt(p_s()), lit(str(">"))))))))),
            w,
        );
        assert(str("<!ENTITY")[1] == 0x21 && str("<!ENTITY")[2] == 0x45 && str("<!ENTITY")[3] == 0x4E);
    }
    if notation_decl_n(nc)(w) {
        lemma_lit_prefix(
            str("<!NOTATION"),
            cat(p_s(), cat(nc, cat(p_s(), cat(alt(p_external_id(), p_public_id()), cat(opt(p_s()), lit(str(">"))))))),
            w,
        );
        assert(str("<!NOTATION")[1] == 0x21 && str("<!NOTATION")[2] == 0x4E);
    }
    if pi_n(nc)(w) {
        lemma_lit_prefix(str("<?"), cat(cat(minus(nc, xml_any_case()), opt(cat(p_s(), pruvo_xml_spec::pi::pi_content()))), lit(str("?>"))), w);
        assert(str("<?")[1] == 0x3F);
    }
    if p_comment()(w) {
        lemma_lit_prefix(str("<!--"), cat(star(pruvo_xml_spec::comment::comment_piece()), lit(str("-->"))), w);
        assert(str("<!--")[1] == 0x21 && str("<!--")[2] == 0x2D);
    }
}

/// With `Name` for every name, each kind of declaration is the internal subset's.
pub proof fn lemma_kinds_name()
    ensures
        element_decl_n(p_name_grammar()) == p_element_decl(),
        attlist_decl_n(p_name_grammar(), p_name_grammar()) == p_attlist_decl(),
        entity_decl_n(p_name_grammar()) == entity_decl_with(entity_value_without_pe()),
        notation_decl_n(p_name_grammar()) == p_notation_decl(),
        pi_n(p_name_grammar()) == p_pi(),
        pe_reference_n(p_name_grammar()) == p_pe_reference(),
{
    lemma_cp_name();
    lemma_reference_name();
    crate::elemdecl::lemma_children_name();
    crate::nsatt::lemma_att_forms(false);
    assert(entity_value_n(p_name_grammar()) == entity_value_without_pe());
}

/// **The markup declaration `t[a..b]` with the names of mode `m`** (`markupdecl_n(qm(m),
/// ncm(m))`): its kind, from its first characters, and that kind's names. With `m`, only element
/// and attribute-list declarations have `QName` positions; without, all but element declarations
/// have `NCName` positions. At most `400 * (b - a) + 100` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn md_names(t: &[u32], a: usize, b: usize, m: bool) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        markupdecl_without_pe()(t@.subrange(a as int, b as int)),
    ensures
        r.0 == markupdecl_n(qm(m), ncm(m))(t@.subrange(a as int, b as int)),
        r.1@ <= 400 * (b - a) + 100,
{
    let ghost w = t@.subrange(a as int, b as int);
    let ghost nn = p_name_grammar();
    let ghost q = qm(m);
    let ghost nc = ncm(m);
    proof {
        lemma_kinds_name();
        lemma_md_sub(m);
        lemma_md_prefixes(nn, nn, w);
        lemma_md_prefixes(q, nc, w);
        assert(markupdecl_without_pe() == markupdecl_n(nn, nn));
        assert(w.len() > 1);
        assert(w[1] == t@[a + 1]);
    }
    if t[a + 1] == 0x3F {
        if m {
            return (true, Ghost(1));
        }
        let (ok, Ghost(c)) = crate::nsdecl::pi_names(t, a, b);
        return (ok, Ghost(c + 1));
    }
    proof {
        assert(w.len() > 2);
        assert(w[2] == t@[a + 2]);
    }
    if t[a + 2] == 0x2D {
        return (true, Ghost(1));
    }
    if t[a + 2] == 0x41 {
        let (ok, Ghost(c)) = crate::nsatt::attlist_names(t, a, b, m);
        return (ok, Ghost(c + 1));
    }
    if t[a + 2] == 0x4E {
        if m {
            return (true, Ghost(1));
        }
        let (ok, Ghost(c)) = crate::nsdecl::notation_names(t, a, b);
        return (ok, Ghost(c + 1));
    }
    proof {
        assert(w.len() > 3);
        assert(w[3] == t@[a + 3]);
    }
    if t[a + 3] == 0x4C {
        if !m {
            return (true, Ghost(1));
        }
        let (ok, Ghost(c)) = crate::nselem::element_names(t, a, b);
        return (ok, Ghost(c + 1));
    }
    if m {
        return (true, Ghost(1));
    }
    let (ok, Ghost(c)) = crate::nsdecl::entity_names(t, a, b);
    (ok, Ghost(c + 1))
}

// --- A run of declarations ---------------------------------------------------------------------------

/// A piece of a run: a declaration in `md`, a reference in `pr`, or white space.
pub open spec fn run_piece(md: Lang, pr: Lang) -> Lang {
    alt(md, alt(pr, p_s()))
}

/// The item `it` is in its part of `run_piece(md, pr)`.
pub open spec fn item_in(md: Lang, pr: Lang, t: Seq<u32>, it: Item) -> bool {
    match it.kind {
        Part::Decl => md(t.subrange(it.start as int, it.end as int)),
        Part::PERef => pr(t.subrange(it.start as int, it.end as int)),
        _ => true,
    }
}

/// A piece of the subset from an aligned position that does not start with white space is one
/// whole item.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_piece_item(t: Seq<u32>, v: Seq<Item>, i: int, j: int, p: int, p2: int) -> (q: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= p < p2 <= j <= t.len(),
        aligned(v, j, p),
        sub_piece()(t.subrange(p, p2)),
        !space()(t[p]),
    ensures
        0 <= q < v.len(),
        v[q].start == p,
        v[q].end == p2,
{
    hide(items_tile);
    hide(p_markupdecl);
    lemma_tile_nonempty(t, v, i, j);
    lemma_tile_at(t, v, i, j, 0);
    let q = lemma_item_of(t, v, i, j, p, 0);
    lemma_tile_at(t, v, i, j, q);
    lemma_aligned_item(t, v, i, j, p, q);
    let w = t.subrange(p, p2);
    assert(w[0] == t[p]);
    lemma_markupdecl_prefixes();
    assert(char_at(p_markupdecl(), 0, |x: u32| x == 0x3C));
    if p_pe_reference()(w) {
        lemma_pe_reference_shape(w);
    }
    if p_s()(w) {
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
    }
    assert(v[q].start == p);
    let e = v[q].end as int;
    if p_markupdecl()(w) {
        assert(t[p] == 0x3C);
        assert(v[q].kind == Part::Decl);
        lemma_markupdecl_det(anything());
        reveal(det2);
        assert(p_markupdecl()(t.subrange(p, e)));
        assert(anything()(t.subrange(p2, p2)));
        assert(anything()(t.subrange(e, e)));
        assert(starts(anything(), t, p2));
        assert(starts(anything(), t, e));
    } else {
        assert(p_pe_reference()(w));
        assert(v[q].kind == Part::PERef);
        let u = t.subrange(p, e);
        assert(u[u.len() - 1] == t[e - 1]);
        assert(w[w.len() - 1] == t[p2 - 1]);
        if p2 < e {
            assert(u[p2 - 1 - p] == t[p2 - 1]);
        } else if p2 > e {
            assert(w[e - 1 - p] == t[e - 1]);
        }
    }
    assert(p2 == e);
    q
}

/// The pieces of a run are pieces of the subset.
proof fn lemma_run_piece_sub(md: Lang, pr: Lang)
    requires
        sub_lang(md, p_markupdecl()),
        sub_lang(pr, p_pe_reference()),
    ensures
        sub_lang(run_piece(md, pr), sub_piece()),
{
}

/// From an aligned position `p`, a run of pieces to the end `j` puts every item from `p` in its
/// part.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_run_items(md: Lang, pr: Lang, t: Seq<u32>, v: Seq<Item>, i: int, j: int, p: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= p <= j <= t.len(),
        aligned(v, j, p),
        sub_lang(md, p_markupdecl()),
        sub_lang(pr, p_pe_reference()),
        in_star(run_piece(md, pr), t.subrange(p, j)),
    ensures
        forall|q: int| 0 <= q < v.len() && v[q].start >= p ==> item_in(md, pr, t, #[trigger] v[q]),
    decreases j - p,
{
    hide(items_tile);
    let d = run_piece(md, pr);
    lemma_run_piece_sub(md, pr);
    if p == j {
        assert forall|q: int| 0 <= q < v.len() && v[q].start >= p implies item_in(md, pr, t, #[trigger] v[q]) by {
            lemma_tile_at(t, v, i, j, q);
            lemma_tile_at(t, v, i, j, (v.len() - 1) as int);
            if q < v.len() - 1 {
                lemma_after(t, v, i, j, q, (v.len() - 1) as int);
            }
        }
    } else {
        let s = t.subrange(p, j);
        let k = choose|k: int| 1 <= k <= s.len() && #[trigger] d(s.subrange(0, k)) && in_star(d, s.subrange(k, s.len() as int));
        let p2 = p + k;
        assert(s.subrange(0, k) =~= t.subrange(p, p2));
        assert(s.subrange(k, s.len() as int) =~= t.subrange(p2, j));
        lemma_piece_aligned(t, v, i, j, p, p2);
        lemma_run_items(md, pr, t, v, i, j, p2);
        let w = t.subrange(p, p2);
        assert forall|q: int| 0 <= q < v.len() && v[q].start >= p implies item_in(md, pr, t, #[trigger] v[q]) by {
            if v[q].start < p2 && v[q].kind != Part::S {
                lemma_tile_at(t, v, i, j, q);
                let y = v[q].start as int;
                assert(w[y - p] == t[y]);
                if p_s()(w) {
                    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
                    assert(space()(w[y - p]));
                }
                assert(!p_s()(w));
                // So `w` starts with `<` or `%`, at an item boundary.
                lemma_markupdecl_prefixes();
                assert(char_at(p_markupdecl(), 0, |x: u32| x == 0x3C));
                assert(w[0] == t[p]);
                if pr(w) {
                    lemma_pe_reference_shape(w);
                }
                let q0 = lemma_piece_item(t, v, i, j, p, p2);
                if q0 < q {
                    lemma_after(t, v, i, j, q0, q);
                    lemma_tile_at(t, v, i, j, q0);
                } else if q0 > q {
                    lemma_starts_mono(t, v, i, j, q, q0);
                }
                assert(q0 == q);
                lemma_tile_at(t, v, i, j, q0);
                if md(w) {
                    assert(t[p] == 0x3C);
                } else {
                    assert(pr(w));
                    assert(t[p] == 0x25);
                }
            }
        }
    }
}

/// From item `a` to item `b`, items in their parts make a run of pieces.
proof fn lemma_items_run_up(md: Lang, pr: Lang, t: Seq<u32>, v: Seq<Item>, i: int, j: int, a: int, b: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
        0 <= a <= b <= v.len(),
        forall|q: int| 0 <= q < v.len() ==> item_in(md, pr, t, #[trigger] v[q]),
    ensures
        ipos(v, j, a) <= ipos(v, j, b),
        in_star(run_piece(md, pr), t.subrange(ipos(v, j, a), ipos(v, j, b))),
    decreases b - a,
{
    hide(items_tile);
    lemma_ipos_bounds(t, v, i, j, a);
    lemma_ipos_bounds(t, v, i, j, b);
    if a < b {
        lemma_items_run_up(md, pr, t, v, i, j, a + 1, b);
        lemma_tile_at(t, v, i, j, a);
        let p = v[a].start as int;
        let e = v[a].end as int;
        assert(ipos(v, j, a + 1) == e);
        let w = t.subrange(p, ipos(v, j, b));
        assert(item_in(md, pr, t, v[a]));
        assert(part_lang(v[a].kind)(t.subrange(p, e)));
        assert(run_piece(md, pr)(t.subrange(p, e)));
        assert(w.subrange(0, e - p) =~= t.subrange(p, e));
        assert(w.subrange(e - p, w.len() as int) =~= t.subrange(e, ipos(v, j, b)));
    } else {
        assert(t.subrange(ipos(v, j, a), ipos(v, j, b)).len() == 0);
    }
}

/// **A run of declarations, item by item**: the internal subset `t[i..j]`, with its items `v`, is a
/// run of `run_piece(md, pr)` exactly when each item is in its part.
pub proof fn lemma_items_run(md: Lang, pr: Lang, t: Seq<u32>, v: Seq<Item>, i: int, j: int)
    requires
        items_tile(t, v, i, j, subset_kind()),
        0 <= i <= j <= t.len(),
        sub_lang(md, p_markupdecl()),
        sub_lang(pr, p_pe_reference()),
    ensures
        star(run_piece(md, pr))(t.subrange(i, j)) == forall|q: int| 0 <= q < v.len() ==> item_in(md, pr, t, #[trigger] v[q]),
{
    hide(items_tile);
    if star(run_piece(md, pr))(t.subrange(i, j)) {
        assert(at_bd(v, j, i)) by {
            if i < j {
                lemma_tile_nonempty(t, v, i, j);
                lemma_tile_at(t, v, i, j, 0);
            }
        }
        lemma_run_items(md, pr, t, v, i, j, i);
        assert forall|q: int| 0 <= q < v.len() implies item_in(md, pr, t, #[trigger] v[q]) by {
            lemma_ipos_bounds(t, v, i, j, q);
        }
    }
    if forall|q: int| 0 <= q < v.len() ==> item_in(md, pr, t, #[trigger] v[q]) {
        lemma_items_run_up(md, pr, t, v, i, j, 0, v.len() as int);
        if v.len() > 0 {
            lemma_tile_at(t, v, i, j, 0);
            lemma_tile_at(t, v, i, j, (v.len() - 1) as int);
        }
        if v.len() == 0 {
            reveal(items_tile);
        }
        assert(ipos(v, j, 0) == i);
        assert(ipos(v, j, v.len() as int) == j);
    }
}

/// The internal subset's declarations are [29] `markupdecl`s.
pub proof fn lemma_wpe_sub()
    ensures
        sub_lang(markupdecl_without_pe(), p_markupdecl()),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset() == star(run_piece(markupdecl_without_pe(), p_pe_reference())),
        sub_lang(p_pe_reference(), p_pe_reference()),
{
    assert forall|w: Seq<u32>| #[trigger] markupdecl_without_pe()(w) implies p_markupdecl()(w) by {
        pruvo_xml_spec::interp::fuel::lemma_markupdecl_without_pe(w);
    }
}

/// One item of the subset with the names of mode `m`: a declaration's (`md_names`), a reference's
/// (`peref_names`), or none for white space. At most `500 * (end - start)` steps.
#[verifier::spinoff_prover]
pub fn item_names(t: &[u32], it: Item, m: bool) -> (r: (bool, Ghost<nat>))
    requires
        it.start < it.end <= t@.len(),
        item_in(markupdecl_without_pe(), p_pe_reference(), t@, it),
    ensures
        r.0 == item_in(markupdecl_n(qm(m), ncm(m)), pe_reference_n(ncm(m)), t@, it),
        r.1@ <= 500 * (it.end - it.start),
{
    proof {
        lemma_kinds_name();
    }
    match it.kind {
        Part::Decl => md_names(t, it.start, it.end, m),
        Part::PERef => if m {
            (true, Ghost(1nat))
        } else {
            crate::nsdecl::peref_names(t, it.start, it.end)
        },
        _ => (true, Ghost(1nat)),
    }
}

/// **A run of declarations with the names of mode `m`** (`decls_n(qm(m), ncm(m))`): given the
/// items `v` of `t[i..j]`, which meets WFC PEs in Internal Subset, each declaration's names
/// (`md_names`) and, without `m`, each reference's (`peref_names`). At most `501 * (j - i) + 1`
/// steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
// `j` is read only by the contract and the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn decls_names(t: &[u32], v: &[Item], i: usize, j: usize, m: bool) -> (r: (bool, Ghost<nat>))
    requires
        items_tile(t@, v@, i as int, j as int, subset_kind()),
        i <= j <= t@.len(),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(t@.subrange(i as int, j as int)),
    ensures
        r.0 == decls_n(qm(m), ncm(m))(t@.subrange(i as int, j as int)),
        r.1@ <= 501 * (j - i) + 1,
{
    let ghost md = markupdecl_n(qm(m), ncm(m));
    let ghost pr = pe_reference_n(ncm(m));
    let ghost wpe = markupdecl_without_pe();
    proof {
        lemma_wpe_sub();
        lemma_md_sub(m);
        assert(sub_lang(md, p_markupdecl()));
        lemma_items_run(wpe, p_pe_reference(), t@, v@, i as int, j as int);
        lemma_items_run(md, pr, t@, v@, i as int, j as int);
        assert(decls_n(qm(m), ncm(m)) == star(run_piece(md, pr)));
    }
    let mut ok = true;
    let mut q: usize = 0;
    let ghost mut cost: nat = 0;
    while q < v.len()
        invariant
            items_tile(t@, v@, i as int, j as int, subset_kind()),
            i <= j <= t@.len(),
            md == markupdecl_n(qm(m), ncm(m)),
            pr == pe_reference_n(ncm(m)),
            forall|y: int| 0 <= y < v@.len() ==> item_in(markupdecl_without_pe(), p_pe_reference(), t@, #[trigger] v@[y]),
            decls_n(qm(m), ncm(m))(t@.subrange(i as int, j as int)) == forall|y: int| 0 <= y < v@.len() ==> item_in(
                md,
                pr,
                t@,
                #[trigger] v@[y],
            ),
            ok == forall|y: int| 0 <= y < q ==> item_in(md, pr, t@, #[trigger] v@[y]),
            q <= v@.len(),
            cost <= 501 * (ipos(v@, j as int, q as int) - i),
        decreases v@.len() - q,
    {
        let it = v[q];
        proof {
            lemma_tile_at(t@, v@, i as int, j as int, q as int);
            lemma_ipos_bounds(t@, v@, i as int, j as int, q as int);
            lemma_ipos_bounds(t@, v@, i as int, j as int, q + 1);
            assert(ipos(v@, j as int, q + 1) == it.end);
        }
        let (oki, Ghost(ci)) = item_names(t, it, m);
        proof {
            assert(oki == item_in(md, pr, t@, v@[q as int]));
            assert((ok && oki) == forall|y: int| 0 <= y < q + 1 ==> item_in(md, pr, t@, #[trigger] v@[y])) by {
                if ok && oki {
                    assert forall|y: int| 0 <= y < q + 1 implies item_in(md, pr, t@, #[trigger] v@[y]) by {
                        if y < q {
                        }
                    }
                }
            }
            assert(ci <= 500 * (it.end - it.start));
            cost = cost + ci + 1;
        }
        ok = ok && oki;
        q += 1;
    }
    proof {
        assert(ipos(v@, j as int, v@.len() as int) == j);
    }
    (ok, Ghost(cost + 1))
}

/// **The DTD as read with the names of mode `m`** (`decls_n(qm(m), ncm(m))`): given a run `o` of
/// declarations and white space, each declaration in turn (`rec_markupdecl`), which must be one
/// of the internal subset's and have its names (`md_names`). The items it reads, one per
/// declaration and one per white-space character, tile `o` (`lemma_items_run`). At most
/// `900 * |o| + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn dtd_names(o: &[u32], m: bool) -> (r: (bool, Ghost<nat>))
    requires
        pruvo_xml_spec::interp::dfltlegal::decls(o@),
    ensures
        r.0 == decls_n(qm(m), ncm(m))(o@),
        r.1@ <= 900 * o@.len() + 1,
{
    let ghost md = markupdecl_n(qm(m), ncm(m));
    let ghost pr = pe_reference_n(ncm(m));
    let n = o.len();
    let mut i: usize = 0;
    let mut ok = true;
    let ghost mut v: Seq<Item> = Seq::empty();
    let ghost mut cost: nat = 0;
    proof {
        lemma_md_sub(m);
        lemma_wpe_sub();
        crate::skeleton::lemma_items_empty(o@, 0, subset_kind());
        assert(o@.subrange(0, n as int) =~= o@);
    }
    while i < n
        invariant
            i <= n == o@.len(),
            md == markupdecl_n(qm(m), ncm(m)),
            pr == pe_reference_n(ncm(m)),
            sub_lang(md, markupdecl_without_pe()),
            pruvo_xml_spec::interp::dfltlegal::decls(o@.subrange(i as int, n as int)),
            items_tile(o@, v, 0, i as int, subset_kind()),
            forall|y: int| 0 <= y < v.len() ==> (#[trigger] v[y]).kind != Part::PERef,
            ok == forall|y: int| 0 <= y < v.len() ==> item_in(md, pr, o@, #[trigger] v[y]),
            cost <= 900 * i,
        decreases n - i,
    {
        let ghost z = o@.subrange(i as int, n as int);
        proof {
            assert(z[0] == o@[i as int]);
        }
        let ghost v0 = v;
        if is_space(o[i]) {
            let ghost it = Item { kind: Part::S, start: i, end: (i + 1) as usize };
            proof {
                crate::atroots::lemma_decls_tail_space(z);
                assert(z.subrange(1, z.len() as int) =~= o@.subrange(i + 1, n as int));
                let w = o@.subrange(i as int, i + 1);
                assert(w[0] == o@[i as int]);
                pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
                crate::skeleton::lemma_items_push(o@, v, 0, i as int, it, subset_kind());
                v = v.push(it);
                assert(item_in(md, pr, o@, it));
                assert(ok == forall|y: int| 0 <= y < v.len() ==> item_in(md, pr, o@, #[trigger] v[y])) by {
                    assert forall|y: int| 0 <= y < v0.len() implies v[y] == v0[y] by {}
                }
                assert forall|y: int| 0 <= y < v.len() implies (#[trigger] v[y]).kind != Part::PERef by {
                    if y < v0.len() {
                        assert(v[y] == v0[y]);
                    }
                }
                cost = cost + 2;
            }
            i += 1;
        } else {
            let ghost mm = crate::atroots::lemma_decls_head(z);
            let (r, wd, _, Ghost(c)) = crate::doctype::rec_markupdecl(o, i, false);
            proof {
                assert(z.subrange(0, mm) =~= o@.subrange(i as int, i + mm));
            }
            let f = match r {
                Some(f) => f,
                None => {
                    proof {
                        assert(false);
                    }
                    return (false, Ghost(cost + c + 1));
                },
            };
            let ghost it = Item { kind: Part::Decl, start: i, end: f };
            proof {
                assert(f == i + mm);
                assert(z.subrange(mm, z.len() as int) =~= o@.subrange(f as int, n as int));
            }
            let (oki, Ghost(ci)) = if wd {
                md_names(o, i, f, m)
            } else {
                (false, Ghost(0nat))
            };
            proof {
                let w = o@.subrange(i as int, f as int);
                if !wd {
                    assert(!md(w));
                }
                assert(oki == md(w));
                crate::skeleton::lemma_items_push(o@, v, 0, i as int, it, subset_kind());
                v = v.push(it);
                assert((ok && oki) == forall|y: int| 0 <= y < v.len() ==> item_in(md, pr, o@, #[trigger] v[y])) by {
                    assert forall|y: int| 0 <= y < v0.len() implies v[y] == v0[y] by {}
                    if ok && oki {
                        assert forall|y: int| 0 <= y < v.len() implies item_in(md, pr, o@, #[trigger] v[y]) by {
                            if y < v0.len() {
                                assert(v[y] == v0[y]);
                            }
                        }
                    }
                    if forall|y: int| 0 <= y < v.len() ==> item_in(md, pr, o@, #[trigger] v[y]) {
                        assert(item_in(md, pr, o@, v[v0.len() as int]));
                        assert forall|y: int| 0 <= y < v0.len() implies item_in(md, pr, o@, #[trigger] v0[y]) by {
                            assert(v[y] == v0[y]);
                        }
                    }
                }
                assert forall|y: int| 0 <= y < v.len() implies (#[trigger] v[y]).kind != Part::PERef by {
                    if y < v0.len() {
                        assert(v[y] == v0[y]);
                    }
                }
                assert(c + ci + 1 <= 900 * (f - i)) by (nonlinear_arith)
                    requires c <= 175 * (f - i) + 210, ci <= 400 * (f - i) + 100, i < f;
                cost = cost + c + ci + 1;
            }
            ok = ok && oki;
            i = f;
        }
    }
    proof {
        lemma_items_run(md, pr, o@, v, 0, n as int);
        assert(decls_n(qm(m), ncm(m)) == star(run_piece(md, pr)));
    }
    (ok, Ghost(cost + 1))
}

} // verus!
