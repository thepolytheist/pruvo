//! Namespaces in XML 1.0 (Third Edition) §7, the names in the DTD (decision 0011, point 2).
//!
//! NS restates XML 1.0's productions [12] to [21] with [7] `QName` for element and attribute names
//! (§5), and requires every other `Name` token that XML 1.0 requires for well-formedness to match
//! [4] `NCName` (§7). Here the productions of the DTD take their name positions as parameters: `q`
//! for the element and attribute names (`QName` positions), `nc` for the other name tokens (entity,
//! parameter-entity and notation names, and PI targets). With `p_name_grammar()` for both, each is
//! the XML 1.0 production it mirrors, as used in the internal subset (`dtd::markupdecl_without_pe`;
//! proven in `interp::nsnames`). The two name rules then take `QName` for `q`, and `NCName` for
//! `nc`, one at a time (`dtd_qnames`, `dtd_ncnames`).

#[cfg(verus_only)]
use crate::attlist::{p_enumeration, p_string_type, p_tokenized_type};
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{entity_value_char_dquote, entity_value_char_squote, p_s};
#[cfg(verus_only)]
use crate::dtd::p_int_subset;
#[cfg(verus_only)]
use crate::element_decl::{choice_with, quantifier, seq_with};
#[cfg(verus_only)]
use crate::entities::{att_value_in, element_in, empty_when_empty, reference_in, subset_part};
#[cfg(verus_only)]
use crate::entity_decl::p_external_id;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::namespaces::{ns_p_nc_name, ns_p_qname};
#[cfg(verus_only)]
use crate::notation::p_public_id;
#[cfg(verus_only)]
use crate::params::dtd_text;
#[cfg(verus_only)]
use crate::pi::{pi_content, xml_any_case};
#[cfg(verus_only)]
use crate::prolog::{p_misc, p_xml_decl};
use vstd::prelude::*;

verus! {

/// The names of `l` as a name predicate (`entities::reference_in` takes one).
pub open spec fn names_of(l: Lang) -> spec_fn(Seq<u32>) -> bool {
    |n: Seq<u32>| l(n)
}

// --- Element type declarations (§3.2, NS [17] to [19]) -------------------------------------------

/// Production [48] `cp` with the names `q` and the inner `cp` as the parameter `cp` (NS [18]).
pub open spec fn cp_with_n(q: Lang, cp: Lang) -> Lang {
    cat(alt(q, alt(choice_with(cp), seq_with(cp))), opt(quantifier()))
}

/// The content particles nested at most `d` deep, with the names `q` (decision 0004).
pub open spec fn cp_at_n(q: Lang, d: nat) -> Lang
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>| false
    } else {
        cp_with_n(q, cp_at_n(q, (d - 1) as nat))
    }
}

/// Production [48] `cp` with the names `q`, nested to any depth.
pub open spec fn cp_n(q: Lang) -> Lang {
    |s: Seq<u32>| exists|d: nat| #[trigger] cp_at_n(q, d)(s)
}

/// Production [47] `children` with the names `q`.
pub open spec fn children_n(q: Lang) -> Lang {
    cat(alt(choice_with(cp_n(q)), seq_with(cp_n(q))), opt(quantifier()))
}

/// The repeated part of production [51] with the names `q`: `S? '|' S? QName` (NS [19]).
pub open spec fn mixed_more_n(q: Lang) -> Lang {
    cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), q)))
}

/// Production [51] `Mixed` with the names `q` (NS [19]).
pub open spec fn mixed_n(q: Lang) -> Lang {
    alt(
        cat(
            lit(str("(")),
            cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(star(mixed_more_n(q)), cat(opt(p_s()), lit(str(")*")))))),
        ),
        cat(lit(str("(")), cat(opt(p_s()), cat(lit(str("#PCDATA")), cat(opt(p_s()), lit(str(")")))))),
    )
}

/// Production [46] `contentspec` with the names `q`.
pub open spec fn content_spec_n(q: Lang) -> Lang {
    alt(lit(str("EMPTY")), alt(lit(str("ANY")), alt(mixed_n(q), children_n(q))))
}

/// Production [45] `elementdecl` with the names `q`: `'<!ELEMENT' S QName S contentspec S? '>'`
/// (NS [17]).
pub open spec fn element_decl_n(q: Lang) -> Lang {
    cat(lit(str("<!ELEMENT")), cat(p_s(), cat(q, cat(p_s(), cat(content_spec_n(q), cat(opt(p_s()), lit(str(">"))))))))
}

// --- Attribute-list declarations (§3.3, NS [20], [21]) -------------------------------------------

/// The repeated part of production [58] with the notation names `nc`.
pub open spec fn notation_type_more_n(nc: Lang) -> Lang {
    cat(opt(p_s()), cat(lit(str("|")), cat(opt(p_s()), nc)))
}

/// Production [58] `NotationType` with the notation names `nc`.
pub open spec fn notation_type_n(nc: Lang) -> Lang {
    cat(
        lit(str("NOTATION")),
        cat(p_s(), cat(lit(str("(")), cat(opt(p_s()), cat(nc, cat(star(notation_type_more_n(nc)), cat(opt(p_s()), lit(str(")")))))))),
    )
}

/// Production [54] `AttType` with the notation names `nc`.
pub open spec fn att_type_n(nc: Lang) -> Lang {
    alt(p_string_type(), alt(p_tokenized_type(), alt(notation_type_n(nc), p_enumeration())))
}

/// Production [60] `DefaultDecl` with the names of the entity references in its [10] `AttValue`
/// in `nc`.
pub open spec fn default_decl_n(nc: Lang) -> Lang {
    alt(lit(str("#REQUIRED")), alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), att_value_in(names_of(nc)))))
}

/// Production [53] `AttDef` with the attribute names `q` (NS [21]: `QName | NSAttName`; every
/// `NSAttName` is a `QName`) and the other names `nc`.
pub open spec fn att_def_n(q: Lang, nc: Lang) -> Lang {
    cat(p_s(), cat(q, cat(p_s(), cat(att_type_n(nc), cat(p_s(), default_decl_n(nc))))))
}

/// Production [52] `AttlistDecl` with the element and attribute names `q` (NS [20]) and the other
/// names `nc`.
pub open spec fn attlist_decl_n(q: Lang, nc: Lang) -> Lang {
    cat(lit(str("<!ATTLIST")), cat(p_s(), cat(q, cat(star(att_def_n(q, nc)), cat(opt(p_s()), lit(str(">")))))))
}

// --- Entity and notation declarations (§4.2, §4.7) -----------------------------------------------

/// Production [9] `EntityValue` without its `PEReference` alternative (as in the internal subset,
/// `dtd::entity_value_without_pe`), with the names of its entity references in `nc`.
pub open spec fn entity_value_n(nc: Lang) -> Lang {
    alt(
        cat(lit(str("\"")), cat(star(alt(class(entity_value_char_dquote()), reference_in(names_of(nc)))), lit(str("\"")))),
        cat(lit(str("'")), cat(star(alt(class(entity_value_char_squote()), reference_in(names_of(nc)))), lit(str("'")))),
    )
}

/// Production [76] `NDataDecl` with the notation names `nc`.
pub open spec fn ndata_decl_n(nc: Lang) -> Lang {
    cat(p_s(), cat(lit(str("NDATA")), cat(p_s(), nc)))
}

/// Production [73] `EntityDef` with the names `nc`.
pub open spec fn entity_def_n(nc: Lang) -> Lang {
    alt(entity_value_n(nc), cat(p_external_id(), opt(ndata_decl_n(nc))))
}

/// Production [74] `PEDef` with the names `nc`.
pub open spec fn pe_def_n(nc: Lang) -> Lang {
    alt(entity_value_n(nc), p_external_id())
}

/// Production [71] `GEDecl` with the names `nc`.
pub open spec fn ge_decl_n(nc: Lang) -> Lang {
    cat(lit(str("<!ENTITY")), cat(p_s(), cat(nc, cat(p_s(), cat(entity_def_n(nc), cat(opt(p_s()), lit(str(">"))))))))
}

/// Production [72] `PEDecl` with the names `nc`.
pub open spec fn pe_decl_n(nc: Lang) -> Lang {
    cat(
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(str("%")), cat(p_s(), cat(nc, cat(p_s(), cat(pe_def_n(nc), cat(opt(p_s()), lit(str(">"))))))))),
    )
}

/// Production [70] `EntityDecl` with the names `nc`.
pub open spec fn entity_decl_n(nc: Lang) -> Lang {
    alt(ge_decl_n(nc), pe_decl_n(nc))
}

/// Production [82] `NotationDecl` with the notation names `nc`.
pub open spec fn notation_decl_n(nc: Lang) -> Lang {
    cat(
        lit(str("<!NOTATION")),
        cat(p_s(), cat(nc, cat(p_s(), cat(alt(p_external_id(), p_public_id()), cat(opt(p_s()), lit(str(">"))))))),
    )
}

/// Production [16] `PI` with its [17] `PITarget` among the names `nc`.
pub open spec fn pi_n(nc: Lang) -> Lang {
    cat(lit(str("<?")), cat(cat(minus(nc, xml_any_case()), opt(cat(p_s(), pi_content()))), lit(str("?>"))))
}

/// Production [69] `PEReference` with the names `nc`.
pub open spec fn pe_reference_n(nc: Lang) -> Lang {
    cat(lit(str("%")), cat(nc, lit(str(";"))))
}

// --- The DTD --------------------------------------------------------------------------------------

/// Production [29] `markupdecl` as in the internal subset (`dtd::markupdecl_without_pe`), with the
/// element and attribute names `q` and the other names `nc`.
pub open spec fn markupdecl_n(q: Lang, nc: Lang) -> Lang {
    alt(
        element_decl_n(q),
        alt(attlist_decl_n(q, nc), alt(entity_decl_n(nc), alt(notation_decl_n(nc), alt(pi_n(nc), p_comment())))),
    )
}

/// A run of markup declarations and [28a] `DeclSep`s, as the internal subset is
/// (`dtd::wfc_pes_in_internal_subset`), with the names `q` and `nc`.
pub open spec fn decls_n(q: Lang, nc: Lang) -> Lang {
    star(alt(markupdecl_n(q, nc), alt(pe_reference_n(nc), p_s())))
}

// --- The prolog --------------------------------------------------------------------------------

/// Production [28] `doctypedecl` with its name in `q` (NS [16]: `QName`) and the internal subset
/// `x`, as in `entities::doctypedecl_with`.
pub open spec fn doctypedecl_with_n(q: Lang, x: Seq<u32>) -> Lang {
    cat(
        lit(str("<!DOCTYPE")),
        cat(p_s(), cat(q, cat(opt(cat(p_s(), p_external_id())), cat(opt(p_s()), cat(subset_part(x, p_int_subset()), lit(str(">"))))))),
    )
}

/// Production [22] `prolog` with the `doctypedecl` name in `q` and the internal subset `x`, as in
/// `entities::prolog_with`.
pub open spec fn prolog_with_n(q: Lang, x: Seq<u32>) -> Lang {
    cat(opt(p_xml_decl()), cat(star(p_misc()), alt(cat(doctypedecl_with_n(q, x), star(p_misc())), empty_when_empty(x))))
}

// --- The two name rules, on the prolog, the DTD and the references ----------------------------------

/// `NS-P-7-QNAME` (NS §7, decision 0011, point 2) on the part of the document `t` that is not its
/// tree: `t`, with its line ends normalized, splits as `expansion::doc_split_raw(t, x, i, j)`. The
/// `doctypedecl` name in `t[0..i]`, and the element and attribute names of the internal subset `x`
/// as written and of the DTD as read (`params::dtd_text`), match [7] `QName`. The names in the
/// document's tree are `namespaces::tree_qnames`.
pub open spec fn dtd_qnames(t: Seq<u32>, x: Seq<u32>, i: int) -> bool {
    &&& prolog_with_n(ns_p_qname(), x)(t.subrange(0, i))
    &&& decls_n(ns_p_qname(), p_name_grammar())(x)
    &&& decls_n(ns_p_qname(), p_name_grammar())(dtd_text(t, x))
}

/// `NS-P-4-NCNAME` (NS §7, decision 0011, point 2) on the part of the document `t` that is not its
/// tree, split as in `dtd_qnames`. In the internal subset `x` as written and in the DTD as read,
/// the entity, parameter-entity and notation names, the PI targets, and the names of the entity
/// references in entity values and default values match [4] `NCName`; so do the names of the
/// entity references, in content and in attribute values, of the document element `t[i..j]` as
/// written. The PI targets in the tree and in the `Misc`s around it are
/// `namespaces::tree_pi_targets` and `namespaces::misc_pi_targets`.
pub open spec fn dtd_ncnames(t: Seq<u32>, x: Seq<u32>, i: int, j: int) -> bool {
    &&& decls_n(p_name_grammar(), ns_p_nc_name())(x)
    &&& decls_n(p_name_grammar(), ns_p_nc_name())(dtd_text(t, x))
    &&& element_in(names_of(ns_p_nc_name()))(t.subrange(i, j))
}

} // verus!
