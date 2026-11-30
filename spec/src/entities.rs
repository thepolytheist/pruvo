//! XML 1.0 (Fifth Edition) §4.1 and §4.2: the constraints on entity references that depend
//! on the document's entity declarations (decision 0005).
//!
//! So far, WFC Entity Declared on the references in the document element. An element whose
//! entity references all name a declared entity is written with the grammar of §3, with
//! [68] `EntityRef` restricted to the declared names `ok`: `entity_ref_in(ok)` and the
//! productions that contain it, down to `element_in(ok)`, which is [39] by nesting depth
//! (decision 0004). The declared names come from the internal subset `x`
//! (`ge_declared_in`), and the document-level predicate `wfc_entity_declared` applies the
//! constraint only where §4.1 makes it a well-formedness constraint.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{att_value_char_dquote, att_value_char_squote, p_s};
#[cfg(verus_only)]
use crate::document::p_document;
#[cfg(verus_only)]
use crate::dtd::{p_doctypedecl, p_int_subset, p_markupdecl};
#[cfg(verus_only)]
use crate::element::{p_element, p_etag};
#[cfg(verus_only)]
use crate::encoding::p_encoding_decl;
#[cfg(verus_only)]
use crate::entity_decl::{p_entity_def, p_external_id};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::{p_eq, p_misc, p_version_info, p_xml_decl};
#[cfg(verus_only)]
use crate::references::p_char_ref;
#[cfg(verus_only)]
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;

verus! {

// --- Declared names --------------------------------------------------------------------------

/// The entities that well-formed documents need not declare, XML 1.0 (Fifth Edition) §4.1,
/// WFC: Entity Declared, and §4.6: `amp`, `lt`, `gt`, `apos` and `quot`.
pub open spec fn predefined_entity(n: Seq<u32>) -> bool {
    n == str("amp") || n == str("lt") || n == str("gt") || n == str("apos") || n == str("quot")
}

/// Production [71] `GEDecl`, XML 1.0 (Fifth Edition) §4.2, with its `Name` fixed to `n`.
pub open spec fn ge_decl_named(n: Seq<u32>) -> Lang {
    cat(
        lit(str("<!ENTITY")),
        cat(p_s(), cat(lit(n), cat(p_s(), cat(p_entity_def(), cat(opt(p_s()), lit(str(">"))))))),
    )
}

/// The internal subset `x`, production [28b], declares the general entity `n` in a [71]
/// `GEDecl` of its own, not inside a parameter entity: XML 1.0 (Fifth Edition) §4.1, WFC:
/// Entity Declared ("an entity declaration that does not occur within the external subset or
/// a parameter entity").
pub open spec fn ge_declared_in(x: Seq<u32>, n: Seq<u32>) -> bool {
    p_name_grammar()(n) && cat(p_int_subset(), cat(ge_decl_named(n), p_int_subset()))(x)
}

/// The names that WFC: Entity Declared, XML 1.0 (Fifth Edition) §4.1, allows in a reference
/// when the internal subset is `x`: those `x` declares, and the predefined ones.
pub open spec fn declared_names(x: Seq<u32>) -> spec_fn(Seq<u32>) -> bool {
    |n: Seq<u32>| predefined_entity(n) || ge_declared_in(x, n)
}

// --- The grammar of §3 with references restricted to the names `ok` ------------------------

/// Production [68] `EntityRef`, XML 1.0 (Fifth Edition) §4.1, with its `Name` in `ok`.
pub open spec fn entity_ref_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    cat(lit(str("&")), cat(|n: Seq<u32>| p_name_grammar()(n) && ok(n), lit(str(";"))))
}

/// Production [67] `Reference`, XML 1.0 (Fifth Edition) §4.1, with entity names in `ok`.
pub open spec fn reference_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    alt(entity_ref_in(ok), p_char_ref())
}

/// Production [10] `AttValue`, XML 1.0 (Fifth Edition) §2.3, with entity names in `ok`.
pub open spec fn att_value_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    alt(
        cat(lit(str("\"")), cat(star(alt(class(att_value_char_dquote()), reference_in(ok))), lit(str("\"")))),
        cat(lit(str("'")), cat(star(alt(class(att_value_char_squote()), reference_in(ok))), lit(str("'")))),
    )
}

/// Production [41] `Attribute`, XML 1.0 (Fifth Edition) §3.1, with entity names in `ok`.
pub open spec fn attribute_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    cat(p_name_grammar(), cat(p_eq(), att_value_in(ok)))
}

/// Production [40] `STag`, XML 1.0 (Fifth Edition) §3.1, with entity names in `ok`.
pub open spec fn stag_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    cat(
        lit(str("<")),
        cat(p_name_grammar(), cat(star(cat(p_s(), attribute_in(ok))), cat(opt(p_s()), lit(str(">"))))),
    )
}

/// Production [44] `EmptyElemTag`, XML 1.0 (Fifth Edition) §3.1, with entity names in `ok`.
pub open spec fn empty_elem_tag_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    cat(
        lit(str("<")),
        cat(p_name_grammar(), cat(star(cat(p_s(), attribute_in(ok))), cat(opt(p_s()), lit(str("/>"))))),
    )
}

/// Production [43] `content`, XML 1.0 (Fifth Edition) §3.1, with entity names in `ok` and
/// the inner `element` as the parameter `element`.
pub open spec fn content_in_with(ok: spec_fn(Seq<u32>) -> bool, element: Lang) -> Lang {
    cat(
        opt(p_char_data()),
        star(
            cat(
                alt(element, alt(reference_in(ok), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
                opt(p_char_data()),
            ),
        ),
    )
}

/// Production [39] `element`, XML 1.0 (Fifth Edition) §3, with entity names in `ok` and the
/// inner `element` as the parameter `element`.
pub open spec fn element_in_with(ok: spec_fn(Seq<u32>) -> bool, element: Lang) -> Lang {
    alt(empty_elem_tag_in(ok), cat(stag_in(ok), cat(content_in_with(ok, element), p_etag())))
}

/// Production [39], XML 1.0 (Fifth Edition) §3, with entity names in `ok`: the elements
/// nested at most `d` deep.
pub open spec fn element_in_at(ok: spec_fn(Seq<u32>) -> bool, d: nat) -> Lang
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>| false
    } else {
        element_in_with(ok, element_in_at(ok, (d - 1) as nat))
    }
}

/// Production [39], XML 1.0 (Fifth Edition) §3, with entity names in `ok`: an element
/// nested to any depth whose entity references, in content and attribute values, all name
/// an entity in `ok`.
pub open spec fn element_in(ok: spec_fn(Seq<u32>) -> bool) -> Lang {
    |s: Seq<u32>| exists|d: nat| #[trigger] element_in_at(ok, d)(s)
}

// --- Where the constraint applies ----------------------------------------------------------

/// Production [32] `SDDecl`, XML 1.0 (Fifth Edition) §2.9, with the value `yes`.
pub open spec fn sd_decl_yes() -> Lang {
    cat(
        p_s(),
        cat(
            lit(str("standalone")),
            cat(
                p_eq(),
                alt(
                    cat(lit(str("'")), cat(lit(str("yes")), lit(str("'")))),
                    cat(lit(str("\"")), cat(lit(str("yes")), lit(str("\"")))),
                ),
            ),
        ),
    )
}

/// Production [23] `XMLDecl`, XML 1.0 (Fifth Edition) §2.8, with `standalone='yes'` (§2.9).
pub open spec fn xml_decl_standalone() -> Lang {
    cat(
        lit(str("<?xml")),
        cat(p_version_info(), cat(opt(p_encoding_decl()), cat(sd_decl_yes(), cat(opt(p_s()), lit(str("?>")))))),
    )
}

/// Production [28b] `intSubset`, XML 1.0 (Fifth Edition) §2.8, without parameter entity
/// references: `(markupdecl | S)*`.
pub open spec fn int_subset_without_pe() -> Lang {
    star(alt(p_markupdecl(), p_s()))
}

/// The string `x`, when it is in `l`.
pub open spec fn exactly(x: Seq<u32>, l: Lang) -> Lang {
    |t: Seq<u32>| t == x && l(x)
}

/// The empty string, when `x` is empty: a document without an internal subset declares
/// nothing.
pub open spec fn empty_when_empty(x: Seq<u32>) -> Lang {
    |t: Seq<u32>| t.len() == 0 && x.len() == 0
}

/// The part `('[' intSubset ']' S?)?` of [28] `doctypedecl`, XML 1.0 (Fifth Edition) §2.8,
/// with the internal subset `x` in `l` (empty when there is none).
pub open spec fn subset_part(x: Seq<u32>, l: Lang) -> Lang {
    alt(empty_when_empty(x), cat(lit(str("[")), cat(exactly(x, l), cat(lit(str("]")), opt(p_s())))))
}

/// Production [28] `doctypedecl`, XML 1.0 (Fifth Edition) §2.8, with the internal subset `x`.
pub open spec fn doctypedecl_with(x: Seq<u32>) -> Lang {
    cat(
        lit(str("<!DOCTYPE")),
        cat(
            p_s(),
            cat(
                p_name_grammar(),
                cat(opt(cat(p_s(), p_external_id())), cat(opt(p_s()), cat(subset_part(x, p_int_subset()), lit(str(">"))))),
            ),
        ),
    )
}

/// Production [28] `doctypedecl`, XML 1.0 (Fifth Edition) §2.8, with no external subset and
/// the internal subset `x`, which has no parameter entity references.
pub open spec fn doctypedecl_internal(x: Seq<u32>) -> Lang {
    cat(
        lit(str("<!DOCTYPE")),
        cat(
            p_s(),
            cat(p_name_grammar(), cat(opt(p_s()), cat(subset_part(x, int_subset_without_pe()), lit(str(">"))))),
        ),
    )
}

/// The prologs, production [22] `prolog`, XML 1.0 (Fifth Edition) §2.8, for which WFC:
/// Entity Declared (§4.1) is a well-formedness constraint, with the internal subset `x`:
/// "a document without any DTD, a document with only an internal DTD subset which contains no
/// parameter entity references, or a document with `standalone='yes'`".
pub open spec fn prolog_declaring(x: Seq<u32>) -> Lang {
    alt(
        cat(
            opt(p_xml_decl()),
            cat(star(p_misc()), alt(cat(doctypedecl_internal(x), star(p_misc())), empty_when_empty(x))),
        ),
        cat(
            xml_decl_standalone(),
            cat(star(p_misc()), alt(cat(doctypedecl_with(x), star(p_misc())), empty_when_empty(x))),
        ),
    )
}

/// Production [28] `doctypedecl`, XML 1.0 (Fifth Edition) §2.8, with an external subset or a
/// parameter entity reference in the internal subset.
pub open spec fn doctypedecl_external() -> Lang {
    minus(
        p_doctypedecl(),
        cat(
            lit(str("<!DOCTYPE")),
            cat(
                p_s(),
                cat(
                    p_name_grammar(),
                    cat(
                        opt(p_s()),
                        cat(
                            opt(cat(lit(str("[")), cat(int_subset_without_pe(), cat(lit(str("]")), opt(p_s()))))),
                            lit(str(">")),
                        ),
                    ),
                ),
            ),
        ),
    )
}

/// The prologs, production [22], XML 1.0 (Fifth Edition) §2.8, for which WFC: Entity
/// Declared (§4.1) is not a well-formedness constraint: an external subset or a parameter
/// entity reference, and no `standalone='yes'`. A reference to an undeclared entity is then
/// not an error; it stays unexpanded (decision 0005).
pub open spec fn prolog_exempt() -> Lang {
    cat(
        opt(minus(p_xml_decl(), xml_decl_standalone())),
        cat(star(p_misc()), cat(doctypedecl_external(), star(p_misc()))),
    )
}

/// Well-formedness constraint: Entity Declared, XML 1.0 (Fifth Edition) §4.1, on the
/// references in the document element, production [1] `document` (§2.1).
///
/// Where it applies (`prolog_declaring`), every entity reference in the document element's
/// content and attribute values names an entity that the internal subset declares, or a
/// predefined one. Where it does not (`prolog_exempt`), any [39] `element` will do. The
/// references in attribute-list default values and in entity values are not covered yet
/// (decision 0005).
pub open spec fn wfc_entity_declared() -> Lang {
    |s: Seq<u32>|
        cat(prolog_exempt(), cat(p_element(), star(p_misc())))(s) || exists|x: Seq<u32>|
            #[trigger] cat(prolog_declaring(x), cat(element_in(declared_names(x)), star(p_misc())))(s)
}

/// The spec's verdict on a document for Entity Declared, XML 1.0 (Fifth Edition) §4.1:
/// production [1] first (`P-1-DOCUMENT`), then the constraint (`WFC-ENTITY-DECLARED`).
pub open spec fn spec_entity_declared_result(s: Seq<u32>) -> WfResult {
    if !p_document()(s) {
        WfResult::NotWellFormed(Rule::P1Document)
    } else if !wfc_entity_declared()(s) {
        WfResult::NotWellFormed(Rule::WfcEntityDeclared)
    } else {
        WfResult::WellFormed
    }
}

} // verus!
