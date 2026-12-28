//! XML 1.0 (Fifth Edition) §3 Logical Structures: elements.
//!
//! Productions [39] to [44]. [39] `element` and [43] `content` are mutually recursive, so
//! they are written by nesting depth (decision 0004): `element_with` and `content_with` are
//! [39] and [43] with the inner `element` as a parameter, `element_at(d)` is the elements
//! nested at most `d` deep, and `p_element` is their union.
//!
//! WFC Element Type Match is written the same way: `element_match_with` is [39] with the
//! end-tag's `Name` tied to the start-tag's, and `wfc_element_type_match` the union over
//! depths, so the constraint holds for the element and every element inside it.
//!
//! WFC Unique Att Spec is written the same way: `element_unique_with` is [39] with tags whose
//! attribute lists are in `attributes_unique` (the lists of [40] and [44] minus those that
//! repeat a `Name`), and `wfc_unique_att_spec` the union over depths.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{p_att_value, p_s};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::p_reference;
#[cfg(verus_only)]
use crate::rules::{Rule, WfResult};
use vstd::prelude::*;

verus! {

// --- Productions [39] to [44] -----------------------------------------------------------------

/// Production [41] `Attribute`, XML 1.0 (Fifth Edition) §3.1.
///
/// `Attribute ::= Name Eq AttValue`
pub open spec fn p_attribute() -> Lang {
    cat(p_name_grammar(), cat(p_eq(), p_att_value()))
}

/// Production [40] `STag`, XML 1.0 (Fifth Edition) §3.1.
///
/// `STag ::= '<' Name (S Attribute)* S? '>'`
pub open spec fn p_stag() -> Lang {
    cat(
        lit(str("<")),
        cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))),
    )
}

/// Production [42] `ETag`, XML 1.0 (Fifth Edition) §3.1.
///
/// `ETag ::= '</' Name S? '>'`
pub open spec fn p_etag() -> Lang {
    cat(lit(str("</")), cat(p_name_grammar(), cat(opt(p_s()), lit(str(">")))))
}

/// Production [44] `EmptyElemTag`, XML 1.0 (Fifth Edition) §3.1.
///
/// `EmptyElemTag ::= '<' Name (S Attribute)* S? '/>'`
pub open spec fn p_empty_elem_tag() -> Lang {
    cat(
        lit(str("<")),
        cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))),
    )
}

/// Production [43] `content`, XML 1.0 (Fifth Edition) §3.1, with the inner `element` as
/// the parameter `element`.
///
/// `content ::= CharData? ((element | Reference | CDSect | PI | Comment) CharData?)*`
pub open spec fn content_with(element: Lang) -> Lang {
    cat(
        opt(p_char_data()),
        star(
            cat(
                alt(element, alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())))),
                opt(p_char_data()),
            ),
        ),
    )
}

/// Production [39] `element`, XML 1.0 (Fifth Edition) §3, with the inner `element` (inside
/// `content`) as the parameter `element`.
///
/// `element ::= EmptyElemTag | STag content ETag`
pub open spec fn element_with(element: Lang) -> Lang {
    alt(p_empty_elem_tag(), cat(p_stag(), cat(content_with(element), p_etag())))
}

/// The elements nested at most `d` deep: none at depth 0, and production [39] with
/// `element_at(d)` for its inner `element` at depth `d + 1`.
pub open spec fn element_at(d: nat) -> Lang
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>| false
    } else {
        element_with(element_at((d - 1) as nat))
    }
}

/// Production [39] `element`, XML 1.0 (Fifth Edition) §3: an element nested to any depth.
///
/// `element ::= EmptyElemTag | STag content ETag`
pub open spec fn p_element() -> Lang {
    |s: Seq<u32>| exists|d: nat| #[trigger] element_at(d)(s)
}

/// Production [43] `content`, XML 1.0 (Fifth Edition) §3.1.
///
/// `content ::= CharData? ((element | Reference | CDSect | PI | Comment) CharData?)*`
pub open spec fn p_content() -> Lang {
    content_with(p_element())
}

// --- WFC: Element Type Match ----------------------------------------------------------------

/// Production [40] `STag`, XML 1.0 (Fifth Edition) §3.1, with its `Name` fixed to `n`; used by
/// WFC: Element Type Match (§3).
pub open spec fn stag_named(n: Seq<u32>) -> Lang {
    cat(lit(str("<")), cat(lit(n), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))))
}

/// Production [42] `ETag`, XML 1.0 (Fifth Edition) §3.1, with its `Name` fixed to `n`; used by
/// WFC: Element Type Match (§3).
pub open spec fn etag_named(n: Seq<u32>) -> Lang {
    cat(lit(str("</")), cat(lit(n), cat(opt(p_s()), lit(str(">")))))
}

/// WFC: Element Type Match, XML 1.0 (Fifth Edition) §3, on production [39] with the inner
/// `element` as the parameter `element`: `EmptyElemTag | STag content ETag`, where `STag`
/// and `ETag` carry the same `Name`.
pub open spec fn element_match_with(element: Lang) -> Lang {
    alt(
        p_empty_elem_tag(),
        |s: Seq<u32>|
            exists|n: Seq<u32>|
                p_name_grammar()(n) && #[trigger] cat(stag_named(n), cat(content_with(element), etag_named(n)))(s),
    )
}

/// WFC: Element Type Match, XML 1.0 (Fifth Edition) §3, on production [39]: the elements
/// nested at most `d` deep whose start- and end-tag names match, at every level.
pub open spec fn element_match_at(d: nat) -> Lang
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>| false
    } else {
        element_match_with(element_match_at((d - 1) as nat))
    }
}

/// Well-formedness constraint: Element Type Match, XML 1.0 (Fifth Edition) §3: the `Name`
/// in an element's end-tag must match the element type in the start-tag.
///
/// An element satisfies it when it matches [39] with the end-tag `Name` equal to the
/// start-tag `Name`, and so does every element in its content, to any depth (decision 0004).
pub open spec fn wfc_element_type_match() -> Lang {
    |s: Seq<u32>| exists|d: nat| #[trigger] element_match_at(d)(s)
}

/// The spec's verdict on an element, XML 1.0 (Fifth Edition) §3: production [39] first
/// (`P-39-ELEMENT`), then WFC: Element Type Match (`WFC-ELEMENT-TYPE-MATCH`).
pub open spec fn spec_element_result(s: Seq<u32>) -> WfResult {
    if !p_element()(s) {
        WfResult::NotWellFormed(Rule::P39Element)
    } else if !wfc_element_type_match()(s) {
        WfResult::NotWellFormed(Rule::WfcElementTypeMatch)
    } else {
        WfResult::WellFormed
    }
}

// --- WFC: Unique Att Spec ------------------------------------------------------------------

/// `(S Attribute)*`, the attribute list of productions [40] `STag` and [44] `EmptyElemTag`,
/// XML 1.0 (Fifth Edition) §3.1.
pub open spec fn attributes() -> Lang {
    star(cat(p_s(), p_attribute()))
}

/// `S Attribute`, XML 1.0 (Fifth Edition) §3.1, production [41], with the attribute's `Name`
/// fixed to `n`.
pub open spec fn s_attribute_named(n: Seq<u32>) -> Lang {
    cat(p_s(), cat(lit(n), cat(p_eq(), p_att_value())))
}

/// The attribute lists of [40] and [44], XML 1.0 (Fifth Edition) §3.1, in which some `Name`
/// appears in two attributes: `(S Attribute)* S n Eq AttValue (S Attribute)* S n Eq AttValue
/// (S Attribute)*` for a `Name` `n`.
pub open spec fn attributes_repeating() -> Lang {
    |s: Seq<u32>|
        exists|n: Seq<u32>|
            p_name_grammar()(n) && #[trigger] cat(
                attributes(),
                cat(s_attribute_named(n), cat(attributes(), cat(s_attribute_named(n), attributes()))),
            )(s)
}

/// Well-formedness constraint: Unique Att Spec, XML 1.0 (Fifth Edition) §3.1, on an attribute
/// list: no attribute name appears more than once.
pub open spec fn attributes_unique() -> Lang {
    minus(attributes(), attributes_repeating())
}

/// Production [40] `STag`, XML 1.0 (Fifth Edition) §3.1, with its attribute list satisfying
/// WFC: Unique Att Spec.
pub open spec fn stag_unique() -> Lang {
    cat(lit(str("<")), cat(p_name_grammar(), cat(attributes_unique(), cat(opt(p_s()), lit(str(">"))))))
}

/// Production [44] `EmptyElemTag`, XML 1.0 (Fifth Edition) §3.1, with its attribute list
/// satisfying WFC: Unique Att Spec.
pub open spec fn empty_elem_tag_unique() -> Lang {
    cat(lit(str("<")), cat(p_name_grammar(), cat(attributes_unique(), cat(opt(p_s()), lit(str("/>"))))))
}

/// WFC: Unique Att Spec, XML 1.0 (Fifth Edition) §3.1, on production [39] with the inner
/// `element` as the parameter `element`: `EmptyElemTag | STag content ETag` with the tags'
/// attribute names unique.
pub open spec fn element_unique_with(element: Lang) -> Lang {
    alt(empty_elem_tag_unique(), cat(stag_unique(), cat(content_with(element), p_etag())))
}

/// WFC: Unique Att Spec, XML 1.0 (Fifth Edition) §3.1, on production [39]: the elements
/// nested at most `d` deep whose tags all have unique attribute names.
pub open spec fn element_unique_at(d: nat) -> Lang
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>| false
    } else {
        element_unique_with(element_unique_at((d - 1) as nat))
    }
}

/// Well-formedness constraint: Unique Att Spec, XML 1.0 (Fifth Edition) §3.1: no attribute
/// name may appear more than once in the same start-tag or empty-element tag.
///
/// An element satisfies it when its own tag and every tag in its content, to any depth, has
/// unique attribute names (decision 0004).
pub open spec fn wfc_unique_att_spec() -> Lang {
    |s: Seq<u32>| exists|d: nat| #[trigger] element_unique_at(d)(s)
}

/// The spec's verdict on an element for Unique Att Spec, XML 1.0 (Fifth Edition) §3.1:
/// production [39] first (`P-39-ELEMENT`), then the constraint (`WFC-UNIQUE-ATT-SPEC`).
pub open spec fn spec_unique_att_spec_result(s: Seq<u32>) -> WfResult {
    if !p_element()(s) {
        WfResult::NotWellFormed(Rule::P39Element)
    } else if !wfc_unique_att_spec()(s) {
        WfResult::NotWellFormed(Rule::WfcUniqueAttSpec)
    } else {
        WfResult::WellFormed
    }
}

} // verus!
