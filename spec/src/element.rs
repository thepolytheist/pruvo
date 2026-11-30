//! XML 1.0 (Fifth Edition) §3 Logical Structures: elements.
//!
//! Productions [39] to [44] (below the spike). [39] `element` and [43] `content` are
//! mutually recursive, so they are written by nesting depth (decision 0004): `element_with`
//! and `content_with` are [39] and [43] with the inner `element` as a parameter,
//! `element_at(d)` is the elements nested at most `d` deep, and `p_element` is their union.
//!
//! **Spike fragment.** `p_bare_element` and its constraint cover only `"<" Name ">" "</"
//! Name ">"`: the `STag content ETag` branch of production [39] with no attributes, no
//! whitespace and empty content. It exists to exercise one well-formedness constraint end to
//! end; it will be removed now that the full productions are here.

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
use crate::names::p_name;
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

pub const LT: u32 = 0x3C; // '<'
pub const GT: u32 = 0x3E; // '>'
pub const SLASH: u32 = 0x2F; // '/'

/// The text `<start></end>`.
pub open spec fn bare_element(start: Seq<u32>, end: Seq<u32>) -> Seq<u32> {
    seq![LT] + start + seq![GT, LT, SLASH] + end + seq![GT]
}

/// The fragment's grammar: `"<" Name ">" "</" Name ">"`.
pub open spec fn p_bare_element(s: Seq<u32>) -> bool {
    exists|start: Seq<u32>, end: Seq<u32>|
        p_name(start) && p_name(end) && s == #[trigger] bare_element(start, end)
}

/// Well-formedness constraint: Element Type Match, XML 1.0 (Fifth Edition) §3.
///
/// "The Name in an element's end-tag MUST match the element type in the start-tag."
pub open spec fn wfc_element_type_match(s: Seq<u32>) -> bool {
    forall|start: Seq<u32>, end: Seq<u32>|
        p_name(start) && p_name(end) && s == #[trigger] bare_element(start, end) ==> start == end
}

/// The spec's verdict on the fragment: grammar first, then the constraint.
pub open spec fn spec_bare_element_result(s: Seq<u32>) -> WfResult {
    if !p_bare_element(s) {
        WfResult::NotWellFormed(Rule::P39Element)
    } else if !wfc_element_type_match(s) {
        WfResult::NotWellFormed(Rule::WfcElementTypeMatch)
    } else {
        WfResult::WellFormed
    }
}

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

} // verus!
