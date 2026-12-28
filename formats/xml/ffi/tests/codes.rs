//! The rule-to-code table (decision 0023, item 7) against the pinned libxml2 2.15.4. Each row is
//! a document, the rule the spec rejects it for, and the error libxml2 reports for it with
//! `XML_PARSE_NOENT | XML_PARSE_NOCDATA` (`None` where libxml2 accepts the document without one),
//! as recorded from libxml2 when the table was written. A rule whose code is `Observed` must
//! have libxml2's code for every one of its rows; every rule a document can be rejected for has
//! a row.

use pruvo_xml_ffi::capi::types::*;
use pruvo_xml_ffi::codes::{Source, rule_code};
use pruvo_xml_ffi::entry::parse_checked;
use pruvo_xml_spec::expansion::DEFAULT_BUDGET;
use pruvo_xml_spec::interp::outcome::OutcomeX;
use pruvo_xml_spec::rules::Rule;

type Row = (&'static str, &'static [u8], Option<i32>);

const ROWS: &[Row] = &[
    (
        "WFC-ELEMENT-TYPE-MATCH",
        b"<a></b>",
        Some(XML_ERR_TAG_NAME_MISMATCH),
    ),
    (
        "WFC-LEGAL-CHARACTER",
        b"<a>&#1;</a>",
        Some(XML_ERR_INVALID_CHAR),
    ),
    (
        "WFC-PES-IN-INTERNAL-SUBSET",
        b"<!DOCTYPE a [<!ENTITY % p 'x'><!ENTITY e '%p;'>]><a/>",
        Some(XML_ERR_ENTITY_PE_INTERNAL),
    ),
    (
        "WFC-UNIQUE-ATT-SPEC",
        b"<a x='1' x='2'/>",
        Some(XML_ERR_ATTRIBUTE_REDEFINED),
    ),
    (
        "WFC-ENTITY-DECLARED",
        b"<a>&e;</a>",
        Some(XML_ERR_UNDECLARED_ENTITY),
    ),
    (
        "WFC-PARSED-ENTITY",
        b"<!DOCTYPE a [<!NOTATION n SYSTEM 'n'><!ENTITY e SYSTEM 'x' NDATA n>]><a>&e;</a>",
        Some(XML_ERR_UNPARSED_ENTITY),
    ),
    (
        "WFC-NO-EXTERNAL-ENTITY-REFERENCES",
        b"<!DOCTYPE a [<!ENTITY e SYSTEM 'x'>]><a x='&e;'/>",
        Some(XML_ERR_ENTITY_IS_EXTERNAL),
    ),
    (
        "WFC-NO-LT-IN-ATTRIBUTE-VALUES",
        b"<!DOCTYPE a [<!ENTITY e '<'>]><a x='&e;'/>",
        Some(XML_ERR_LT_IN_ATTRIBUTE),
    ),
    (
        "WFC-NO-RECURSION",
        b"<!DOCTYPE a [<!ENTITY e '&e;'>]><a>&e;</a>",
        Some(XML_ERR_ENTITY_LOOP),
    ),
    (
        "P-43-CONTENT",
        b"<!DOCTYPE a [<!ENTITY e '<b>'>]><a>&e;</a>",
        Some(XML_ERR_TAG_NOT_FINISHED),
    ),
    (
        "P-10-ATTVALUE",
        b"<!DOCTYPE a [<!ENTITY f '&#38;x'>]><a y='&f;'/>",
        Some(XML_ERR_ENTITYREF_SEMICOL_MISSING),
    ),
    (
        "WFC-PE-BETWEEN-DECLARATIONS",
        b"<!DOCTYPE a [<!ENTITY % p 'x'> %p;]><a/>",
        Some(XML_ERR_INT_SUBSET_NOT_FINISHED),
    ),
    (
        "OUT-OF-SCOPE-UNREAD-ENTITY",
        b"<!DOCTYPE a [<!ENTITY % p SYSTEM 'x'> %p; <!ENTITY e 'v'>]><a>&e;</a>",
        None,
    ),
    (
        "NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES",
        b"<a xmlns:xml='urn:x'/>",
        Some(XML_NS_ERR_XML_NAMESPACE),
    ),
    // libxml2 does not look at declarations given as defaults; the table keeps the code above.
    (
        "NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES",
        b"<!DOCTYPE a [<!ATTLIST a xmlns:xml CDATA 'u'>]><a/>",
        None,
    ),
    (
        "NSC-PREFIX-DECLARED",
        b"<p:a/>",
        Some(XML_NS_ERR_UNDEFINED_NAMESPACE),
    ),
    (
        "NSC-NO-PREFIX-UNDECLARING",
        b"<a xmlns:p=''/>",
        Some(XML_NS_ERR_XML_NAMESPACE),
    ),
    (
        "NSC-ATTRIBUTES-UNIQUE",
        b"<a xmlns:p='u' xmlns:q='u' p:x='1' q:x='2'/>",
        Some(XML_NS_ERR_ATTRIBUTE_REDEFINED),
    ),
    ("NS-P-7-QNAME", b"<a:b:c/>", Some(XML_NS_ERR_QNAME)),
    (
        "NS-P-4-NCNAME",
        b"<!DOCTYPE a [<!ENTITY a:b 'x'>]><a/>",
        Some(XML_NS_ERR_COLON),
    ),
    (
        "OUT-OF-SCOPE-ENCODING",
        b"<?xml version='1.0' encoding='ISO-8859-1'?><a/>",
        None,
    ),
    (
        "ENC-DECLARATION-MISMATCH",
        b"<?xml version='1.0' encoding='UTF-16'?><a/>",
        Some(XML_ERR_XMLDECL_NOT_FINISHED),
    ),
    (
        "ENC-ILLEGAL-BYTE-SEQUENCE",
        b"<a>\xff</a>",
        Some(XML_ERR_INVALID_ENCODING),
    ),
    // [1]: libxml2's code depends on where the text stops matching.
    ("P-1-DOCUMENT", b"<a/><b/>", Some(XML_ERR_DOCUMENT_END)),
    ("P-1-DOCUMENT", b"", Some(XML_ERR_DOCUMENT_EMPTY)),
    ("P-1-DOCUMENT", b"<a x='1'", Some(XML_ERR_GT_REQUIRED)),
    (
        "P-1-DOCUMENT",
        b"<a><b></a>",
        Some(XML_ERR_TAG_NAME_MISMATCH),
    ),
    ("P-1-DOCUMENT", b"<a>&#xZ;</a>", Some(XML_ERR_INVALID_CHAR)),
    (
        "P-1-DOCUMENT",
        b"<!DOCTYPE a [<!ELEMENT>]><a/>",
        Some(XML_ERR_INT_SUBSET_NOT_FINISHED),
    ),
];

/// Rules that are never a document's outcome: [1] fails first wherever they would.
const NOT_OUTCOMES: [Rule; 3] = [Rule::P39Element, Rule::P66CharRef, Rule::P28bIntSubset];

fn rule_of(x: &[u8]) -> Rule {
    match parse_checked(x, DEFAULT_BUDGET) {
        Ok(OutcomeX::NotWellFormed(r) | OutcomeX::Unsupported(r)) => r,
        _ => panic!("{} is not rejected", String::from_utf8_lossy(x)),
    }
}

#[test]
fn each_row_is_rejected_for_its_rule() {
    for (id, x, _) in ROWS {
        assert_eq!(rule_of(x).id(), *id, "{}", String::from_utf8_lossy(x));
    }
}

#[test]
fn observed_codes_are_libxml2s() {
    for (_, x, lib) in ROWS {
        let c = rule_code(rule_of(x));
        if let (Source::Observed, Some(l)) = (c.source, lib) {
            assert_eq!(c.code, *l, "{}", String::from_utf8_lossy(x));
        }
    }
}

/// A code is chosen exactly when libxml2 does not pin one down: it reports no code for any of
/// the rule's rows, or different codes for different rows.
#[test]
fn chosen_codes_are_for_rules_libxml2_does_not_pin_down() {
    let mut by_rule: std::collections::BTreeMap<&str, (Rule, Vec<i32>)> = Default::default();
    for (id, x, lib) in ROWS {
        by_rule
            .entry(id)
            .or_insert_with(|| (rule_of(x), Vec::new()))
            .1
            .extend(*lib);
    }
    for (id, (r, codes)) in &by_rule {
        let pinned = !codes.is_empty() && codes.iter().all(|c| *c == codes[0]);
        assert_eq!(rule_code(*r).source == Source::Chosen, !pinned, "{id}");
    }
    for r in NOT_OUTCOMES {
        assert_eq!(rule_code(r).source, Source::Chosen, "{}", r.id());
    }
}

#[test]
fn every_rule_a_document_can_break_has_a_row() {
    let all = [
        Rule::P39Element,
        Rule::WfcElementTypeMatch,
        Rule::P66CharRef,
        Rule::WfcLegalCharacter,
        Rule::P28bIntSubset,
        Rule::WfcPEsInInternalSubset,
        Rule::WfcUniqueAttSpec,
        Rule::P1Document,
        Rule::WfcEntityDeclared,
        Rule::WfcParsedEntity,
        Rule::WfcNoExternalEntityReferences,
        Rule::WfcNoLtInAttributeValues,
        Rule::WfcNoRecursion,
        Rule::P43Content,
        Rule::P10AttValue,
        Rule::WfcPeBetweenDeclarations,
        Rule::OutOfScopeUnreadEntity,
        Rule::NscReservedPrefixesAndNamespaceNames,
        Rule::NscPrefixDeclared,
        Rule::NscNoPrefixUndeclaring,
        Rule::NscAttributesUnique,
        Rule::NsP7QName,
        Rule::NsP4NcName,
        Rule::OutOfScopeEncoding,
        Rule::EncDeclarationMismatch,
        Rule::EncIllegalByteSequence,
    ];
    for r in all {
        let has_row = ROWS.iter().any(|(id, _, _)| *id == r.id());
        assert_eq!(has_row, !NOT_OUTCOMES.contains(&r), "{}", r.id());
    }
}
