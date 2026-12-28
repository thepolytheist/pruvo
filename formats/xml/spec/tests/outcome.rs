//! The outcome of a whole document (`outcome::spec_document_result`), through its checker
//! `interp::outcome::document_result`.

use pruvo_xml_spec::expansion::{Budget, DEFAULT_BUDGET};
use pruvo_xml_spec::interp::outcome::{OutcomeX, document_result};
use pruvo_xml_spec::model::Limit;

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn outcome(s: &str, b: Budget) -> String {
    match document_result(&cps(s), b) {
        OutcomeX::Accepted(_) => "accepted".to_string(),
        OutcomeX::NotWellFormed(r) => r.id().to_string(),
        OutcomeX::Unsupported(r) => format!("unsupported {}", r.id()),
        OutcomeX::ResourceLimit(Limit::EntityExpansionDepth) => "limit: depth".to_string(),
        OutcomeX::ResourceLimit(Limit::EntityExpansionCount) => "limit: count".to_string(),
        OutcomeX::ResourceLimit(Limit::EntityExpansionSize) => "limit: size".to_string(),
    }
}

fn f(s: &str) -> String {
    outcome(s, DEFAULT_BUDGET)
}

#[test]
fn accepted() {
    assert_eq!(f("<a/>"), "accepted");
    assert_eq!(
        f("<?xml version='1.0'?><!-- c --><a x='1'><b/>t</a><?p q?>"),
        "accepted"
    );
    assert_eq!(f("<!DOCTYPE a [<!ENTITY e '<b/>'>]><a>&e;</a>"), "accepted");
    assert_eq!(f("<p:a xmlns:p='urn:x'><p:b/></p:a>"), "accepted");
}

#[test]
fn rules_in_order() {
    // [1] document first.
    assert_eq!(f("<a>"), "P-1-DOCUMENT");
    // Then the XML 1.0 rules, in the harness's order.
    assert_eq!(f("<a></b>"), "WFC-ELEMENT-TYPE-MATCH");
    assert_eq!(f("<a x='1' x='2'/>"), "WFC-UNIQUE-ATT-SPEC");
    assert_eq!(f("<a>&u;</a>"), "WFC-ENTITY-DECLARED");
    assert_eq!(
        f("<!DOCTYPE a [<!ENTITY e '&e;'>]><a>&e;</a>"),
        "WFC-NO-RECURSION"
    );
    // Then the namespace name rules.
    assert_eq!(f("<a:b:c/>"), "NS-P-7-QNAME");
    assert_eq!(f("<a><?p:q?></a>"), "NS-P-4-NCNAME");
    // Then the namespace constraints, over the tree.
    assert_eq!(f("<p:a/>"), "NSC-PREFIX-DECLARED");
}

#[test]
fn out_of_scope() {
    // References the tree cannot read: an external entity, directly or through a replacement
    // text, or an undeclared name where the DTD may declare more than it shows (an external
    // subset, an external parameter entity).
    for d in [
        "<!DOCTYPE a [<!ENTITY x SYSTEM 'x.xml'>]><a>&x;</a>",
        "<!DOCTYPE a [<!ENTITY x SYSTEM 'x.xml'><!ENTITY y '&x;'>]><a>&y;</a>",
        "<!DOCTYPE a SYSTEM 'a.dtd' [<!ENTITY y 'z'>]><a>&u;</a>",
        "<!DOCTYPE a [<!ENTITY % p SYSTEM 'p.dtd'>%p;]><a>&u;</a>",
    ] {
        assert_eq!(f(d), "unsupported OUT-OF-SCOPE-UNREAD-ENTITY", "{d}");
    }
    // An external entity in an attribute value, a default one included: an earlier rule.
    assert_eq!(
        f("<!DOCTYPE a [<!ENTITY x SYSTEM 'x.xml'><!ATTLIST a v CDATA '&x;'>]><a/>"),
        "WFC-NO-EXTERNAL-ENTITY-REFERENCES"
    );
}

#[test]
fn limits() {
    let small = Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 100,
    };
    let long = "y".repeat(60);
    // A default within the budget once, over it on three elements: the budget over the tree.
    let d = format!("<!DOCTYPE r [<!ATTLIST a x CDATA '{long}'>]><r><a/><a/><a/></r>");
    assert_eq!(outcome(&d, small), "limit: size");
    assert_eq!(f(&d), "accepted");
    // An entity expansion over the budget is caught first, by the expansion rules.
    let e = format!("<!DOCTYPE r [<!ENTITY e '{long}'>]><r>&e;&e;</r>");
    assert_eq!(outcome(&e, small), "limit: size");
}

#[test]
fn element_type_match_in_replacement_texts() {
    // Ledger 0042: an element read from an entity in content must end with its own name.
    assert_eq!(
        f("<!DOCTYPE b [<!ENTITY e '<c></d>'>]><b>&e;</b>"),
        "WFC-ELEMENT-TYPE-MATCH"
    );
    assert_eq!(
        f("<!DOCTYPE b [<!ENTITY e '<c><d></c></d>'>]><b>&e;</b>"),
        "WFC-ELEMENT-TYPE-MATCH"
    );
    // Through another entity's replacement text.
    assert_eq!(
        f("<!DOCTYPE b [<!ENTITY f '<c></d>'><!ENTITY e 'x&f;'>]><b>&e;</b>"),
        "WFC-ELEMENT-TYPE-MATCH"
    );
    // Matching elements, at any depth, are accepted; an entity never referenced is not read.
    assert_eq!(
        f("<!DOCTYPE b [<!ENTITY e '<c><d></d></c>'>]><b>&e;</b>"),
        "accepted"
    );
    assert_eq!(f("<!DOCTYPE b [<!ENTITY e '<c></d>'>]><b/>"), "accepted");
}
