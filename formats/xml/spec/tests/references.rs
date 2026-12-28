//! Tests for XML 1.0 (Fifth Edition) §4.1: [66] CharRef with WFC Legal Character,
//! [67] Reference, [68] EntityRef, [69] PEReference.

use pruvo_xml_spec::interp::references::{
    check_char_ref, is_char_ref, is_entity_ref, is_pe_reference, is_reference,
};
use pruvo_xml_spec::rules::{Rule, WfResult};

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

#[test]
fn char_ref_syntax() {
    for ok in [
        "&#65;",
        "&#0;",
        "&#00065;",
        "&#x41;",
        "&#x0;",
        "&#xaBc;",
        "&#99999999999999999999;",
    ] {
        assert!(is_char_ref(&cps(ok)), "{ok:?}");
    }
    for bad in [
        "", "&#;", "&#x;", "&#X41;", "&#65", "#65;", "&65;", "&#6 5;", "&#x4g;", "&#-1;",
        "&#xx41;", "&# 65;", "&#65;;",
    ] {
        assert!(!is_char_ref(&cps(bad)), "{bad:?}");
    }
}

#[test]
fn legal_character() {
    let ok = WfResult::WellFormed;
    let syntax = WfResult::NotWellFormed(Rule::P66CharRef);
    let illegal = WfResult::NotWellFormed(Rule::WfcLegalCharacter);
    let cases = [
        ("&#65;", ok),
        ("&#x9;", ok),
        ("&#10;", ok),
        ("&#13;", ok),
        ("&#x20;", ok),
        ("&#xD7FF;", ok),
        ("&#xE000;", ok),
        ("&#xFFFD;", ok),
        ("&#x10000;", ok),
        ("&#x10FFFF;", ok),
        ("&#1114111;", ok),
        ("&#0;", illegal),
        ("&#x8;", illegal),
        ("&#xB;", illegal),
        ("&#x1F;", illegal),
        ("&#xD800;", illegal),
        ("&#xDFFF;", illegal),
        ("&#xFFFE;", illegal),
        ("&#xFFFF;", illegal),
        ("&#x110000;", illegal),
        ("&#1114112;", illegal),
        // Values that overflow 32 bits must not wrap around to a legal character.
        ("&#4294967361;", illegal), // 2^32 + 65
        ("&#x100000041;", illegal), // 2^32 + 0x41
        ("&#99999999999999999999;", illegal),
        ("&#x0000000000041;", ok), // leading zeros are fine
        ("&#X41;", syntax),
        ("&#;", syntax),
    ];
    for (s, expected) in cases {
        assert_eq!(check_char_ref(&cps(s)), expected, "{s:?}");
    }
}

#[test]
fn rule_ids_are_stable() {
    assert_eq!(Rule::P66CharRef.id(), "P-66-CHARREF");
    assert_eq!(Rule::WfcLegalCharacter.id(), "WFC-LEGAL-CHARACTER");
}

#[test]
fn entity_and_pe_references() {
    for ok in ["&a;", "&amp;", "&x-y.z;", "&a:b;", "&é;"] {
        assert!(is_entity_ref(&cps(ok)), "{ok:?}");
        let pe = format!("%{}", &ok[1..]);
        assert!(is_pe_reference(&cps(&pe)), "{pe:?}");
    }
    for bad in ["&;", "&a", "a;", "&1a;", "& a;", "&a b;", "&a;;", "%a;"] {
        assert!(!is_entity_ref(&cps(bad)), "{bad:?}");
    }
    for bad in ["%;", "%a", "%1;", "&a;"] {
        assert!(!is_pe_reference(&cps(bad)), "{bad:?}");
    }
}

#[test]
fn reference() {
    for ok in ["&a;", "&#65;", "&#x41;", "&#0;"] {
        assert!(is_reference(&cps(ok)), "{ok:?}");
    }
    for bad in ["%a;", "&#;", "&;", "&", ";"] {
        assert!(!is_reference(&cps(bad)), "{bad:?}");
    }
}
