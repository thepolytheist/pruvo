//! Tests for XML 1.0 (Fifth Edition) §2.8: [22] prolog, [28] doctypedecl, [28a] DeclSep,
//! [28b] intSubset, [29] markupdecl, and WFC PEs in Internal Subset.

use pruvo_xml_spec::interp::dtd::{
    check_int_subset, is_decl_sep, is_doctypedecl, is_int_subset, is_markupdecl,
};
use pruvo_xml_spec::interp::prolog::is_prolog;
use pruvo_xml_spec::rules::{Rule, WfResult};

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn check(f: fn(&[u32]) -> bool, accept: &[&str], reject: &[&str]) {
    for s in accept {
        assert!(f(&cps(s)), "should accept {s:?}");
    }
    for s in reject {
        assert!(!f(&cps(s)), "should reject {s:?}");
    }
}

#[test]
fn decl_sep_and_markupdecl() {
    check(is_decl_sep, &["%p;", " ", "\n\t"], &["", "%p", "% p;", "x"]);
    check(
        is_markupdecl,
        &[
            "<!ELEMENT e ANY>",
            "<!ATTLIST e a CDATA #IMPLIED>",
            "<!ENTITY a 'b'>",
            "<!ENTITY % a 'b'>",
            "<!NOTATION n SYSTEM 'u'>",
            "<?pi x?>",
            "<!-- c -->",
        ],
        &[
            "",
            " <!ELEMENT e ANY>",
            "%p;",
            "<!ELEMENT e ANY><!ELEMENT f ANY>",
            "<!ELEMENT e ANY",
        ],
    );
}

#[test]
fn int_subset() {
    check(
        is_int_subset,
        &[
            "",
            " ",
            "%p;",
            "<!ELEMENT e ANY>",
            " <!ELEMENT e (a|b)*> %p; <!-- c --> <!ENTITY a 'v'>\n",
            "<!ENTITY % p 'x'>%p;",
            "<!ELEMENT e ANY><!ELEMENT f EMPTY>",
        ],
        &[
            "<!ELEMENT e>",
            "x",
            "]",
            "<!ELEMENT e ANY",
            "%p",
            "<!ELEMENT e ANY>junk",
        ],
    );
}

#[test]
fn pes_in_internal_subset() {
    let ok = WfResult::WellFormed;
    let wfc = WfResult::NotWellFormed(Rule::WfcPEsInInternalSubset);
    let grammar = WfResult::NotWellFormed(Rule::P28bIntSubset);
    for (s, want) in [
        ("<!ENTITY a 'v'>", ok),
        ("%p;", ok),
        ("<!ENTITY a '&b;'>", ok),
        ("<!-- %p; -->", ok),
        ("<?pi %p;?>", ok),
        ("<!ATTLIST e a CDATA '%p;'>", ok),
        ("<!ENTITY a SYSTEM '%p;'>", ok),
        ("<!ENTITY % p 'v'> %p; <!ENTITY a 'w'>", ok),
        ("<!ENTITY a '%p;'>", wfc),
        ("<!ENTITY % a \"x%p;y\">", wfc),
        (" <!ENTITY a 'v'> <!ENTITY b '%p;'>", wfc),
        ("<!ENTITY a '%p'>", grammar),
        ("x", grammar),
    ] {
        assert_eq!(check_int_subset(&cps(s)), want, "{s:?}");
    }
    assert_eq!(
        Rule::WfcPEsInInternalSubset.id(),
        "WFC-PES-IN-INTERNAL-SUBSET"
    );
    assert_eq!(Rule::P28bIntSubset.id(), "P-28B-INTSUBSET");
}

#[test]
fn doctypedecl() {
    check(
        is_doctypedecl,
        &[
            "<!DOCTYPE r>",
            "<!DOCTYPE r >",
            "<!DOCTYPE r SYSTEM 'r.dtd'>",
            "<!DOCTYPE r PUBLIC '-//x' 'r.dtd' [<!ELEMENT r ANY>]>",
            "<!DOCTYPE r [ ]>",
            "<!DOCTYPE r [<!ELEMENT r (#PCDATA)>] >",
            "<!DOCTYPE r[]>",
            "<!DOCTYPE r SYSTEM 'a'[]>",
        ],
        &[
            "<!DOCTYPEr>",
            "<!DOCTYPE r SYSTEM>",
            "<!DOCTYPE r [<!ELEMENT r ANY>]",
            "<!DOCTYPE r [<!ELEMENT r ANY>>",
            "<!DOCTYPE r 'a'>",
            "<!doctype r>",
            "<!DOCTYPE r [] []>",
            "<!DOCTYPE r [<!ELEMENT r>]>",
        ],
    );
}

#[test]
fn prolog() {
    check(
        is_prolog,
        &[
            "",
            " ",
            "<?xml version='1.0'?>",
            "<?xml version='1.0'?>\n<!-- c -->\n<!DOCTYPE r [<!ELEMENT r ANY>]>\n<?pi?>\n",
            "<!DOCTYPE r>",
            "<!-- a --><!DOCTYPE r><!-- b -->",
        ],
        &[
            " <?xml version='1.0'?>",
            "<!DOCTYPE r><!DOCTYPE r>",
            "<?xml version='1.0'?><?xml version='1.0'?>",
            "text",
            "<!DOCTYPE r>x",
        ],
    );
}
