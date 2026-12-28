//! Tests for XML 1.0 (Fifth Edition) §3.3 attribute-list declarations ([52]–[60]) and the
//! §2.3 productions [6] Names and [8] Nmtokens.

use pruvo_xml_spec::interp::attlist::{
    is_att_def, is_att_type, is_attlist_decl, is_default_decl, is_enumerated_type, is_enumeration,
    is_notation_type, is_string_type, is_tokenized_type,
};
use pruvo_xml_spec::interp::common::is_nmtokens;
use pruvo_xml_spec::interp::names::is_names;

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
fn names_and_nmtokens() {
    check(
        is_names,
        &["a", "a b", "a:b c.d e"],
        &["", " a", "a ", "a  b", "a\tb", "a 1b"],
    );
    check(
        is_nmtokens,
        &["1", "1 a", "-.x y"],
        &["", " a", "a ", "a  b", "a\nb"],
    );
}

#[test]
fn types() {
    check(is_string_type, &["CDATA"], &["cdata", "CDATA ", ""]);
    check(
        is_tokenized_type,
        &[
            "ID", "IDREF", "IDREFS", "ENTITY", "ENTITIES", "NMTOKEN", "NMTOKENS",
        ],
        &["id", "IDREFSS", "ENTITYS", "NMTOKENSX", "CDATA", ""],
    );
    check(
        is_notation_type,
        &["NOTATION (a)", "NOTATION ( a | b )", "NOTATION\t(a|b|c)"],
        &[
            "NOTATION(a)",
            "NOTATION ()",
            "NOTATION (1a)",
            "NOTATION (a|)",
            "NOTATION (a b)",
            "NOTATION (a",
        ],
    );
    check(
        is_enumeration,
        &["(a)", "( 1 | -x )", "(a|b|c)", "(\na\n)"],
        &["()", "(a|)", "(a b)", "a", "(a", "(a|b", "(a,b)"],
    );
    check(
        is_enumerated_type,
        &["(a)", "NOTATION (n)"],
        &["NOTATION", "(a) "],
    );
    check(
        is_att_type,
        &["CDATA", "ID", "NMTOKENS", "(a)", "NOTATION (n)"],
        &["", "CDATA (a)", "ID ", "STRING"],
    );
}

#[test]
fn default_decl() {
    check(
        is_default_decl,
        &[
            "#REQUIRED",
            "#IMPLIED",
            "\"v\"",
            "''",
            "#FIXED \"v\"",
            "#FIXED\t'a&b;'",
            "\"&#60;\"",
        ],
        &[
            "#FIXED",
            "#FIXED\"v\"",
            "#required",
            "\"a<b\"",
            "\"a&b\"",
            "#IMPLIED \"v\"",
            "v",
        ],
    );
}

#[test]
fn att_def() {
    check(
        is_att_def,
        &[
            " a CDATA #IMPLIED",
            "\ta\tID\t#REQUIRED",
            " x (a|b) 'a'",
            " n NOTATION (g) #FIXED 'g'",
            " xml:lang NMTOKEN 'en'",
        ],
        &[
            "a CDATA #IMPLIED",
            " a CDATA#IMPLIED",
            " a CDATA",
            " a #IMPLIED",
            " a CDATA #IMPLIED ",
        ],
    );
}

#[test]
fn attlist_decl() {
    check(
        is_attlist_decl,
        &[
            "<!ATTLIST e>",
            "<!ATTLIST e >",
            "<!ATTLIST e a CDATA #IMPLIED>",
            "<!ATTLIST e a CDATA #IMPLIED b ID #REQUIRED\n>",
            "<!ATTLIST e\n  a (x|y) 'x'>",
        ],
        &[
            "<!ATTLIST>",
            "<!ATTLISTe>",
            "<!ATTLIST e a CDATA #IMPLIEDb ID #REQUIRED>",
            "<!ATTLIST e a>",
            "<!attlist e>",
            "<!ATTLIST e a CDATA #IMPLIED",
        ],
    );
}
