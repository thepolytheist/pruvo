//! Tests for XML 1.0 (Fifth Edition) §3.2 element type declarations ([45]–[51]).

use pruvo_xml_spec::interp::element_decl::{
    is_children, is_choice, is_content_spec, is_cp, is_element_decl, is_mixed, is_seq,
};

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
fn cp() {
    check(
        is_cp,
        &[
            "a",
            "a?",
            "a*",
            "a+",
            "(a)",
            "(a|b)",
            "(a,b)*",
            "((a|b),c)+",
            "( a , ( b | c )? )",
            "((((((a))))))",
            "(a,(b,(c|(d,e)*)?)+)",
        ],
        &[
            "",
            "a??",
            "()",
            "(a|)",
            "(a,)",
            "(a|b,c)",
            "a b",
            "(a",
            "a)",
            "#PCDATA",
            "((a)",
            "(a))",
            "(a,(b|c) ?)",
        ],
    );
}

#[test]
fn choice_and_seq() {
    check(
        is_choice,
        &["(a|b)", "( a | b | c )", "((a)|b)", "(a*|(b,c))"],
        &["(a)", "(a,b)", "(a|b)*", "a|b"],
    );
    check(
        is_seq,
        &["(a)", "(a,b)", "(a , b,c)", "((a|b))"],
        &["(a|b)", "(a,b)?", "()", "a,b"],
    );
}

#[test]
fn children() {
    check(
        is_children,
        &["(a)", "(a|b)*", "(a,(b|c)+)?", "((a))"],
        &["a", "a*", "(a|b,c)", "(a)??", "(#PCDATA)"],
    );
}

#[test]
fn mixed() {
    check(
        is_mixed,
        &[
            "(#PCDATA)",
            "( #PCDATA )",
            "(#PCDATA)*",
            "(#PCDATA|a)*",
            "(#PCDATA | a | b )*",
        ],
        &[
            "(#PCDATA|a)",
            "(#PCDATA)+",
            "(#pcdata)",
            "(a|#PCDATA)*",
            "(#PCDATA,a)*",
            "(#PCDATA|)*",
            "(#PCDATA|a) *",
        ],
    );
}

#[test]
fn content_spec_and_element_decl() {
    check(
        is_content_spec,
        &["EMPTY", "ANY", "(#PCDATA)", "(a,b)", "(#PCDATA|a)*"],
        &["empty", "EMPTY ", "a", "", "(a,b"],
    );
    check(
        is_element_decl,
        &[
            "<!ELEMENT e EMPTY>",
            "<!ELEMENT e ANY >",
            "<!ELEMENT e (#PCDATA|a)*>",
            "<!ELEMENT e\n(a,(b|c)*,d?)+>",
            "<!ELEMENT e ((a))>",
            "<!ELEMENT a:b (c)>",
        ],
        &[
            "<!ELEMENT e>",
            "<!ELEMENTe EMPTY>",
            "<!ELEMENT e EMPTY",
            "<!ELEMENT e(a)>",
            "<!ELEMENT e (a|b,c)>",
            "<!element e EMPTY>",
            "<!ELEMENT e EMPTY>>",
        ],
    );
}
