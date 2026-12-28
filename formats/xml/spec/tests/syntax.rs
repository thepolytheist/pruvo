//! Tests for XML 1.0 (Fifth Edition) §2.3–§2.7 productions written with the grammar
//! combinators: [3] S, [7] Nmtoken, [11] SystemLiteral, [12] PubidLiteral, [13] PubidChar,
//! [14] CharData, [15] Comment, [18]–[21] CDATA sections.

use pruvo_xml_spec::interp::cdata::{is_cd_end, is_cd_sect, is_cd_start, is_cdata};
use pruvo_xml_spec::interp::chardata::is_char_data;
use pruvo_xml_spec::interp::comment::is_comment;
use pruvo_xml_spec::interp::common::{
    is_nmtoken, is_pubid_char, is_pubid_literal, is_s, is_system_literal,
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
fn s() {
    check(
        is_s,
        &[" ", "\t", "\r\n", " \t\r\n "],
        &["", "a", " a", "\u{a0}", "\u{2028}"],
    );
}

#[test]
fn nmtoken() {
    check(
        is_nmtoken,
        &["a", "1", "-", ".x", "a:b", "\u{b7}"],
        &["", " ", "a b", "a>", "\u{2041}"],
    );
}

#[test]
fn system_literal() {
    check(
        is_system_literal,
        &[
            "\"\"",
            "''",
            "\"a'b\"",
            "'a\"b'",
            "\"http://x/y.dtd\"",
            "'<&>'",
        ],
        &["", "\"", "'", "\"a'", "'a\"", "\"a\"b\"", "a", "\"\u{0}\""],
    );
}

#[test]
fn pubid() {
    check(
        is_pubid_char,
        &[" ", "a", "Z", "9", "-", "'", "%"],
        &["", "\"", "<", "&", "ab", "\t"],
    );
    check(
        is_pubid_literal,
        &[
            "\"\"",
            "''",
            "\"-//W3C//DTD XHTML 1.0//EN\"",
            "\"it's\"",
            "'a(b)c'",
        ],
        &["\"a<b\"", "'it's'", "'a\"b'", "\"\t\"", "\""],
    );
}

#[test]
fn char_data() {
    check(
        is_char_data,
        &["", "abc", "a]]b", "]]", "]>", "a > b", "\u{10000}"],
        &["]]>", "a]]>b", "<", "a&b", "\u{0}", "\u{fffe}"],
    );
}

#[test]
fn comment() {
    check(
        is_comment,
        &[
            "<!---->",
            "<!-- a -->",
            "<!-- - -->",
            "<!--a-b-c-->",
            "<!--<&>-->",
        ],
        &[
            "<!-->",
            "<!--->",
            "<!-- -- -->",
            "<!-- --->",
            "<!--a--",
            "<!- a -->",
            "<!--\u{0}-->",
        ],
    );
}

#[test]
fn cdata() {
    check(
        is_cd_start,
        &["<![CDATA["],
        &["<![CDATA", "<![cdata[", "<![CDATA[x"],
    );
    check(is_cd_end, &["]]>"], &["]]", "]]>>", "]>"]);
    check(
        is_cdata,
        &["", "a<b&c", "]]", "]>", "] ]>"],
        &["]]>", "a]]>b", "\u{1}"],
    );
    check(
        is_cd_sect,
        &[
            "<![CDATA[]]>",
            "<![CDATA[<a>&]]>",
            "<![CDATA[]]]]>",
            "<![CDATA[]>]]>",
        ],
        &[
            "<![CDATA[]]>]]>",
            "<![CDATA[",
            "<![CDATA[]]",
            "<![CDATA[x]]>y",
            "<![CDATA]]>",
        ],
    );
}
