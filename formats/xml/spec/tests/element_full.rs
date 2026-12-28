//! Tests for XML 1.0 (Fifth Edition) §3 productions [39]–[44], and §2.1 [1] document.

use pruvo_xml_spec::interp::document::{is_document, is_document_unique_att_spec};
use pruvo_xml_spec::interp::element::{
    check_element, check_unique_att_spec, is_attribute, is_content, is_element,
    is_element_type_match, is_empty_elem_tag, is_etag, is_stag, is_unique_att_spec,
};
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
fn tags_and_attributes() {
    check(
        is_attribute,
        &["a='b'", "a = \"b\"", "x:y='&amp;'", "a=''"],
        &["a", "a=b", "='b'", "a='<'", "a='b' "],
    );
    check(
        is_stag,
        &["<a>", "<a >", "<a b='c'>", "<a\tb='c'\nd=\"e\" >", "<a:b>"],
        &[
            "<a/>",
            "< a>",
            "<a b>",
            "<ab='c'>",
            "<a b='c'd='e'>",
            "<a",
            "</a>",
        ],
    );
    check(
        is_etag,
        &["</a>", "</a >", "</a:b\n>"],
        &["</ a>", "</a b='c'>", "</>", "<a>"],
    );
    check(
        is_empty_elem_tag,
        &["<a/>", "<a />", "<a b='c'/>"],
        &["<a>", "<a / >", "<a/ >", "<a b/>"],
    );
}

#[test]
fn element_and_content() {
    check(
        is_element,
        &[
            "<a/>",
            "<a></a>",
            "<a>text</a>",
            "<a><b/></a>",
            "<a x='1'><b>t<c/>u</b><!-- c --><?p?>&e;&#60;<![CDATA[<x>]]></a>",
            "<a><a><a><a/></a></a></a>",
            "<a></b>",
        ],
        &[
            "",
            "<a>",
            "<a></a></a>",
            "<a><b></a>",
            "<a>x<y</a>",
            "<a>]]></a>",
            "<a/><b/>",
            "text",
            "<a>&e</a>",
        ],
    );
    check(
        is_content,
        &["", "text", "<a/>", "x<a/>y<b></b>z", "&e;<!--c-->"],
        &["<a>", "]]>", "<", "&"],
    );
}

#[test]
fn document() {
    check(
        is_document,
        &[
            "<a/>",
            " <a/> ",
            "<?xml version='1.0'?><!DOCTYPE a [<!ELEMENT a (b)*>]><a><b/></a><!--c-->",
            "<!-- c --><?p?><a>t</a>\n<?q?>",
        ],
        &[
            "",
            "<a/><b/>",
            "text<a/>",
            "<a/>text",
            "<?xml version='1.0'?>",
            "<!DOCTYPE a><!DOCTYPE a><a/>",
            " <?xml version='1.0'?><a/>",
        ],
    );
}

#[test]
fn element_type_match() {
    check(
        is_element_type_match,
        &[
            "<a/>",
            "<a></a>",
            "<a >t</a >",
            "<a:b x='1'><c/>t<d></d></a:b>",
            "<a><a><a><a/></a></a></a>",
            "<a><b><c></c></b><b/></a>",
            "<a.b-c\u{b7}></a.b-c\u{b7}>",
        ],
        &[
            "<a></b>",
            "<a></ab>",
            "<ab></a>",
            "<a><b></c></a>",
            "<a><b></b></c>",
            "<a><a><a></b></a></a>",
            "<a b='c'></a b>",
            "<a>",
            "",
        ],
    );
    let wf = |s: &str| check_element(&cps(s));
    assert_eq!(wf("<a><b/></a>"), WfResult::WellFormed);
    assert_eq!(
        wf("<a><b></c></a>"),
        WfResult::NotWellFormed(Rule::WfcElementTypeMatch)
    );
    assert_eq!(wf("<a><b></a>"), WfResult::NotWellFormed(Rule::P39Element));
    assert_eq!(wf("<a>"), WfResult::NotWellFormed(Rule::P39Element));
}

#[test]
fn unique_att_spec() {
    check(
        is_unique_att_spec,
        &[
            "<a/>",
            "<a b='1'/>",
            "<a b='1' c='2'>t</a>",
            "<a b='1' bb='2' b.c='3'/>",
            "<a b='x b=1'/>",
            "<a b=\"c='1' c='2'\"/>",
            "<a b='1'><a b='2'/><c b='3'></c></a>",
            "<a b='1'></b>",
        ],
        &[
            "<a b='1' b='2'/>",
            "<a b='1' c='2' b='3'>t</a>",
            "<a b = '1'\nb=\"1\"/>",
            "<a x:y='1' x:y='2'/>",
            "<a><b c='1' c='1'/></a>",
            "<a><b><c d='1' e='2' d='3'/></b></a>",
            "<a b='1' b='2'></a>",
            "<a b='1'>",
            "",
        ],
    );
    let wf = |s: &str| check_unique_att_spec(&cps(s));
    assert_eq!(wf("<a b='1' c='1'/>"), WfResult::WellFormed);
    assert_eq!(
        wf("<a b='1' b='1'/>"),
        WfResult::NotWellFormed(Rule::WfcUniqueAttSpec)
    );
    assert_eq!(
        wf("<a b='1' b/>"),
        WfResult::NotWellFormed(Rule::P39Element)
    );
    assert_eq!(wf("<a></b>"), WfResult::WellFormed);
}

#[test]
fn document_unique_att_spec() {
    check(
        is_document_unique_att_spec,
        &["<!--p--><r><a x='1' y='2'/></r><?q?>", "<r x='1'/>"],
        &[
            "<!--p--><r><a x='1' x='2'/></r><?q?>",
            "<r x='1' x='1'/>",
            "<!--p-->",
        ],
    );
}
