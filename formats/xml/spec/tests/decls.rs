//! Tests for XML 1.0 (Fifth Edition) §4.2 entity declarations ([70]–[76]) and §4.7
//! notation declarations ([82], [83]).

use pruvo_xml_spec::interp::entity_decl::{
    is_entity_decl, is_entity_def, is_external_id, is_ge_decl, is_ndata_decl, is_pe_decl, is_pe_def,
};
use pruvo_xml_spec::interp::notation::{is_notation_decl, is_public_id};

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
fn external_id() {
    check(
        is_external_id,
        &[
            "SYSTEM \"a.dtd\"",
            "SYSTEM 'x'",
            "SYSTEM\t\"\"",
            "PUBLIC \"-//A//B\" \"u\"",
            "PUBLIC '-//A' 'u'",
            "PUBLIC\n\"p\"\r\n'it\"s'",
        ],
        &[
            "",
            "SYSTEM\"a\"",
            "SYSTEM \"a\" ",
            "system \"a\"",
            "PUBLIC \"a\"",
            "PUBLIC \"a<\" \"u\"",
            "PUBLIC \"a\"\"u\"",
            "SYSTEM \"a\" \"b\"",
        ],
    );
}

#[test]
fn ndata_decl() {
    check(
        is_ndata_decl,
        &[" NDATA gif", "\nNDATA\tn:x"],
        &[
            "NDATA gif",
            " NDATA ",
            " NDATAgif",
            " NDATA 1x",
            " ndata gif",
        ],
    );
}

#[test]
fn entity_def() {
    check(
        is_entity_def,
        &[
            "\"v\"",
            "'a&b;c'",
            "\"%p;\"",
            "\"&#60;\"",
            "SYSTEM \"u\"",
            "SYSTEM \"u\" NDATA n",
            "PUBLIC \"p\" \"s\" NDATA n",
        ],
        &[
            "\"a&b\"",
            "\"a%\"",
            "SYSTEM \"u\" NDATA",
            "SYSTEM \"u\"NDATA n",
            "v",
        ],
    );
}

#[test]
fn pe_def() {
    check(
        is_pe_def,
        &["\"v\"", "'%p;'", "SYSTEM \"u\"", "PUBLIC \"p\" 's'"],
        &["SYSTEM \"u\" NDATA n", "\"a%\"", ""],
    );
}

#[test]
fn ge_decl() {
    check(
        is_ge_decl,
        &[
            "<!ENTITY a \"b\">",
            "<!ENTITY a 'b' >",
            "<!ENTITY\na\t'x'\n>",
            "<!ENTITY a SYSTEM \"u\" NDATA n >",
            "<!ENTITY a:b PUBLIC \"p\" \"s\">",
        ],
        &[
            "<!ENTITY a\"b\">",
            "<!ENTITY % a \"b\">",
            "<!ENTITY a \"b\"",
            "<!entity a \"b\">",
            "<!ENTITY a \"b\"x>",
            "<!ENTITY 1a \"b\">",
            "<!ENTITY a>",
            "<!ENTITY a \"b\">>",
        ],
    );
}

#[test]
fn pe_decl() {
    check(
        is_pe_decl,
        &[
            "<!ENTITY % a \"b\">",
            "<!ENTITY % a SYSTEM \"u\">",
            "<!ENTITY\t%\ta\t'%b;'\t>",
        ],
        &[
            "<!ENTITY %a \"b\">",
            "<!ENTITY% a \"b\">",
            "<!ENTITY % a SYSTEM \"u\" NDATA n>",
            "<!ENTITY a \"b\">",
        ],
    );
}

#[test]
fn entity_decl() {
    check(
        is_entity_decl,
        &["<!ENTITY a \"b\">", "<!ENTITY % a \"b\">"],
        &["<!ENTITY a b>", "<!ENTITY % % \"b\">", "<!ENTITY>"],
    );
}

#[test]
fn notation() {
    check(
        is_public_id,
        &["PUBLIC \"x\"", "PUBLIC\t'-//x'"],
        &["PUBLIC \"x\" \"y\"", "PUBLIC\"x\"", "SYSTEM \"x\""],
    );
    check(
        is_notation_decl,
        &[
            "<!NOTATION gif SYSTEM \"image/gif\">",
            "<!NOTATION n PUBLIC \"p\">",
            "<!NOTATION n PUBLIC \"p\" \"s\" >",
        ],
        &[
            "<!NOTATION n>",
            "<!NOTATION n SYSTEM>",
            "<!NOTATION n \"x\">",
            "<!NOTATION n PUBLIC \"p\" NDATA x>",
            "<!NOTATIONn SYSTEM \"x\">",
        ],
    );
}
