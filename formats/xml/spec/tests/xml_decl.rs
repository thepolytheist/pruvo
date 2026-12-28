//! Tests for the XML declaration: XML 1.0 (Fifth Edition) §2.8 [23] XMLDecl, [24]
//! VersionInfo, [25] Eq, [27] Misc, §2.9 [32] SDDecl, and §4.3.3 [80] EncodingDecl.

use pruvo_xml_spec::interp::xml_decl::{
    is_encoding_decl, is_eq, is_misc, is_sd_decl, is_version_info, is_xml_decl,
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
fn eq() {
    check(
        is_eq,
        &["=", " =", "= ", " \t=\n ", "\r\n=\r\n"],
        &["", " ", "==", "a=", "= a", "\u{a0}="],
    );
}

#[test]
fn version_info() {
    check(
        is_version_info,
        &[
            " version='1.0'",
            " version=\"1.0\"",
            "  version = '1.1'",
            "\nversion\t=\t\"1.10\"",
        ],
        &[
            "version='1.0'",
            " version='1.0\"",
            " version='2.0'",
            " version=1.0",
            " Version='1.0'",
            " version='1.0' ",
            " version=='1.0'",
            " version '1.0'",
            " version=''",
        ],
    );
}

#[test]
fn encoding_decl() {
    check(
        is_encoding_decl,
        &[
            " encoding='UTF-8'",
            " encoding=\"utf-16\"",
            "\tencoding = 'ISO-8859-1'",
        ],
        &[
            "encoding='UTF-8'",
            " encoding='8bit'",
            " encoding='UTF 8'",
            " encoding=UTF-8",
            " encoding=''",
        ],
    );
}

#[test]
fn sd_decl() {
    check(
        is_sd_decl,
        &[
            " standalone='yes'",
            " standalone=\"no\"",
            " standalone = 'no'",
        ],
        &[
            " standalone='Yes'",
            " standalone='true'",
            "standalone='yes'",
            " standalone='yes\"",
            " standalone=yes",
        ],
    );
}

#[test]
fn xml_decl() {
    check(
        is_xml_decl,
        &[
            "<?xml version='1.0'?>",
            "<?xml version=\"1.0\" ?>",
            "<?xml version='1.0' encoding='UTF-8'?>",
            "<?xml version='1.0' standalone='yes'?>",
            "<?xml version='1.0' encoding=\"utf-8\" standalone=\"no\" ?>",
            "<?xml\tversion = '1.1'\n encoding = 'x'\r\n standalone = 'yes'\t?>",
        ],
        &[
            "",
            "<?xml?>",
            "<?xml ?>",
            "<?xmlversion='1.0'?>",
            "<?xml version='1.0'>",
            "<?xml version='1.0'",
            "<?xml encoding='UTF-8' version='1.0'?>",
            "<?xml version='1.0' standalone='yes' encoding='UTF-8'?>",
            "<?xml version='1.0'encoding='UTF-8'?>",
            "<?xml version='1.0' encoding='UTF-8'standalone='yes'?>",
            "<?xml version='1.0' foo='bar'?>",
            "<?xml version='1.0' encoding='UTF-8' encoding='UTF-8'?>",
            "<?XML version='1.0'?>",
            "<?xml version='1.0'?> ",
            " <?xml version='1.0'?>",
            "<?xml version='1.0' standalone='maybe'?>",
        ],
    );
}

#[test]
fn misc() {
    check(
        is_misc,
        &[" ", "\n\t", "<!-- c -->", "<?pi data?>"],
        &["", "a", "<!-- c -- -->", "<?xml?>", "<a/>"],
    );
}
