//! Tests for production [9] `EntityValue` and [10] `AttValue` (XML 1.0 Fifth Edition §2.3).

use pruvo_xml_spec::interp::common::{is_att_value, is_entity_value};

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

#[test]
fn att_value() {
    for ok in [
        "\"\"",
        "''",
        "\"abc\"",
        "'abc'",
        "\"it's\"",
        "'say \"hi\"'",
        "\"a&amp;b\"",
        "\"&#60;\"",
        "\"&#x3C;&lt;\"",
        "\"100%\"",
        "\"%a;\"",
        "\"a;b\"",
        "\";\"",
        "\"a > b\"",
        "\"&a;&b;\"",
        "\"\u{10000}\"",
    ] {
        assert!(is_att_value(&cps(ok)), "should accept {ok:?}");
    }
    for bad in [
        "",
        "\"",
        "\"abc'",
        "'abc\"",
        "\"a<b\"",
        "\"a&b\"",
        "\"&;\"",
        "\"&a\"",
        "\"&#;\"",
        "\"&#X41;\"",
        "\"a\"b\"",
        "'a'b'",
        "\"\u{0}\"",
        "abc",
        "\"& a;\"",
    ] {
        assert!(!is_att_value(&cps(bad)), "should reject {bad:?}");
    }
}

#[test]
fn entity_value() {
    for ok in [
        "\"\"",
        "''",
        "\"text\"",
        "\"<b>bold</b>\"",
        "\"&amp;\"",
        "\"&#38;\"",
        "\"%pe;\"",
        "\"%pe;&ge;&#60;\"",
        "'it\"s'",
        "\"a;b\"",
        "\";\"",
    ] {
        assert!(is_entity_value(&cps(ok)), "should accept {ok:?}");
    }
    for bad in [
        "\"100%\"",
        "\"%\"",
        "\"%;\"",
        "\"%a\"",
        "\"a&b\"",
        "\"&\"",
        "\"a\"b\"",
        "\"abc'",
        "\"\u{0}\"",
        "\"%a b;\"",
    ] {
        assert!(!is_entity_value(&cps(bad)), "should reject {bad:?}");
    }
}
