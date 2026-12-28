//! Tests for production [26] `VersionNum` (XML 1.0 Fifth Edition §2.8) and [81] `EncName`
//! (§4.3.3).

use pruvo_xml_spec::interp::encoding::is_enc_name;
use pruvo_xml_spec::interp::prolog::is_version_num;

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

#[test]
fn version_num() {
    for ok in ["1.0", "1.1", "1.10", "1.0123456789"] {
        assert!(is_version_num(&cps(ok)), "{ok:?}");
    }
    for bad in [
        "",
        "1",
        "1.",
        "2.0",
        "1,0",
        "1.x",
        "1.0 ",
        " 1.0",
        "1.0a",
        "01.0",
        "1.\u{661}",
    ] {
        assert!(!is_version_num(&cps(bad)), "{bad:?}");
    }
}

#[test]
fn enc_name() {
    for ok in ["UTF-8", "utf-16", "ISO-8859-1", "x", "Shift_JIS", "a.b-c_9"] {
        assert!(is_enc_name(&cps(ok)), "{ok:?}");
    }
    for bad in [
        "", "8bit", "-x", "_x", ".x", "UTF 8", "UTF:8", "é", "a\u{0}",
    ] {
        assert!(!is_enc_name(&cps(bad)), "{bad:?}");
    }
}
