//! Tests for production [16] `PI` and [17] `PITarget` (XML 1.0 Fifth Edition §2.6).

use pruvo_xml_spec::interp::pi::{is_pi, is_pi_target};

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

#[test]
fn pi_target() {
    for ok in [
        "a",
        "xml-stylesheet",
        "xm",
        "xmlx",
        "XMLA",
        "_xml",
        "x:ml",
        "pi1",
    ] {
        assert!(is_pi_target(&cps(ok)), "{ok:?}");
    }
    for bad in ["xml", "XML", "Xml", "xMl", "xmL", "", "1a", "a b", "a?"] {
        assert!(!is_pi_target(&cps(bad)), "{bad:?}");
    }
}

#[test]
fn pi() {
    for ok in [
        "<?a?>",
        "<?a ?>",
        "<?a  data?>",
        "<?a data more?>",
        "<?a\tdata?>",
        "<?a \n?>",
        "<?xml-stylesheet href=\"s.css\"?>",
        "<?a <&>]]>?>",
        "<?a ??>",
        "<?a >?>",
        "<?a ? >?>",
    ] {
        assert!(is_pi(&cps(ok)), "{ok:?}");
    }
    for bad in [
        "<?xml?>",
        "<?XML data?>",
        "<??>",
        "<? a?>",
        "<?a?",
        "<?a data",
        "<?adata?>?>",
        "<?a ?>?>",
        "<?a?b?>",
        "<?a \u{0}?>",
        "<?1?>",
        "<?>",
    ] {
        assert!(!is_pi(&cps(bad)), "{bad:?}");
    }
}
