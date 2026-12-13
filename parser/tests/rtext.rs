//! The replacement text of an entity value (`rtext::rt_at`) agrees with the spec's checker
//! (`interp::expansion::replacement_text_of`), on hand-picked values.

use pruvo_parser::rtext::rt_at;
use pruvo_spec::interp::expansion::replacement_text_of;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn agrees_with_spec() {
    for s in [
        "''",
        "'abc'",
        "\"a&#60;b\"",
        "'&#x3C;!ENTITY e \"x\">'",
        "'&amp;&lt;'",
        "'&#0;'",
        "'&#x110000;'",
        "'&#99999999999999999999;'",
        "'& x'",
        "'&x'",
        "'&1;'",
        "'&#;'",
        "'&#xg;'",
        "'a&#37;b'",
        "'%x;'",
        "'&#38;#37;'",
    ] {
        let v = u(s);
        let spec = replacement_text_of(&v);
        let (got, _) = rt_at(&v, 1, v.len() - 1);
        assert_eq!(got, spec, "value {s}");
    }
}
