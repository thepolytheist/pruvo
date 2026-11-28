//! Tests for the spike's bare-element fragment and `WFC-ELEMENT-TYPE-MATCH`
//! (XML 1.0 Fifth Edition §3).

use pruvo_spec::interp::element::check_bare_element;
use pruvo_spec::rules::{Rule, WfResult};

fn check(s: &str) -> WfResult {
    check_bare_element(&s.chars().map(u32::from).collect::<Vec<_>>())
}

#[test]
fn matching_tags_are_well_formed() {
    for s in ["<a></a>", "<doc></doc>", "<a:b></a:b>", "<日本></日本>"] {
        assert_eq!(check(s), WfResult::WellFormed, "{s}");
    }
}

#[test]
fn mismatched_tags_violate_element_type_match() {
    for s in ["<a></b>", "<a></A>", "<ab></a>", "<a></ab>", "<a:b></b:a>"] {
        assert_eq!(
            check(s),
            WfResult::NotWellFormed(Rule::WfcElementTypeMatch),
            "{s}"
        );
    }
}

#[test]
fn other_inputs_fail_the_grammar() {
    for s in [
        "",
        "<",
        "<a>",
        "<a></a",
        "<></>",
        "<a></>",
        "<1></1>",
        "<a/>",
        "<a> </a>",
        "<a></a >",
        "x<a></a>",
        "<a></a>x",
        "<a><a></a>",
    ] {
        assert_eq!(check(s), WfResult::NotWellFormed(Rule::P39Element), "{s:?}");
    }
}

#[test]
fn rule_ids_are_stable() {
    assert_eq!(Rule::WfcElementTypeMatch.id(), "WFC-ELEMENT-TYPE-MATCH");
    assert_eq!(Rule::P39Element.id(), "P-39-ELEMENT");
}
