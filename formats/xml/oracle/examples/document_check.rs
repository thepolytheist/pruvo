//! Reads one candidate document per line on stdin and prints nine digits, each `1` or `0`
//! (the last two are `2` when the reading of the DTD stopped at a limit of `DEFAULT_BUDGET`, so
//! those checks did not run; decision 0008):
//! whether the verified checker accepts it as a [1] document, whether its root element also
//! satisfies WFC Element Type Match, whether it satisfies WFC Unique Att Spec, WFC Entity
//! Declared, WFC Parsed Entity, WFC No External Entity References, WFC No < in Attribute
//! Values, and the step-3 constraints on the entities it references (No Recursion, Legal
//! Character, `content`, No <, attribute value text), and Entity Declared, Parsed Entity and
//! No External Entity References on every reference it reaches, through replacement texts too.
//! Used by `formats/xml/oracle/spike/content_diff.py`.

use pruvo_xml_spec::interp::document::{
    is_document, is_document_type_match, is_document_unique_att_spec,
};
use pruvo_xml_spec::interp::entities::{
    check_entity_refs, check_expansion_constraints, is_entity_declared,
    is_no_external_entity_references, is_no_lt_in_attribute_values, is_parsed_entity,
    stops_default,
};
use std::io::BufRead;

fn main() {
    for line in std::io::stdin().lock().lines() {
        // Lines use `\t` and `\n` escapes so declarations can contain any whitespace.
        let line = line
            .expect("utf-8 input")
            .replace("\\t", "\t")
            .replace("\\n", "\n");
        let s: Vec<u32> = line.chars().map(u32::from).collect();
        let stopped = stops_default(&s);
        let refs_digit = |none: bool| if stopped { 2 } else { u8::from(none) };
        println!(
            "{}{}{}{}{}{}{}{}{}",
            u8::from(is_document(&s)),
            u8::from(is_document_type_match(&s)),
            u8::from(is_document_unique_att_spec(&s)),
            u8::from(is_entity_declared(&s)),
            u8::from(is_parsed_entity(&s)),
            u8::from(is_no_external_entity_references(&s)),
            u8::from(is_no_lt_in_attribute_values(&s)),
            refs_digit(check_expansion_constraints(&s).is_none()),
            refs_digit(check_entity_refs(&s).is_none())
        );
    }
}
