//! Reads one document per line on stdin, as hexadecimal code points separated by spaces, then a
//! tab and its internal subset in the same form (or `-` if it has none), and prints the verified
//! checkers' verdict: `ok`, the rule ID of the first constraint the document breaks, or `limit`
//! when it is over the expansion budget (`DEFAULT_BUDGET`, decisions 0006 and 0008).
//!
//! The checks are those of `pe_check.rs`, in its order: [1] document, the internal subset
//! ([28b] and WFC PEs in Internal Subset), Element Type Match, Unique Att Spec, the step-2 entity
//! rules (decision 0005), then `check_expansion`. The input is code points so that any document
//! (tabs, newlines, backslashes, characters outside the BMP) passes through unchanged. Used by
//! `oracle/spike/xmlts_run.py`.

use pruvo_spec::expansion::{DEFAULT_BUDGET, ExpansionResult};
use pruvo_spec::interp::document::{
    is_document, is_document_type_match, is_document_unique_att_spec,
};
use pruvo_spec::interp::dtd::check_int_subset;
use pruvo_spec::interp::entities::{
    check_expansion, is_entity_declared, is_no_external_entity_references,
    is_no_lt_in_attribute_values, is_parsed_entity,
};
use pruvo_spec::rules::WfResult;
use std::io::BufRead;

/// A verified checker of a whole document, and the rule it checks.
type Check = (fn(&[u32]) -> bool, &'static str);

fn code_points(s: &str) -> Vec<u32> {
    s.split_ascii_whitespace()
        .map(|h| u32::from_str_radix(h, 16).expect("hexadecimal code point"))
        .collect()
}

fn verdict(s: &[u32], subset: Option<Vec<u32>>) -> String {
    if !is_document(s) {
        return "P-1-DOCUMENT".to_string();
    }
    if let Some(x) = subset
        && let WfResult::NotWellFormed(r) = check_int_subset(&x)
    {
        return r.id().to_string();
    }
    let checks: [Check; 6] = [
        (is_document_type_match, "WFC-ELEMENT-TYPE-MATCH"),
        (is_document_unique_att_spec, "WFC-UNIQUE-ATT-SPEC"),
        (is_entity_declared, "WFC-ENTITY-DECLARED"),
        (is_parsed_entity, "WFC-PARSED-ENTITY"),
        (
            is_no_external_entity_references,
            "WFC-NO-EXTERNAL-ENTITY-REFERENCES",
        ),
        (
            is_no_lt_in_attribute_values,
            "WFC-NO-LT-IN-ATTRIBUTE-VALUES",
        ),
    ];
    for (f, id) in checks {
        if !f(s) {
            return id.to_string();
        }
    }
    match check_expansion(s, DEFAULT_BUDGET) {
        ExpansionResult::WithinBudget => "ok".to_string(),
        ExpansionResult::NotWellFormed(r) => r.id().to_string(),
        ExpansionResult::ResourceLimit(_) => "limit".to_string(),
    }
}

fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("utf-8 input");
        let (doc, subset) = line.split_once('\t').expect("document<TAB>subset");
        let subset = (subset != "-").then(|| code_points(subset));
        println!("{}", verdict(&code_points(doc), subset));
    }
}
