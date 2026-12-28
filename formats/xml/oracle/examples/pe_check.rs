//! Reads one candidate per line on stdin: a document, a tab, and its internal subset (or `-`
//! if it has none), and prints the verified checkers' verdict: `ok`, the rule ID of the first
//! constraint the document breaks, or `limit` when it is over the expansion budget
//! (`DEFAULT_BUDGET`, decisions 0006 and 0008). The checks run in this order: [1] document,
//! WFC PEs in Internal Subset, Element Type Match, Unique Att Spec, the step-2 entity rules
//! (decision 0005), then `check_expansion` (the reading of the internal subset, decision 0007;
//! the step-3 constraints; the budget). Used by `formats/xml/oracle/spike/pe_diff.py`.

use pruvo_xml_spec::expansion::{DEFAULT_BUDGET, ExpansionResult};
use pruvo_xml_spec::interp::document::{
    is_document, is_document_type_match, is_document_unique_att_spec,
};
use pruvo_xml_spec::interp::dtd::check_int_subset;
use pruvo_xml_spec::interp::entities::{
    check_expansion, is_entity_declared, is_no_external_entity_references,
    is_no_lt_in_attribute_values, is_parsed_entity,
};
use pruvo_xml_spec::rules::WfResult;
use std::io::BufRead;

/// A verified checker of a whole document, and the rule it checks.
type Check = (fn(&[u32]) -> bool, &'static str);

fn unescape(s: &str) -> Vec<u32> {
    // `\t` and `\n` escapes let the document contain any whitespace; a real tab separates fields.
    s.replace("\\t", "\t")
        .replace("\\n", "\n")
        .chars()
        .map(u32::from)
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
        let subset = (subset != "-").then(|| unescape(subset));
        println!("{}", verdict(&unescape(doc), subset));
    }
}
