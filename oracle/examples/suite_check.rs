//! Reads one document per line on stdin, as hexadecimal code points separated by spaces, then a
//! tab and its internal subset in the same form (or `-` if it has none), and prints the verified
//! checker's verdict: `ok`, the rule ID of the first constraint the document breaks, or `limit`
//! when it is over the expansion budget (`DEFAULT_BUDGET`, decisions 0006 and 0008). After `ok`
//! come a tab and the document's canonical form (`interp::canonical::canonical_x`, decision 0013)
//! as hexadecimal code points separated by spaces, one line per document.
//!
//! The verdict is `interp::outcome::document_result`, the checker of the whole spec,
//! `outcome::spec_document_result`: every XML 1.0 rule in `pe_check.rs`'s order, the expansion
//! budget, the namespace name rules, `OUT-OF-SCOPE-UNREAD-ENTITY`, the budget over the tree and the
//! namespace constraints (decision 0012, point 7). It finds the internal subset itself, so the
//! subset column is read but not used. The input is code points so that any document (tabs,
//! newlines, backslashes, characters outside the BMP) passes through unchanged. Used by
//! `oracle/spike/xmlts_run.py`.

use pruvo_spec::expansion::DEFAULT_BUDGET;
use pruvo_spec::interp::canonical::canonical_x;
use pruvo_spec::interp::outcome::{OutcomeX, document_result};
use std::io::BufRead;

fn code_points(s: &str) -> Vec<u32> {
    s.split_ascii_whitespace()
        .map(|h| u32::from_str_radix(h, 16).expect("hexadecimal code point"))
        .collect()
}

fn verdict(s: &[u32]) -> String {
    match document_result(s, DEFAULT_BUDGET) {
        OutcomeX::Accepted(d) => {
            let form: Vec<String> = canonical_x(&d).iter().map(|c| format!("{c:x}")).collect();
            format!("ok\t{}", form.join(" "))
        }
        OutcomeX::NotWellFormed(r) => r.id().to_string(),
        OutcomeX::ResourceLimit(_) => "limit".to_string(),
    }
}

fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("utf-8 input");
        let (doc, _subset) = line.split_once('\t').expect("document<TAB>subset");
        println!("{}", verdict(&code_points(doc)));
    }
}
