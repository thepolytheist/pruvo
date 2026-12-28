//! Reads one document per line on stdin, as hexadecimal bytes (two digits each, no separators),
//! and prints the verified checker's verdict: `ok`, the rule ID of the first constraint the
//! document breaks, `unsupported`, a tab and the `OUT-OF-SCOPE` rule ID when v1 does not read the
//! document (decision 0031: no verdict), or `limit` when it is over the expansion budget
//! (`DEFAULT_BUDGET`, decisions 0006 and 0008). After `ok` come a tab and the document's canonical form
//! (`interp::canonical::canonical_x`, decision 0013) as hexadecimal code points separated by
//! spaces, one line per document.
//!
//! The verdict is `interp::outcome::bytes_result`, the checker of the whole spec from bytes,
//! `outcome::spec_bytes_result` (decision 0014): the encoding layer (detection, decoding, the
//! encoding declaration's agreement), then every XML 1.0 rule in `pe_check.rs`'s order, the
//! expansion budget, the namespace name rules, `OUT-OF-SCOPE-UNREAD-ENTITY`, the budget over the
//! tree and the namespace constraints (decision 0012, point 7). The input is the document's bytes
//! as they are, so the spec, not the harness, decides what they encode. Used by
//! `formats/xml/oracle/spike/xmlts_run.py`, `formats/xml/oracle/spike/canon_diff.py` and `formats/xml/fuzz/grammar/workers.py`.

use pruvo_xml_spec::expansion::DEFAULT_BUDGET;
use pruvo_xml_spec::interp::canonical::canonical_x;
use pruvo_xml_spec::interp::outcome::{OutcomeX, bytes_result};
use std::io::BufRead;

fn bytes(s: &str) -> Vec<u8> {
    assert!(
        s.len().is_multiple_of(2),
        "an even number of hexadecimal digits"
    );
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hexadecimal byte"))
        .collect()
}

fn verdict(x: &[u8]) -> String {
    match bytes_result(x, DEFAULT_BUDGET) {
        OutcomeX::Accepted(d) => {
            let form: Vec<String> = canonical_x(&d).iter().map(|c| format!("{c:x}")).collect();
            format!("ok\t{}", form.join(" "))
        }
        OutcomeX::NotWellFormed(r) => r.id().to_string(),
        OutcomeX::Unsupported(r) => format!("unsupported\t{}", r.id()),
        OutcomeX::ResourceLimit(_) => "limit".to_string(),
    }
}

fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("ASCII input");
        println!("{}", verdict(&bytes(line.trim_end())));
    }
}
