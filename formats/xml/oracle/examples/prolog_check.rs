//! Reads one candidate per line on stdin: a prolog, a tab, and the internal subset inside it
//! (or `-` if it has none), and prints `1` if the verified checkers accept the prolog as a
//! [22] prolog and its internal subset satisfies WFC PEs in Internal Subset, else `0`. Used by
//! `formats/xml/oracle/spike/dtd_diff.py`.

use pruvo_xml_spec::interp::dtd::check_int_subset;
use pruvo_xml_spec::interp::prolog::is_prolog;
use pruvo_xml_spec::rules::WfResult;
use std::io::BufRead;

fn unescape(s: &str) -> Vec<u32> {
    // `\t` and `\n` escapes let the prolog contain any whitespace; a real tab separates fields.
    s.replace("\\t", "\t")
        .replace("\\n", "\n")
        .chars()
        .map(u32::from)
        .collect()
}

fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("utf-8 input");
        let (prolog, subset) = line.split_once('\t').expect("prolog<TAB>subset");
        let ok = is_prolog(&unescape(prolog))
            && (subset == "-" || check_int_subset(&unescape(subset)) == WfResult::WellFormed);
        println!("{}", u8::from(ok));
    }
}
