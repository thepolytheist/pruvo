//! Reads one candidate character reference per line on stdin and prints `1` if the verified
//! checker finds it well-formed (a [66] CharRef satisfying WFC Legal Character), else `0`.
//! Used by `formats/xml/oracle/spike/charref_diff.py`.

use pruvo_xml_spec::interp::references::check_char_ref;
use pruvo_xml_spec::rules::WfResult;
use std::io::BufRead;

fn main() {
    for line in std::io::stdin().lock().lines() {
        let s: Vec<u32> = line.expect("utf-8 input").chars().map(u32::from).collect();
        println!("{}", u8::from(check_char_ref(&s) == WfResult::WellFormed));
    }
}
