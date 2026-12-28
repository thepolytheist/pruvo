//! Reads one candidate XML declaration per line on stdin and prints `1` if the verified
//! checker accepts it as a [23] XMLDecl, else `0`. Used by `formats/xml/oracle/spike/xml_decl_diff.py`.

use pruvo_xml_spec::interp::xml_decl::is_xml_decl;
use std::io::BufRead;

fn main() {
    for line in std::io::stdin().lock().lines() {
        // Lines use `\t` and `\n` escapes so declarations can contain any whitespace.
        let line = line
            .expect("utf-8 input")
            .replace("\\t", "\t")
            .replace("\\n", "\n");
        let s: Vec<u32> = line.chars().map(u32::from).collect();
        println!("{}", u8::from(is_xml_decl(&s)));
    }
}
