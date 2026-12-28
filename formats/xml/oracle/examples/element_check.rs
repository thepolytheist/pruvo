//! Reads one candidate element type declaration per line on stdin and prints `1` if the
//! verified checker accepts it as a [45] elementdecl, else `0`. Used by
//! `formats/xml/oracle/spike/element_diff.py`.

use pruvo_xml_spec::interp::element_decl::is_element_decl;
use std::io::BufRead;

fn main() {
    for line in std::io::stdin().lock().lines() {
        // Lines use `\t` and `\n` escapes so declarations can contain any whitespace.
        let line = line
            .expect("utf-8 input")
            .replace("\\t", "\t")
            .replace("\\n", "\n");
        let s: Vec<u32> = line.chars().map(u32::from).collect();
        println!("{}", u8::from(is_element_decl(&s)));
    }
}
