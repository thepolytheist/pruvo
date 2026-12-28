//! Reads one candidate markup declaration per line on stdin and prints `1` if the verified
//! checkers accept it as a [70] EntityDecl or a [82] NotationDecl, else `0`. Used by
//! `formats/xml/oracle/spike/decl_diff.py`.

use pruvo_xml_spec::interp::entity_decl::is_entity_decl;
use pruvo_xml_spec::interp::notation::is_notation_decl;
use std::io::BufRead;

fn main() {
    for line in std::io::stdin().lock().lines() {
        // Lines use `\t` and `\n` escapes so declarations can contain any whitespace.
        let line = line
            .expect("utf-8 input")
            .replace("\\t", "\t")
            .replace("\\n", "\n");
        let s: Vec<u32> = line.chars().map(u32::from).collect();
        println!("{}", u8::from(is_entity_decl(&s) || is_notation_decl(&s)));
    }
}
