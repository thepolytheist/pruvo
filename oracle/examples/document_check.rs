//! Reads one candidate document per line on stdin and prints three digits, each `1` or `0`:
//! whether the verified checker accepts it as a [1] document, whether its root element also
//! satisfies WFC Element Type Match, and whether it satisfies WFC Unique Att Spec. Used by
//! `oracle/spike/content_diff.py`.

use pruvo_spec::interp::document::{
    is_document, is_document_type_match, is_document_unique_att_spec,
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
        println!(
            "{}{}{}",
            u8::from(is_document(&s)),
            u8::from(is_document_type_match(&s)),
            u8::from(is_document_unique_att_spec(&s))
        );
    }
}
