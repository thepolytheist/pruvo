//! Reads lines `<kind> <value>` on stdin, where kind is `att` ([10] AttValue) or `ent`
//! ([9] EntityValue), and prints `1` if the verified checker accepts the value, else `0`.
//! Used by `formats/xml/oracle/spike/value_diff.py`.

use pruvo_xml_spec::interp::common::{is_att_value, is_entity_value};
use std::io::BufRead;

fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("utf-8 input");
        let (kind, value) = line.split_once(' ').expect("kind and value");
        let s: Vec<u32> = value.chars().map(u32::from).collect();
        let ok = match kind {
            "att" => is_att_value(&s),
            "ent" => is_entity_value(&s),
            other => panic!("unknown kind {other}"),
        };
        println!("{}", u8::from(ok));
    }
}
