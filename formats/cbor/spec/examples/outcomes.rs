//! Reads inputs in hexadecimal, one on each line, and writes each one's outcome at the three levels:
//! `ok`, or the ID of a rule or a limit. Other tools are compared with the specification through this.
//!
//! `cargo run -q --release -p pruvo-cbor-spec --example outcomes -- 256 < inputs.txt`, where 256 is the
//! depth limit.

use std::io::{BufRead, Write};

use pruvo_cbor_spec::interp::outcome::{check_deterministic, check_valid, check_well_formed};
use pruvo_cbor_spec::interp::result::OutcomeX;

fn id(r: OutcomeX) -> &'static str {
    match r {
        OutcomeX::Accepted(_) => "ok",
        OutcomeX::Rejected(rule) => rule.id(),
        OutcomeX::ResourceLimit(limit) => limit.id(),
    }
}

fn main() {
    let max_depth = std::env::args()
        .nth(1)
        .map_or(256, |a| a.parse().expect("a depth limit"));
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("a line");
        assert!(
            line.len().is_multiple_of(2) && line.bytes().all(|b| b.is_ascii_hexdigit()),
            "not pairs of hexadecimal digits: {line:?}"
        );
        let x: Vec<u8> = (0..line.len() / 2)
            .map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).expect("hexadecimal"))
            .collect();
        writeln!(
            out,
            "{} {} {}",
            id(check_well_formed(&x, max_depth)),
            id(check_valid(&x, max_depth)),
            id(check_deterministic(&x, max_depth))
        )
        .expect("standard output");
    }
}
