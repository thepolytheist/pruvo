//! Reads inputs in hexadecimal, one on each line, and writes each one's outcome at the three levels:
//! `ok`, or the ID of a rule or a limit. Then comes the value of a well-formed input, as
//! `formats/cbor/fuzz/README.md` writes values, or else `-`. Other tools are compared with the
//! specification through this.
//!
//! `cargo run -q --release -p pruvo-cbor-spec --example outcomes -- 256 < inputs.txt`, where 256 is the
//! depth limit.

use std::io::{BufRead, Write};

use pruvo_cbor_spec::interp::float::{widen_half_x, widen_single_x};
use pruvo_cbor_spec::interp::outcome::{check_deterministic, check_valid, check_well_formed};
use pruvo_cbor_spec::interp::result::{ItemX, OutcomeX, StrX};

fn id(r: &OutcomeX) -> &'static str {
    match r {
        OutcomeX::Accepted(_) => "ok",
        OutcomeX::Rejected(rule) => rule.id(),
        OutcomeX::ResourceLimit(limit) => limit.id(),
    }
}

fn hex(s: &StrX) -> String {
    let byte = |b: &u8| format!("{b:02x}");
    match s {
        StrX::Definite(c) => c.data.iter().map(byte).collect(),
        StrX::Indefinite(cs) => cs.iter().flat_map(|c| &c.data).map(byte).collect(),
    }
}

/// The value without its encoding: no widths, no chunks, and a map's pairs in the order of their text.
fn value(t: &ItemX) -> String {
    match t {
        ItemX::Unsigned(_, n) => n.to_string(),
        ItemX::Negative(_, n) => (-1 - i128::from(*n)).to_string(),
        ItemX::Bytes(s) => format!("h{}", hex(s)),
        ItemX::Text(s) => format!("t{}", hex(s)),
        ItemX::Array(_, ts) => {
            let parts: Vec<String> = ts.iter().map(value).collect();
            format!("[{}]", parts.join(","))
        }
        ItemX::Map(_, ts) => {
            let mut parts: Vec<String> = ts
                .chunks(2)
                .map(|p| format!("{}:{}", value(&p[0]), value(&p[1])))
                .collect();
            parts.sort();
            format!("{{{}}}", parts.join(","))
        }
        ItemX::Tag(_, n, content) => format!("{n}({})", value(content)),
        ItemX::Simple(n) => format!("s{n}"),
        ItemX::Half(f) => format!("f{:016x}", widen_half_x(*f)),
        ItemX::Single(f) => format!("f{:016x}", widen_single_x(*f)),
        ItemX::Double(f) => format!("f{f:016x}"),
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
        let well_formed = check_well_formed(&x, max_depth);
        let read = match &well_formed {
            OutcomeX::Accepted(t) => value(t),
            _ => "-".to_string(),
        };
        writeln!(
            out,
            "{} {} {} {read}",
            id(&well_formed),
            id(&check_valid(&x, max_depth)),
            id(&check_deterministic(&x, max_depth))
        )
        .expect("standard output");
    }
}
