//! Drivers of Vest's `cbor` module and of ciborium for `formats/cbor/fuzz/run.py`. See the README.md there
//! for the lines they read and write. The argument is `vest`, `vest-det` or `ciborium`.

use std::io::{BufRead, Write};

use vest_lib::cbor::{CborBytes, CborFloat, CborFmt, CborText, CborValue};
use vest_lib::core::exec::Parser;

/// Deeper than any input of the fuzzer whose depth is not its point.
const DEPTH: usize = 400;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The binary64 bits of a number of `digits` significand bits, whose exponent has the bias `bias`.
fn widen(bits: u64, digits: u32, bias: i32) -> u64 {
    let ones = 2 * bias as u64 + 1;
    let sign = bits >> (digits + ones.count_ones());
    let (exponent, significand) = (bits >> digits & ones, bits & ((1 << digits) - 1));
    let magnitude = if exponent == ones {
        0x7ff << 52 | significand << (52 - digits)
    } else {
        let (whole, e) = match exponent {
            0 => (significand, 1),
            e => (significand | 1 << digits, e as i32),
        };
        (whole as f64 * 2f64.powi(e - bias - digits as i32)).to_bits()
    };
    sign << 63 | magnitude
}

fn list(parts: Vec<String>) -> String {
    format!("[{}]", parts.join(","))
}

fn map(mut parts: Vec<String>) -> String {
    parts.sort();
    format!("{{{}}}", parts.join(","))
}

fn vest(v: &CborValue) -> String {
    match v {
        CborValue::Integer(n) => n.to_string(),
        CborValue::Bytes(CborBytes::Definite(b)) => format!("h{}", hex(b)),
        CborValue::Bytes(CborBytes::Indefinite(b)) => format!("h{}", hex(b)),
        CborValue::Text(CborText::Definite(s)) => format!("t{}", hex(s.as_bytes())),
        CborValue::Text(CborText::Indefinite(s)) => format!("t{}", hex(s.as_bytes())),
        CborValue::Array(vs) => list(vs.iter().map(vest).collect()),
        CborValue::Map(ps) => map(ps
            .iter()
            .map(|(k, v)| format!("{}:{}", vest(k), vest(v)))
            .collect()),
        CborValue::Tag(n, v) => format!("{n}({})", vest(v)),
        CborValue::Float(f) => {
            let bits = match *f {
                CborFloat::F16(f) => widen(f.into(), 10, 15),
                CborFloat::F32(f) => widen(f.into(), 23, 127),
                CborFloat::F64(f) => f,
            };
            format!("f{bits:016x}")
        }
        CborValue::Bool(b) => format!("s{}", 20 + u8::from(*b)),
        CborValue::Null => "s22".into(),
        CborValue::Undefined => "s23".into(),
        CborValue::Simple(n) => format!("s{n}"),
    }
}

fn read_vest<const DET: bool>(x: &[u8]) -> String
where
    CborFmt<DET, DEPTH>: for<'i> Parser<&'i [u8], PT = CborValue<'i>>,
{
    use vest_lib::core::exec::ParseErrorKind::RecursionLimitExceeded;
    match CborFmt::<DET, DEPTH>.parse(&x) {
        Ok((n, v)) if n == x.len() => vest(&v),
        Err(e) if matches!(e.kind, RecursionLimitExceeded) => "limit".into(),
        _ => "reject".into(),
    }
}

fn ciborium(v: &ciborium::Value) -> String {
    use ciborium::Value;
    match v {
        Value::Integer(n) => i128::from(*n).to_string(),
        Value::Bytes(b) => format!("h{}", hex(b)),
        Value::Float(f) => format!("f{:016x}", f.to_bits()),
        Value::Text(s) => format!("t{}", hex(s.as_bytes())),
        Value::Bool(b) => format!("s{}", 20 + u8::from(*b)),
        Value::Null => "s22".into(),
        Value::Tag(n, v) => format!("{n}({})", ciborium(v)),
        Value::Array(vs) => list(vs.iter().map(ciborium).collect()),
        Value::Map(ps) => map(ps
            .iter()
            .map(|(k, v)| format!("{}:{}", ciborium(k), ciborium(v)))
            .collect()),
        _ => "<unknown>".into(),
    }
}

fn read_ciborium(mut x: &[u8]) -> String {
    match ciborium::de::from_reader_with_recursion_limit(&mut x, DEPTH) {
        Ok(v) if x.is_empty() => ciborium(&v),
        Err(ciborium::de::Error::RecursionLimitExceeded) => "limit".into(),
        _ => "reject".into(),
    }
}

fn main() {
    let read = match std::env::args().nth(1).as_deref() {
        Some("vest") => read_vest::<false>,
        Some("vest-det") => read_vest::<true>,
        Some("ciborium") => read_ciborium,
        _ => panic!("vest, vest-det or ciborium"),
    };
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("a line");
        let x: Vec<u8> = (0..line.len() / 2)
            .map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).expect("hexadecimal"))
            .collect();
        writeln!(out, "{}", read(&x)).expect("standard output");
    }
}
