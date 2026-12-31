//! The driver for serde_json: `from_slice` into a `Value`. The contract is in
//! docs/parser-checks/README.md. Numbers are binary64, or as serde_json keeps their text with the
//! feature `arbitrary_precision`.

use serde_json::Value;
use std::fmt::Write as _;
use std::io::{BufRead, BufWriter, Write};

fn string(s: &str, out: &mut String) {
    out.push('\'');
    for c in s.chars() {
        write!(out, "<{:X}>", c as u32).unwrap();
    }
    out.push('\'');
}

fn show(v: &Value, out: &mut String) {
    match v {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => write!(out, "{b}").unwrap(),
        Value::Number(n) if cfg!(feature = "arbitrary_precision") => write!(out, "{n}").unwrap(),
        Value::Number(n) => write!(out, "f{:016X}", n.as_f64().unwrap().to_bits()).unwrap(),
        Value::String(s) => string(s, out),
        Value::Array(vs) => {
            out.push('[');
            for v in vs {
                show(v, out);
                out.push(',');
            }
            out.push(']');
        }
        Value::Object(ms) => {
            out.push('{');
            for (k, v) in ms {
                string(k, out);
                out.push(':');
                show(v, out);
                out.push(',');
            }
            out.push('}');
        }
    }
}

fn main() {
    let mut out = BufWriter::new(std::io::stdout().lock());
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let x: Vec<u8> = (0..line.len() / 2)
            .map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap())
            .collect();
        let mut s = String::new();
        match serde_json::from_slice::<Value>(&x) {
            Ok(v) => show(&v, &mut s),
            Err(e) if e.to_string().starts_with("recursion limit exceeded") => s.push_str("limit"),
            Err(_) => s.push_str("reject"),
        }
        writeln!(out, "{s}").unwrap();
    }
}
