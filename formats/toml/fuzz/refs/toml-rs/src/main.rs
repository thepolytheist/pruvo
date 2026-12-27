//! The driver for toml-rs. The contract is in formats/toml/fuzz/README.md.

use std::fmt::Write as _;
use std::io::{BufRead, BufWriter, Write};
use toml::value::{Datetime, Offset};
use toml::{Table, Value};

fn string(s: &str, out: &mut String) {
    out.push('\'');
    for c in s.chars() {
        write!(out, "<{:X}>", c as u32).unwrap();
    }
    out.push('\'');
}

fn datetime(d: &Datetime, out: &mut String) {
    if let Some(d) = d.date {
        write!(out, "D{:04}-{:02}-{:02}", d.year, d.month, d.day).unwrap();
    }
    if let Some(t) = d.time {
        write!(
            out,
            "T{:02}:{:02}:{:02}",
            t.hour,
            t.minute,
            t.second.unwrap_or(0)
        )
        .unwrap();
        let f = format!("{:09}", t.nanosecond.unwrap_or(0));
        let f = f.trim_end_matches('0');
        if !f.is_empty() {
            write!(out, ".{f}").unwrap();
        }
    }
    match d.offset {
        Some(Offset::Z) => out.push_str("+0"),
        Some(Offset::Custom { minutes }) => write!(out, "{minutes:+}").unwrap(),
        None => {}
    }
}

fn table(t: &Table, out: &mut String) {
    let mut ms: Vec<_> = t.iter().collect();
    ms.sort_by_key(|m| m.0);
    out.push('{');
    for (k, v) in ms {
        string(k, out);
        out.push(':');
        show(v, out);
        out.push(',');
    }
    out.push('}');
}

fn show(v: &Value, out: &mut String) {
    match v {
        Value::String(s) => string(s, out),
        Value::Integer(i) => write!(out, "{i}").unwrap(),
        Value::Float(x) if x.is_nan() => out.push_str("fnan"),
        Value::Float(x) => write!(out, "f{:016X}", x.to_bits()).unwrap(),
        Value::Boolean(b) => write!(out, "{b}").unwrap(),
        Value::Datetime(d) => datetime(d, out),
        Value::Array(vs) => {
            out.push('[');
            for v in vs {
                show(v, out);
                out.push(',');
            }
            out.push(']');
        }
        Value::Table(t) => table(t, out),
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
        match std::str::from_utf8(&x)
            .ok()
            .and_then(|x| x.parse::<Table>().ok())
        {
            Some(t) => table(&t, &mut s),
            None => s.push_str("reject"),
        }
        writeln!(out, "{s}").unwrap();
    }
}
