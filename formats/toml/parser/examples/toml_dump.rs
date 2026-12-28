//! The verified parser's driver for differential fuzzing (`formats/toml/fuzz/README.md`): one text per
//! line in, in hex; one line out: `reject`, a space and the rule, or the value, a space and `ok`.

use pruvo_toml::parse::parse;
use pruvo_toml::result::{DateTimeX, DateX, OffsetX, OutcomeX, ScalarX, TimeX, ValueX};
use std::fmt::Write as _;
use std::io::{BufRead, BufWriter, Write};

/// Deeper than any text the fuzzer makes nests.
const MAX_DEPTH: usize = 1000;

fn text(c: &[u32]) -> String {
    c.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

fn string(s: &[u32], out: &mut String) {
    out.push('\'');
    for c in s {
        write!(out, "<{c:X}>").unwrap();
    }
    out.push('\'');
}

/// The integer in decimal, whatever its size.
fn integer(t: &[u32]) -> String {
    let t = text(t).replace('_', "");
    let (minus, t) = match t.strip_prefix('-') {
        Some(t) => ("-", t),
        None => ("", t.strip_prefix('+').unwrap_or(&t)),
    };
    let (radix, digits) = match t.get(..2) {
        Some("0x") => (16, &t[2..]),
        Some("0o") => (8, &t[2..]),
        Some("0b") => (2, &t[2..]),
        _ => (10, t),
    };
    // Decimal digits, the last first.
    let mut n: Vec<u32> = vec![0];
    for d in digits.chars() {
        let mut carry = d.to_digit(radix).unwrap();
        for x in &mut n {
            let v = *x * radix + carry;
            *x = v % 10;
            carry = v / 10;
        }
        while carry > 0 {
            n.push(carry % 10);
            carry /= 10;
        }
    }
    while n.len() > 1 && n.last() == Some(&0) {
        n.pop();
    }
    let digits: String = n.iter().rev().map(|d| d.to_string()).collect();
    if digits == "0" {
        digits
    } else {
        format!("{minus}{digits}")
    }
}

/// The nearest binary64 to the float, by its bits.
fn float(t: &[u32], out: &mut String) {
    let x: f64 = text(t).replace('_', "").parse().unwrap();
    if x.is_nan() {
        out.push_str("fnan");
    } else {
        write!(out, "f{:016X}", x.to_bits()).unwrap();
    }
}

fn date(d: &DateX, out: &mut String) {
    write!(out, "D{:04}-{:02}-{:02}", d.year, d.month, d.day).unwrap();
}

/// Every digit of the fraction but the zeros that end it.
fn time(t: &TimeX, out: &mut String) {
    write!(out, "T{:02}:{:02}:{:02}", t.hour, t.minute, t.second).unwrap();
    let f = text(&t.fraction);
    let f = f.trim_end_matches('0');
    if !f.is_empty() {
        write!(out, ".{f}").unwrap();
    }
}

/// The offset in minutes.
fn offset(o: &OffsetX) -> i32 {
    match o {
        OffsetX::Z => 0,
        OffsetX::Number {
            negative,
            hour,
            minute,
        } => {
            let m = i32::from(*hour) * 60 + i32::from(*minute);
            if *negative { -m } else { m }
        }
    }
}

fn scalar(x: &ScalarX, out: &mut String) {
    match x {
        ScalarX::String(c) => string(c, out),
        ScalarX::Integer(t) => out.push_str(&integer(t)),
        ScalarX::Float(t) => float(t, out),
        ScalarX::Boolean(b) => out.push_str(if *b { "true" } else { "false" }),
        ScalarX::DateTime(d) => match d {
            DateTimeX::Offset(d, t, o) => {
                date(d, out);
                time(t, out);
                write!(out, "{:+}", offset(o)).unwrap();
            }
            DateTimeX::Local(d, t) => {
                date(d, out);
                time(t, out);
            }
            DateTimeX::Date(d) => date(d, out),
            DateTimeX::Time(t) => time(t, out),
        },
    }
}

/// A table's members are sorted by name, because not every parser keeps their order.
fn show(v: &ValueX, out: &mut String) {
    match v {
        ValueX::Scalar(x) => scalar(x, out),
        ValueX::Array(vs) => {
            out.push('[');
            for v in vs {
                show(v, out);
                out.push(',');
            }
            out.push(']');
        }
        ValueX::Table(ms) => {
            let mut ms: Vec<_> = ms.iter().collect();
            ms.sort_by(|a, b| a.name.cmp(&b.name));
            out.push('{');
            for m in ms {
                string(&m.name, out);
                out.push(':');
                show(&m.value, out);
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
        match parse(&x, MAX_DEPTH).0 {
            OutcomeX::Accepted(v) => {
                show(&v, &mut s);
                s.push_str(" ok");
            }
            OutcomeX::NotToml(rule) => write!(s, "reject {}", rule.id()).unwrap(),
            OutcomeX::ResourceLimit(limit) => write!(s, "limit {}", limit.id()).unwrap(),
        }
        writeln!(out, "{s}").unwrap();
    }
}
