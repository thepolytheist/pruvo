//! The driver for saphyr in values.py. The contract is in formats/yaml/fuzz/README.md.

use saphyr::{LoadableYamlNode, Scalar, Yaml};
use std::fmt::Write as _;
use std::io::{BufRead, BufWriter, Write};

fn string(s: &str, out: &mut String) {
    out.push('\'');
    for c in s.chars() {
        write!(out, "<{:X}>", c as u32).unwrap();
    }
    out.push('\'');
}

fn show(v: &Yaml, out: &mut String) {
    match v {
        Yaml::Value(Scalar::Null) => out.push_str(" null"),
        Yaml::Value(Scalar::Boolean(b)) => write!(out, " {b}").unwrap(),
        Yaml::Value(Scalar::Integer(i)) => {
            write!(out, " int='{:016X}'", (*i as f64).to_bits()).unwrap()
        }
        Yaml::Value(Scalar::FloatingPoint(f)) => {
            write!(out, " float='{:016X}'", f.into_inner().to_bits()).unwrap()
        }
        Yaml::Value(Scalar::String(s)) => {
            out.push_str(" str=");
            string(s, out);
        }
        Yaml::Sequence(s) => {
            out.push_str(" +S");
            s.iter().for_each(|v| show(v, out));
            out.push_str(" -S");
        }
        Yaml::Mapping(m) => {
            out.push_str(" +M");
            for (a, b) in m {
                show(a, out);
                show(b, out);
            }
            out.push_str(" -M");
        }
        Yaml::Tagged(t, v) => {
            out.push_str(" !");
            string(&format!("{}{}", t.handle, t.suffix), out);
            show(v, out);
        }
        _ => out.push_str(" bad"),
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
        match Yaml::load_from_str(&String::from_utf8(x).unwrap()) {
            Ok(docs) => {
                docs.iter().for_each(|d| show(d, &mut s));
                s.push_str(" ok");
            }
            Err(_) => s.push_str("reject"),
        }
        writeln!(out, "{s}").unwrap();
    }
}
