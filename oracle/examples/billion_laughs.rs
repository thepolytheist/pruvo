//! Benchmark of entity-expansion attacks against the verified `check_expansion` with
//! `DEFAULT_BUDGET` (plan §6.2 T4, decision 0006): each must return `ResourceLimit`, in time
//! that depends on the input, not on its expansion (which reaches 10^10 characters here).
//! Prints one line per input: the family, its parameters, the input length, the outcome and
//! the time, then a baseline without entities. The reference checker's grammar tables are
//! quadratic in the input's length, so
//! the inputs are kept to a few thousand characters; speed is the parser's job (T4b).
//!
//! Usage: `cargo run --release -p pruvo-oracle --example billion_laughs`

use pruvo_spec::expansion::{DEFAULT_BUDGET, ExpansionResult};
use pruvo_spec::interp::entities::check_expansion;
use pruvo_spec::model::Limit;
use std::time::Instant;

/// Nested laughs: `levels` entities, each referencing the previous one `width` times.
fn laughs(levels: usize, width: usize) -> String {
    let mut d = String::from("<!DOCTYPE d [<!ENTITY l0 'lol'>");
    for i in 1..levels {
        d.push_str(&format!(
            "<!ENTITY l{i} '{}'>",
            format!("&l{};", i - 1).repeat(width)
        ));
    }
    d.push_str(&format!("]><d>&l{};</d>", levels - 1));
    d
}

/// Quadratic blowup, nested once to keep the input short: an entity of `len` characters,
/// another referencing it `len` times, and the document referencing that one `refs` times.
fn quadratic(len: usize, refs: usize) -> String {
    format!(
        "<!DOCTYPE d [<!ENTITY a '{}'><!ENTITY b '{}'>]><d>{}</d>",
        "x".repeat(len),
        "&a;".repeat(len),
        "&b;".repeat(refs)
    )
}

/// Many entities, each referencing the next twice: a wide subset with deep doubling.
fn chain(n: usize) -> String {
    let mut d = String::from("<!DOCTYPE d [");
    for i in 0..n {
        let body = if i + 1 < n {
            format!("&e{};&e{};", i + 1, i + 1)
        } else {
            "x".to_string()
        };
        d.push_str(&format!("<!ENTITY e{i} '{body}'>"));
    }
    d.push_str("]><d>&e0;</d>");
    d
}

/// A baseline without entities, of about `len` characters.
fn plain(len: usize) -> String {
    format!("<d>{}</d>", "x".repeat(len))
}

fn run(family: &str, params: &str, doc: &str) -> bool {
    let s: Vec<u32> = doc.chars().map(u32::from).collect();
    let t = Instant::now();
    let r = check_expansion(&s, DEFAULT_BUDGET);
    let ms = t.elapsed().as_secs_f64() * 1000.0;
    let (name, limited) = match r {
        ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth) => ("depth", true),
        ExpansionResult::ResourceLimit(Limit::EntityExpansionCount) => ("count", true),
        ExpansionResult::ResourceLimit(Limit::EntityExpansionSize) => ("size", true),
        ExpansionResult::WithinBudget => ("within", false),
        ExpansionResult::NotWellFormed(_) => ("not-wf", false),
    };
    println!(
        "{family:10} {params:16} {:>8} chars  {name:7} {ms:10.1} ms",
        s.len()
    );
    limited
}

fn main() {
    let mut all = true;
    for (levels, width) in [(10, 10), (20, 10), (40, 10), (10, 100), (65, 2), (200, 2)] {
        all &= run(
            "laughs",
            &format!("{levels}x{width}"),
            &laughs(levels, width),
        );
    }
    for (len, refs) in [(1_000, 11), (500, 41), (2_000, 3)] {
        all &= run("quadratic", &format!("{len}x{refs}"), &quadratic(len, refs));
    }
    for n in [20, 40, 80] {
        all &= run("chain", &format!("{n}"), &chain(n));
    }
    assert!(all, "every attack must return ResourceLimit");
    // The same lengths without entities: the time is the input's, not the expansion's.
    for len in [500, 2_000, 5_500, 8_000] {
        let s: Vec<u32> = plain(len).chars().map(u32::from).collect();
        let t = Instant::now();
        let r = check_expansion(&s, DEFAULT_BUDGET);
        let ms = t.elapsed().as_secs_f64() * 1000.0;
        assert!(matches!(r, ExpansionResult::WithinBudget));
        println!(
            "{:10} {:16} {:>8} chars  {:7} {ms:10.1} ms",
            "baseline",
            "no entities",
            s.len(),
            "within"
        );
    }
}
