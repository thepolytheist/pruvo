//! The benchmark's verified-parse figure (decision 0026, item 1): `entry::parse_checked` alone,
//! with the default budget, timed as `formats/xml/bench/readmem.c` times `xmlReadMemory` (two warm-up runs,
//! then at least 30 runs and a second). Prints `LABEL\tRUN\tNANOSECONDS` per run.
//!
//! `cargo run --release -p pruvo-xml-ffi-core --example bench_parse -- LABEL FILE...`

use pruvo_xml_ffi_core::entry::parse_checked;
use pruvo_xml_spec::expansion::DEFAULT_BUDGET;
use pruvo_xml_spec::interp::outcome::OutcomeX;
use std::time::{Duration, Instant};

/// The allocator of `libpruvo_xml_ffi`, so this figure is its parse (decision 0030).
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn run(docs: &[Vec<u8>]) -> bool {
    docs.iter()
        .all(|d| matches!(parse_checked(d, DEFAULT_BUDGET), Ok(OutcomeX::Accepted(_))))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some((label, files)) = args.split_first().filter(|(_, f)| !f.is_empty()) else {
        eprintln!("usage: bench_parse LABEL FILE...");
        std::process::exit(2);
    };
    let docs: Vec<Vec<u8>> = files
        .iter()
        .map(|f| std::fs::read(f).unwrap_or_else(|e| panic!("{f}: {e}")))
        .collect();
    for _ in 0..2 {
        if !run(&docs) {
            eprintln!("{label}: a document was not accepted");
            std::process::exit(1);
        }
    }
    let mut total = Duration::ZERO;
    let mut r = 0;
    while r < 30 || total < Duration::from_secs(1) {
        let t0 = Instant::now();
        let ok = run(&docs);
        let t = t0.elapsed();
        if !ok {
            eprintln!("{label}: a document was not accepted in run {r}");
            std::process::exit(1);
        }
        total += t;
        println!("{label}\t{r}\t{}", t.as_nanos());
        r += 1;
    }
}
