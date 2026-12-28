//! Reads one file path per line on stdin and prints, per file, the outcome of the verified
//! `check_expansion` with an unlimited budget and, for a document within it, the smallest
//! depth, count and size limits it fits within (`spec_expansion_result`, decision 0006).
//! Used by `formats/xml/oracle/spike/budget_survey.py` to choose the default budget.
//!
//! Output: `path<TAB>outcome<TAB>depth<TAB>count<TAB>size<TAB>default`, the last the outcome
//! with `DEFAULT_BUDGET`, with `-` for the measures of a
//! document that is not within budget, `skip` for an encoding other than UTF-8 or UTF-16, and
//! `large` for a document over `MAX_CHARS` characters: the checker's element table is
//! quadratic in the input's length.

use pruvo_xml_spec::expansion::{Budget, DEFAULT_BUDGET, ExpansionResult};
use pruvo_xml_spec::interp::entities::check_expansion;
use pruvo_xml_spec::model::Limit;
use std::io::BufRead;

/// The longest document surveyed.
const MAX_CHARS: usize = 100_000;

fn decode(b: &[u8]) -> Option<Vec<u32>> {
    let utf16 = |be: bool| -> Option<Vec<u32>> {
        let units: Vec<u16> = b[2..]
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&c| {
                if be {
                    u16::from_be_bytes(c)
                } else {
                    u16::from_le_bytes(c)
                }
            })
            .collect();
        char::decode_utf16(units)
            .map(|r| r.ok().map(u32::from))
            .collect()
    };
    if b.starts_with(&[0xFE, 0xFF]) {
        utf16(true)
    } else if b.starts_with(&[0xFF, 0xFE]) {
        utf16(false)
    } else {
        let b = b.strip_prefix(&[0xEF, 0xBB, 0xBF]).unwrap_or(b);
        std::str::from_utf8(b)
            .ok()
            .map(|s| s.chars().map(u32::from).collect())
    }
}

fn hit(s: &[u32], l: Limit, v: u64) -> bool {
    let mut b = Budget {
        max_depth: u64::MAX,
        max_count: u64::MAX,
        max_size: u64::MAX,
    };
    match l {
        Limit::EntityExpansionDepth => b.max_depth = v,
        Limit::EntityExpansionCount => b.max_count = v,
        Limit::EntityExpansionSize => b.max_size = v,
    }
    matches!(check_expansion(s, b), ExpansionResult::ResourceLimit(_))
}

/// The smallest limit for `l` that `s` fits within.
fn least(s: &[u32], l: Limit) -> u64 {
    let lim = |l: &Limit| match l {
        Limit::EntityExpansionDepth => Limit::EntityExpansionDepth,
        Limit::EntityExpansionCount => Limit::EntityExpansionCount,
        Limit::EntityExpansionSize => Limit::EntityExpansionSize,
    };
    if !hit(s, lim(&l), 0) {
        return 0;
    }
    // Doubles up to `u64::MAX`; a document over even that reports `u64::MAX`.
    let mut hi: u64 = 1;
    while hi < u64::MAX && hit(s, lim(&l), hi) {
        hi = hi.saturating_mul(2);
    }
    let mut lo = hi / 2;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if hit(s, lim(&l), mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    hi
}

fn main() {
    for line in std::io::stdin().lock().lines() {
        let path = line.expect("utf-8 path");
        let Some(s) = std::fs::read(&path).ok().and_then(|b| decode(&b)) else {
            println!("{path}\tskip\t-\t-\t-\t-");
            continue;
        };
        if s.len() > MAX_CHARS {
            println!("{path}\tlarge\t-\t-\t-\t-");
            continue;
        }
        let max = Budget {
            max_depth: u64::MAX,
            max_count: u64::MAX,
            max_size: u64::MAX,
        };
        let dflt = match check_expansion(&s, DEFAULT_BUDGET) {
            ExpansionResult::WithinBudget => "within".to_string(),
            ExpansionResult::NotWellFormed(r) => r.id().to_string(),
            ExpansionResult::ResourceLimit(_) => "over".to_string(),
        };
        match check_expansion(&s, max) {
            ExpansionResult::WithinBudget => println!(
                "{path}\twithin\t{}\t{}\t{}\t{dflt}",
                least(&s, Limit::EntityExpansionDepth),
                least(&s, Limit::EntityExpansionCount),
                least(&s, Limit::EntityExpansionSize)
            ),
            ExpansionResult::NotWellFormed(r) => println!("{path}\t{}\t-\t-\t-\t{dflt}", r.id()),
            ExpansionResult::ResourceLimit(_) => println!("{path}\tover\t-\t-\t-\t{dflt}"),
        }
    }
}
