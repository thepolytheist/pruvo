//! The parser's `Misc*` run agrees with the spec's checker (`w_misc` of
//! `pruvo_xml_spec::interp::xml_decl`) at every position of hand-picked and generated texts, and at
//! every position of the W3C suite's documents up to 2 KiB that decode (decision 0018, section 7):
//! the positions reachable from the start by `Misc` pieces end where the run ends, and no `Misc`
//! starts there.

mod common;

use pruvo_xml::prolog::rec_misc_run;
use pruvo_xml_spec::interp::xml_decl::w_misc;

fn agree_at(t: &[u32], k: usize) {
    let n = t.len();
    let mut reach = vec![false; n + 1];
    reach[k] = true;
    for p in k..=n {
        if !reach[p] {
            continue;
        }
        let e = w_misc(t, p);
        let ends: Vec<usize> = (e.lo.max(p + 1)..e.hi().min(n + 1))
            .filter(|&x| e.get(x))
            .collect();
        for x in ends {
            reach[x] = true;
        }
    }
    let last = (k..=n).rev().find(|&p| reach[p]).unwrap_or(k);
    let m = rec_misc_run(t, k).0;
    assert_eq!(m, last, "Misc* run at {k} in {t:02X?}");
    let e = w_misc(t, m);
    assert!(
        !(e.lo.max(m)..e.hi().min(n + 1)).any(|x| e.get(x)),
        "a Misc starts where the run ends, at {m} in {t:02X?}"
    );
}

fn agree(t: &[u32]) {
    for k in 0..=t.len() {
        agree_at(t, k);
    }
}

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn hand_picked() {
    for s in [
        "",
        " ",
        "  <!-- c -->  <?p x?> <a/>",
        "<?xml version='1.0'?>",
        "<?xmlx ok?>",
        "<!-- c --x--> <a/>",
        "<!--",
        "<?",
        "<!DOCTYPE a>",
        "\t\r\n<?p?>\n",
    ] {
        agree(&u(s));
    }
}

/// A small deterministic generator (xorshift), so the test needs no dependency.
fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

#[test]
fn generated() {
    let pieces: &[&str] = &[
        " ",
        "\n",
        "<!--",
        "-->",
        "--",
        "<?",
        "?>",
        "p",
        "xml",
        "<a>",
        "<!DOCTYPE",
        "x",
    ];
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    for _ in 0..2_000 {
        let n = (next(&mut state) % 10) as usize;
        let mut t = Vec::new();
        for _ in 0..n {
            t.extend(u(pieces[(next(&mut state) >> 8) as usize % pieces.len()]));
        }
        agree(&t);
    }
}

/// The start of each of the W3C suite's `.xml` documents up to 2 KiB that `decl::decode` accepts,
/// and every `>` in it (where a run of `Misc` may begin), once the suite has been fetched; see
/// `common::suite_files`.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, _)), _) = pruvo_xml::decl::decode(x) {
            agree_at(&t, 0);
            for k in 0..t.len() {
                if t[k] == 0x3E {
                    agree_at(&t, k + 1);
                }
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("Misc run agreed with the checker on {seen} suite files");
}
