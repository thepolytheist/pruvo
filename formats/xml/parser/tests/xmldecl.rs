//! The parser's XML declaration recognizer agrees with the spec's checker (`w_xml_decl` of
//! `pruvo_xml_spec::interp::xml_decl`) at every position of hand-picked and generated texts, and at
//! every `<` of the W3C suite's documents up to 2 KiB that decode (decision 0018, section 7).

mod common;

use pruvo_xml::xmldecl::rec_xml_decl;
use pruvo_xml_spec::interp::wends::Ends;
use pruvo_xml_spec::interp::xml_decl::w_xml_decl;

/// The one end the spec's checker finds from `k`, if any; it never finds two.
fn the_end(e: &Ends, k: usize, n: usize, t: &[u32]) -> Option<usize> {
    let ends: Vec<usize> = (e.lo.max(k)..e.hi().min(n + 1))
        .filter(|&m| e.get(m))
        .collect();
    assert!(ends.len() <= 1, "XMLDecl: ends {ends:?} at {k} in {t:02X?}");
    ends.first().copied()
}

fn agree_at(t: &[u32], k: usize) {
    let want = the_end(&w_xml_decl(t, k), k, t.len(), t);
    assert_eq!(rec_xml_decl(t, k).0, want, "XMLDecl at {k} in {t:02X?}");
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
        "<?xml version='1.0'?>",
        "<?xml version='1.0'?><a/>",
        "<?xml version='1.0' encoding='UTF-8' standalone='no'?>\n<!DOCTYPE a><a/>",
        "<?xml version=\"1.0\" ?>",
        "<?xml version = '1.10' encoding = 'UTF-8' standalone = 'yes' ?>",
        "<?xml version='1.0' encoding=\"utf-16\"?>",
        "<?xml version='1.0' standalone='no'?>",
        "<?xml version='1.0' standalone='maybe'?>",
        "<?xml version='1.0'encoding='UTF-8'?>",
        "<?xml version='1.0' encoding='8bit'?>",
        "<?xml version='1.' ?>",
        "<?xml version='2.0'?>",
        "<?xml version='1.0\"?>",
        "<?xml version=1.0?>",
        "<?xml encoding='UTF-8' version='1.0'?>",
        "<?xml standalone='yes' encoding='UTF-8' version='1.0'?>",
        "<?xml version='1.0' standalone='yes' encoding='UTF-8'?>",
        "<?xml version='1.0'? >",
        "<?xml version='1.0'",
        "<?xmlversion='1.0'?>",
        "<?XML version='1.0'?>",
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
        "<?xml",
        " ",
        "version",
        "encoding",
        "standalone",
        "=",
        "'",
        "\"",
        "1.0",
        "1.",
        "UTF-8",
        "yes",
        "no",
        "?>",
        "?",
        ">",
        "x",
    ];
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    for _ in 0..3_000 {
        let n = (next(&mut state) % 12) as usize;
        let mut t = u("<?xml");
        for _ in 0..n {
            t.extend(u(pieces[(next(&mut state) >> 8) as usize % pieces.len()]));
        }
        agree(&t);
    }
}

/// Every `<` of the W3C suite's `.xml` documents up to 2 KiB that `decl::decode` accepts, once the
/// suite has been fetched; see `common::suite_files`. Larger files and files that fail to decode
/// are skipped.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, _)), _) = pruvo_xml::decl::decode(x) {
            for k in 0..t.len() {
                if t[k] == 0x3C {
                    agree_at(&t, k);
                }
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("XML declaration recognizer agreed with the checker on {seen} suite files");
}
