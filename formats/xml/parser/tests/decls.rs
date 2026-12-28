//! The parser's declaration recognizers agree with the spec's checkers (`w_external_id` and
//! `w_entity_decl` of `pruvo_xml_spec::interp::entity_decl`, `w_notation_decl` of
//! `pruvo_xml_spec::interp::notation`) at every position of hand-picked and generated texts, and at
//! every `<`, `S` and `P` of the W3C suite's documents up to 2 KiB that decode (decision 0018,
//! section 7).

mod common;

use pruvo_xml::decls::{rec_entity_decl, rec_external_id, rec_notation_decl};
use pruvo_xml_spec::interp::entity_decl::{w_entity_decl, w_external_id};
use pruvo_xml_spec::interp::notation::w_notation_decl;
use pruvo_xml_spec::interp::wends::Ends;

/// The one end the spec's checker finds from `k`, if any; it never finds two.
fn the_end(e: &Ends, k: usize, n: usize, what: &str, t: &[u32]) -> Option<usize> {
    let ends: Vec<usize> = (e.lo.max(k)..e.hi().min(n + 1))
        .filter(|&m| e.get(m))
        .collect();
    assert!(ends.len() <= 1, "{what}: ends {ends:?} at {k} in {t:02X?}");
    ends.first().copied()
}

fn agree_at(t: &[u32], k: usize) {
    let n = t.len();
    let ext = the_end(&w_external_id(t, k), k, n, "ExternalID", t);
    assert_eq!(
        rec_external_id(t, k).0,
        ext,
        "ExternalID at {k} in {t:02X?}"
    );
    let nd = the_end(&w_notation_decl(t, k), k, n, "NotationDecl", t);
    assert_eq!(
        rec_notation_decl(t, k).0,
        nd,
        "NotationDecl at {k} in {t:02X?}"
    );
    let ed = the_end(&w_entity_decl(t, k), k, n, "EntityDecl", t);
    assert_eq!(
        rec_entity_decl(t, k, false).0,
        ed,
        "EntityDecl at {k} in {t:02X?}"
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
        "SYSTEM 'a'",
        "SYSTEM'a'",
        "SYSTEM \"a\" ",
        "PUBLIC 'p' 's'",
        "PUBLIC 'p''s'",
        "PUBLIC 'p'",
        "PUBLIC \"a'b\" 'c'",
        "PUBLIC 'a\"b' 'c'",
        "PUBLIC 'é' 's'",
        "<!NOTATION n SYSTEM 's'>",
        "<!NOTATION n SYSTEM 's' >",
        "<!NOTATION n PUBLIC 'p'>",
        "<!NOTATION n PUBLIC 'p' >",
        "<!NOTATION n PUBLIC 'p' 's'>",
        "<!NOTATION n PUBLIC 'p' 's' >",
        "<!NOTATION n PUBLIC 'p''s'>",
        "<!NOTATION n PUBLIC 'p' 's' x>",
        "<!NOTATION nSYSTEM 's'>",
        "<!NOTATION  n\tSYSTEM\n's'\r>",
        "<!NOTATION n 's'>",
        "<!ENTITY e 'v'>",
        "<!ENTITY e \"v\" >",
        "<!ENTITY e 'a&amp;b'>",
        "<!ENTITY e '<'>",
        "<!ENTITY e '%p;'>",
        "<!ENTITY e SYSTEM 's'>",
        "<!ENTITY e SYSTEM 's' NDATA n>",
        "<!ENTITY e SYSTEM 's' NDATA n >",
        "<!ENTITY e SYSTEM 's'NDATA n>",
        "<!ENTITY e SYSTEM 's' NDATAn>",
        "<!ENTITY e PUBLIC 'p' 's' NDATA n>",
        "<!ENTITY e PUBLIC 'p'>",
        "<!ENTITY % p 'v'>",
        "<!ENTITY % p SYSTEM 's'>",
        "<!ENTITY % p SYSTEM 's' NDATA n>",
        "<!ENTITY %p 'v'>",
        "<!ENTITY% p 'v'>",
        "<!ENTITY e'v'>",
        "<!ENTITY e 'v'",
        "<!ENTITY 'v'>",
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
        "<!ENTITY",
        "<!NOTATION",
        "SYSTEM",
        "PUBLIC",
        "NDATA",
        "%",
        " ",
        "\t",
        "'",
        "\"",
        "a",
        "b1",
        "'s'",
        "\"p\"",
        ">",
        "&amp;",
        "%p;",
        "<",
    ];
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    for _ in 0..3_000 {
        let n = (next(&mut state) % 10) as usize;
        let mut t = Vec::new();
        for _ in 0..n {
            t.extend(u(pieces[(next(&mut state) >> 8) as usize % pieces.len()]));
        }
        agree(&t);
    }
}

/// Every `<`, `S` and `P` of the W3C suite's `.xml` documents up to 2 KiB that `decl::decode`
/// accepts, once the suite has been fetched; see `common::suite_files`. Larger files and files
/// that fail to decode are skipped.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, _)), _) = pruvo_xml::decl::decode(x) {
            for k in 0..t.len() {
                if t[k] == 0x3C || t[k] == 0x53 || t[k] == 0x50 {
                    agree_at(&t, k);
                }
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("declaration recognizers agreed with the checkers on {seen} suite files");
}
