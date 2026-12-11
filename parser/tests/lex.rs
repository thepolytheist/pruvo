//! The parser's leaf recognizers agree with the spec's checkers (the `w_*` ends functions of
//! `pruvo_spec::interp`, proven equal to the same productions), at every position of hand-picked
//! texts, of generated ones and of the W3C suite's documents (decision 0018, section 7).

use pruvo_parser::lex::{
    rec_att_value, rec_cd_sect, rec_char_data, rec_comment, rec_entity_value, rec_name,
    rec_pe_reference, rec_pi, rec_pubid_literal, rec_reference, rec_s, rec_system_literal,
};
use pruvo_spec::interp::cdata::w_cd_sect;
use pruvo_spec::interp::chardata::w_char_data;
use pruvo_spec::interp::comment::w_comment;
use pruvo_spec::interp::common::{
    w_att_value, w_entity_value, w_pubid_literal, w_s, w_system_literal,
};
use pruvo_spec::interp::names::w_name;
use pruvo_spec::interp::pi::w_pi;
use pruvo_spec::interp::references::{w_pe_reference, w_reference};
use pruvo_spec::interp::wends::Ends;

/// The ends the spec's checker finds from `k`.
fn ends(e: &Ends, k: usize, n: usize) -> Vec<usize> {
    (k..=n).filter(|&m| e.get(m)).collect()
}

/// A recognizer with one end agrees with the checker's set of ends: it is that end, or there is
/// none.
fn one(name: &str, t: &[u32], k: usize, got: Option<usize>, e: &Ends) {
    let want = ends(e, k, t.len());
    assert!(
        want.len() <= 1,
        "{name}: several ends {want:?} at {k} in {t:02X?}"
    );
    assert_eq!(got, want.first().copied(), "{name} at {k} in {t:02X?}");
}

/// A run recognizer returns the longest of the checker's ends.
fn longest(name: &str, t: &[u32], k: usize, got: Option<usize>, e: &Ends) {
    let want = ends(e, k, t.len());
    assert_eq!(got, want.last().copied(), "{name} at {k} in {t:02X?}");
}

fn agree_at(t: &[u32], k: usize) {
    longest("S", t, k, rec_s(t, k).0, &w_s(t, k));
    longest("Name", t, k, rec_name(t, k).0, &w_name(t, k));
    one("Comment", t, k, rec_comment(t, k).0, &w_comment(t, k));
    one("PI", t, k, rec_pi(t, k).0, &w_pi(t, k));
    one("CDSect", t, k, rec_cd_sect(t, k).0, &w_cd_sect(t, k));
    one("Reference", t, k, rec_reference(t, k).0, &w_reference(t, k));
    let pe = rec_pe_reference(t, k).0;
    one("PEReference", t, k, pe, &w_pe_reference(t, k));
    one("AttValue", t, k, rec_att_value(t, k).0, &w_att_value(t, k));
    one(
        "EntityValue",
        t,
        k,
        rec_entity_value(t, k).0,
        &w_entity_value(t, k),
    );
    let sl = rec_system_literal(t, k).0;
    one("SystemLiteral", t, k, sl, &w_system_literal(t, k));
    let pl = rec_pubid_literal(t, k).0;
    one("PubidLiteral", t, k, pl, &w_pubid_literal(t, k));
}

/// Character data is used up to the next markup: the recognizer gives the longest run when it
/// is character data, and nothing when that run holds `]]>`.
fn char_data(t: &[u32], k: usize) {
    let mut m = k;
    while m < t.len() && t[m] != 0x3C && t[m] != 0x26 && pruvo_spec::interp::chars::is_char(t[m]) {
        m += 1;
    }
    let e = w_char_data(t, k);
    let want = if e.get(m) { Some(m) } else { None };
    assert_eq!(rec_char_data(t, k).0, want, "CharData at {k} in {t:02X?}");
}

fn agree(t: &[u32]) {
    for k in 0..=t.len() {
        agree_at(t, k);
        char_data(t, k);
    }
}

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn hand_picked() {
    for s in [
        "",
        " \t\r\n x",
        "a:b-c.d_e1 f",
        "<!---->",
        "<!-- a - b -->",
        "<!-- a -- b -->",
        "<!-- a --->",
        "<!--->",
        "<!-- open",
        "<?pi?>",
        "<?pi data ?>",
        "<?pi??>",
        "<?pi ??>",
        "<?xml version='1.0'?>",
        "<?XmL x?>",
        "<?xml-stylesheet a?>",
        "<? x?>",
        "<?pi",
        "<![CDATA[]]>",
        "<![CDATA[ a ] ]] ]]]>",
        "<![CDATA[x]]]]>",
        "<![CDATA[ open",
        "&amp;",
        "&#38;",
        "&#x26;",
        "&#xG;",
        "&#;",
        "&a b;",
        "&;",
        "&amp",
        "%pe;",
        "%;",
        "%a%b;",
        "a ]] > b<",
        "a ]]> b",
        "x]]",
        "\"a&amp;b\"",
        "'a\"b'",
        "\"a<b\"",
        "\"a&b\"",
        "\"open",
        "\"%p;&e;\"",
        "'&#38;'",
        "\"-//W3C//DTD X 1.0//EN\"",
        "'it\"s'",
        "'a'b'",
    ] {
        agree(&u(s));
    }
    // Characters that are not `Char`s.
    agree(&[0x3C, 0x21, 0x2D, 0x2D, 0x01, 0x2D, 0x2D, 0x3E]);
    agree(&[0x3C, 0x3F, 0x61, 0x20, 0xFFFE, 0x3F, 0x3E]);
    agree(&[
        0x3C, 0x21, 0x5B, 0x43, 0x44, 0x41, 0x54, 0x41, 0x5B, 0x0, 0x5D, 0x5D, 0x3E,
    ]);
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
        "<!--",
        "-->",
        "-",
        "<?",
        "?>",
        "?",
        "<![CDATA[",
        "]]>",
        "]",
        ">",
        "&",
        "&#",
        "&#x",
        ";",
        "%",
        "a",
        "x",
        "m",
        "l",
        "X",
        "1",
        "F",
        " ",
        "\t",
        "<",
        "#",
        "\"",
        "'",
    ];
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    for _ in 0..3_000 {
        let n = (next(&mut state) % 10) as usize;
        let mut t = Vec::new();
        for _ in 0..n {
            let p = pieces[(next(&mut state) >> 8) as usize % pieces.len()];
            t.extend(u(p));
        }
        if next(&mut state).is_multiple_of(8) && !t.is_empty() {
            let i = (next(&mut state) >> 8) as usize % t.len();
            t[i] = [0x0, 0xFFFE, 0x1F600, 0x85][(next(&mut state) >> 4) as usize % 4];
        }
        agree(&t);
    }
}

/// Every position where a markup token can start in the W3C suite's documents (once fetched,
/// `scripts/fetch-xmlts.sh`); documents over 2 KiB are skipped to keep the checker's side cheap.
#[test]
fn w3c_suite() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../oracle/xmlts");
    match std::fs::metadata(&root) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("W3C suite not fetched; skipped");
            return;
        }
        Err(e) => panic!("stat {}: {e}", root.display()),
        Ok(_) => {}
    }
    let mut stack = vec![root];
    let mut seen = 0;
    while let Some(dir) = stack.pop() {
        let entries =
            std::fs::read_dir(&dir).unwrap_or_else(|e| panic!("read {}: {e}", dir.display()));
        for e in entries {
            let p = e
                .unwrap_or_else(|e| panic!("entry of {}: {e}", dir.display()))
                .path();
            let meta =
                std::fs::metadata(&p).unwrap_or_else(|e| panic!("stat {}: {e}", p.display()));
            if meta.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "xml") && meta.len() <= 2048 {
                let x = std::fs::read(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()));
                if let (Ok(t), _) = pruvo_parser::decl::decode(&x) {
                    for k in 0..t.len() {
                        if matches!(t[k], 0x3C | 0x26 | 0x25 | 0x22 | 0x27) {
                            agree_at(&t, k);
                        }
                        if t[k] == 0x3E {
                            char_data(&t, k + 1);
                        }
                    }
                    seen += 1;
                }
            }
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("leaf recognizers agreed with the checkers on {seen} suite files");
}
