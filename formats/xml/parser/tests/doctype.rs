//! The parser's `markupdecl` and `doctypedecl` recognizers agree with the spec's checkers
//! (`is_markupdecl` and `is_doctypedecl` of `pruvo_xml_spec::interp::dtd`) on hand-picked and
//! generated texts and on the W3C suite's documents up to 2 KiB that decode (decision 0018,
//! section 7). Both productions start with `<` and end with `>`, so the checkers are asked from
//! each `<` about every end just after a `>`; elsewhere both sides say no by the first character.

mod common;

use pruvo_xml::doctype::{rec_doctypedecl, rec_markupdecl};
use pruvo_xml_spec::interp::dtd::{is_doctypedecl, is_markupdecl};

fn ends_of(t: &[u32], k: usize, f: fn(&[u32]) -> bool, what: &str) -> Option<usize> {
    let ends: Vec<usize> = (k..t.len())
        .filter(|&x| t[x] == 0x3E && f(&t[k..x + 1]))
        .map(|x| x + 1)
        .collect();
    assert!(ends.len() <= 1, "{what}: ends {ends:?} at {k} in {t:02X?}");
    ends.first().copied()
}

fn agree_at(t: &[u32], k: usize) {
    let md = ends_of(t, k, is_markupdecl, "markupdecl");
    assert_eq!(
        rec_markupdecl(t, k, false).0,
        md,
        "markupdecl at {k} in {t:02X?}"
    );
    let dt = ends_of(t, k, is_doctypedecl, "doctypedecl");
    assert_eq!(
        rec_doctypedecl(t, k).0,
        dt,
        "doctypedecl at {k} in {t:02X?}"
    );
}

/// Every `<`, and the start of the text.
fn agree(t: &[u32]) {
    for k in 0..=t.len() {
        if k == 0 || (k < t.len() && t[k] == 0x3C) {
            agree_at(t, k);
        }
    }
}

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn hand_picked() {
    for s in [
        "",
        "<!DOCTYPE a>",
        "<!DOCTYPE a >",
        "<!DOCTYPE a SYSTEM 's'>",
        "<!DOCTYPE a PUBLIC 'p' 's' >",
        "<!DOCTYPE a []>",
        "<!DOCTYPE a [ ] >",
        "<!DOCTYPE a SYSTEM 's' [<!ELEMENT a EMPTY>]>",
        "<!DOCTYPE a [<!ELEMENT a (#PCDATA)> <!ATTLIST a b CDATA #IMPLIED> <!ENTITY e 'v'>]>",
        "<!DOCTYPE a [<!ENTITY % p 'x'> %p; <!NOTATION n SYSTEM 's'> <?pi x?> <!-- c -->]>",
        "<!DOCTYPE a [%p;%q;]>",
        "<!DOCTYPE a [<!ELEMENT a ANY>",
        "<!DOCTYPE a [<!ELEMENT a ANY>]",
        "<!DOCTYPE a [<!ELEMENT>]>",
        "<!DOCTYPE a [x]>",
        "<!DOCTYPE a SYSTEM>",
        "<!DOCTYPE aSYSTEM 's'>",
        "<!DOCTYPE a SYSTEM 's'[]>",
        "<!DOCTYPE a] >",
        "<!DOCTYPE>",
        "<!DOCTYPE a [<!-- ] -->]>",
        "<!DOCTYPE a [<!ENTITY e ']>'>]>",
        "<!ELEMENT a EMPTY>",
        "<?pi?>",
        "<!-- x -->",
        "<!ENTITY e 'v'>",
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
        "<!DOCTYPE a",
        " ",
        "SYSTEM 's'",
        "PUBLIC 'p' 's'",
        "[",
        "]",
        ">",
        "<!ELEMENT a EMPTY>",
        "<!ENTITY e 'v'>",
        "<!ATTLIST a b CDATA #IMPLIED>",
        "<!NOTATION n SYSTEM 's'>",
        "%p;",
        "<?p x?>",
        "<!--c-->",
        "x",
        "<",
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

/// Every `<!` of the W3C suite's `.xml` documents up to 2 KiB that `decl::decode` accepts, once
/// the suite has been fetched; see `common::suite_files`. Larger files and files that fail to
/// decode are skipped.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, _)), _) = pruvo_xml::decl::decode(x) {
            for k in 0..t.len() {
                if t[k..].starts_with(&[0x3C, 0x21]) || t[k..].starts_with(&[0x3C, 0x3F]) {
                    agree_at(&t, k);
                }
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("doctype recognizers agreed with the checkers on {seen} suite files");
}
