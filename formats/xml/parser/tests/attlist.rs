//! The parser's attribute-list recognizers agree with the spec's checkers (`w_default_decl`,
//! `w_enumeration`, `w_notation_type`, `w_att_def` and `w_attlist_decl` of
//! `pruvo_xml_spec::interp::attlist`) at every position of hand-picked and generated texts, and at
//! every `<`, `(`, `#`, `N` and white space of the W3C suite's documents up to 2 KiB that decode
//! (decision 0018, section 7).

mod common;

use pruvo_xml::attlist::{
    rec_att_def, rec_attlist_decl, rec_default_decl, rec_notation_type, rec_paren_list,
};
use pruvo_xml_spec::interp::attlist::{
    w_att_def, w_attlist_decl, w_default_decl, w_enumeration, w_notation_type,
};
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
    let dd = the_end(&w_default_decl(t, k), k, n, "DefaultDecl", t);
    assert_eq!(
        rec_default_decl(t, k).0,
        dd,
        "DefaultDecl at {k} in {t:02X?}"
    );
    let en = the_end(&w_enumeration(t, k), k, n, "Enumeration", t);
    assert_eq!(
        rec_paren_list(t, k, false).0,
        en,
        "Enumeration at {k} in {t:02X?}"
    );
    let nt = the_end(&w_notation_type(t, k), k, n, "NotationType", t);
    assert_eq!(
        rec_notation_type(t, k).0,
        nt,
        "NotationType at {k} in {t:02X?}"
    );
    let ad = the_end(&w_att_def(t, k), k, n, "AttDef", t);
    assert_eq!(rec_att_def(t, k).0, ad, "AttDef at {k} in {t:02X?}");
    let al = the_end(&w_attlist_decl(t, k), k, n, "AttlistDecl", t);
    assert_eq!(
        rec_attlist_decl(t, k).0,
        al,
        "AttlistDecl at {k} in {t:02X?}"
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
        "<!ATTLIST a>",
        "<!ATTLIST a >",
        "<!ATTLIST a b CDATA #IMPLIED>",
        "<!ATTLIST a b CDATA #REQUIRED >",
        "<!ATTLIST a b CDATA 'x'>",
        "<!ATTLIST a b CDATA #FIXED 'x'>",
        "<!ATTLIST a b CDATA #FIXED'x'>",
        "<!ATTLIST a b ID #IMPLIED c IDREF #IMPLIED d IDREFS #IMPLIED>",
        "<!ATTLIST a b ENTITY #IMPLIED c ENTITIES #IMPLIED>",
        "<!ATTLIST a b NMTOKEN #IMPLIED c NMTOKENS #IMPLIED>",
        "<!ATTLIST a b IDS #IMPLIED>",
        "<!ATTLIST a b (x|y|z) 'x'>",
        "<!ATTLIST a b ( x | y ) #IMPLIED>",
        "<!ATTLIST a b (1|-.) #IMPLIED>",
        "<!ATTLIST a b () #IMPLIED>",
        "<!ATTLIST a b (x|) #IMPLIED>",
        "<!ATTLIST a b (x y) #IMPLIED>",
        "<!ATTLIST a b NOTATION (n|m) #IMPLIED>",
        "<!ATTLIST a b NOTATION(n) #IMPLIED>",
        "<!ATTLIST a b NOTATION (1) #IMPLIED>",
        "<!ATTLIST a b CDATA#IMPLIED>",
        "<!ATTLIST a bCDATA #IMPLIED>",
        "<!ATTLIST ab CDATA #IMPLIED>",
        "<!ATTLIST a b CDATA #IMPLIED c CDATA 'v'>",
        "<!ATTLIST a b CDATA #IMPLIEDc CDATA 'v'>",
        "<!ATTLIST a b CDATA #REQ>",
        "<!ATTLIST a b cdata #IMPLIED>",
        "<!ATTLIST a b CDATA '<'>",
        "<!ATTLIST a b CDATA 'a&amp;b'>",
        "<!ATTLIST a b CDATA #IMPLIED",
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
        "<!ATTLIST",
        " a",
        " b1",
        " ",
        "\t",
        "CDATA",
        "ID",
        "IDREFS",
        "NOTATION",
        "NMTOKEN",
        "(",
        ")",
        "|",
        "x",
        "#IMPLIED",
        "#REQUIRED",
        "#FIXED",
        "'v'",
        "\"w\"",
        ">",
        "1",
    ];
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    for _ in 0..3_000 {
        let n = (next(&mut state) % 12) as usize;
        let mut t = Vec::new();
        for _ in 0..n {
            t.extend(u(pieces[(next(&mut state) >> 8) as usize % pieces.len()]));
        }
        agree(&t);
    }
}

/// Every `<`, `(`, `#`, `N` and white space of the W3C suite's `.xml` documents up to 2 KiB that
/// `decl::decode` accepts, once the suite has been fetched; see `common::suite_files`. Larger files
/// and files that fail to decode are skipped.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, _)), _) = pruvo_xml::decl::decode(x) {
            for k in 0..t.len() {
                if matches!(t[k], 0x3C | 0x28 | 0x23 | 0x4E | 0x20 | 0x9 | 0xA | 0xD) {
                    agree_at(&t, k);
                }
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("attribute-list recognizers agreed with the checkers on {seen} suite files");
}
