//! The parser's document recognizer agrees with the spec's checker (`is_document` of
//! `pruvo_spec::interp::document`) on hand-picked and generated texts and on every W3C suite
//! document up to 2 KiB that decodes, after line-end normalization (decision 0018, section 7), and,
//! with `--ignored`, on the local mutation corpus.

mod common;

use pruvo_parser::document::rec_document;
use pruvo_spec::interp::document::is_document;

fn agree(t: &[u32]) {
    assert_eq!(
        rec_document(t).0.is_some(),
        is_document(t),
        "document {t:02X?}"
    );
}

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn hand_picked() {
    for s in [
        "",
        "<a/>",
        "<a></a>",
        " <a/> ",
        "<a/><b/>",
        "<?xml version='1.0'?><a/>",
        "<?xml version='1.0'?>\n<!-- c --><?p x?>\n<a/>\n<!-- d -->",
        "<?xml version='1.0'?><!DOCTYPE a><a/>",
        "<?xml version='1.0' encoding='UTF-8'?>\n<!DOCTYPE a [<!ELEMENT a EMPTY>]>\n<a/>",
        "<!DOCTYPE a SYSTEM 's'><a/>",
        "<!DOCTYPE a><!DOCTYPE a><a/>",
        "<a/><!DOCTYPE a>",
        "<?xml version='1.0'?><?xml version='1.0'?><a/>",
        " <?xml version='1.0'?><a/>",
        "<?xmlfoo bar?><a/>",
        "<?xml-stylesheet href='x'?><a/>",
        "<?xml version='1.0'?>",
        "<!-- c -->",
        "<a/>x",
        "<a/><!--",
        "<a>text &amp; <b/> <![CDATA[x]]></a>",
        "<a></b>",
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
        "<?xml version='1.0'?>",
        " ",
        "\n",
        "<!-- c -->",
        "<?p x?>",
        "<!DOCTYPE a>",
        "<!DOCTYPE a [<!ELEMENT a EMPTY>]>",
        "<a/>",
        "<a>",
        "</a>",
        "x",
        "<",
    ];
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    for _ in 0..3_000 {
        let n = (next(&mut state) % 8) as usize;
        let mut t = Vec::new();
        for _ in 0..n {
            t.extend(u(pieces[(next(&mut state) >> 8) as usize % pieces.len()]));
        }
        agree(&t);
    }
}

/// Every W3C suite `.xml` document up to 2 KiB that `decl::decode` accepts, after line-end
/// normalization, once the suite has been fetched; see `common::suite_files`.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    let mut yes = 0;
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(x) {
            let (n, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            agree(&n);
            if rec_document(&n).0.is_some() {
                yes += 1;
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!(
        "document recognizer agreed with the checker on {seen} suite files ({yes} match [1])"
    );
}

/// Every mutation-corpus input up to 2 KiB that `decl::decode` accepts, after line-end
/// normalization (decision 0018: each stage is also tested on the mutation corpus). The corpus is
/// local, so this runs only with `--ignored`; see `common::corpus_files`.
#[test]
#[ignore = "needs the local mutation corpus (formats/xml/fuzz/mutation/corpus/bytes)"]
fn mutation_corpus() {
    let Some(files) = common::corpus_files(2048) else {
        return;
    };
    let mut seen = 0;
    let mut yes = 0;
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(x) {
            let (n, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            agree(&n);
            if rec_document(&n).0.is_some() {
                yes += 1;
            }
            seen += 1;
        }
    }
    eprintln!(
        "document recognizer agreed with the checker on {seen} corpus inputs ({yes} match [1])"
    );
}
