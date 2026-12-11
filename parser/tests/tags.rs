//! The parser's tag recognizers agree with the spec's checkers (`w_attribute`, `w_stag`,
//! `w_empty_elem_tag` and `w_etag` of `pruvo_spec::interp::element`) at every position of
//! hand-picked and generated texts, and at every `<` of the W3C suite's documents (decision
//! 0018, section 7).

use pruvo_parser::tags::{rec_attribute, rec_etag, rec_tag};
use pruvo_spec::interp::element::{w_attribute, w_empty_elem_tag, w_etag, w_stag};
use pruvo_spec::interp::wends::Ends;

/// The one end the spec's checker finds from `k`, if any; it never finds two.
fn the_end(e: &Ends, k: usize, n: usize, what: &str, t: &[u32]) -> Option<usize> {
    let ends: Vec<usize> = (k..=n).filter(|&m| e.get(m)).collect();
    assert!(ends.len() <= 1, "{what}: ends {ends:?} at {k} in {t:02X?}");
    ends.first().copied()
}

fn agree_at(t: &[u32], k: usize) {
    let n = t.len();
    let attr = the_end(&w_attribute(t, k), k, n, "Attribute", t);
    assert_eq!(rec_attribute(t, k).0, attr, "Attribute at {k} in {t:02X?}");
    let stag = the_end(&w_stag(t, k), k, n, "STag", t);
    let empty = the_end(&w_empty_elem_tag(t, k), k, n, "EmptyElemTag", t);
    let want = match (stag, empty) {
        (Some(j), None) => Some((j, false)),
        (None, Some(j)) => Some((j, true)),
        (None, None) => None,
        (Some(_), Some(_)) => panic!("both tags at {k} in {t:02X?}"),
    };
    assert_eq!(rec_tag(t, k).0, want, "tag at {k} in {t:02X?}");
    let etag = the_end(&w_etag(t, k), k, n, "ETag", t);
    assert_eq!(rec_etag(t, k).0, etag, "ETag at {k} in {t:02X?}");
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
        "<a>",
        "<a/>",
        "<a >",
        "<a />",
        "<a b='c'>",
        "<a b = \"c\" d='e'/>",
        "<a b='c'd='e'>",
        "<a b='c' >",
        "<a\tb\n=\r'&amp;'/>",
        "<a b>",
        "<a b=c>",
        "<a b='<'>",
        "<a b='c' / >",
        "<a b='c'",
        "< a>",
        "<1>",
        "</a>",
        "</a >",
        "</a/>",
        "</ a>",
        "</a b>",
        "x='y'",
        "x = 'y' z",
        "x=",
        "<a:b c:d='&#x20;'>",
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
        "<", "</", ">", "/>", "/", "a", "b1", ":", " ", "\t", "=", "'", "\"", "x", "&amp;", "&",
        ";", "<a", " c='d'",
    ];
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    for _ in 0..3_000 {
        let n = (next(&mut state) % 9) as usize;
        let mut t = Vec::new();
        for _ in 0..n {
            t.extend(u(pieces[(next(&mut state) >> 8) as usize % pieces.len()]));
        }
        agree(&t);
    }
}

/// Every `<` of the W3C suite's documents up to 2 KiB, once the suite is fetched
/// (`scripts/fetch-xmlts.sh`). An absent suite skips the test; once it is there, a directory,
/// entry or file that cannot be listed, examined or read fails it.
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
                        if t[k] == 0x3C {
                            agree_at(&t, k);
                        }
                    }
                    seen += 1;
                }
            }
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("tag recognizers agreed with the checkers on {seen} suite files");
}
