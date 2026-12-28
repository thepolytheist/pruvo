//! The parser's element recognizer agrees with the spec's checker (`element_table` of
//! `pruvo_xml_spec::interp::element`, proven equal to [39] `element`) at every position of
//! hand-picked and generated texts, and at every `<` of the W3C suite's documents up to 2 KiB that
//! decode (decision 0018, section 7).

mod common;

use pruvo_xml::element::rec_element;
use pruvo_xml_spec::interp::element::element_table;

/// The recognizer at every position agrees with the checker's table of ends.
fn agree(t: &[u32]) {
    let table = element_table(t);
    for (k, ends) in table.iter().enumerate() {
        agree_with(t, k, ends);
    }
}

fn agree_with(t: &[u32], k: usize, ends: &pruvo_xml_spec::interp::wends::Ends) {
    let want: Vec<usize> = (k..=t.len()).filter(|&m| ends.get(m)).collect();
    assert!(want.len() <= 1, "several ends {want:?} at {k} in {t:02X?}");
    assert_eq!(
        rec_element(t, k).0,
        want.first().copied(),
        "element at {k} in {t:02X?}"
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
        "<a>x</a>",
        "<a>x</b>",
        "<a><b/></a>",
        "<a><b></b><c/>text&amp;<!--c--><?p x?><![CDATA[<]]></a>",
        "<a><a><a></a></a></a>",
        "<a><a></a>",
        "<a></a></a>",
        "<a>]]></a>",
        "<a>]]</a>",
        "<a><</a>",
        "<a>&</a>",
        "<a><!x></a>",
        "<a><!-- -- --></a>",
        "<a b='c'>d</a >",
        "<a>x</a",
        "<a>x<",
        "<a>\u{1}</a>",
        "text<a/>",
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
        "<a>",
        "</a>",
        "<b x='1'>",
        "</b>",
        "<c/>",
        "x",
        " ",
        "&amp;",
        "&#65;",
        "<!--c-->",
        "<?p?>",
        "<![CDATA[z]]>",
        "]]>",
        "<",
        "&",
        "</",
        ">",
        "]",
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

/// Every `<` of the W3C suite's `.xml` documents up to 2 KiB that `decl::decode` accepts, once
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
            let table = element_table(&t);
            for k in 0..t.len() {
                if t[k] == 0x3C {
                    agree_with(&t, k, &table[k]);
                }
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("element recognizer agreed with the checker on {seen} suite files");
}

/// A match is not a verdict: [39] does not compare names, and the text after it is not read.
#[test]
fn match_is_not_a_verdict() {
    assert_eq!(rec_element(&u("<a></b>tail"), 0).0, Some(7));
}
