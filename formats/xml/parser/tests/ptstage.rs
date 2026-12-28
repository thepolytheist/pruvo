//! The tree stage (`ptstage::tree_x`) after the cascade (`cascade::upto_limits_x`) passes a
//! document: the events of the tree it returns are those of the spec's end-to-end tree builder
//! (`interp::treefuel::doc_tree_full`). On hand-picked documents with entities and default values,
//! and on the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_xml::cascade::upto_limits_x;
use pruvo_xml::ptstage::tree_x;
use pruvo_xml_spec::expansion::Budget;
use pruvo_xml_spec::interp::build::EventX;
use pruvo_xml_spec::interp::treefuel::doc_tree_full;
use vstd::prelude::Ghost;

const BUDGET: Budget = Budget {
    max_depth: 64,
    max_count: 100_000,
    max_size: 10_000_000,
};

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn s(v: &[u32]) -> String {
    v.iter()
        .map(|&c| char::from_u32(c).unwrap_or('?'))
        .collect()
}

/// An event's fields, for comparison: its kind, its name or target or text, its attributes (name,
/// value, specified) and a PI's content.
type Key = (u8, Vec<u32>, Vec<(Vec<u32>, Vec<u32>, bool)>, Vec<u32>);

fn key(e: &EventX) -> Key {
    match e {
        EventX::Start(n, a) => (
            0,
            n.clone(),
            a.iter()
                .map(|(an, av, sp)| (an.clone(), av.clone(), *sp))
                .collect(),
            Vec::new(),
        ),
        EventX::End => (1, Vec::new(), Vec::new(), Vec::new()),
        EventX::Text(x) => (2, x.clone(), Vec::new(), Vec::new()),
        EventX::Comment(x) => (3, x.clone(), Vec::new(), Vec::new()),
        EventX::Pi(tg, c) => (4, tg.clone(), Vec::new(), c.clone()),
    }
}

/// The events, written out for messages: attributes with `*` when defaulted.
fn show(evs: &[EventX]) -> Vec<String> {
    evs.iter()
        .map(|e| match e {
            EventX::Start(n, a) => {
                let atts: String = a
                    .iter()
                    .map(|(an, av, sp)| {
                        format!(" {}={}{}", s(an), s(av), if *sp { "" } else { "*" })
                    })
                    .collect();
                format!("<{}{}>", s(n), atts)
            }
            EventX::End => "</>".to_string(),
            EventX::Text(x) => format!("T:{}", s(x)),
            EventX::Comment(x) => format!("C:{}", s(x)),
            EventX::Pi(tg, c) => format!("P:{}:{}", s(tg), s(c)),
        })
        .collect()
}

/// Runs the cascade and, when it passes the document, the tree stage, checking the tree against the
/// spec's builder; whether the stage ran.
fn agree(t: &[u32]) -> bool {
    let (up, _) = upto_limits_x(t, BUDGET, Ghost::assume_new());
    if up.stop.is_some() {
        return false;
    }
    let (Some(sk), Some(x)) = (up.skel, up.st) else {
        panic!("the cascade passed a document without its state");
    };
    let (w, _, _, _, _) = tree_x(t, &sk, BUDGET, x, Ghost::assume_new());
    let (got, _) = w.out.expect("the tree stage found no tree");
    let want = doc_tree_full(t).expect("the spec's builder found no tree");
    let same =
        got.len() == want.len() && got.iter().zip(want.iter()).all(|(a, b)| key(a) == key(b));
    assert!(
        same,
        "document {}: the tree stage gives {:?}, the spec's builder {:?}",
        s(t),
        show(&got),
        show(&want)
    );
    true
}

#[test]
fn hand_picked() {
    let cases = [
        "<r/>",
        "<r>a&amp;b&#65;<![CDATA[c]]><!--x--><?p d?></r>",
        "<!DOCTYPE r [<!ENTITY e 'x<s>y</s>z'>]><r>1&e;2&e;3</r>",
        "<!DOCTYPE r [<!ENTITY e '&f;&f;'><!ENTITY f '<a/>'>]><r>&e;</r>",
        "<!DOCTYPE r [<!ATTLIST a v CDATA 'd' w NMTOKEN ' x '>]><r><a/><a v='s'/><a w=' y  z '/></r>",
        "<!DOCTYPE r [<!ENTITY e 'q'><!ATTLIST a v CDATA '&e;&e;'>]><r><a/></r>",
        "<!DOCTYPE r [<!ENTITY e '<a/>'><!ATTLIST a v CDATA 'k'>]><r>&e;</r>",
        "<!DOCTYPE r [<!ATTLIST a v CDATA 'one'><!ATTLIST a v CDATA 'two' u CDATA 'three'>]><r><a/></r>",
    ];
    for doc in cases {
        assert!(agree(&u(doc)), "the cascade stopped on {doc}");
    }
}

/// The W3C suite documents up to 2 KiB that the cascade passes.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_xml::decl::decode(x) {
            let (t, _) = pruvo_xml::normalize::le_norm_in_place(t, cr);
            seen += agree(&t) as usize;
        }
    }
    assert!(seen > 0);
    eprintln!("the tree stage agrees with the spec's builder on {seen} documents");
}
