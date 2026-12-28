//! Part (A) of `OUT-OF-SCOPE-UNREAD-ENTITY` (`oosa::unread_a_x`) is the spec's checker's
//! (`interp::unread::unread_a_x`) at the document's split, on the documents whose expansion is
//! within the budget: on hand-picked documents, on the W3C suite once it has been fetched
//! (`scripts/fetch-xmlts.sh`), and on the local mutation corpus (`--ignored`).

mod common;

use pruvo_parser::document::rec_document;
use pruvo_parser::dtdb::dtd_b_state;
use pruvo_parser::oosa::unread_a_x;
use pruvo_parser::xresult::doc_graph;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::params::ReadBX;
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

const BUDGET: Budget = Budget {
    max_depth: 64,
    max_count: 100_000,
    max_size: 10_000_000,
};

/// Ours, after checking it against the spec's; `None` when the stage does not run.
fn agree(t: &[u32]) -> Option<bool> {
    let (s, _) = rec_document(t);
    let s = s?;
    let sub = s.doctype.as_ref().and_then(|d| d.subset.as_ref());
    if !sub.is_none_or(|sub| sub.pes_ok) {
        return None;
    }
    let (e, rb, d, _) = dtd_b_state(t, &s, BUDGET, None);
    if e.is_some() || !matches!(rb, ReadBX::Ok(..)) {
        return None;
    }
    let (mut xg, _, _) = doc_graph(
        &d,
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    // The document element's roots and spans, as `xresult::ref_checks` puts them in the graph.
    let (roots, rns, _, spans, rs, _) = pruvo_parser::docroots::doc_roots(
        t,
        s.body.el_start,
        s.body.el_end,
        s.body.events.as_slice(),
        &xg.gn.names,
        xg.gn.ids.as_slice(),
        &d.ge,
        Ghost::assume_new(),
    );
    xg.roots = roots;
    xg.rns = rns;
    xg.spans = spans;
    xg.rs = rs;
    let (ours, _) = unread_a_x(
        t,
        &s,
        Ghost::assume_new(),
        Ghost::assume_new(),
        &d,
        &xg,
        Ghost::assume_new(),
    );
    let x: Vec<u32> = sub.map_or(Vec::new(), |sub| t[sub.start..sub.end].to_vec());
    let want = pruvo_spec::interp::unread::unread_a_x(t, &x, s.body.el_start, s.body.el_end, d.sa);
    assert_eq!(
        ours,
        want,
        "document {:?}",
        t.iter()
            .map(|&c| char::from_u32(c).unwrap_or('?'))
            .collect::<String>()
    );
    Some(ours)
}

#[test]
fn hand_picked() {
    let cases: Vec<(&str, bool)> = vec![
        ("<r/>", false),
        ("<r>&amp;&lt;</r>", false),
        ("<!DOCTYPE r [<!ENTITY a 'x'>]><r>&a;</r>", false),
        // An external parsed entity read in content.
        ("<!DOCTYPE r [<!ENTITY e SYSTEM 'e.xml'>]><r>&e;</r>", true),
        // Reached through an internal entity.
        (
            "<!DOCTYPE r [<!ENTITY e SYSTEM 'e.xml'><!ENTITY a 'x&e;'>]><r>&a;</r>",
            true,
        ),
        // Declared but not read.
        ("<!DOCTYPE r [<!ENTITY e SYSTEM 'e.xml'>]><r/>", false),
        // Undeclared, where Entity Declared does not apply (a parameter-entity reference).
        ("<!DOCTYPE r [<!ENTITY % p ''>%p;]><r>&u;</r>", true),
        // A predefined entity declared as external.
        (
            "<!DOCTYPE r [<!ENTITY lt SYSTEM 'lt.xml'>]><r>&lt;</r>",
            true,
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc)).unwrap_or_else(|| panic!("document {doc} is not compared"));
        assert_eq!(got, want, "document {doc}");
    }
}

/// The W3C suite documents up to 2 KiB that reach the stage.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    let mut yes = 0;
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if let Some(r) = agree(&t) {
                seen += 1;
                yes += r as usize;
            }
        }
    }
    assert!(seen > 0);
    eprintln!("unread_a_x agrees with the spec's on {seen} W3C documents ({yes} unread)");
}

/// Every mutation-corpus input up to 2 KiB that reaches the stage. The corpus is local, so this
/// runs only with `--ignored`; see `common::corpus_files`.
#[test]
#[ignore = "needs the local mutation corpus (formats/xml/fuzz/mutation/corpus/bytes)"]
fn mutation_corpus() {
    let Some(files) = common::corpus_files(2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(x) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if agree(&t).is_some() {
                seen += 1;
            }
        }
    }
    eprintln!("unread_a_x agrees with the spec's on {seen} corpus inputs");
}
