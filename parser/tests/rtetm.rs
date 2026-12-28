//! WFC Element Type Match in the replacement texts read in content (`rtetm::etm_stage`) is the
//! spec's checker's (`interp::typematch::entities_element_type_match_x`), on the documents whose
//! expansion is within the budget: on hand-picked documents, and on the W3C suite once it has been
//! fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::document::rec_document;
use pruvo_parser::dtdb::dtd_b_state;
use pruvo_parser::rtetm::etm_stage;
use pruvo_parser::xresult::doc_graph;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::params::ReadBX;
use pruvo_spec::interp::typematch::entities_element_type_match_x;
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

const BUDGET: Budget = Budget {
    max_depth: 64,
    max_count: 100_000,
    max_size: 10_000_000,
};

/// Ours, after checking it against the spec's; `None` when the stage does not run: the recognizer
/// rejects the document, its internal subset breaks WFC PEs in Internal Subset, or the budgeted
/// reading of the subset does not succeed.
fn agree(t: &[u32]) -> Option<bool> {
    let (s, _) = rec_document(t);
    let s = s?;
    let pes = s
        .doctype
        .as_ref()
        .and_then(|d| d.subset.as_ref())
        .is_none_or(|sub| sub.pes_ok);
    if !pes {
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
    // The document element's roots, as `xresult::ref_checks` puts them in the graph.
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
    let (ours, _) = etm_stage(
        t,
        &s,
        Ghost::assume_new(),
        Ghost::assume_new(),
        &d,
        &xg,
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    let want = entities_element_type_match_x(t);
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
        ("<r/>", true),
        ("<!DOCTYPE r [<!ENTITY a 'xyz'>]><r>&a;&a;</r>", true),
        ("<!DOCTYPE r [<!ENTITY a '<b></b>'>]><r>&a;</r>", true),
        ("<!DOCTYPE r [<!ENTITY a '<b></c>'>]><r>&a;</r>", false),
        // Reached through another entity.
        (
            "<!DOCTYPE r [<!ENTITY a '<b><c/></d>'><!ENTITY e 'x&a;'>]><r>&e;</r>",
            false,
        ),
        // Reached only in an attribute value, where it is never read as content: `]]>` is allowed
        // in an attribute value but is not `content` (CharData excludes it), so a check that read
        // the attribute-value marks as content would answer false here.
        ("<!DOCTYPE r [<!ENTITY a ']]>'>]><r v='&a;'/>", true),
        // Declared but not referenced.
        ("<!DOCTYPE r [<!ENTITY e '<b></c>'>]><r/>", true),
        // Nested elements, the inner one mismatched.
        (
            "<!DOCTYPE r [<!ENTITY a '<b><c></b></c>'>]><r>&a;</r>",
            false,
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
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if agree(&t).is_some() {
                seen += 1;
            }
        }
    }
    assert!(seen > 0);
    eprintln!(
        "Element Type Match in replacement texts agreed with the spec on {seen} suite documents"
    );
}
