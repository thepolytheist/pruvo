//! The namespace name rules and `OUT-OF-SCOPE-UNREAD-ENTITY` (`nsoos::ns_oos`) are the spec's
//! checkers' (`interp::outcome::ns_names_x`, `interp::unread::out_of_scope_unread_x`) on the
//! documents whose expansion is within the budget: on hand-picked documents, on the W3C suite once
//! it has been fetched (`scripts/fetch-xmlts.sh`), and on the local mutation corpus (`--ignored`).

mod common;

use pruvo_parser::document::rec_document;
use pruvo_parser::dtdb::dtd_b_state;
use pruvo_parser::nsoos::ns_oos;
use pruvo_parser::xoutcome::expansion_result;
use pruvo_parser::xresult::doc_graph;
use pruvo_spec::expansion::{Budget, ExpansionResult};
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

/// Ours, `(qnames, ncnames, out of scope)`, after checking it against the spec's; `None` when the
/// stage does not run.
fn agree(t: &[u32]) -> Option<(bool, bool, bool)> {
    let (s, _) = rec_document(t);
    let s = s?;
    let sub = s.doctype.as_ref().and_then(|d| d.subset.as_ref());
    if !sub.is_none_or(|sub| sub.pes_ok) {
        return None;
    }
    let (x, _) = expansion_result(t, &s, BUDGET);
    if !matches!(x, ExpansionResult::WithinBudget) {
        return None;
    }
    let (e, rb, d, _) = dtd_b_state(t, &s, BUDGET, None);
    let o = match (e, rb) {
        (None, ReadBX::Ok(o, _, _)) => o,
        _ => return None,
    };
    let (mut xg, _, _) = doc_graph(
        &d,
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    // The document element's roots and the default values', as `xresult::ref_checks` puts them in
    // the graph.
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
    let (dss, des, _) = pruvo_parser::atroots::dtd_roots_of(
        &o,
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    xg.dss = dss;
    xg.des = des;
    let (q, n, oos, _) = ns_oos(
        t,
        &s,
        Ghost::assume_new(),
        &o,
        &d,
        &xg,
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    let (wq, wn) = pruvo_spec::interp::outcome::ns_names_x(t);
    let woos = pruvo_spec::interp::unread::out_of_scope_unread_x(t);
    assert_eq!(
        (q, n, oos),
        (wq, wn, woos),
        "document {:?}",
        t.iter()
            .map(|&c| char::from_u32(c).unwrap_or('?'))
            .collect::<String>()
    );
    Some((q, n, oos))
}

#[test]
fn hand_picked() {
    let cases: Vec<(&str, (bool, bool, bool))> = vec![
        ("<r/>", (true, true, false)),
        ("<a:r xmlns:a='u'/>", (true, true, false)),
        ("<a:b:r/>", (false, true, false)),
        ("<r><?a:b x?></r>", (true, false, false)),
        ("<r/><?a:b x?>", (true, false, false)),
        ("<?a:b x?><r/>", (true, false, false)),
        // A tag read from a replacement text.
        (
            "<!DOCTYPE r [<!ENTITY e '<a:b:c/>'>]><r>&e;</r>",
            (false, true, false),
        ),
        (
            "<!DOCTYPE r [<!ENTITY e '<?a:b x?>'>]><r>&e;</r>",
            (true, false, false),
        ),
        // A default value that reads an undeclared entity, after a parameter-entity reference
        // (where Entity Declared does not apply): out of scope, and no tree to name.
        (
            "<!DOCTYPE r [<!ENTITY % p ''>%p;<!ATTLIST r a CDATA '&u;'>]><r/>",
            (true, true, true),
        ),
        (
            "<!DOCTYPE r [<!ENTITY % p ''>%p;<!ATTLIST r a CDATA '&u;'>]><r><?a:b x?></r>",
            (true, true, true),
        ),
        // Specified, so the default is not read.
        (
            "<!DOCTYPE r [<!ENTITY % p ''>%p;<!ATTLIST r a CDATA '&u;'>]><r a='x'/>",
            (true, true, false),
        ),
        // Another element type's default.
        (
            "<!DOCTYPE r [<!ENTITY % p ''>%p;<!ATTLIST s a CDATA '&u;'>]><r/>",
            (true, true, false),
        ),
        // Through an internal entity, on a tag read from a replacement text.
        (
            "<!DOCTYPE r [<!ENTITY % p ''>%p;<!ENTITY f 'y&u;'><!ATTLIST s a CDATA '&f;'><!ENTITY g '<s/>'>]><r>&g;</r>",
            (true, true, true),
        ),
        // Part (A): an external entity read in content.
        (
            "<!DOCTYPE r [<!ENTITY e SYSTEM 'e.xml'>]><r>&e;</r>",
            (true, true, true),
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
    let mut out = 0;
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if let Some(r) = agree(&t) {
                seen += 1;
                out += r.2 as usize;
            }
        }
    }
    assert!(seen > 0);
    eprintln!("ns_oos agrees with the spec's on {seen} W3C documents ({out} out of scope)");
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
    eprintln!("ns_oos agrees with the spec's on {seen} corpus inputs");
}
