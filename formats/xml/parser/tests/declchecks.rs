//! WFC Entity Declared on the references the document element reaches through the replacement
//! texts of the internal subset's own declarations (`declchecks::doc_declared`) gives the spec's
//! answer: the references reached are found again from the spec's checkers over the subset as
//! written (`interp::entities::internal_entities_of`, `declared_names_of`, and the references by
//! `interp::refscan::element_refs_of` and `rt_refs_of`), and each name is checked against the names
//! declared and the predefined ones. On hand-picked documents, and on those of the W3C suite once
//! it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::bind::{NONE, Tree, bind_read};
use pruvo_parser::declchecks::{GraphRef, doc_declared};
use pruvo_parser::entdecl::find_pos;
use pruvo_parser::gerts::{ge_names, ge_rts};
use pruvo_parser::getab::GeTab;
use pruvo_parser::rgraph::build_graph;
use pruvo_parser::rtrefs::Spans;
use pruvo_spec::interp::entities::{declared_names_of, internal_entities_of};
use pruvo_spec::interp::refscan::{ScX, element_refs_of, rt_refs_of};
use std::collections::{BTreeMap, BTreeSet};
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

/// `doc_declared` on the element `t[at.0..at.1]`, handed the graph over the table `ge` and the
/// element's lookups in its names.
fn declared(t: &[u32], at: (usize, usize), sp: &Spans, tr: &Tree, ge: &GeTab) -> bool {
    let (rts, _) = ge_rts(tr, ge, Ghost::assume_new(), Ghost::assume_new());
    let (gn, _) = ge_names(tr, ge, Ghost::assume_new(), Ghost::assume_new());
    let (gr, _) = build_graph(&rts, &gn.names, &gn.ids, ge, Ghost::assume_new());
    let nl = &gn.names;
    let el = &t[at.0..at.1];
    let look: Vec<Option<usize>> = sp
        .iter()
        .map(|&(_, a, b)| find_pos(&nl.u, &nl.v, &nl.s, el, a, b).0)
        .collect();
    let pg = GraphRef {
        g: ge,
        gn: &gn,
        rts: &rts,
        gr: &gr,
    };
    doc_declared(
        t,
        at.0,
        at.1,
        sp,
        pg,
        &look,
        Ghost::assume_new(),
        tr,
        ge.gk.len(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    )
    .0
}

/// Ours and the spec's, for the document `t`; `None` when it is not a document or its internal
/// subset breaks WFC PEs in Internal Subset.
fn both(t: &[u32]) -> Option<(bool, bool)> {
    let (s, _) = pruvo_parser::document::rec_document(t);
    let s = s?;
    let sa = s.xml_end > 0 && pruvo_parser::entexempt::xml_standalone(t, s.xml_end).0;
    let x: &[u32] = match s.doctype.as_ref().and_then(|d| d.subset.as_ref()) {
        Some(sub) => &t[sub.start..sub.end],
        None => &[],
    };
    let (_, _, _, _, out) = bind_read(x, sa);
    if !out.tr.infos[0].ok {
        return None;
    }
    let (i, j) = (s.body.el_start, s.body.el_end);
    // The element's spans, which `docroots::doc_roots` hands on in the parser.
    let (sp, _) = pruvo_parser::rtrefs::scan_p(&t[i..j], ScX::Content, false);
    // With the graph over the DTD as read, as the parser hands it on: read again when Bind bound
    // each entity to the subset's own declaration.
    let ours = declared(t, (i, j), &sp, &out.tr, &out.ge);
    // With a graph that binds nothing, so the subset's own graph is built whenever it binds a name.
    let n = out.ge.gk.len();
    let none = GeTab {
        gk: vec![NONE; n],
        gq: vec![0; n],
        gnm: Ghost::assume_new(),
    };
    let own = declared(t, (i, j), &sp, &out.tr, &none);
    assert_eq!(ours, own, "the graph handed on changes the answer");

    // The spec's side, over the subset as written.
    let (ns, rs) = internal_entities_of(x);
    let rt: BTreeMap<Vec<u32>, Vec<u32>> = ns.into_iter().zip(rs).collect();
    let declared: BTreeSet<Vec<u32>> = declared_names_of(x).into_iter().collect();
    let predefined: BTreeSet<Vec<u32>> = ["lt", "gt", "amp", "apos", "quot"]
        .iter()
        .map(|n| u(n))
        .collect();
    let roots = element_refs_of(&t[i..j]).expect("the document element has its references");
    let mut seen: BTreeSet<(bool, Vec<u32>)> = BTreeSet::new();
    let mut todo: Vec<(bool, Vec<u32>)> = roots;
    while let Some(e) = todo.pop() {
        if !seen.insert(e.clone()) {
            continue;
        }
        if let Some(r) = rt.get(&e.1)
            && let Some(refs) = rt_refs_of(e.0, r)
        {
            todo.extend(refs);
        }
    }
    let want = seen
        .iter()
        .all(|(_, n)| declared.contains(n) || predefined.contains(n));
    Some((ours, want))
}

fn agree(t: &[u32]) -> Option<bool> {
    let (ours, want) = both(t)?;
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
    let cases: [(&str, bool); 11] = [
        ("<r/>", true),
        ("<r>&amp;&lt;</r>", true),
        ("<r>&x;</r>", false),
        ("<!DOCTYPE r [<!ENTITY a 'x'>]><r>&a;</r>", true),
        ("<!DOCTYPE r [<!ENTITY a '&b;'>]><r>&a;</r>", false),
        (
            "<!DOCTYPE r [<!ENTITY a '&b;'><!ENTITY b 'y'>]><r>&a;</r>",
            true,
        ),
        ("<!DOCTYPE r [<!ENTITY a '&b;'>]><r/>", true),
        // Declared in a parameter entity only: not one of the subset's own declarations.
        (
            "<?xml version='1.0' standalone='yes'?><!DOCTYPE r [<!ENTITY % p '<!ENTITY b \"y\">'> %p; <!ENTITY a '&b;'>]><r>&a;</r>",
            false,
        ),
        // Declared after a parameter-entity reference: still one of the subset's own.
        (
            "<?xml version='1.0' standalone='yes'?><!DOCTYPE r [<!ENTITY % p ''> %p; <!ENTITY a '&b;'><!ENTITY b 'y'>]><r>&a;</r>",
            true,
        ),
        // The first declaration binds: `a`'s first replacement text names an undeclared entity.
        (
            "<!DOCTYPE r [<!ENTITY a '&c;'><!ENTITY a 'x'>]><r>&a;</r>",
            false,
        ),
        // In an attribute value, through a replacement text.
        ("<!DOCTYPE r [<!ENTITY a '&c;'>]><r q='&a;'/>", false),
    ];
    for (s, want) in cases {
        assert_eq!(agree(&u(s)), Some(want), "document {s}");
    }
}

/// The W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut broken) = (0, 0);
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if let Some(ok) = agree(&t) {
                seen += 1;
                if !ok {
                    broken += 1;
                }
            }
        }
    }
    assert!(seen > 0, "no suite document read");
    eprintln!(
        "Entity Declared agreed with the spec on {seen} suite documents, {broken} breaking it"
    );
}
