//! The seven constraints on the references the document element reaches (`rtchecks::doc_checks`)
//! give the spec's answers: the references reached are found again from the spec's checkers (the element's references by `interp::refscan::element_refs_of`, the
//! replacement texts of `interp::entities::internal_entities_of` over the DTD as read, and their
//! references by `rt_refs_of`), and each constraint is checked on them directly. On hand-picked
//! documents, and on those of the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::badnames::bad_names;
use pruvo_parser::bind::{RdX, bind_read};
use pruvo_parser::gerts::{ge_names, ge_rts};
use pruvo_parser::rgraph::build_graph;
use pruvo_parser::rtchecks::doc_checks;
use pruvo_spec::interp::entities::{internal_entities_of, kind_names};
use pruvo_spec::interp::params::{ReadBX, dtd_read_bx};
use pruvo_spec::interp::refgraph::char_refs_ok;
use pruvo_spec::interp::refscan::{element_refs_of, rt_char_refs_of, rt_refs_of};
use std::collections::{BTreeMap, BTreeSet};
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

/// The four results, ours and the spec's, for the document `t`; `None` when it is not a document
/// or the reading of its internal subset fails.
fn both(t: &[u32]) -> Option<([bool; 7], [bool; 7])> {
    let (s, _) = pruvo_parser::document::rec_document(t);
    let s = s?;
    let sa = s.xml_end > 0 && pruvo_parser::entexempt::xml_standalone(t, s.xml_end).0;
    let x: &[u32] = match s.doctype.as_ref().and_then(|d| d.subset.as_ref()) {
        Some(sub) => &t[sub.start..sub.end],
        None => &[],
    };
    let (rd, _, _, _, out) = bind_read(x, sa);
    if !matches!(rd, RdX::Ok) {
        return None;
    }
    let (rts, _) = ge_rts(&out.tr, &out.ge, Ghost::assume_new(), Ghost::assume_new());
    let (gn, _) = ge_names(&out.tr, &out.ge, Ghost::assume_new(), Ghost::assume_new());
    let (gr, _) = build_graph(&rts, &gn.names, &gn.ids, &out.ge, Ghost::assume_new());
    let (i, j) = (s.body.el_start, s.body.el_end);
    let (unp, ext, _, _) = bad_names(&out.tr, &out.ge, Ghost::assume_new(), Ghost::assume_new());
    let (ok, pe, ne, nr, _, _, _, _, _, _) = doc_checks(
        t,
        i,
        j,
        s.body.events.as_slice(),
        &gr,
        &rts,
        &gn.names,
        &gn.ids,
        &out.ge,
        &unp,
        &ext,
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    let ours = [ok[0], ok[1], ok[2], ok[3], pe, ne, nr];

    // The spec's side: the references reached from the element, by a search over names.
    let ReadBX::Ok(o, _, _) = dtd_read_bx(sa, (1 << 20, 1 << 40, 1 << 40), x) else {
        panic!("the spec's reading does not succeed");
    };
    let (ns, rs) = internal_entities_of(&o);
    let rt: BTreeMap<Vec<u32>, Vec<u32>> = ns.into_iter().zip(rs).collect();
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
    // The references each reference leads to, through replacement texts (one or more steps).
    let next = |e: &(bool, Vec<u32>)| -> Vec<(bool, Vec<u32>)> {
        rt.get(&e.1)
            .and_then(|r| rt_refs_of(e.0, r))
            .unwrap_or_default()
    };
    let leads_to = |from: &(bool, Vec<u32>)| -> BTreeSet<(bool, Vec<u32>)> {
        let mut out: BTreeSet<(bool, Vec<u32>)> = BTreeSet::new();
        let mut todo = next(from);
        while let Some(e) = todo.pop() {
            if out.insert(e.clone()) {
                todo.extend(next(&e));
            }
        }
        out
    };
    let mut want = [true; 7];
    let unparsed: BTreeSet<Vec<u32>> = kind_names(&o, 0).into_iter().collect();
    let external: BTreeSet<Vec<u32>> = kind_names(&o, 1).into_iter().collect();
    for (a, n) in &seen {
        let after = leads_to(&(*a, n.clone()));
        if after.contains(&(false, n.clone())) || after.contains(&(true, n.clone())) {
            want[6] = false;
        }
        if unparsed.contains(n) {
            want[4] = false;
        }
        if *a && external.contains(n) {
            want[5] = false;
        }
        let Some(r) = rt.get(n) else { continue };
        if let Some(cs) = rt_char_refs_of(*a, r)
            && !char_refs_ok(&cs)
        {
            want[0] = false;
        }
        if !*a && rt_refs_of(false, r).is_none() {
            want[1] = false;
        }
        if *a && r.contains(&0x3C) {
            want[2] = false;
        }
        if *a && rt_refs_of(true, r).is_none() {
            want[3] = false;
        }
    }
    Some((ours, want))
}

fn agree(t: &[u32]) -> Option<[bool; 7]> {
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
    let cases: [(&str, [bool; 7]); 22] = [
        ("<r/>", [true; 7]),
        ("<!DOCTYPE r [<!ENTITY a 'x'>]><r>&a;</r>", [true; 7]),
        // `&#0;` is read when the entity is declared: no replacement text, so nothing to check.
        ("<!DOCTYPE r [<!ENTITY a '&#0;'>]><r>&a;</r>", [true; 7]),
        (
            "<!DOCTYPE r [<!ENTITY a '&#38;#0;'>]><r>&a;</r>",
            [false, true, true, true, true, true, true],
        ),
        ("<!DOCTYPE r [<!ENTITY a '&#0;'>]><r/>", [true; 7]),
        (
            "<!DOCTYPE r [<!ENTITY a '&b;'><!ENTITY b '&#38;#1;'>]><r>&a;</r>",
            [false, true, true, true, true, true, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '<x>'>]><r>&a;</r>",
            [true, false, true, true, true, true, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '&#60;'>]><r q='&a;'/>",
            [true, true, false, false, true, true, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '&#60;'>]><r>&a;</r>",
            [true, false, true, true, true, true, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '&#38;'>]><r q='&a;'/>",
            [true, true, true, false, true, true, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '<p q=\"&b;\"/>'><!ENTITY b 'v&#38;'>]><r>&a;</r>",
            [true, true, true, false, true, true, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '&a;'>]><r>&a;&undeclared;</r>",
            [true, true, true, true, true, true, false],
        ),
        (
            "<!DOCTYPE r [<!ENTITY b '&#38;#0;'><!ENTITY a '&c;'>]><r q='&a;'/>",
            [true; 7],
        ),
        // Parsed Entity: an unparsed entity reached, directly or through a replacement text.
        (
            "<!DOCTYPE r [<!NOTATION n SYSTEM 'n'><!ENTITY u SYSTEM 'u' NDATA n><!ENTITY a '&u;'>]><r>&a;</r>",
            [true, true, true, true, false, true, true],
        ),
        (
            "<!DOCTYPE r [<!NOTATION n SYSTEM 'n'><!ENTITY u SYSTEM 'u' NDATA n><!ENTITY a '&u;'>]><r/>",
            [true; 7],
        ),
        // No External Entity References: an external entity reached in an attribute value only.
        (
            "<!DOCTYPE r [<!ENTITY x SYSTEM 'x'><!ENTITY a '&x;'><!ENTITY b '<p q=\"&a;\"/>'>]><r>&b;</r>",
            [true, true, true, true, true, false, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY x SYSTEM 'x'><!ENTITY a '&x;'>]><r>&a;</r>",
            [true; 7],
        ),
        // No Recursion: a cycle in content, one in an attribute value, and a path from content to
        // the same entity in an attribute value, which is no cycle of the graph.
        (
            "<!DOCTYPE r [<!ENTITY a '&b;'><!ENTITY b '&a;'>]><r>&a;</r>",
            [true, true, true, true, true, true, false],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '&b;'><!ENTITY b '&a;'>]><r q='&a;'/>",
            [true, true, true, true, true, true, false],
        ),
        (
            "<!DOCTYPE r [<!ENTITY e '<x y=\"&e;\"/>'>]><r>&e;</r>",
            // `e` is also reached in an attribute value, where its `<` is not allowed.
            [true, true, false, false, true, true, false],
        ),
        (
            "<!DOCTYPE r [<!ENTITY e '<x y=\"&f;\"/>'><!ENTITY f 'v'>]><r>&e;&e;</r>",
            [true; 7],
        ),
        // Recursion not reached from the document element.
        (
            "<!DOCTYPE r [<!ENTITY a '&a;'><!ENTITY b 'x'>]><r>&b;</r>",
            [true; 7],
        ),
    ];
    for (s, want) in cases {
        assert_eq!(agree(&u(s)), Some(want), "document {s}");
    }
}

/// The W3C suite documents up to 2 KiB that the recognizer accepts and whose internal subset is
/// read.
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
                if ok.contains(&false) {
                    broken += 1;
                }
            }
        }
    }
    assert!(seen > 0, "no suite document read");
    eprintln!(
        "The seven constraints agreed with the spec on {seen} suite documents, {broken} breaking one"
    );
}
