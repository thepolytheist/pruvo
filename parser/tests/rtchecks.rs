//! The four constraints on the replacement texts the document element reaches
//! (`rtchecks::doc_text_checks`) give the spec's answers: the references reached are found again
//! from the spec's checkers (the element's references by `interp::refscan::element_refs_of`, the
//! replacement texts of `interp::entities::internal_entities_of` over the DTD as read, and their
//! references by `rt_refs_of`), and each constraint is checked on them directly. On hand-picked
//! documents, and on those of the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::bind::{RdX, bind_read};
use pruvo_parser::gerts::{ge_names, ge_rts};
use pruvo_parser::rgraph::build_graph;
use pruvo_parser::rtchecks::doc_text_checks;
use pruvo_spec::interp::entities::internal_entities_of;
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
fn both(t: &[u32]) -> Option<([bool; 4], [bool; 4])> {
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
    let (ok, _, _) = doc_text_checks(
        t,
        i,
        j,
        &gr,
        &rts,
        &gn.names,
        &gn.ids,
        &out.ge,
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    let ours = [ok[0], ok[1], ok[2], ok[3]];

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
    let mut want = [true; 4];
    for (a, n) in &seen {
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

fn agree(t: &[u32]) -> Option<[bool; 4]> {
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
    let cases: [(&str, [bool; 4]); 13] = [
        ("<r/>", [true; 4]),
        ("<!DOCTYPE r [<!ENTITY a 'x'>]><r>&a;</r>", [true; 4]),
        // `&#0;` is read when the entity is declared: no replacement text, so nothing to check.
        ("<!DOCTYPE r [<!ENTITY a '&#0;'>]><r>&a;</r>", [true; 4]),
        (
            "<!DOCTYPE r [<!ENTITY a '&#38;#0;'>]><r>&a;</r>",
            [false, true, true, true],
        ),
        ("<!DOCTYPE r [<!ENTITY a '&#0;'>]><r/>", [true; 4]),
        (
            "<!DOCTYPE r [<!ENTITY a '&b;'><!ENTITY b '&#38;#1;'>]><r>&a;</r>",
            [false, true, true, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '<x>'>]><r>&a;</r>",
            [true, false, true, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '&#60;'>]><r q='&a;'/>",
            [true, true, false, false],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '&#60;'>]><r>&a;</r>",
            [true, false, true, true],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '&#38;'>]><r q='&a;'/>",
            [true, true, true, false],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '<p q=\"&b;\"/>'><!ENTITY b 'v&#38;'>]><r>&a;</r>",
            [true, true, true, false],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a '&a;'>]><r>&a;&undeclared;</r>",
            [true; 4],
        ),
        (
            "<!DOCTYPE r [<!ENTITY b '&#38;#0;'><!ENTITY a '&c;'>]><r q='&a;'/>",
            [true; 4],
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
        if let (Ok(t), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t);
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
        "The four constraints agreed with the spec on {seen} suite documents, {broken} breaking one"
    );
}
