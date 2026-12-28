//! The summary of the document element's measures (`measures::roots_summ`, over the summaries
//! of the reference graph's nodes in a topological order, `measures::summaries` and
//! `cycles::topo_order`) is the spec's checker's (`interp::measure::split_summary`, over the
//! replacement texts of `interp::entities::internal_entities_of` of the DTD as read). Under a tight
//! budget and a loose one, on hand-picked documents, and on those of the W3C suite once it has been
//! fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::bind::{RdX, bind_read};
use pruvo_parser::cycles::topo_order;
use pruvo_parser::gerts::{ge_names, ge_rts};
use pruvo_parser::measures::{roots_summ, summaries};
use pruvo_parser::reach::reach_marks;
use pruvo_parser::rgraph::{build_graph, span_nodes};
use pruvo_parser::rtrefs::scan_p;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::entities::internal_entities_of;
use pruvo_spec::interp::measure::{Sx, split_summary};
use pruvo_spec::interp::params::{ReadBX, dtd_read_bx};
use pruvo_spec::interp::refgraph::tables_of;
use pruvo_spec::interp::refscan::{ScX, element_refs_of};
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

const BUDGETS: [Budget; 2] = [
    Budget {
        max_depth: 3,
        max_count: 10,
        max_size: 40,
    },
    Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 10_000_000,
    },
];

/// Ours and the spec's summaries for the document `t` under each budget; `None` when it is not a
/// document, the reading of its internal subset fails, or the element reaches a cycle.
fn both(t: &[u32]) -> Option<Vec<(Sx, Sx)>> {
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
    let el = &t[s.body.el_start..s.body.el_end];
    let (sp, _) = scan_p(el, ScX::Content, false);
    let (roots, _, _) = span_nodes(el, &sp, &gn.names, &gn.ids, &out.ge, Ghost::assume_new());
    let (marks, _) = reach_marks(&gr.adj, &roots);
    let (ord, _) = topo_order(&gr.adj, &marks);
    let ord = ord?;

    let ReadBX::Ok(o, _, _) = dtd_read_bx(sa, (1 << 20, 1 << 40, 1 << 40), x) else {
        panic!("the spec's reading does not succeed");
    };
    let (names, rtx) = internal_entities_of(&o);
    let tb = tables_of(Ghost::assume_new(), names, rtx);
    let roots_e = element_refs_of(el).expect("the document element has its references");

    let mut res = Vec::new();
    for b in BUDGETS {
        let c = (
            b.max_depth as u128 + 1,
            b.max_count as u128 + 1,
            b.max_size as u128 + 1,
        );
        let (sm, _, _) = summaries(
            &gr,
            &rts,
            &gn.names,
            &gn.ids,
            &out.ge,
            &ord,
            c,
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        );
        let (ours, _) = roots_summ(
            el,
            &sp,
            None,
            &sm,
            &gn.names,
            &gn.ids,
            &out.ge,
            c,
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        );
        let want = split_summary(Ghost::assume_new(), &tb, &roots_e, b);
        res.push((ours, want));
    }
    Some(res)
}

fn agree(t: &[u32]) -> Option<Vec<Sx>> {
    let rs = both(t)?;
    for (ours, want) in &rs {
        assert_eq!(
            ours,
            want,
            "document {:?}",
            t.iter()
                .map(|&c| char::from_u32(c).unwrap_or('?'))
                .collect::<String>()
        );
    }
    Some(rs.into_iter().map(|r| r.0).collect())
}

#[test]
fn hand_picked() {
    let lol = "<!DOCTYPE r [<!ENTITY a 'xy'><!ENTITY b '&a;&a;&a;'><!ENTITY c '&b;&b;&b;'><!ENTITY d '&c;&c;&c;'>]><r>&d;</r>";
    let cases: [(&str, [Sx; 2]); 6] = [
        ("<r/>", [Some((0, 0, 0)); 2]),
        ("<r>&amp;&x;</r>", [Some((0, 0, 0)); 2]),
        (
            "<!DOCTYPE r [<!ENTITY a 'xyz'>]><r>&a;&a;</r>",
            [Some((1, 2, 6)); 2],
        ),
        (
            "<!DOCTYPE r [<!ENTITY a 'x'><!ENTITY b '&a;'>]><r a='&b;'>&a;</r>",
            [Some((2, 3, 5)); 2],
        ),
        // Depth 4, 1 + 3 + 9 + 27 = 40 expansions, 9 + 3 * (9 + 3 * (9 + 3 * 2)) = 171
        // characters: capped under the tight budget.
        (lol, [Some((4, 11, 41)), Some((4, 40, 171))]),
        // An external entity measures nothing.
        (
            "<!DOCTYPE r [<!ENTITY e SYSTEM 'e'>]><r>&e;</r>",
            [Some((0, 0, 0)); 2],
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc)).expect("a document without a cycle");
        assert_eq!(got, want.to_vec(), "document {doc}");
    }
}

/// The W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut some) = (0, 0);
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if let Some(rs) = agree(&t) {
                seen += 1;
                if rs.iter().any(|r| matches!(r, Some(m) if m.1 > 0)) {
                    some += 1;
                }
            }
        }
    }
    assert!(some > 0);
    eprintln!(
        "The element's measures agreed with the spec on {seen} suite documents, {some} with an expansion"
    );
}
