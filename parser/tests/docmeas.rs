//! The limits a document's expansions exceed (`docmeas::doc_limits`, from the measure of reading
//! its internal subset, `readbm::read_budgeted`, the default values' summary,
//! `dfltmeas::dmeas_all`, and the document element's, `docmeas::elem_meas`) are the spec's
//! checker's (`interp::entities::flags_of` of `doc_summary`, the capped summary of
//! `expansion::doc_measures`). Under a tight budget and a loose one, on hand-picked documents, and
//! on those of the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::atroots::dtd_roots_of;
use pruvo_parser::bind::{RdX, bind_read};
use pruvo_parser::dfltmeas::dmeas_all;
use pruvo_parser::docmeas::{doc_limits, elem_meas};
use pruvo_parser::gerts::{ge_names, ge_rts};
use pruvo_parser::readbm::read_budgeted;
use pruvo_parser::rgraph::build_graph;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::entities::{doc_summary, flags_of};
use pruvo_spec::interp::params::ReadBX;
use pruvo_spec::interp::refscan::ScX;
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

type Flags = (bool, bool, bool);

/// Ours and the spec's limits for the document `t` under each budget; `None` when it is not a
/// document, Bind's reading or the budgeted one does not succeed, or the element or a default value
/// reaches a cycle.
fn both(t: &[u32]) -> Option<Vec<(Flags, Flags)>> {
    let (s, _) = pruvo_parser::document::rec_document(t);
    let s = s?;
    let sa = s.xml_end > 0 && pruvo_parser::entexempt::xml_standalone(t, s.xml_end).0;
    let x: &[u32] = match s.doctype.as_ref().and_then(|d| d.subset.as_ref()) {
        Some(sub) => &t[sub.start..sub.end],
        None => &[],
    };
    let (i, j) = (s.body.el_start, s.body.el_end);
    let mut res = Vec::new();
    for b in BUDGETS {
        let (rd, _, _, _, mut out) = bind_read(x, sa);
        if !matches!(rd, RdX::Ok) {
            return None;
        }
        let (rts, _) = ge_rts(&out.tr, &out.ge, Ghost::assume_new(), Ghost::assume_new());
        let (gn, _) = ge_names(&out.tr, &out.ge, Ghost::assume_new(), Ghost::assume_new());
        let (gr, _) = build_graph(&rts, &gn.names, &gn.ids, &out.ge, Ghost::assume_new());
        let c = (
            b.max_depth as u128 + 1,
            b.max_count as u128 + 1,
            b.max_size as u128 + 1,
        );
        // The element's spans, which `docroots::doc_roots` hands on in the parser.
        let (sp, _) = pruvo_parser::rtrefs::scan_p(&t[i..j], ScX::Content, false);
        // And their nodes, which `docroots::doc_roots` hands on with them.
        let (roots, rs, _) = pruvo_parser::rgraph::span_nodes_rs(
            &t[i..j],
            &sp,
            &gn.names,
            &gn.ids,
            &out.ge,
            Ghost::assume_new(),
            None,
        );
        let (se, _, _) = elem_meas(
            t,
            i,
            j,
            &sp,
            &rs,
            &roots,
            &gr,
            &rts,
            &gn.names,
            &gn.ids,
            &out.ge,
            c,
            Ghost::assume_new(),
            Ghost::assume_new(),
        );
        let (rb, _, _ge2, gids2, gend, _) =
            read_budgeted(&mut out, sa, (b.max_depth, b.max_count, b.max_size));
        let ReadBX::Ok(o, _, um) = rb else {
            return None;
        };
        let (ss, es, _) = dtd_roots_of(
            &o,
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        );
        let (sd, _) = dmeas_all(
            &o,
            &ss,
            &es,
            &out.tr,
            &out.ge,
            &gids2,
            &gend,
            c,
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        );
        let (Some(se), Some(sd)) = (se, sd) else {
            return None;
        };
        let (ours, dm) = doc_limits(
            um,
            sd,
            se,
            b,
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        );
        let ds = doc_summary(t, x, i, j, sa, b);
        // The summary handed on is the interpreter's, capped the same way.
        assert_eq!(dm, ds);
        let want = flags_of(ds, b);
        res.push((ours, want));
    }
    Some(res)
}

fn agree(t: &[u32]) -> Option<Vec<Flags>> {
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
    let no = (false, false, false);
    let lol = "<!DOCTYPE r [<!ENTITY a 'xy'><!ENTITY b '&a;&a;&a;'><!ENTITY c '&b;&b;&b;'><!ENTITY d '&c;&c;&c;'>]><r>&d;</r>";
    let lol_att = "<!DOCTYPE r [<!ENTITY a 'xy'><!ENTITY b '&a;&a;&a;'><!ENTITY c '&b;&b;&b;'><!ENTITY d '&c;&c;&c;'><!ATTLIST r a CDATA '&d;'>]><r/>";
    let cases: Vec<(&str, [Flags; 2])> = vec![
        ("<r/>", [no; 2]),
        ("<!DOCTYPE r [<!ENTITY a 'xyz'>]><r>&a;&a;</r>", [no; 2]),
        // Depth 4, 40 expansions, 171 characters: over each tight limit.
        (lol, [(true, true, true), no]),
        // The same through a default value only.
        (lol_att, [(true, true, true), no]),
        // Two expansions of 21 characters each: over the tight size only.
        (
            "<!DOCTYPE r [<!ENTITY a 'xxxxxxxxxxxxxxxxxxxxx'>]><r>&a;&a;</r>",
            [(false, false, true), no],
        ),
        // A cycle: no measures, so not compared.
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc)).expect("a document without a cycle");
        assert_eq!(got, want.to_vec(), "document {doc}");
    }
    assert!(agree(&u("<!DOCTYPE r [<!ENTITY a '&a;'>]><r>&a;</r>")).is_none());
}

/// The W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut over) = (0, 0);
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if let Some(rs) = agree(&t) {
                seen += 1;
                if rs.iter().any(|r| r.0 || r.1 || r.2) {
                    over += 1;
                }
            }
        }
    }
    assert!(seen > 0);
    eprintln!(
        "The document's limits agreed with the spec on {seen} suite documents, {over} over a limit"
    );
}
