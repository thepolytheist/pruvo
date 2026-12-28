//! The reference graph of the DTD as read (`rgraph::build_graph`) has the edges the spec gives
//! (`expansion::ref_edge`): each node's edges are computed again from the spec's checkers, the
//! replacement texts of `interp::entities::internal_entities_of` over the DTD as read and their
//! references by `interp::refscan::rt_refs_of`. On hand-picked internal subsets, and on those of
//! the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::bind::{RdX, bind_read};
use pruvo_parser::gerts::{ge_names, ge_rts};
use pruvo_parser::rgraph::build_graph;
use pruvo_spec::interp::entities::{declared_names_of, internal_entities_of};
use pruvo_spec::interp::params::{ReadBX, dtd_read_bx};
use pruvo_spec::interp::refscan::rt_refs_of;
use std::collections::{BTreeMap, BTreeSet};
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

/// The edges as `(entity, context) -> {(entity, context)}` by name, and whether each node's
/// replacement text is in its context's grammar; `None` when the reading fails.
type Edges = BTreeMap<(Vec<u32>, bool), (bool, BTreeSet<(Vec<u32>, bool)>)>;

fn both(x: &[u32], sa: bool) -> Option<(Edges, Edges)> {
    let (rd, _, _, _, out) = bind_read(x, sa);
    if !matches!(rd, RdX::Ok) {
        return None;
    }
    let (rts, _) = ge_rts(&out.tr, &out.ge, Ghost::assume_new(), Ghost::assume_new());
    let (gn, _) = ge_names(&out.tr, &out.ge, Ghost::assume_new(), Ghost::assume_new());
    let (gr, _) = build_graph(&rts, &gn.names, &gn.ids, &out.ge, Ghost::assume_new());
    // The name of each entry, from the sorted list.
    let l = &gn.names;
    let mut name_of: BTreeMap<usize, Vec<u32>> = BTreeMap::new();
    for (k, &i) in gn.ids.iter().enumerate() {
        name_of.insert(i, l.u[l.v[k].start..l.v[k].name_end].to_vec());
    }
    let mut ours = Edges::new();
    for (i, r) in rts.iter().enumerate() {
        if r.is_none() {
            // No replacement text: both nodes read nothing and have no edges.
            for a in [false, true] {
                let v = 2 * i + usize::from(a);
                assert!(
                    gr.ok[v] && gr.adj[v].is_empty(),
                    "entry {i} has no replacement text"
                );
            }
            continue;
        }
        for a in [false, true] {
            let v = 2 * i + usize::from(a);
            let set = gr.adj[v]
                .iter()
                .map(|&t| (name_of[&(t / 2)].clone(), t % 2 == 1))
                .collect();
            ours.insert((name_of[&i].clone(), a), (gr.ok[v], set));
        }
    }
    let ReadBX::Ok(o, _, _) = dtd_read_bx(sa, (1 << 20, 1 << 40, 1 << 40), x) else {
        panic!("the spec's reading of {x:02X?} does not succeed");
    };
    let (ns, rs) = internal_entities_of(&o);
    // The names the DTD as read declares, from the spec's checker, independently of the parser's table.
    let declared: BTreeSet<Vec<u32>> = declared_names_of(&o).into_iter().collect();
    let mut want = Edges::new();
    for (n, r) in ns.iter().zip(rs.iter()) {
        for a in [false, true] {
            let (ok, set) = match rt_refs_of(a, r) {
                Some(refs) => (
                    true,
                    refs.into_iter()
                        .filter(|(_, m)| declared.contains(m))
                        .map(|(b, m)| (m, b))
                        .collect(),
                ),
                None => (false, BTreeSet::new()),
            };
            want.insert((n.clone(), a), (ok, set));
        }
    }
    Some((ours, want))
}

fn agree(x: &[u32], sa: bool) -> bool {
    match both(x, sa) {
        Some((ours, want)) => {
            assert_eq!(ours, want, "subset {x:02X?}, standalone {sa}");
            true
        }
        None => false,
    }
}

#[test]
fn hand_picked() {
    let cases = [
        "",
        "<!ENTITY a 'x'>",
        "<!ENTITY a '&b;'><!ENTITY b 'y'>",
        "<!ENTITY a '&a;'>",
        "<!ENTITY e '&#60;x y=\"&e;\"/>'>",
        "<!ENTITY a '<p q=\"&b;\">&c;&undeclared;</p>'><!ENTITY b 'v'><!ENTITY c '&a;'>",
        "<!ENTITY a '&b;&b;'><!ENTITY b '<'><!ENTITY c SYSTEM 'u'><!ENTITY d '&c;'>",
        "<!ENTITY a 'x'><!ENTITY a '&a;'>",
        "<!ENTITY % p '<!ENTITY a \"&#38;b;\">'> %p; <!ENTITY b '&a;'>",
        "<!ENTITY a '&#38;b;'><!ENTITY b ']]>'>",
    ];
    for s in cases {
        for sa in [false, true] {
            assert!(agree(&u(s), sa), "subset {s} not read");
        }
    }
}

/// The internal subsets of the W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            let (s, _) = pruvo_parser::document::rec_document(&t);
            let Some(s) = s else { continue };
            let Some(d) = &s.doctype else { continue };
            let Some(sub) = &d.subset else { continue };
            if agree(&t[sub.start..sub.end], false) {
                seen += 1;
            }
        }
    }
    assert!(seen > 0, "no suite subset read");
    eprintln!("The reference graph agreed with the spec on {seen} suite subsets");
}
