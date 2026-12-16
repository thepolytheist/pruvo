//! WFC Entity Declared on the default values of the internal subset itself
//! (`dfltdecl::dflt_declared`) gives the spec's answer: for each `AttlistDecl` of the subset's own,
//! the references of its default values (`interp::refscan::attlist_default_refs_of`) and those they
//! reach through the replacement texts of the subset's own text before it
//! (`interp::entities::internal_entities_of`, `rt_refs_of`) each name an entity that text declares
//! (`declared_names_of`) or a predefined one. On hand-picked internal subsets, and on those of the
//! W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::bind::bind_read;
use pruvo_parser::declchecks::raw_graph;
use pruvo_parser::dfltdecl::dflt_declared;
use pruvo_parser::skeleton::Part;
use pruvo_spec::interp::entities::{declared_names_of, internal_entities_of};
use pruvo_spec::interp::refscan::{attlist_default_refs_of, rt_refs_of};
use std::collections::{BTreeMap, BTreeSet};
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

/// The spec's answer for one `AttlistDecl` `d` read against the subset's own text `y` before it.
fn spec_one(y: &[u32], d: &[u32]) -> bool {
    let (ns, rs) = internal_entities_of(y);
    let rt: BTreeMap<Vec<u32>, Vec<u32>> = ns.into_iter().zip(rs).collect();
    let declared: BTreeSet<Vec<u32>> = declared_names_of(y).into_iter().collect();
    let predefined: BTreeSet<Vec<u32>> = ["lt", "gt", "amp", "apos", "quot"]
        .iter()
        .map(|n| u(n))
        .collect();
    let roots = attlist_default_refs_of(d).expect("a declaration has its references");
    let mut seen: BTreeSet<(bool, Vec<u32>)> = BTreeSet::new();
    let mut todo = roots;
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
    seen.iter()
        .all(|(_, n)| declared.contains(n) || predefined.contains(n))
}

/// Ours and the spec's answers for the internal subset `x`, with the number of its own
/// `AttlistDecl`s; `None` when it breaks WFC PEs in Internal Subset.
fn both(x: &[u32]) -> Option<(bool, bool, usize)> {
    let (_, _, _, _, out) = bind_read(x, false);
    if !out.tr.infos[0].ok {
        return None;
    }
    let n = out.ge.gk.len();
    let (rg, _, _, _) = raw_graph(&out.tr, n, Ghost::assume_new(), Ghost::assume_new());
    let (ours, _) = dflt_declared(
        &out.tr,
        n,
        &rg,
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    let mut own: Vec<u32> = Vec::new();
    let mut want = true;
    let mut atts = 0;
    for it in &out.tr.infos[0].items {
        let w = &x[it.start..it.end];
        match it.kind {
            Part::PERef => continue,
            Part::Decl if w.starts_with(&u("<!A")) => {
                atts += 1;
                want = want && spec_one(&own, w);
            }
            _ => {}
        }
        own.extend_from_slice(w);
    }
    Some((ours, want, atts))
}

fn agree(x: &[u32]) -> Option<(bool, usize)> {
    let (ours, want, atts) = both(x)?;
    assert_eq!(
        ours,
        want,
        "subset {:?}",
        x.iter()
            .map(|&c| char::from_u32(c).unwrap_or('?'))
            .collect::<String>()
    );
    Some((ours, atts))
}

#[test]
fn hand_picked() {
    let cases: [(&str, bool); 11] = [
        ("", true),
        ("<!ATTLIST e a CDATA 'v'>", true),
        ("<!ATTLIST e a CDATA '&amp;&lt;'>", true),
        ("<!ATTLIST e a CDATA '&a;'>", false),
        // Declared after the declaration: not declared there.
        ("<!ATTLIST e a CDATA '&a;'><!ENTITY a 'x'>", false),
        ("<!ENTITY a 'x'><!ATTLIST e a CDATA '&a;'>", true),
        // Reached through a replacement text, declared after the declaration.
        (
            "<!ENTITY a '&b;'><!ATTLIST e a CDATA '&a;'><!ENTITY b 'y'>",
            false,
        ),
        (
            "<!ENTITY a '&b;'><!ENTITY b 'y'><!ATTLIST e a CDATA '&a;'>",
            true,
        ),
        // Declared in a parameter entity only: not one of the subset's own declarations.
        (
            "<!ENTITY % p '<!ENTITY b \"y\">'> %p; <!ATTLIST e a CDATA '&b;'>",
            false,
        ),
        // Each declaration against the table as it stands there: `b` is declared between the two,
        // so the second passes, which a stale table would fail.
        (
            "<!ENTITY a 'x'><!ATTLIST e a CDATA '&a;'><!ENTITY b 'y'><!ATTLIST f b CDATA '&b;'>",
            true,
        ),
        // A default value that is not used still counts; `#IMPLIED` has none.
        (
            "<!ATTLIST e a CDATA #IMPLIED><!ATTLIST f b CDATA #FIXED '&c;'>",
            false,
        ),
    ];
    for (x, want) in cases {
        assert_eq!(agree(&u(x)).map(|r| r.0), Some(want), "subset {x}");
    }
}

/// The internal subsets of the W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut atts, mut broken) = (0, 0, 0);
    for (_, b) in &files {
        if let (Ok(t), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t);
            let (s, _) = pruvo_parser::document::rec_document(&t);
            let Some(s) = s else { continue };
            let Some(d) = &s.doctype else { continue };
            let Some(sub) = &d.subset else { continue };
            let x = t[sub.start..sub.end].to_vec();
            if let Some((ok, a)) = agree(&x) {
                seen += 1;
                atts += a;
                if !ok {
                    broken += 1;
                }
            }
        }
    }
    assert!(atts > 0);
    eprintln!(
        "WFC Entity Declared on default values agreed with the spec on {seen} suite subsets, {atts} declarations, {broken} breaking it"
    );
}
