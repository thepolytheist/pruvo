//! The constraints on the references of each attribute-list declaration's default values
//! (`dfltchecks::root_graph`, `root_checks`) give the spec's answers. On the spec's side: the
//! default values' references (`interp::refscan::attlist_default_refs_of`), the replacement texts
//! of the DTD as read before the declaration (`interp::entities::internal_entities_of`) and their
//! references (`rt_refs_of`), each constraint checked on what they reach. On hand-picked internal
//! subsets, and on those of the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::atroots::dtd_roots_of;
use pruvo_parser::bind::{RdX, bind_read};
use pruvo_parser::dfltall::dflt_all;
use pruvo_parser::dfltchecks::{root_checks, root_graph};
use pruvo_parser::readbm::read_budgeted;
use pruvo_spec::interp::entities::{internal_entities_of, kind_names};
use pruvo_spec::interp::params::ReadBX;
use pruvo_spec::interp::refgraph::char_refs_ok;
use pruvo_spec::interp::refscan::{attlist_default_refs_of, rt_char_refs_of, rt_refs_of};
use std::collections::{BTreeMap, BTreeSet};
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

const BUDGET: (u64, u64, u64) = (64, 100_000, 10_000_000);

/// The spec's seven answers for the references `refs` read against the DTD as read `y`: the four
/// text checks, Parsed Entity, No External Entity References, No Recursion.
fn spec_answers(y: &[u32], refs: Vec<(bool, Vec<u32>)>) -> [bool; 7] {
    let (ns, rs) = internal_entities_of(y);
    let rt: BTreeMap<Vec<u32>, Vec<u32>> = ns.into_iter().zip(rs).collect();
    let next = |e: &(bool, Vec<u32>)| -> Vec<(bool, Vec<u32>)> {
        rt.get(&e.1)
            .and_then(|r| rt_refs_of(e.0, r))
            .unwrap_or_default()
    };
    let mut seen: BTreeSet<(bool, Vec<u32>)> = BTreeSet::new();
    let mut todo = refs;
    while let Some(e) = todo.pop() {
        if seen.insert(e.clone()) {
            todo.extend(next(&e));
        }
    }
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
    let unparsed: BTreeSet<Vec<u32>> = kind_names(y, 0).into_iter().collect();
    let external: BTreeSet<Vec<u32>> = kind_names(y, 1).into_iter().collect();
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
    want
}

/// For each root of the internal subset `x`, ours and the spec's answers; `None` when the reading
/// of `x` does not succeed.
fn both(x: &[u32], sa: bool) -> Option<Vec<([bool; 7], [bool; 7])>> {
    let (rd, _, _, _, mut out) = bind_read(x, sa);
    if !matches!(rd, RdX::Ok) {
        return None;
    }
    let (rb, _, _ge2, gids2, gend, _) = read_budgeted(&mut out, sa, BUDGET);
    let ReadBX::Ok(o, _, _) = rb else {
        return None;
    };
    let (ss, es, _) = dtd_roots_of(
        &o,
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    let mut res = Vec::new();
    for j in 0..ss.len() {
        let (s, e) = (ss[j], es[j]);
        let (rg, _, _) = root_graph(
            &out.tr,
            &out.ge,
            &gids2,
            &gend,
            s,
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        );
        let (ok, pe, ne, nr, _, _) = root_checks(
            &o,
            s,
            e,
            &out.tr,
            &rg,
            Ghost::assume_new(),
            Ghost::assume_new(),
            Ghost::assume_new(),
        );
        let ours = [ok[0], ok[1], ok[2], ok[3], pe, ne, nr];
        let refs = attlist_default_refs_of(&o[s..e]).expect("a root has its references");
        res.push((ours, spec_answers(&o[..s], refs)));
    }
    // The loop over every root gives each constraint over all of them.
    let all = dflt_all(
        &o,
        &ss,
        &es,
        &out.tr,
        &out.ge,
        &gids2,
        &gend,
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    )
    .0;
    let mut want = [true; 7];
    for (_, w) in &res {
        for c in 0..7 {
            want[c] = want[c] && w[c];
        }
    }
    assert_eq!(all, want.to_vec(), "all roots of {}", show(x));
    Some(res)
}

fn show(x: &[u32]) -> String {
    x.iter()
        .map(|&c| char::from_u32(c).unwrap_or('?'))
        .collect()
}

/// Checks that ours and the spec's agree on every root of `x`; returns the roots' answers.
fn agree(x: &[u32], sa: bool) -> Option<Vec<[bool; 7]>> {
    let rs = both(x, sa)?;
    for (j, (ours, want)) in rs.iter().enumerate() {
        assert_eq!(ours, want, "root {j} of {}", show(x));
    }
    Some(rs.into_iter().map(|(o, _)| o).collect())
}

#[test]
fn hand_picked() {
    let t = [true; 7];
    let cases: Vec<(&str, Vec<[bool; 7]>)> = vec![
        ("<!ATTLIST e a CDATA 'v'>", vec![t]),
        ("<!ENTITY a 'x'><!ATTLIST e a CDATA '&a;'>", vec![t]),
        // Declared after the declaration: not bound there, so nothing to check.
        ("<!ATTLIST e a CDATA '&a;'><!ENTITY a '&#38;#0;'>", vec![t]),
        (
            "<!ENTITY a '&#38;#0;'><!ATTLIST e a CDATA '&a;'>",
            vec![[false, true, true, true, true, true, true]],
        ),
        (
            "<!ENTITY a '&#60;'><!ATTLIST e a CDATA '&a;'>",
            vec![[true, true, false, false, true, true, true]],
        ),
        (
            "<!ENTITY a '&#38;'><!ATTLIST e a CDATA '&a;'>",
            vec![[true, true, true, false, true, true, true]],
        ),
        (
            "<!ENTITY a '&a;'><!ATTLIST e a CDATA '&a;'>",
            vec![[true, true, true, true, true, true, false]],
        ),
        // Recursion only through a later declaration: not seen from the root.
        (
            "<!ENTITY a '&b;'><!ATTLIST e a CDATA '&a;'><!ENTITY b '&a;'>",
            vec![t],
        ),
        (
            "<!ENTITY a '&b;'><!ENTITY b '&a;'><!ATTLIST e a CDATA '&a;'>",
            vec![[true, true, true, true, true, true, false]],
        ),
        (
            // An unparsed entity is external too: in an attribute value it breaks both.
            "<!NOTATION n SYSTEM 'n'><!ENTITY u SYSTEM 'u' NDATA n><!ATTLIST e a CDATA '&u;'>",
            vec![[true, true, true, true, false, false, true]],
        ),
        (
            "<!ENTITY x SYSTEM 'x'><!ATTLIST e a CDATA '&x;'>",
            vec![[true, true, true, true, true, false, true]],
        ),
        // Two roots, each against the DTD before it.
        (
            "<!ATTLIST e a CDATA '&a;'><!ENTITY a '&#60;'><!ATTLIST f b CDATA '&a;'>",
            vec![t, [true, true, false, false, true, true, true]],
        ),
        // A root inside a parameter entity, read twice.
        (
            "<!ENTITY a '&#60;'><!ENTITY % p '<!ATTLIST e a CDATA \"&a;\">'>%p;%p;",
            vec![[true, true, false, false, true, true, true]; 2],
        ),
        ("<!ATTLIST e a CDATA #IMPLIED b CDATA '&#60;'>", vec![t]),
    ];
    for (x, want) in cases {
        let got = agree(&u(x), false).expect("the reading succeeds");
        assert_eq!(got, want, "roots of {x}");
    }
}

/// The internal subsets of the W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut roots, mut broken) = (0, 0, 0);
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            let (s, _) = pruvo_parser::document::rec_document(&t);
            let Some(s) = s else { continue };
            let Some(d) = &s.doctype else { continue };
            let Some(sub) = &d.subset else { continue };
            let x = t[sub.start..sub.end].to_vec();
            let sa = s.xml_end > 0 && pruvo_parser::entexempt::xml_standalone(&t, s.xml_end).0;
            if let Some(rs) = agree(&x, sa) {
                seen += 1;
                roots += rs.len();
                broken += rs.iter().filter(|r| r.iter().any(|b| !b)).count();
            }
        }
    }
    assert!(seen > 0, "no suite subset read");
    assert!(roots > 0, "no root compared");
    eprintln!(
        "The default values' constraints agreed with the spec on {seen} suite subsets, {roots} roots, {broken} breaking one"
    );
}
