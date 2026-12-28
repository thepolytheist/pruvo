//! The summary of the default values' measures (`dfltmeas::dmeas_all`, each root's references
//! over Bind's table masked to the entities declared before it, `dfltchecks::root_graph`, summed
//! by `measures::measure_roots`) is the spec's checker's (`interp::entities::dflt_summary`, over
//! the roots of `interp::params::dtd_roots_x`). Under a tight budget and a loose one, on
//! hand-picked internal subsets, and on those of the W3C suite once it has been fetched
//! (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::atroots::dtd_roots_of;
use pruvo_parser::bind::{RdX, bind_read};
use pruvo_parser::dfltmeas::dmeas_all;
use pruvo_parser::readbm::read_budgeted;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::entities::{dflt_summary, internal_entities_of};
use pruvo_spec::interp::measure::Sx;
use pruvo_spec::interp::params::{ReadBX, ReadX, dtd_roots_x};
use pruvo_spec::interp::refscan::{attlist_default_refs_of, rt_refs_of};
use std::collections::{BTreeMap, BTreeSet};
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

/// The budget of the reading itself: loose, so that it does not decide the outcome.
const READ: (u64, u64, u64) = (64, 100_000, 10_000_000);

/// Whether the references `refs`, read against the DTD as read `y`, reach a cycle (No Recursion
/// broken), decided from the spec's replacement texts and references alone.
fn spec_cycle(y: &[u32], refs: Vec<(bool, Vec<u32>)>) -> bool {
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
    seen.iter().any(|(a, n)| {
        let mut out: BTreeSet<(bool, Vec<u32>)> = BTreeSet::new();
        let mut todo = next(&(*a, n.clone()));
        while let Some(e) = todo.pop() {
            if out.insert(e.clone()) {
                todo.extend(next(&e));
            }
        }
        out.contains(&(false, n.clone())) || out.contains(&(true, n.clone()))
    })
}

/// Ours and the spec's summaries for the internal subset `x` under each budget; `None` when the
/// reading of `x` does not succeed. When some root reaches a cycle (decided here, on the spec's
/// side), ours must be `None` and the spec's is `None` too, since it defines no measures there;
/// otherwise the spec's is `Some` of `dflt_summary`.
fn both(x: &[u32], sa: bool) -> Option<Vec<(Option<Sx>, Option<Sx>)>> {
    let (rd, _, _, _, mut out) = bind_read(x, sa);
    if !matches!(rd, RdX::Ok) {
        return None;
    }
    let (rb, _, _ge2, gids2, gend, _) = read_budgeted(&mut out, sa, READ);
    let ReadBX::Ok(o, _, _) = rb else {
        return None;
    };
    let (ss, es, _) = dtd_roots_of(
        &o,
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    let (rr, roots, _own) = dtd_roots_x(sa, x);
    let ReadX::Ok(o2, _) = rr else {
        panic!("the spec's reading does not succeed");
    };
    assert_eq!(o, o2, "the DTD as read of {}", show(x));
    let cyclic = (0..ss.len()).any(|k| {
        let refs = attlist_default_refs_of(&o[ss[k]..es[k]]).expect("a root has its references");
        spec_cycle(&o[..ss[k]], refs)
    });
    let mut res = Vec::new();
    for b in BUDGETS {
        let c = (
            b.max_depth as u128 + 1,
            b.max_count as u128 + 1,
            b.max_size as u128 + 1,
        );
        let (ours, _) = dmeas_all(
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
        let want = if cyclic {
            None
        } else {
            Some(dflt_summary(
                &o2,
                Ghost::assume_new(),
                &roots,
                Ghost::assume_new(),
                b,
            ))
        };
        res.push((ours, want));
    }
    Some(res)
}

fn show(x: &[u32]) -> String {
    x.iter()
        .map(|&c| char::from_u32(c).unwrap_or('?'))
        .collect()
}

/// Checks that ours and the spec's agree on `x` under each budget; returns ours.
fn agree(x: &[u32], sa: bool) -> Option<Vec<Option<Sx>>> {
    let rs = both(x, sa)?;
    for (ours, want) in &rs {
        assert_eq!(ours, want, "subset {}", show(x));
    }
    Some(rs.into_iter().map(|r| r.0).collect())
}

#[test]
fn hand_picked() {
    let z = Some(Some((0, 0, 0)));
    let lol = "<!ENTITY a 'xy'><!ENTITY b '&a;&a;&a;'><!ENTITY c '&b;&b;&b;'><!ENTITY d '&c;&c;&c;'><!ATTLIST e a CDATA '&d;'>";
    let cases: Vec<(&str, [Option<Sx>; 2])> = vec![
        ("", [z; 2]),
        ("<!ATTLIST e a CDATA 'v'>", [z; 2]),
        ("<!ATTLIST e a CDATA '&amp;'>", [z; 2]),
        (
            "<!ENTITY a 'xyz'><!ATTLIST e a CDATA '&a;&a;'>",
            [Some(Some((1, 2, 6))); 2],
        ),
        // Declared after the declaration: not bound there, so it measures nothing.
        ("<!ATTLIST e a CDATA '&a;'><!ENTITY a 'xyz'>", [z; 2]),
        // Two roots: their measures add up, the depth is the larger; `b` is 3 characters.
        (
            "<!ENTITY a 'x'><!ENTITY b '&a;'><!ATTLIST e a CDATA '&b;'><!ATTLIST f b CDATA '&a;'>",
            [Some(Some((2, 3, 5))); 2],
        ),
        // Depth 4, 40 expansions, 171 characters: capped under the tight budget.
        (lol, [Some(Some((4, 11, 41))), Some(Some((4, 40, 171)))]),
        // A cycle reached from a root: none.
        ("<!ENTITY a '&a;'><!ATTLIST e a CDATA '&a;'>", [None; 2]),
        // Three roots without a cycle, then one with: none.
        (
            "<!ENTITY a 'x'><!ATTLIST e a CDATA '&a;'><!ATTLIST f a CDATA '&a;'><!ATTLIST g a CDATA '&a;'><!ENTITY b '&b;'><!ATTLIST h a CDATA '&b;'>",
            [None; 2],
        ),
        // Three roots without a cycle: each counts.
        (
            "<!ENTITY a 'x'><!ATTLIST e a CDATA '&a;'><!ATTLIST f a CDATA '&a;'><!ATTLIST g a CDATA '&a;'>",
            [Some(Some((1, 3, 3))); 2],
        ),
        // A root inside a parameter entity, read twice.
        (
            "<!ENTITY a 'xy'><!ENTITY % p '<!ATTLIST e a CDATA \"&a;\">'>%p;%p;",
            [Some(Some((1, 2, 4))); 2],
        ),
    ];
    for (x, want) in cases {
        let got = agree(&u(x), false).expect("the reading succeeds");
        assert_eq!(got, want.to_vec(), "subset {x}");
    }
}

/// The internal subsets of the W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut some) = (0, 0);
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
                if rs.iter().any(|r| matches!(r, Some(Some(m)) if m.1 > 0)) {
                    some += 1;
                }
            }
        }
    }
    assert!(seen > 0, "no suite subset read");
    eprintln!(
        "The default values' measures agreed with the spec on {seen} suite subsets, {some} with an expansion"
    );
}
