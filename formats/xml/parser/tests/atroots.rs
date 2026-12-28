//! The default values' roots of the DTD as read (`atroots::dtd_roots_of`, over the output of
//! `readbm::read_budgeted`) agree with the spec's checker (`interp::params::dtd_roots_x`): the same
//! `AttlistDecl`s, in order, each after the same prefix. And the reading records where each general
//! entity's binding declaration ends (`gepos`): that declaration is the item Bind's table names,
//! first written there.

mod common;

use pruvo_parser::atroots::dtd_roots_of;
use pruvo_parser::bind::{NONE, bind_read};
use pruvo_parser::readbm::read_budgeted;
use pruvo_spec::interp::params::{ReadBX, ReadX, dtd_roots_x};
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

const BUDGET: (u64, u64, u64) = (64, 100_000, 10_000_000);

/// The declarations of a run of declarations and white space, as spans: a comment ends at `-->`, a
/// processing instruction at `?>`, any other declaration at the first `>` outside quotes.
fn decls(o: &[u32]) -> Vec<(usize, usize)> {
    let (lt, gt, q1, q2) = (0x3C, 0x3E, 0x27, 0x22);
    let mut v = Vec::new();
    let mut i = 0;
    while i < o.len() {
        if o[i] != lt {
            i += 1;
            continue;
        }
        let rest = &o[i..];
        let end = if rest.starts_with(&u("<!--")) {
            (i + 4..o.len())
                .find(|&j| o[j..].starts_with(&u("-->")))
                .map(|j| j + 3)
        } else if rest.starts_with(&u("<?")) {
            (i + 2..o.len())
                .find(|&j| o[j..].starts_with(&u("?>")))
                .map(|j| j + 2)
        } else {
            let mut quote = None;
            let mut e = None;
            for (j, &c) in o.iter().enumerate().skip(i) {
                match quote {
                    Some(q) if c == q => quote = None,
                    Some(_) => {}
                    None if c == q1 || c == q2 => quote = Some(c),
                    None if c == gt => {
                        e = Some(j + 1);
                        break;
                    }
                    None => {}
                }
            }
            e
        };
        let Some(e) = end else { break };
        v.push((i, e));
        i = e;
    }
    v
}

/// Checks `x` read with standalone `sa`; returns the number of roots, or `None` when the budgeted
/// reading does not succeed. With `exact`, also checks that each binding declaration's record is
/// the end of its first occurrence in the DTD as read.
fn check(x: &[u32], sa: bool, exact: bool) -> Option<usize> {
    let (_, _, _, _, mut out) = bind_read(x, sa);
    let (rb, _, ge, gids, gend, _) = read_budgeted(&mut out, sa, BUDGET);
    let ReadBX::Ok(o, _, _) = rb else {
        return None;
    };
    let (ss, es, _) = dtd_roots_of(
        &o,
        Ghost::assume_new(),
        Ghost::assume_new(),
        Ghost::assume_new(),
    );
    let (rd, want, _) = dtd_roots_x(sa, x);
    let ReadX::Ok(o2, _) = rd else {
        panic!("the budgeted reading succeeds but the reading does not: {x:02X?}");
    };
    assert_eq!(o, o2, "the DTD as read differs: {x:02X?}");
    assert_eq!(
        ss.len(),
        want.len(),
        "the number of roots differs: {x:02X?}"
    );
    for (j, r) in want.iter().enumerate() {
        assert_eq!(ss[j], r.0, "root {j} starts elsewhere: {x:02X?}");
        assert_eq!(o[ss[j]..es[j]].to_vec(), r.3, "root {j} differs: {x:02X?}");
    }
    // Each entry's binding declaration, as Bind's tree holds it, ends where the record says.
    for (i, &k) in ge.gk.iter().enumerate() {
        if k == NONE {
            continue;
        }
        let q = ge.gq[i];
        assert_eq!(
            gids[k][q],
            Some(i),
            "entry {i} is not its declaration's: {x:02X?}"
        );
        let it = out.tr.infos[k].items[q];
        let d = &out.tr.texts[k][it.start..it.end];
        let e = gend[i];
        assert!(
            e >= d.len() && e <= o.len(),
            "entry {i}'s record is out of range: {x:02X?}"
        );
        assert_eq!(
            &o[e - d.len()..e],
            d,
            "entry {i}'s record is not its declaration's end: {x:02X?}"
        );
        if exact {
            let first = decls(&o)
                .into_iter()
                .find(|&(a, b)| &o[a..b] == d)
                .map(|(_, b)| b);
            assert_eq!(
                first,
                Some(e),
                "entry {i}'s declaration is first written elsewhere: {x:02X?}"
            );
        }
    }
    Some(ss.len())
}

#[test]
fn hand_picked() {
    let cases = [
        ("", Some(0)),
        ("<!ATTLIST e a CDATA 'v'>", Some(1)),
        (
            "<!ATTLIST e a CDATA 'v'> <!ATTLIST e b CDATA #IMPLIED>",
            Some(2),
        ),
        (
            "<!ENTITY a '<!ATTLIST e a CDATA \"v\">'> <!ATTLIST e a CDATA '&a;'>",
            Some(1),
        ),
        (
            "<!ENTITY % p '<!ATTLIST e a CDATA \"v\">'> %p; %p;",
            Some(2),
        ),
        (
            "<!ENTITY % p '<!ENTITY a \"1\">'> <!ENTITY a '0'> %p; <!ATTLIST e a CDATA '&a;'>",
            Some(1),
        ),
        (
            "<!ENTITY % p '<!ENTITY a \"1\">'> %p; <!ENTITY a '0'> <!ATTLIST e a CDATA '&a;'>",
            Some(1),
        ),
        (
            "<!ENTITY % e SYSTEM 'u'> <!ATTLIST e a CDATA 'v'> %e; <!ATTLIST e b CDATA 'v'>",
            Some(1),
        ),
        ("<!--<!ATTLIST e a CDATA 'v'>--> <?pi <!ATTLIST?>", Some(0)),
        ("<!ENTITY % p '%p;'> %p;", Some(0)),
    ];
    for (s, n) in cases {
        let x = u(s);
        assert_eq!(check(&x, false, true), n, "roots of {s}");
    }
    // Standalone: the unread external reference does not stop the processing after it.
    let x = u("<!ENTITY % e SYSTEM 'u'> <!ATTLIST e a CDATA 'v'> %e; <!ATTLIST e b CDATA 'v'>");
    assert_eq!(check(&x, true, true), Some(2));
}

/// The internal subsets of the W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut roots) = (0, 0);
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            let (s, _) = pruvo_parser::document::rec_document(&t);
            let Some(s) = s else { continue };
            let Some(d) = &s.doctype else { continue };
            let Some(sub) = &d.subset else { continue };
            let x = t[sub.start..sub.end].to_vec();
            if let Some(n) = check(&x, false, false) {
                seen += 1;
                roots += n;
            }
        }
    }
    assert!(seen > 0, "no suite subset read");
    eprintln!("The roots agreed with the spec on {seen} suite subsets, {roots} roots in all");
}
