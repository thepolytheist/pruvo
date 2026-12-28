//! The budgeted reading of the internal subset (`readbm::read_budgeted`, over the tree
//! `bind::bind_read` builds) agrees with the spec's checker (`interp::params::dtd_read_bx`): the
//! outcome, the DTD as read, the cutoff flag and the measure, or the failure's rule or the limit,
//! on hand-picked subsets under several budgets, and on the W3C suite's internal subsets.

mod common;

use pruvo_parser::bind::bind_read;
use pruvo_parser::readbm::read_budgeted;
use pruvo_spec::interp::params::{ReadBX, dtd_read_bx};
use pruvo_spec::model::Limit;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn show(r: &ReadBX) -> String {
    match r {
        ReadBX::Ok(o, c, m) => format!(
            "ok {:?} cut={c} m={m:?}",
            String::from_iter(o.iter().map(|&x| char::from_u32(x).unwrap_or('?')))
        ),
        ReadBX::Fail(rule) => format!("fail {}", rule.id()),
        ReadBX::Limit(l) => format!(
            "limit {}",
            match l {
                Limit::EntityExpansionDepth => "depth",
                Limit::EntityExpansionCount => "count",
                Limit::EntityExpansionSize => "size",
            }
        ),
        ReadBX::Fuel => "fuel".to_string(),
    }
}

/// Whether the budgeted reading agrees with the spec's checker on `x`, standalone `sa`, budget
/// `lim`.
fn agree(x: &[u32], sa: bool, lim: (u64, u64, u64)) {
    let (_, _, _, _, mut out) = bind_read(x, sa);
    let (ours, _, _, _, _, _) = read_budgeted(&mut out, sa, lim);
    let want = dtd_read_bx(sa, lim, x);
    assert_eq!(
        show(&ours),
        show(&want),
        "subset {x:02X?}, standalone {sa}, budget {lim:?}"
    );
}

const BUDGETS: [(u64, u64, u64); 6] = [
    (64, 100_000, 10_000_000),
    (0, 100, 1000),
    (1, 1, 1000),
    (2, 3, 10),
    (1, 100, 3),
    (3, 5, 40),
];

#[test]
fn agrees_with_spec() {
    let cases = [
        "",
        " ",
        "<!ENTITY a 'x'>",
        "<!ENTITY % p '<!ENTITY a \"x\">'> %p;",
        "%p;",
        "%p; <!ENTITY a 'x'> <!ATTLIST e a CDATA #IMPLIED>",
        "<!ENTITY % p '%p;'> %p;",
        "<!ENTITY % p '&#37;q;'> <!ENTITY % q '&#37;p;'> %p;",
        "<!ENTITY % p '&#37;q;'> %p; <!ENTITY % q '<!ENTITY e SYSTEM \"x\">'> %p; <!ENTITY e 'safe'>",
        "<!ENTITY % a '<!--x-->'> <!ENTITY % b '&#37;a;&#37;a;&#37;a;'> <!ENTITY % c '&#37;b;&#37;b;&#37;b;'> %c; %c;",
        "<!ENTITY % q '<!ENTITY &#37; p \"<!--x-->\"> &#37;p;'> %q;%p;",
        "<!ENTITY % e SYSTEM 'u'> %e; <!ENTITY a 'x'> <!ATTLIST e a CDATA 'v'>",
        "<!ENTITY % p '<!ELEMENT'> %p;",
        "<!ENTITY % p '<!ENTITY &#37; q \"<!ENTITY a &#38;#39;x&#38;#39;>\">'> %p; %q; %q;",
    ];
    for s in cases {
        let x = u(s);
        for sa in [false, true] {
            for lim in BUDGETS {
                agree(&x, sa, lim);
            }
        }
    }
}

/// Nested inclusions add up: two inclusions of `c`, each including `b` three times, each
/// including `a` three times, are 26 inclusions three deep, copying `2 * (9 + 3 * 9 + 9 * 8)`
/// characters; a depth limit of 2 stops the reading.
#[test]
fn nested_fan_out() {
    let x = u(
        "<!ENTITY % a '<!--x-->'> <!ENTITY % b '&#37;a;&#37;a;&#37;a;'> <!ENTITY % c '&#37;b;&#37;b;&#37;b;'> %c; %c;",
    );
    let (_, _, _, _, mut out) = bind_read(&x, false);
    let (r, _, _, _, _, _) = read_budgeted(&mut out, false, BUDGETS[0]);
    let ReadBX::Ok(_, _, m) = r else {
        panic!("the reading does not succeed: {}", show(&r));
    };
    assert_eq!(m, (3, 26, 216));
    let (r, _, _, _, _, _) = read_budgeted(&mut out, false, (2, 100, 1000));
    assert_eq!(show(&r), "limit depth");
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
            let x = t[sub.start..sub.end].to_vec();
            for lim in [BUDGETS[0], BUDGETS[3]] {
                agree(&x, false, lim);
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no suite subset read");
    eprintln!("The budgeted reading agreed with the spec on {seen} suite subsets");
}
