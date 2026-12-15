//! The replacement texts of the general entities in the DTD as read (`gerts::ge_rts`), by entry of
//! Bind's table, agree with the spec's checker (`interp::entities::internal_entities_of` over the
//! DTD as read): on hand-picked internal subsets, and on those of the W3C suite once it has been
//! fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::bind::{RdX, bind_read};
use pruvo_parser::gerts::{ge_names, ge_rts};
use pruvo_spec::interp::entities::internal_entities_of;
use pruvo_spec::interp::params::{ReadBX, dtd_read_bx};
use std::collections::BTreeMap;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn is_space(c: u32) -> bool {
    c == 0x20 || c == 0x9 || c == 0xA || c == 0xD
}

/// The name of the general-entity declaration `d` (`<!ENTITY` S Name ...).
fn decl_name(d: &[u32]) -> Vec<u32> {
    let mut i = 8;
    while is_space(d[i]) {
        i += 1;
    }
    let mut j = i;
    while !is_space(d[j]) {
        j += 1;
    }
    d[i..j].to_vec()
}

/// The replacement texts by name from `ge_rts`, and from the spec's checker, on the subset `x`;
/// `None` when the reading fails.
type Rts = BTreeMap<Vec<u32>, Vec<u32>>;

fn both(x: &[u32], sa: bool) -> Option<(Rts, Rts)> {
    let (rd, _, _, _, out) = bind_read(x, sa);
    if !matches!(rd, RdX::Ok) {
        return None;
    }
    let (rts, _) = ge_rts(
        &out.tr,
        &out.ge,
        vstd::prelude::Ghost::assume_new(),
        vstd::prelude::Ghost::assume_new(),
    );
    let mut ours = Rts::new();
    for (i, r) in rts.iter().enumerate() {
        if let Some(r) = r {
            let k = out.ge.gk[i];
            let it = out.tr.infos[k].items[out.ge.gq[i]];
            let n = decl_name(&out.tr.texts[k][it.start..it.end]);
            assert!(ours.insert(n, r.clone()).is_none());
        }
    }
    check_names(&out);
    let ReadBX::Ok(o, _, _) = dtd_read_bx(sa, (1 << 20, 1 << 40, 1 << 40), x) else {
        panic!("the spec's reading of {x:02X?} does not succeed");
    };
    let (ns, rs) = internal_entities_of(&o);
    let mut want = Rts::new();
    for (n, r) in ns.into_iter().zip(rs) {
        want.insert(n, r);
    }
    Some((ours, want))
}

/// The sorted names of `ge_names` are those of the entries with a binding declaration, each with
/// its entry, in order.
fn check_names(out: &pruvo_parser::bind::BindOut) {
    let (gn, _) = ge_names(
        &out.tr,
        &out.ge,
        vstd::prelude::Ghost::assume_new(),
        vstd::prelude::Ghost::assume_new(),
    );
    let l = &gn.names;
    let name = |x: usize| l.u[l.v[x].start..l.v[x].name_end].to_vec();
    let mut want: Vec<Vec<u32>> = Vec::new();
    for (i, &k) in out.ge.gk.iter().enumerate() {
        if k < out.tr.texts.len() {
            let it = out.tr.infos[k].items[out.ge.gq[i]];
            want.push(decl_name(&out.tr.texts[k][it.start..it.end]));
        }
    }
    want.sort();
    let got: Vec<Vec<u32>> = l.s.iter().map(|&x| name(x)).collect();
    assert_eq!(got, want);
    for (x, &i) in gn.ids.iter().enumerate() {
        let k = out.ge.gk[i];
        let it = out.tr.infos[k].items[out.ge.gq[i]];
        assert_eq!(name(x), decl_name(&out.tr.texts[k][it.start..it.end]));
    }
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
        "<!ENTITY a 'x'><!ENTITY a 'y'>",
        "<!ENTITY a '&#60;b/>&#x26;c;&d;'>",
        "<!ENTITY a '&#0;'>",
        "<!ENTITY a SYSTEM 'u'><!ENTITY a 'x'>",
        "<!NOTATION n SYSTEM 'u'><!ENTITY a SYSTEM 'u' NDATA n><!ENTITY b \"q'q\">",
        "<!ENTITY % p '<!ENTITY a \"x\">'> %p; <!ENTITY a 'y'>",
        "<!ENTITY % p '<!ENTITY &#37; q \"<!ENTITY a &#38;#39;z&#38;#39;>\">'> %p; %q; %q;",
        "%p; <!ENTITY a 'x'>",
        "<!ENTITY % e SYSTEM 'u'> %e; <!ENTITY a 'x'>",
    ];
    let mut read = 0;
    for s in cases {
        for sa in [false, true] {
            if agree(&u(s), sa) {
                read += 1;
            }
        }
    }
    // Two readings fail with WFC Entity Declared: standalone, a top-level `%p;` or `%q;` whose
    // entity the subset itself does not declare.
    assert_eq!(read, 2 * cases.len() - 2);
}

/// The internal subsets of the W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, b) in &files {
        if let (Ok(t), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t);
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
    eprintln!("The replacement texts agreed with the spec on {seen} suite subsets");
}
