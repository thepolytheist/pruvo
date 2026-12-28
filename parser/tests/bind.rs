//! Bind's reading of the internal subset (`bind::bind_read`) agrees with the spec's checker
//! (`interp::params::dtd_read_x`) on hand-picked subsets: the outcome, the rule a failure names,
//! and the cutoff flag.

mod common;

use pruvo_parser::bind::{RdX, bind_read};
use pruvo_spec::interp::params::{ReadX, dtd_read_x};

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn show_ours(r: &RdX, cut: bool) -> String {
    match r {
        RdX::Ok => format!("ok cut={cut}"),
        RdX::Fail(rule) => format!("fail {}", rule.id()),
        RdX::Fuel => "fuel".to_string(),
    }
}

fn show_spec(r: &ReadX) -> String {
    match r {
        ReadX::Ok(_, cut) => format!("ok cut={cut}"),
        ReadX::Fail(rule) => format!("fail {}", rule.id()),
        ReadX::Fuel => "fuel".to_string(),
    }
}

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
        "<!ENTITY % p '<!ENTITY a %q;>'> %p;",
        "<!ENTITY % p SYSTEM 'u'> %p; <!ENTITY a 'x'>",
        "<!ENTITY % p '<!ENTITY &#37; q \"<!ENTITY b &#39;y&#39;>\">'> %p; %q;",
        "<!ENTITY % p 'a'> <!ENTITY % p '<!ENTITY a \"x\">'> %p;",
        "<!ENTITY % p '<!ENTITY &#37; r \"x\">'> %p; %r;",
        "<!ENTITY % e ''> %e; %e; %e;",
        "<!ENTITY % p '&#37;q;'> %p; <!ENTITY % q '<!ENTITY a \"x\">'> %p;",
    ];
    for s in cases {
        let x = u(s);
        for sa in [false, true] {
            let (ours, _, cut, _, _) = bind_read(&x, sa);
            let spec = dtd_read_x(sa, &x);
            assert_eq!(
                show_ours(&ours, cut),
                show_spec(&spec),
                "subset {s:?}, standalone {sa}"
            );
        }
    }
}

/// Deep nesting of parameter entities runs on Bind's explicit stack, not the native one: a chain
/// of references many thousands deep reads, on a thread with a small stack.
#[test]
fn deep_nesting_uses_no_native_stack() {
    let n = 20_000;
    let mut s = String::from("<!ENTITY % e0 '<!ENTITY a \"x\">'>");
    for i in 1..=n {
        s.push_str(&format!(" <!ENTITY % e{i} '&#37;e{};'>", i - 1));
    }
    s.push_str(&format!(" %e{n};"));
    let x = u(&s);
    let r = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let (ours, _, cut, _, _) = bind_read(&x, false);
            show_ours(&ours, cut)
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(r, "ok cut=false");
}

/// The names of the general entities `o` declares, each with its first declaration's text, as the
/// subset recognizer splits `o` (whole declarations and white space).
fn first_ges(o: &[u32]) -> std::collections::BTreeMap<Vec<u32>, Vec<u32>> {
    let mut t = o.to_vec();
    t.extend(u("]>"));
    let (end, sub, _, _) = pruvo_parser::doctype::rec_subset_close(&t, 0, false);
    assert!(end.is_some(), "the DTD as read is a subset");
    let mut m = std::collections::BTreeMap::new();
    for it in &sub.items {
        if let pruvo_parser::skeleton::Part::Decl = it.kind {
            let (nm, _) = pruvo_parser::entnames::ge_item_name(&t, it.start, it.end);
            if let Some((a, b)) = nm {
                m.entry(t[a..b].to_vec())
                    .or_insert_with(|| t[it.start..it.end].to_vec());
            }
        }
    }
    m
}

/// Bind's table of general-entity bindings (`getab`) names, for each general entity the DTD as
/// read declares, its first declaration.
/// Whether Bind's table agrees with the first declarations of the spec's DTD as read for the
/// subset `x`; `false` when the spec's reading does not succeed.
fn ge_agree(x: &[u32], sa: bool) -> bool {
    let (ours, _, _, _, out) = bind_read(x, sa);
    let ReadX::Ok(o, _) = dtd_read_x(sa, x) else {
        return false;
    };
    assert!(matches!(ours, RdX::Ok));
    let want = first_ges(&o);
    let mut got = std::collections::BTreeMap::new();
    for i in 0..out.ge.gk.len() {
        let k = out.ge.gk[i];
        if k != pruvo_parser::bind::NONE {
            let it = out.tr.infos[k].items[out.ge.gq[i]];
            let t = &out.tr.texts[k];
            let (nm, _) = pruvo_parser::entnames::ge_item_name(t, it.start, it.end);
            let (a, b) = nm.expect("an entry is a general-entity declaration");
            got.insert(t[a..b].to_vec(), t[it.start..it.end].to_vec());
        }
    }
    assert_eq!(got, want, "subset {x:02X?}, standalone {sa}");
    true
}

/// The names of a list of `badnames`, as a set.
fn names_of(nl: &pruvo_parser::badnames::Names) -> std::collections::BTreeSet<Vec<u32>> {
    nl.v.iter()
        .map(|a| nl.u[a.start..a.name_end].to_vec())
        .collect()
}

/// Whether the three lists of names (`badnames::bad_names`) agree with the spec checker's names
/// bound to unparsed entities, external entities and values with a `<` in the DTD as read
/// (`interp::entities::kind_names`), and are sorted; `false` when the spec's reading does not
/// succeed.
fn kinds_agree(x: &[u32], sa: bool) -> bool {
    let (ours, _, _, _, out) = bind_read(x, sa);
    let ReadX::Ok(o, _) = dtd_read_x(sa, x) else {
        return false;
    };
    assert!(matches!(ours, RdX::Ok));
    let (l0, l1, l2, _) = pruvo_parser::badnames::bad_names(
        &out.tr,
        &out.ge,
        vstd::prelude::Ghost::assume_new(),
        vstd::prelude::Ghost::assume_new(),
    );
    for (kind, nl) in [(0u8, &l0), (1, &l1), (2, &l2)] {
        let want: std::collections::BTreeSet<Vec<u32>> =
            pruvo_spec::interp::entities::kind_names(&o, kind)
                .into_iter()
                .collect();
        assert_eq!(
            names_of(nl),
            want,
            "subset {x:02X?}, standalone {sa}, kind {kind}"
        );
        assert_eq!(nl.s.len(), nl.v.len());
        let sorted: Vec<&[u32]> =
            nl.s.iter()
                .map(|&i| &nl.u[nl.v[i].start..nl.v[i].name_end])
                .collect();
        assert!(
            sorted.windows(2).all(|w| w[0] <= w[1]),
            "kind {kind} is sorted"
        );
    }
    true
}

#[test]
fn kinds_agree_with_spec() {
    let cases = [
        "",
        "<!ENTITY a 'x'>",
        "<!ENTITY a SYSTEM 'u'> <!ENTITY b SYSTEM 'u' NDATA n> <!ENTITY c PUBLIC 'p' 'u'  NDATA  n >",
        "<!ENTITY a '<'> <!ENTITY b '&#60;'> <!ENTITY c '&#x3C;'> <!ENTITY d '&#x3c;x'> <!ENTITY e '&lt;'>",
        "<!ENTITY a \"a&#61;b\"> <!ENTITY b '&#38;#60;'> <!ENTITY c \"'<'\"> <!ENTITY d '%p;'>",
        "<!ENTITY a 'x'> <!ENTITY a SYSTEM 'u'> <!ENTITY b SYSTEM 'u'> <!ENTITY b '<'>",
        "<!ENTITY % p '<!ENTITY a SYSTEM \"u\" NDATA n>'> %p; <!ENTITY a '<'>",
        "<!ENTITY % p '<!ENTITY q \"&#60;\">'> %p; %p; <!ENTITY r SYSTEM 'u'>",
        "<!ENTITY a SYSTEM 'u'NDATA n><!ENTITY b SYSTEM \"u\">",
        "<!ENTITY lt '&#38;#60;'> <!ENTITY gt '&#62;'> <!ENTITY amp '&#38;#38;'>",
    ];
    for s in cases {
        let x = u(s);
        for sa in [false, true] {
            kinds_agree(&x, sa);
        }
    }
}

/// The internal subsets of the W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn ge_bindings_w3c_suite() {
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
            if ge_agree(&x, false) {
                assert!(kinds_agree(&x, false));
                seen += 1;
            }
        }
    }
    assert!(seen > 0, "no suite subset read");
    eprintln!("Bind's general-entity bindings agreed with the spec on {seen} suite subsets");
}

#[test]
fn ge_bindings_agree_with_spec() {
    let cases = [
        "",
        "<!ENTITY a 'x'>",
        "<!ENTITY a 'x'> <!ENTITY a 'y'>",
        "<!ENTITY % p '<!ENTITY a \"x\">'> %p; <!ENTITY a 'y'>",
        "<!ENTITY a 'y'> <!ENTITY % p '<!ENTITY a \"x\">'> %p;",
        "<!ENTITY % p '<!ENTITY b \"x\">'> %p; %p; <!ENTITY c SYSTEM 'u' NDATA n>",
        "<!ENTITY g \"<!ENTITY e 'x'>\"> <!ENTITY e 'y'>",
        "<!ENTITY % p SYSTEM 'u'> %p; <!ENTITY a 'x'>",
        "<!ENTITY % p '&#37;q;'> <!ENTITY % q '<!ENTITY a \"x\">'> %p; %q; <!ENTITY b 'z'>",
        "<!ENTITY % e ''> %e; <!ENTITY  a  PUBLIC 'p' 'u' > %e;",
    ];
    for s in cases {
        let x = u(s);
        for sa in [false, true] {
            ge_agree(&x, sa);
        }
    }
}
