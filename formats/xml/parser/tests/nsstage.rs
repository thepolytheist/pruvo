//! The DTD side of the namespace name rules (`nsstage::ns_dtd_stage`) is the spec's checkers'
//! (`interp::nsnames::dtd_qnames_x`, `dtd_ncnames_x`) at the document's split, on the documents
//! whose internal subset is read within the budget: on hand-picked documents, and on the W3C suite
//! once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::document::rec_document;
use pruvo_parser::dtdb::dtd_b_state;
use pruvo_parser::nsstage::ns_dtd_stage;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::nsnames::{dtd_ncnames_x, dtd_qnames_x};
use pruvo_spec::interp::params::ReadBX;
use vstd::prelude::Ghost;

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

const BUDGET: Budget = Budget {
    max_depth: 64,
    max_count: 100_000,
    max_size: 10_000_000,
};

/// Ours, after checking it against the spec's; `None` when the stage does not run: the recognizer
/// rejects the document, its internal subset breaks WFC PEs in Internal Subset, or the budgeted
/// reading of the subset does not succeed.
fn agree(t: &[u32]) -> Option<(bool, bool)> {
    let (s, _) = rec_document(t);
    let s = s?;
    let sub = s.doctype.as_ref().and_then(|d| d.subset.as_ref());
    if !sub.is_none_or(|sub| sub.pes_ok) {
        return None;
    }
    let (e, rb, d, _) = dtd_b_state(t, &s, BUDGET, None);
    let o = match (e, rb) {
        (None, ReadBX::Ok(o, _, _)) => o,
        _ => return None,
    };
    let (q, n, _) = ns_dtd_stage(t, &s, Ghost::assume_new(), &o, &d);
    let x: Vec<u32> = sub.map_or(Vec::new(), |sub| t[sub.start..sub.end].to_vec());
    let (i, j) = (s.body.el_start, s.body.el_end);
    let doc = || {
        t.iter()
            .map(|&c| char::from_u32(c).unwrap_or('?'))
            .collect::<String>()
    };
    assert_eq!(q, dtd_qnames_x(t, &x, &o, i), "QName, document {:?}", doc());
    assert_eq!(
        n,
        dtd_ncnames_x(t, &x, &o, i, j),
        "NCName, document {:?}",
        doc()
    );
    Some((q, n))
}

#[test]
fn hand_picked() {
    let cases: Vec<(&str, bool, bool)> = vec![
        ("<r/>", true, true),
        ("<a:r/>", true, true),
        ("<!DOCTYPE a:r><a:r/>", true, true),
        ("<!DOCTYPE :r><r/>", false, true),
        (
            "<!DOCTYPE r [<!ELEMENT a:b (c:d, (e | f:g)*)>]><r/>",
            true,
            true,
        ),
        (
            "<!DOCTYPE r [<!ELEMENT a:b (c:d, (e | :g)*)>]><r/>",
            false,
            true,
        ),
        (
            "<!DOCTYPE r [<!ELEMENT a (#PCDATA | b:c | d)*>]><r/>",
            true,
            true,
        ),
        (
            "<!DOCTYPE r [<!ELEMENT a (#PCDATA | b:c:d)*>]><r/>",
            false,
            true,
        ),
        (
            "<!DOCTYPE r [<!ATTLIST a:b c:d CDATA #IMPLIED>]><r/>",
            true,
            true,
        ),
        (
            "<!DOCTYPE r [<!ATTLIST a:b c:: CDATA #IMPLIED>]><r/>",
            false,
            true,
        ),
        (
            "<!DOCTYPE r [<!ATTLIST a b NOTATION (n | m:o) #IMPLIED>]><r/>",
            true,
            false,
        ),
        ("<!DOCTYPE r [<!ENTITY a:b 'x'>]><r/>", true, false),
        (
            "<!DOCTYPE r [<!ENTITY a 'x'><!ATTLIST r v CDATA '&a;'>]><r/>",
            true,
            true,
        ),
        (
            "<!DOCTYPE r [<!ENTITY a:b 'x'><!ATTLIST r v CDATA '&a:b;'>]><r/>",
            true,
            false,
        ),
        (
            "<!DOCTYPE r [<!ENTITY a 'x&b:c;'><!ENTITY b:c 'y'>]><r/>",
            true,
            false,
        ),
        (
            "<!DOCTYPE r [<!ENTITY % p:e '<!ELEMENT a EMPTY>'>]><r/>",
            true,
            false,
        ),
        (
            "<!DOCTYPE r [<!ENTITY % e '<!ELEMENT a:b:c EMPTY>'>%e;]><r/>",
            false,
            true,
        ),
        ("<!DOCTYPE r [<!NOTATION n:m SYSTEM 'x'>]><r/>", true, false),
        ("<!DOCTYPE r [<?p:i x?>]><r/>", true, false),
        ("<!DOCTYPE r [<!ENTITY a:b 'x'>]><r>&a:b;</r>", true, false),
        (
            "<!DOCTYPE r [<!ENTITY a 'x'>]><r v='&a;'>&a;</r>",
            true,
            true,
        ),
    ];
    for (doc, wq, wn) in cases {
        let got = agree(&u(doc)).unwrap_or_else(|| panic!("document {doc} is not compared"));
        assert_eq!(got, (wq, wn), "document {doc}");
    }
}

/// The W3C suite documents up to 2 KiB that reach the stage.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if agree(&t).is_some() {
                seen += 1;
            }
        }
    }
    assert!(seen > 0);
    eprintln!("ns_dtd_stage agrees with dtd_qnames_x and dtd_ncnames_x on {seen} W3C documents");
}

/// Every mutation-corpus input up to 2 KiB that `decl::decode` accepts and that reaches the stage,
/// after line-end normalization (decision 0018: each stage is also tested on the mutation corpus).
/// The corpus is local, so this runs only with `--ignored`; see `common::corpus_files`.
#[test]
#[ignore = "needs the local mutation corpus (formats/xml/fuzz/mutation/corpus/bytes)"]
fn mutation_corpus() {
    let Some(files) = common::corpus_files(2048) else {
        return;
    };
    let mut seen = 0;
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(x) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if agree(&t).is_some() {
                seen += 1;
            }
        }
    }
    eprintln!("ns_dtd_stage agrees with dtd_qnames_x and dtd_ncnames_x on {seen} corpus inputs");
}

/// The document element's references on their own (`nswalk::nc_walk`), so that a walk that
/// accepted every name would fail here even where the DTD side already answers false.
#[test]
fn element_references() {
    let cases: Vec<(&str, bool)> = vec![
        ("<!DOCTYPE r [<!ENTITY a 'x'>]><r>&a;</r>", true),
        ("<!DOCTYPE r [<!ENTITY a 'x'>]><r v='&a;'/>", true),
        ("<!DOCTYPE r [<!ENTITY a:b 'x'>]><r>&a:b;</r>", false),
        ("<!DOCTYPE r [<!ENTITY a:b 'x'>]><r v='&a:b;'/>", false),
        (
            "<!DOCTYPE r [<!ENTITY a:b 'x'>]><r><s v='x&a:b;'/></r>",
            false,
        ),
        ("<r>&#58;&lt;</r>", true),
    ];
    for (doc, want) in cases {
        let t = u(doc);
        let (s, _) = rec_document(&t);
        let s = s.unwrap_or_else(|| panic!("document {doc} is not recognized"));
        let (got, _) = pruvo_parser::nswalk::nc_walk(&t, &s.body);
        assert_eq!(got, want, "document {doc}");
    }
}
