//! The first of the eight constraints of expansion that a document breaks
//! (`xresult::first_broken`, after `dtdb::dtd_b_state`'s budgeted reading succeeds) is the spec's
//! checker's (`interp::entities::expansion_first_broken`). On hand-picked documents, one or more
//! per constraint, and on the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::document::rec_document;
use pruvo_parser::dtdb::dtd_b_state;
use pruvo_parser::xresult::first_broken;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::entities::expansion_first_broken;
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

/// Ours and the spec's first broken constraint (8 for none) of the document `t`; `None` when the
/// recognizer rejects it, its internal subset breaks WFC PEs in Internal Subset, or the budgeted
/// reading of the subset decides the outcome.
fn both(t: &[u32]) -> Option<(u8, u8)> {
    let (s, _) = rec_document(t);
    let s = s?;
    let pes = s
        .doctype
        .as_ref()
        .and_then(|d| d.subset.as_ref())
        .is_none_or(|sub| sub.pes_ok);
    if !pes {
        return None;
    }
    let (e, rb, d, _) = dtd_b_state(t, &s, BUDGET, None);
    if e.is_some() {
        return None;
    }
    let ReadBX::Ok(mut o, _, _) = rb else {
        return None;
    };
    let (lo, _) = pruvo_parser::rtitems::text_legal_vec(&mut o);
    let (w, _, _, _, _, _, _) = first_broken(t, &s, Ghost::assume_new(), &o, &d, lo);
    // Past the eight, the spec's checker counts the unbudgeted reading's failures, which a
    // budgeted reading that succeeds rules out.
    let want = expansion_first_broken(t, 0).min(8);
    Some((w, want))
}

fn agree(t: &[u32]) -> Option<u8> {
    let (ours, want) = both(t)?;
    assert_eq!(
        ours,
        want,
        "document {:?}",
        t.iter()
            .map(|&c| char::from_u32(c).unwrap_or('?'))
            .collect::<String>()
    );
    Some(ours)
}

#[test]
fn hand_picked() {
    let cases: [(&str, u8); 14] = [
        ("<a/>", 8),
        ("<!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;</a>", 8),
        // No Recursion: through the element, and through a default value.
        ("<!DOCTYPE a [<!ENTITY e '&e;'>]><a>&e;</a>", 0),
        (
            "<!DOCTYPE a [<!ENTITY e '&e;'><!ATTLIST a x CDATA '&e;'>]><a/>",
            0,
        ),
        // Legal Character: in an entity value, and in the document element.
        ("<!DOCTYPE a [<!ENTITY e '&#0;'>]><a/>", 1),
        ("<a>&#0;</a>", 1),
        // `content`, No `<` in Attribute Values, and the `AttValue` text.
        ("<!DOCTYPE a [<!ENTITY e '<b>'>]><a>&e;</a>", 2),
        ("<!DOCTYPE a [<!ENTITY e '&#60;'>]><a x='&e;'/>", 3),
        ("<!DOCTYPE a [<!ENTITY e '&#38;'>]><a x='&e;'/>", 4),
        // Entity Declared: applies without a DTD, and not with a parameter-entity reference.
        ("<a>&e;</a>", 5),
        ("<!DOCTYPE a [<!ENTITY % p ''>%p;]><a>&e;</a>", 8),
        // Parsed Entity, and No External Entity References.
        (
            "<!DOCTYPE a [<!NOTATION n SYSTEM 'n'><!ENTITY e SYSTEM 'u' NDATA n>]><a>&e;</a>",
            6,
        ),
        ("<!DOCTYPE a [<!ENTITY e SYSTEM 'u'>]><a x='&e;'/>", 7),
        (
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'u'><!ATTLIST a x CDATA '&e;'>]><a/>",
            7,
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc)).unwrap_or_else(|| panic!("document {doc} is not compared"));
        assert_eq!(got, want, "document {doc}");
    }
}

/// The W3C suite documents up to 2 KiB that the recognizer accepts and whose reading succeeds.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut broken) = (0, 0);
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if let Some(w) = agree(&t) {
                seen += 1;
                if w < 8 {
                    broken += 1;
                }
            }
        }
    }
    assert!(seen > 0);
    eprintln!(
        "The first broken constraint agreed with the spec on {seen} suite documents, {broken} broken"
    );
}
