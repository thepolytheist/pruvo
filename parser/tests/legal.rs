//! WFC Legal Character on what the document writes: the document element's character references
//! (`legal::elem_legal`) and each declaration of the internal subset (`doctype::rec_markupdecl`
//! with its legal flag, through `lex::ev_legal`, `decls::rec_entity_decl` and
//! `legal::attlist_legal`) give the spec's checkers' answers (`interp::refscan::element_char_refs_of`
//! with `interp::refgraph::char_refs_ok`, and `interp::expansion::is_int_subset_legal_chars`, which
//! holds of a subset exactly when it holds of each of its declarations). On hand-picked documents
//! and subsets, and on those of the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::doctype::rec_markupdecl;
use pruvo_parser::legal::elem_legal;
use pruvo_parser::rtitems::{text_legal, text_legal_vec};
use pruvo_parser::rtrefs::{scan_ev, scan_p};
use pruvo_parser::skeleton::Part;
use pruvo_spec::interp::expansion::is_int_subset_legal_chars;
use pruvo_spec::interp::params::{ReadX, dtd_roots_x};
use pruvo_spec::interp::refgraph::char_refs_ok;
use pruvo_spec::interp::refscan::{ScX, element_char_refs_of};

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn show(x: &[u32]) -> String {
    x.iter()
        .map(|&c| char::from_u32(c).unwrap_or('?'))
        .collect()
}

/// Ours and the spec's answers for the document `t`: the element's character references, and the
/// internal subset's declarations; `None` when it is not a document.
type Pair = (bool, bool);

fn both(t: &[u32]) -> Option<(Pair, Option<Pair>)> {
    let (s, _) = pruvo_parser::document::rec_document(t);
    let s = s?;
    let (i, j) = (s.body.el_start, s.body.el_end);
    // With and without what the scan for entity references saw (`docroots::doc_roots`).
    let evs = s.body.events.as_slice();
    let (_, chr, _) = scan_ev(&t[i..j], ScX::Content, false, evs, i);
    let (ours_e, _) = elem_legal(t, i, j, evs, chr);
    assert_eq!(ours_e, elem_legal(t, i, j, evs, true).0);
    let cs = element_char_refs_of(&t[i..j]).expect("an element has its character references");
    let want_e = char_refs_ok(&cs);
    assert!(chr || cs.is_empty(), "a character reference not seen");
    let sub = s
        .doctype
        .as_ref()
        .and_then(|d| d.subset.as_ref())
        .map(|sub| {
            let mut ours = true;
            for it in &sub.items {
                if matches!(it.kind, Part::Decl) {
                    let (r, _, l, _) = rec_markupdecl(t, it.start, true);
                    assert_eq!(
                        r,
                        Some(it.end),
                        "the declaration ends where the skeleton says"
                    );
                    ours = ours && l;
                }
            }
            let x = &t[sub.start..sub.end];
            let want = is_int_subset_legal_chars(x);
            // The whole subset at once, as the outcome reads it.
            assert_eq!(text_legal(x).0, want, "subset {}", show(x));
            // And the DTD as read, when the reading succeeds.
            let sa = s.xml_end > 0 && pruvo_parser::entexempt::xml_standalone(t, s.xml_end).0;
            if let (ReadX::Ok(o, _), _, _) = dtd_roots_x(sa, x) {
                let want_o = is_int_subset_legal_chars(&o);
                assert_eq!(text_legal(&o).0, want_o, "the DTD as read of {}", show(x));
                // In place, leaving the text as it was.
                let mut o2 = o.clone();
                assert_eq!(
                    text_legal_vec(&mut o2).0,
                    want_o,
                    "in place, the DTD as read of {}",
                    show(x)
                );
                assert_eq!(o2, o);
            }
            (ours, want)
        });
    Some(((ours_e, want_e), sub))
}

/// Checks that ours and the spec's agree on `t`; returns ours.
fn agree(t: &[u32]) -> Option<(bool, Option<bool>)> {
    let ((oe, we), sub) = both(t)?;
    assert_eq!(oe, we, "element of {}", show(t));
    if let Some((os, ws)) = sub {
        assert_eq!(os, ws, "subset of {}", show(t));
    }
    Some((oe, sub.map(|p| p.0)))
}

/// Pieces of content around runs of text shorter and longer than those the search for `&#` passes
/// over: the references found, read ahead by the events or not, and the legality of the character
/// references are the spec's.
#[test]
fn long_runs_of_text() {
    let pieces = [
        "",
        "&#65;",
        "&#0;",
        "&amp;",
        "<b a='&#0;'/>",
        "<b a='x &lt; y'>&gt;</b>",
        "<!-- &#0; -->",
        "<![CDATA[&#0;&amp;<]]>",
        "<?p &#0;?>",
    ];
    for n in [1, 15, 16, 17, 63, 64, 65, 200] {
        let run = "x#;".repeat(n)[..n].to_string();
        for a in pieces {
            for b in pieces {
                for doc in [
                    format!("<r>{a}{run}{b}</r>"),
                    format!("<r>{run}{a}{b}{run}</r>"),
                ] {
                    let t = u(&doc);
                    assert!(agree(&t).is_some(), "a document: {doc}");
                    let (s, _) = pruvo_parser::document::rec_document(&t);
                    let b = s.expect("a document").body;
                    let el = &t[b.el_start..b.el_end];
                    for cr in [false, true] {
                        assert_eq!(
                            scan_ev(el, ScX::Content, cr, &b.events, b.el_start).0,
                            scan_p(el, ScX::Content, cr).0,
                            "references of {doc}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn hand_picked() {
    let cases: Vec<(&str, (bool, Option<bool>))> = vec![
        ("<r/>", (true, None)),
        ("<r>&#65;&#x42;</r>", (true, None)),
        ("<r>&#0;</r>", (false, None)),
        ("<r a='&#1;'/>", (false, None)),
        ("<r><![CDATA[&#0;]]><!-- &#0; --></r>", (true, None)),
        (
            "<!DOCTYPE r [<!ENTITY a 'x&#65;'>]><r/>",
            (true, Some(true)),
        ),
        (
            "<!DOCTYPE r [<!ENTITY a 'x&#0;'>]><r/>",
            (true, Some(false)),
        ),
        (
            "<!DOCTYPE r [<!ENTITY % p 'x&#xFFFE;'>]><r/>",
            (true, Some(false)),
        ),
        (
            "<!DOCTYPE r [<!ENTITY a SYSTEM 'x&#0;'>]><r/>",
            (true, Some(true)),
        ),
        (
            "<!DOCTYPE r [<!ATTLIST r a CDATA '&#0;'>]><r/>",
            (true, Some(false)),
        ),
        (
            "<!DOCTYPE r [<!ATTLIST r a CDATA #FIXED '&#9;&amp;'>]><r/>",
            (true, Some(true)),
        ),
        (
            "<!DOCTYPE r [<!-- &#0; --><?p &#0;?><!ELEMENT r ANY>]><r/>",
            (true, Some(true)),
        ),
        (
            "<!DOCTYPE r [<!ENTITY % p 'a'> %p; <!ENTITY b '&#0;'>]><r/>",
            (true, Some(false)),
        ),
        // A declaration read from a parameter entity: legal as written, not as read.
        (
            "<!DOCTYPE r [<!ENTITY % p '<!ENTITY b \"&#38;#0;\">'> %p;]><r/>",
            (true, Some(true)),
        ),
    ];
    for (doc, want) in cases {
        let got = agree(&u(doc)).expect("a document");
        assert_eq!(got, want, "document {doc}");
    }
}

/// The W3C suite documents up to 2 KiB that the recognizer accepts.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut subsets, mut broken) = (0, 0, 0);
    for (_, b) in &files {
        if let (Ok((t, cr)), _) = pruvo_parser::decl::decode(b) {
            let (t, _) = pruvo_parser::normalize::le_norm_in_place(t, cr);
            if let Some((e, s)) = agree(&t) {
                seen += 1;
                if s.is_some() {
                    subsets += 1;
                }
                if !e || s == Some(false) {
                    broken += 1;
                }
            }
        }
    }
    assert!(seen > 0);
    eprintln!(
        "Legal Character agreed with the spec on {seen} suite documents, {subsets} with a subset, {broken} breaking it"
    );
}
