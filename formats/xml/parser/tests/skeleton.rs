//! The skeleton `rec_document` records (decision 0018, section 1): its parts follow each other
//! from the start of the text to its end; the `Misc` items, white space and PE references match
//! their productions by the spec's checkers (`w_misc`, `w_s`, `w_comment`, `w_pi`,
//! `w_pe_reference`, `w_xml_decl`); and the internal subset and the document element are those of
//! the spec's split (`interp::split::document_split`). The internal subset's rules read off the
//! skeleton (`check::subset_result`) agree with `interp::dtd::check_int_subset`, and Element Type
//! Match (`check::type_match_result`) with `interp::document::is_document_type_match`, and Unique
//! Att Spec (`check::unique_att_result`) with `interp::document::is_document_unique_att_spec` and
//! with a direct comparison of the recorded attribute names. On hand-picked texts and on the W3C
//! suite's documents up to 2 KiB.

mod common;

use pruvo_xml::check::{subset_result, type_match_result, unique_att_result};
use pruvo_xml::doctype::rec_markupdecl;
use pruvo_xml::document::rec_document;
use pruvo_xml::element::Kind;
use pruvo_xml::skeleton::{Item, Part, Skeleton};
use pruvo_xml_spec::interp::comment::w_comment;
use pruvo_xml_spec::interp::common::w_s;
use pruvo_xml_spec::interp::document::{is_document_type_match, is_document_unique_att_spec};
use pruvo_xml_spec::interp::dtd::check_int_subset;
use pruvo_xml_spec::interp::element::w_attribute;
use pruvo_xml_spec::interp::names::is_name;
use pruvo_xml_spec::interp::pi::w_pi;
use pruvo_xml_spec::interp::references::w_pe_reference;
use pruvo_xml_spec::interp::split::document_split;
use pruvo_xml_spec::interp::xml_decl::{w_misc, w_xml_decl};

/// The items cover `[i, j)` and each matches its production; `misc` says which kinds may occur.
fn check_items(t: &[u32], v: &[Item], i: usize, j: usize, misc: bool) {
    let mut k = i;
    for it in v {
        assert_eq!(it.start, k, "items do not tile at {k} in {t:02X?}");
        assert!(it.start < it.end);
        let ok = match it.kind {
            Part::S => w_s(t, it.start).get(it.end),
            Part::Comment => misc && w_comment(t, it.start).get(it.end),
            Part::PI => misc && w_pi(t, it.start).get(it.end),
            Part::PERef => !misc && w_pe_reference(t, it.start).get(it.end),
            Part::Decl => !misc && rec_markupdecl(t, it.start, false).0 == Some(it.end),
        };
        assert!(ok, "{:?} at {}..{} in {t:02X?}", it.kind, it.start, it.end);
        if misc {
            assert!(w_misc(t, it.start).get(it.end));
        }
        k = it.end;
    }
    assert_eq!(k, j, "items end at {k}, not {j}, in {t:02X?}");
}

/// Whether `c` is [3] `S`.
fn is_space(c: u32) -> bool {
    c == 0x20 || c == 0x9 || c == 0xA || c == 0xD
}

/// The attributes each tag records: after white space, a name that ends at the first character
/// that cannot continue it, an `Attribute` ending where the tag says, and after the last one only
/// white space and the tag's `>` or `/>`; and whether some tag repeats a name.
fn check_atts(t: &[u32], s: &Skeleton) -> bool {
    let mut repeats = false;
    for ev in &s.body.events {
        if !matches!(ev.kind, Kind::STag | Kind::EmptyTag) {
            continue;
        }
        let mut k = ev.name_end;
        let atts = &s.body.atts[ev.att_lo..ev.att_hi];
        for a in atts {
            assert!(
                k < a.start,
                "no white space before the attribute at {} in {t:02X?}",
                a.start
            );
            assert!(t[k..a.start].iter().all(|&c| is_space(c)));
            assert!(is_name(&t[a.start..a.name_end]));
            assert!(
                !is_name(&t[a.start..a.name_end + 1]),
                "the name at {} goes on in {t:02X?}",
                a.start
            );
            assert!(
                w_attribute(t, a.start).get(a.end),
                "attribute at {} in {t:02X?}",
                a.start
            );
            k = a.end;
        }
        let close: &[u32] = if ev.kind == Kind::EmptyTag {
            &[0x2F, 0x3E]
        } else {
            &[0x3E]
        };
        assert!(ev.end >= k + close.len());
        assert!(t[k..ev.end - close.len()].iter().all(|&c| is_space(c)));
        assert_eq!(
            &t[ev.end - close.len()..ev.end],
            close,
            "tag end in {t:02X?}"
        );
        for (x, a) in atts.iter().enumerate() {
            for b in &atts[x + 1..] {
                if t[a.start..a.name_end] == t[b.start..b.name_end] {
                    repeats = true;
                }
            }
        }
    }
    repeats
}

fn check(t: &[u32]) -> Option<Skeleton> {
    let (r, _) = rec_document(t);
    let split = document_split(t);
    assert_eq!(r.is_some(), split.is_some(), "document {t:02X?}");
    let s = r?;
    let (x, i, j) = split?;
    assert_eq!(
        (s.body.el_start, s.body.el_end),
        (i, j),
        "element in {t:02X?}"
    );
    if s.xml_end > 0 {
        assert!(w_xml_decl(t, 0).get(s.xml_end));
    }
    let subset: &[u32] = match &s.doctype {
        Some(d) => {
            check_items(t, &s.misc1, s.xml_end, d.start, true);
            assert!(is_name(&t[d.name_start..d.name_end]));
            check_items(t, &s.misc2, d.end, s.body.el_start, true);
            match &d.subset {
                Some(sub) => {
                    check_items(t, &sub.items, sub.start, sub.end, false);
                    &t[sub.start..sub.end]
                }
                None => &[],
            }
        }
        None => {
            check_items(t, &s.misc1, s.xml_end, s.body.el_start, true);
            assert!(s.misc2.is_empty());
            &[]
        }
    };
    assert_eq!(subset, &x[..], "internal subset in {t:02X?}");
    assert_eq!(
        subset_result(t, &s),
        check_int_subset(&x),
        "subset rules in {t:02X?}"
    );
    assert_eq!(
        type_match_result(t, &s).0,
        is_document_type_match(t),
        "type match in {t:02X?}"
    );
    assert_eq!(
        !check_atts(t, &s),
        is_document_unique_att_spec(t),
        "unique attribute names in {t:02X?}"
    );
    assert_eq!(
        unique_att_result(t, &s).0,
        is_document_unique_att_spec(t),
        "unique att spec in {t:02X?}"
    );
    check_items(t, &s.body.misc, s.body.el_end, t.len(), true);
    assert_eq!(s.body.events[0].start, i);
    assert_eq!(s.body.events[s.body.events.len() - 1].end, j);
    Some(s)
}

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn hand_picked() {
    for s in [
        "<a/>",
        "<?xml version='1.0'?>\n<!-- c --><?p?> <a/> <!--d-->",
        "<!DOCTYPE a><a/>",
        "<!DOCTYPE a SYSTEM 'x'><a/>",
        "<!DOCTYPE a []><a/>",
        "<!DOCTYPE a [ <!ENTITY % e 'x'> %e; <!ELEMENT a ANY> <!-- c --> ] > <a/>",
        "<!DOCTYPE a [ <!ENTITY % e 'x'> <!ENTITY f '%e;'> ]><a/>",
        "<!DOCTYPE a [ <!ENTITY % e '&#37;x'> <!ENTITY f SYSTEM '%e;'> <!-- %e; --> <?p %e;?> ]><a/>",
        "<?xml version='1.0' standalone='yes'?><!DOCTYPE a PUBLIC 'p' 's' [<!ATTLIST a b CDATA '1'>]><!--x--><a/>\n",
        "<a><b></a></b>",
        "<a><b/></ab>",
        "<ab><a></a></ab >",
        "<a>x<b>y<c/>&amp;<![CDATA[z]]><?p?><!--c--></b ></a>",
        "<a:b></a:c>",
        "<a x='1' y=\"2\"><b x = '1' x='2'/></a>",
        "<a xmlns:p='u' p:x='1' x='2'  ></a>",
        "<a x='1' x='2'/>",
        "<a b='' c='' d='' e='' f='' g='' h='' b=''/>",
        "<a h='' g='' f='' e='' d='' c='' bb='' b=''><b ab='1' a='2'/></a>",
        "<a><b><c><d x='1' y='2' z='3' y='4'></d></c></b></a>",
        "<a><b/><c x='1'/><d/>text</a>",
    ] {
        let t = u(s);
        assert!(check(&t).is_some(), "no skeleton for {s}");
    }
    for s in [
        "",
        "<a/><b/>",
        "<!DOCTYPE a [<a/>",
        "<?xml version='1.0'?><?xml version='1.0'?><a/>",
    ] {
        assert!(check(&u(s)).is_none(), "a skeleton for {s}");
    }
}

/// The W3C suite's `.xml` documents up to 2 KiB that `decl::decode` accepts, with their line ends
/// normalized, once the suite has been fetched; see `common::suite_files`.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut yes, mut subsets, mut pes, mut etm, mut uas) = (0, 0, 0, 0, 0, 0);
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_xml::decl::decode(x) {
            let (n, _) = pruvo_xml::normalize::le_norm_in_place(t, cr);
            if let Some(s) = check(&n) {
                yes += 1;
                if subset_result(&n, &s) != pruvo_xml_spec::rules::WfResult::WellFormed {
                    pes += 1;
                }
                if !type_match_result(&n, &s).0 {
                    etm += 1;
                }
                if !unique_att_result(&n, &s).0 {
                    uas += 1;
                }
                if s.doctype.is_some_and(|d| d.subset.is_some()) {
                    subsets += 1;
                }
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!(
        "checked {yes} skeletons ({subsets} with an internal subset, {pes} breaking PEs in Internal Subset, {etm} breaking Element Type Match, {uas} breaking Unique Att Spec) on {seen} suite files"
    );
}

/// The local mutation corpus (`formats/xml/fuzz/mutation/corpus/bytes`), when present: `cargo test --release
/// -p pruvo-xml --test skeleton -- --ignored`.
#[test]
#[ignore]
fn mutation_corpus() {
    let Some(files) = common::corpus_files(2048) else {
        return;
    };
    let (mut seen, mut yes, mut etm, mut uas) = (0, 0, 0, 0);
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_xml::decl::decode(x) {
            let (n, _) = pruvo_xml::normalize::le_norm_in_place(t, cr);
            if let Some(s) = check(&n) {
                yes += 1;
                if !type_match_result(&n, &s).0 {
                    etm += 1;
                }
                if !unique_att_result(&n, &s).0 {
                    uas += 1;
                }
            }
            seen += 1;
        }
    }
    eprintln!(
        "checked {yes} skeletons ({etm} breaking Element Type Match, {uas} breaking Unique Att Spec) on {seen} corpus inputs"
    );
}
