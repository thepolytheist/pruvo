//! The events `rec_element` records tile the element it finds, and each one matches its
//! production by the spec's checkers (`w_stag`, `w_empty_elem_tag`, `w_etag`, `w_char_data`,
//! `w_reference`, `w_cd_sect`, `w_comment`, `w_pi`, and `is_name` for a tag's name), on
//! hand-picked texts and on every `<` of the W3C suite's documents up to 2 KiB that decode
//! (decision 0018, section 7).

mod common;

use pruvo_xml::element::{Kind, rec_element};
use pruvo_xml_spec::interp::cdata::w_cd_sect;
use pruvo_xml_spec::interp::chardata::w_char_data;
use pruvo_xml_spec::interp::comment::w_comment;
use pruvo_xml_spec::interp::element::{w_empty_elem_tag, w_etag, w_stag};
use pruvo_xml_spec::interp::names::is_name;
use pruvo_xml_spec::interp::pi::w_pi;
use pruvo_xml_spec::interp::references::w_reference;

fn check_at(t: &[u32], k: usize) -> usize {
    let (r, evs, _, _) = rec_element(t, k);
    let Some(j) = r else {
        return 0;
    };
    assert!(
        !evs.is_empty(),
        "no events for the element at {k} in {t:02X?}"
    );
    assert_eq!(evs[0].start, k);
    assert_eq!(evs[evs.len() - 1].end, j);
    for w in evs.windows(2) {
        assert_eq!(
            w[0].end, w[1].start,
            "events do not tile at {k} in {t:02X?}"
        );
    }
    for e in &evs {
        assert!(e.start < e.end);
        let ends = match e.kind {
            Kind::STag => w_stag(t, e.start),
            Kind::EmptyTag => w_empty_elem_tag(t, e.start),
            Kind::ETag => w_etag(t, e.start),
            Kind::CharData => w_char_data(t, e.start),
            Kind::Ref => w_reference(t, e.start),
            Kind::CData => w_cd_sect(t, e.start),
            Kind::Comment => w_comment(t, e.start),
            Kind::PI => w_pi(t, e.start),
        };
        assert!(
            ends.get(e.end),
            "{:?} at {}..{} in {t:02X?}",
            e.kind,
            e.start,
            e.end
        );
        if matches!(e.kind, Kind::STag | Kind::EmptyTag) {
            assert!(
                is_name(&t[e.start + 1..e.name_end]),
                "tag name at {} in {t:02X?}",
                e.start
            );
            assert!(e.name_end <= e.end);
        }
    }
    evs.len()
}

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

#[test]
fn hand_picked() {
    for s in [
        "<a/>",
        "<a></a>",
        "<a b='c'>text &amp; &#x20; <b/><![CDATA[<x>]]><!-- c --><?p x?></a>",
        "<a><b><c/></b>tail</a>",
        "<a:b c:d='e'>x</a:b>",
    ] {
        let t = u(s);
        assert!(check_at(&t, 0) > 0, "no element in {s}");
    }
}

/// Every `<` of the W3C suite's `.xml` documents up to 2 KiB that `decl::decode` accepts, once
/// the suite has been fetched; see `common::suite_files`.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let mut seen = 0;
    let mut events = 0;
    for (_, x) in &files {
        if let (Ok((t, _)), _) = pruvo_xml::decl::decode(x) {
            for k in 0..t.len() {
                if t[k] == 0x3C {
                    events += check_at(&t, k);
                }
            }
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("checked {events} events on {seen} suite files");
}
