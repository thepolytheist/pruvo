//! The references of a replacement text (`rtrefs::refs_of`) agree with the spec's checkers
//! (`interp::refscan::rt_refs_of`, `rt_char_refs_of`), in content and in attribute values: on
//! hand-picked texts, and on the replacement texts of the W3C suite's internal subsets once it has
//! been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_parser::pframe::rt_one;
use pruvo_parser::rtrefs::refs_of;
use pruvo_spec::interp::refscan::{rt_char_refs_of, rt_refs_of};

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

type Refs = Option<Vec<(bool, Vec<u32>)>>;

fn ours(in_att: bool, cr: bool, r: &[u32]) -> Refs {
    let (x, _) = rt_one(r);
    let (v, _) = refs_of(in_att, cr, r, &x);
    v.map(|v| {
        v.into_iter()
            .map(|(a, s, e)| (a, r[s..e].to_vec()))
            .collect()
    })
}

/// Whether `r` is in the grammar of each context, checked against the spec in all four modes.
fn agree(r: &[u32]) -> (bool, bool) {
    for in_att in [false, true] {
        assert_eq!(
            ours(in_att, false, r),
            rt_refs_of(in_att, r),
            "text {r:02X?}, in_att {in_att}"
        );
        assert_eq!(
            ours(in_att, true, r),
            rt_char_refs_of(in_att, r),
            "text {r:02X?}, in_att {in_att}, char refs"
        );
    }
    (
        ours(false, false, r).is_some(),
        ours(true, false, r).is_some(),
    )
}

#[test]
fn hand_picked() {
    let cases: [(&str, (bool, bool)); 14] = [
        ("", (true, true)),
        ("x", (true, true)),
        ("&a;", (true, true)),
        ("x&a;y&#38;z&b;", (true, true)),
        ("<b/>", (true, false)),
        ("<b c='&d;'>&e;</b>", (true, false)),
        ("<b c=\"&d;&#60;\"/>&#x26;", (true, false)),
        ("<b>", (false, false)),
        ("</b>", (false, false)),
        ("<b></c>", (true, false)),
        ("a\"b'c", (true, true)),
        ("&", (false, false)),
        ("<!--&a;--><?p &b;?><![CDATA[&c;]]>&d;", (true, false)),
        ("&a", (false, false)),
    ];
    for (r, want) in cases {
        assert_eq!(agree(&u(r)), want, "text {r}");
    }
}

/// The replacement texts of the internal subsets of the W3C suite documents up to 2 KiB.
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
            let (_, rts) =
                pruvo_spec::interp::entities::internal_entities_of(&t[sub.start..sub.end]);
            for r in rts {
                agree(&r);
                seen += 1;
            }
        }
    }
    assert!(seen > 0, "no replacement text read");
    eprintln!("The references agreed with the spec on {seen} suite replacement texts");
}
