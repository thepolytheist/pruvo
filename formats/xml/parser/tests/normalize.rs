//! The parser's normalize stage agrees with the spec's checker (`pruvo_xml_spec::interp::normalize`),
//! which is proven equal to the same definition, on hand-picked texts, on generated ones and on
//! the W3C suite after decoding (decision 0018, section 7).

mod common;

use pruvo_xml::decl::decode;
use pruvo_xml::normalize::le_norm_in_place;
use pruvo_xml_spec::interp::normalize::le_norm_of;

fn agree(s: &[u32]) {
    let cr = s.contains(&0x0D);
    // The stage may be told of a carriage return that is not there, never the reverse.
    for cr in [cr, true] {
        let (r, _) = le_norm_in_place(s.to_vec(), cr);
        assert_eq!(r, le_norm_of(s), "le_norm {s:02X?}");
    }
}

#[test]
fn hand_picked() {
    let cases: &[&[u32]] = &[
        &[],
        &[0x0D],
        &[0x0A],
        &[0x0D, 0x0A],
        &[0x0A, 0x0D],
        &[0x0D, 0x0D],
        &[0x0D, 0x0D, 0x0A],
        &[0x0D, 0x0A, 0x0A],
        &[0x0D, 0x0A, 0x0D, 0x0A],
        &[0x61, 0x0D],
        &[0x0D, 0x61, 0x0D, 0x0A, 0x62, 0x0D],
        &[0x85, 0x2028, 0x0D, 0x85],
    ];
    for s in cases {
        agree(s);
    }
}

/// A small deterministic generator (xorshift), so the test needs no dependency.
fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

#[test]
fn generated() {
    let pool: &[u32] = &[
        0x0D, 0x0D, 0x0A, 0x0A, 0x20, 0x61, 0x09, 0x85, 0x2028, 0x1F600,
    ];
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    for _ in 0..20_000 {
        let len = (next(&mut state) % 40) as usize;
        let s: Vec<u32> = (0..len)
            .map(|_| pool[(next(&mut state) >> 8) as usize % pool.len()])
            .collect();
        agree(&s);
    }
}

/// Every file of the W3C suite (`.xml`, `.ent`, `.dtd`) that `decl::decode` accepts, once the
/// suite has been fetched; see `common::suite_files`. Files that fail to decode are skipped.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml", "ent", "dtd"], u64::MAX) else {
        return;
    };
    let (mut seen, mut with_cr) = (0, 0);
    for (_, x) in &files {
        if let (Ok((s, _)), _) = decode(x) {
            with_cr += usize::from(s.contains(&0x0D));
            agree(&s);
            seen += 1;
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("le_norm agreed with le_norm_of on {seen} suite files ({with_cr} with a CR)");
}
