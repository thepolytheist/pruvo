//! The parser's decode stage agrees with the spec's checker (`pruvo_spec::interp::encoding`), which
//! is proven equal to the same definitions, on hand-picked byte sequences and on many generated
//! ones (decision 0018, section 7: each stage is tested against the corresponding piece of
//! `interp/`).

use pruvo_parser::decode::{detect_bytes, utf8_decode_bytes, utf16_decode_bytes};
use pruvo_spec::interp::encoding::{detect_x, utf8_decode_x, utf16_decode_x};

fn agree(x: &[u8]) {
    assert_eq!(detect_bytes(x), detect_x(x), "detect {x:02X?}");
    for start in 0..=x.len().min(4) {
        let (p, ok, _) = utf8_decode_bytes(x, start);
        assert_eq!(
            (p, ok),
            utf8_decode_x(x, start),
            "UTF-8 {x:02X?} from {start}"
        );
        for be in [true, false] {
            let (p, ok, _) = utf16_decode_bytes(x, start, be);
            assert_eq!(
                (p, ok),
                utf16_decode_x(x, start, be),
                "UTF-16 {x:02X?} from {start}"
            );
        }
    }
}

#[test]
fn hand_picked() {
    let cases: &[&[u8]] = &[
        b"",
        b"<a/>",
        &[0xEF, 0xBB, 0xBF, b'<', b'a', b'/', b'>'],
        &[0xFE, 0xFF, 0x00, 0x3C],
        &[0xFF, 0xFE, 0x3C, 0x00],
        &[0x00, 0x3C, 0x00, 0x3F],
        &[0x3C, 0x00, 0x3F, 0x00],
        &[0x00, 0x00, 0xFE, 0xFF],
        &[0x4C, 0x6F, 0xA7, 0x94],
        &[0xC3, 0xA9],
        &[0xC0, 0x80],
        &[0xED, 0xA0, 0x80],
        &[0xF4, 0x90, 0x80, 0x80],
        &[0xF0, 0x9F, 0x98, 0x80],
        &[0xD8, 0x3D, 0xDE, 0x00],
        &[0xDC, 0x00],
        &[0x00],
    ];
    for x in cases {
        agree(x);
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
    // Bytes drawn mostly from the values that matter to detection and decoding.
    let pool: &[u8] = &[
        0x00, 0x3C, 0x3F, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xA7, 0xBB, 0xBF, 0xC2, 0xDF,
        0xD8, 0xDB, 0xDC, 0xE0, 0xED, 0xEF, 0xF0, 0xF4, 0xFE, 0xFF,
    ];
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    for _ in 0..20_000 {
        let len = (next(&mut state) % 12) as usize;
        let x: Vec<u8> = (0..len)
            .map(|_| {
                let r = next(&mut state);
                if r.is_multiple_of(4) {
                    r as u8
                } else {
                    pool[(r >> 8) as usize % pool.len()]
                }
            })
            .collect();
        agree(&x);
    }
}

// --- The whole stage: `decl::decode` against `bytes_chars_x` -----------------------------------

use pruvo_parser::decl::decode;
use pruvo_spec::interp::encoding::bytes_chars_x;

fn agree_stage(x: &[u8]) {
    let (r, _) = decode(x);
    assert_eq!(r, bytes_chars_x(x), "decode {x:02X?}");
}

/// `s` encoded as UTF-16 in the byte order `be`, with or without a byte order mark.
fn utf16(s: &str, be: bool, mark: bool) -> Vec<u8> {
    let mut out = Vec::new();
    if mark {
        out.extend_from_slice(if be { &[0xFE, 0xFF] } else { &[0xFF, 0xFE] });
    }
    for u in s.encode_utf16() {
        let [hi, lo] = u.to_be_bytes();
        if be {
            out.extend_from_slice(&[hi, lo]);
        } else {
            out.extend_from_slice(&[lo, hi]);
        }
    }
    out
}

#[test]
fn declarations() {
    let names = [
        "UTF-8",
        "utf-8",
        "UTF-16",
        "utf-16",
        "UTF-16BE",
        "UTF-16LE",
        "ISO-8859-1",
        "x",
        "",
    ];
    let tails = [
        "?>",
        " ?>",
        " standalone='yes'?>",
        " standalone=\"no\" ?>",
        " standalone='maybe'?>",
        "?",
    ];
    let mut docs: Vec<String> = vec![
        "<a/>".into(),
        "<?xml version='1.0'?><a/>".into(),
        "<?xml version=\"1.0\" ?><a/>".into(),
        "<?xml version='1.0' standalone='yes'?><a/>".into(),
        "<?xml version='1.x' encoding='UTF-8'?><a/>".into(),
        "<?xml  version = '1.0'  encoding = 'UTF-8' ?><a/>".into(),
        "<?xml version='1.0' encoding='UTF-8'".into(),
        "<?xml version='1.0' encoding=UTF-8?><a/>".into(),
        "<?xml".into(),
    ];
    for n in names {
        for t in tails {
            docs.push(format!("<?xml version='1.0' encoding='{n}'{t}<a/>"));
            docs.push(format!("<?xml version=\"1.0\" encoding=\"{n}\"{t}<a/>"));
        }
    }
    for d in &docs {
        agree_stage(d.as_bytes());
        let mut bom = vec![0xEF, 0xBB, 0xBF];
        bom.extend_from_slice(d.as_bytes());
        agree_stage(&bom);
        for be in [true, false] {
            for mark in [true, false] {
                agree_stage(&utf16(d, be, mark));
            }
        }
    }
}

#[test]
fn generated_stage() {
    let pool: &[u8] =
        b"<?xml version='1.0' encoding=\"UTF-16LE\" standalone='yes'?>\x00\xFE\xFF\xC3\xA9 ";
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    for _ in 0..20_000 {
        let len = (next(&mut state) % 40) as usize;
        let x: Vec<u8> = (0..len)
            .map(|_| pool[(next(&mut state) >> 8) as usize % pool.len()])
            .collect();
        agree_stage(&x);
    }
}

/// Every file of the W3C suite, when it has been fetched (`scripts/fetch-xmlts.sh`).
#[test]
fn w3c_suite() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../oracle/xmlts");
    let mut stack = vec![root];
    let mut seen = 0;
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p
                .extension()
                .is_some_and(|x| x == "xml" || x == "ent" || x == "dtd")
                && let Ok(x) = std::fs::read(&p)
            {
                agree_stage(&x);
                seen += 1;
            }
        }
    }
    eprintln!("decode agreed with bytes_chars_x on {seen} suite files");
}
