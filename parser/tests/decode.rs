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

/// One of `xs`, chosen by the generator.
fn pick<'a>(state: &mut u64, xs: &[&'a str]) -> &'a str {
    xs[(next(state) >> 8) as usize % xs.len()]
}

/// Declarations built from a template, so that most generated inputs reach the declaration
/// scan: each field's spacing, quotes and value vary (including wrong ones), fields may be left
/// out, and some inputs are cut short or have one byte changed. Each is tried in UTF-8, with a
/// byte-order mark, and in UTF-16 in both byte orders with and without a mark.
#[test]
fn generated_declarations() {
    let ws = ["", " ", "  ", "\t", "\n", "\r\n", " \t "];
    let eq = ["=", " =", "= ", " = ", "\t=\n", "", "=="];
    let q = ["'", "\"", "'", "\""];
    let versions = ["1.0", "1.1", "1.", "1.00", "2.0", ""];
    let encodings = [
        "UTF-8",
        "utf-8",
        "UTF-16",
        "utf-16",
        "UTF-16LE",
        "UTF-16BE",
        "ISO-8859-1",
        "US-ASCII",
        "EBCDIC",
        "x",
        "8bit",
        "UTF_8",
        "",
        "UTF-8 ",
    ];
    let sds = ["yes", "no", "YES", "maybe", ""];
    let tails = ["<a/>", "<a>\u{e9}</a>", "", "<a/>\u{1F600}", "<"];
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let (mut ok, mut err) = (0, 0);
    for _ in 0..4_000 {
        let mut d = String::from("<?xml");
        if !next(&mut state).is_multiple_of(8) {
            d += pick(&mut state, &ws[1..]);
            d += "version";
            d += pick(&mut state, &eq);
            let qv = pick(&mut state, &q);
            d += &format!("{qv}{}{qv}", pick(&mut state, &versions));
        }
        if !next(&mut state).is_multiple_of(3) {
            d += pick(&mut state, &ws);
            d += "encoding";
            d += pick(&mut state, &eq);
            let qe = pick(&mut state, &q);
            let qe2 = if next(&mut state).is_multiple_of(16) {
                pick(&mut state, &q)
            } else {
                qe
            };
            d += &format!("{qe}{}{qe2}", pick(&mut state, &encodings));
        }
        if next(&mut state).is_multiple_of(3) {
            d += pick(&mut state, &ws);
            d += "standalone";
            d += pick(&mut state, &eq);
            let qs = pick(&mut state, &q);
            d += &format!("{qs}{}{qs}", pick(&mut state, &sds));
        }
        d += pick(&mut state, &ws);
        d += if next(&mut state).is_multiple_of(16) {
            "?"
        } else {
            "?>"
        };
        d += pick(&mut state, &tails);
        let mut forms = vec![d.clone().into_bytes()];
        let mut bom = vec![0xEF, 0xBB, 0xBF];
        bom.extend_from_slice(d.as_bytes());
        forms.push(bom);
        for be in [true, false] {
            for mark in [true, false] {
                forms.push(utf16(&d, be, mark));
            }
        }
        for mut x in forms {
            match next(&mut state) % 8 {
                0 if !x.is_empty() => x.truncate((next(&mut state) >> 8) as usize % x.len()),
                1 if !x.is_empty() => {
                    let i = (next(&mut state) >> 8) as usize % x.len();
                    x[i] = (next(&mut state) >> 16) as u8;
                }
                _ => {}
            }
            agree_stage(&x);
            if bytes_chars_x(&x).is_ok() {
                ok += 1;
            } else {
                err += 1;
            }
        }
    }
    // Both outcomes are reached often, so the template exercises acceptance and rejection.
    assert!(ok > 1_000 && err > 1_000, "{ok} accepted, {err} rejected");
}

/// Every file of the W3C suite, when it has been fetched (`scripts/fetch-xmlts.sh`). An absent
/// suite skips the test; once it is there, a directory, entry or file that cannot be listed,
/// examined or read fails it.
#[test]
fn w3c_suite() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../oracle/xmlts");
    match std::fs::metadata(&root) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("W3C suite not fetched; skipped");
            return;
        }
        Err(e) => panic!("stat {}: {e}", root.display()),
        Ok(_) => {}
    }
    let mut stack = vec![root];
    let mut seen = 0;
    while let Some(dir) = stack.pop() {
        let entries =
            std::fs::read_dir(&dir).unwrap_or_else(|e| panic!("read {}: {e}", dir.display()));
        for e in entries {
            let p = e
                .unwrap_or_else(|e| panic!("entry of {}: {e}", dir.display()))
                .path();
            let meta =
                std::fs::metadata(&p).unwrap_or_else(|e| panic!("stat {}: {e}", p.display()));
            if meta.is_dir() {
                stack.push(p);
            } else if p
                .extension()
                .is_some_and(|x| x == "xml" || x == "ent" || x == "dtd")
            {
                let x = std::fs::read(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()));
                agree_stage(&x);
                seen += 1;
            }
        }
    }
    assert!(seen > 0, "no suite files under oracle/xmlts");
    eprintln!("decode agreed with bytes_chars_x on {seen} suite files");
}
