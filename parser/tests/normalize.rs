//! The parser's normalize stage agrees with the spec's checker (`pruvo_spec::interp::normalize`),
//! which is proven equal to the same definition, on hand-picked texts, on generated ones and on
//! the W3C suite after decoding (decision 0018, section 7).

use pruvo_parser::decl::decode;
use pruvo_parser::normalize::le_norm_in_place;
use pruvo_spec::interp::normalize::le_norm_of;

fn agree(s: &[u32]) {
    let (r, _) = le_norm_in_place(s.to_vec());
    assert_eq!(r, le_norm_of(s), "le_norm {s:02X?}");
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

/// Every file of the W3C suite that decodes, when the suite has been fetched
/// (`scripts/fetch-xmlts.sh`). An absent suite skips the test; once it is there, a directory, entry
/// or file that cannot be listed, examined or read fails it.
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
    let (mut seen, mut with_cr) = (0, 0);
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
                if let (Ok(s), _) = decode(&x) {
                    with_cr += usize::from(s.contains(&0x0D));
                    agree(&s);
                    seen += 1;
                }
            }
        }
    }
    assert!(seen > 0, "no decodable suite files under oracle/xmlts");
    eprintln!("le_norm agreed with le_norm_of on {seen} suite files ({with_cr} with a CR)");
}
