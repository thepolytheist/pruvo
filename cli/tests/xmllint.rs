//! `pruvo-xmllint`'s output checked two ways over the W3C suite (decision 0025, item 6):
//!
//! - **Against libxml2:** where the pinned xmllint (`scripts/fetch-libxml2.sh`) and
//!   `pruvo-xmllint` both accept a document, their output is the same, byte for byte, with
//!   xmllint run as `--noent --nocdata --dropdtd --nonet`. Every allowance is listed below with
//!   its reason. A second pass adds `--dtdattr` to both, over the documents that load nothing
//!   external: xmllint's `--dtdattr` also loads the external DTD and external parameter
//!   entities, which `pruvo-xmllint` never does.
//! - **Against the parser:** every output, parsed again, gives the same tree (`tree::build`), up
//!   to what writing cannot keep: an XML declaration is always written, and defaulted
//!   attributes written with `--dtdattr` come back as specified ones.
//!
//! The suite comes from `scripts/fetch-xmlts.sh`. Without the suite or the built xmllint the
//! test skips, unless `PRUVO_REQUIRE_FFI_DEPS` is set, as in CI, where it fails instead.

use pruvo_cli::{run, status};
use pruvo_ffi_core::entry::parse_checked;
use pruvo_ffi_core::tree::{Doc, Node, build};
use pruvo_spec::expansion::DEFAULT_BUDGET;
use pruvo_spec::interp::outcome::OutcomeX;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Documents whose output differs from xmllint's, and why. The paths are relative to the suite.
const ALLOWED: &[(&str, &str)] = &[
    // The model, like the Infoset, does not keep the white space between a PI's target and its
    // empty data: `<?x ?>` is written `<?x?>`. xmllint keeps a space.
    ("ibm/valid/P16/ibm16v02.xml", "PI"),
    ("ibm/valid/P16/out/ibm16v01.xml", "PI"),
    ("ibm/valid/P16/out/ibm16v02.xml", "PI"),
    ("oasis/p16pass1.xml", "PI"),
    ("xmltest/valid/sa/out/016.xml", "PI"),
    ("xmltest/valid/sa/out/017.xml", "PI"),
    // libxml2 turns a CR from an entity into LF; the spec keeps it, as the suite's output does
    // (ledger 0035).
    ("xmltest/valid/sa/068.xml", "ledger 0035"),
    ("ibm/xml-1.1/valid/P02/ibm02v04.xml", "ledger 0035"),
    // libxml2 counts CR LF in an entity value as two characters in an attribute value (ledger
    // 0039).
    ("xmltest/valid/sa/108.xml", "ledger 0039"),
];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// Skips, or fails where the dependencies are required.
fn skip(why: &str) {
    if std::env::var_os("PRUVO_REQUIRE_FFI_DEPS").is_some() {
        panic!("{why}, and PRUVO_REQUIRE_FFI_DEPS is set");
    }
    eprintln!("skipped: {why}");
}

/// Every `.xml` file under `dir`, sorted.
fn xml_files(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "xml") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

/// `pruvo-xmllint`'s status and output for `file`.
fn pruvo(file: &Path, dtdattr: bool) -> (i32, Vec<u8>) {
    let mut args = vec![file.to_string_lossy().into_owned()];
    if dtdattr {
        args.insert(0, "--dtdattr".into());
    }
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run(&args, &mut std::io::empty(), &mut out, &mut err);
    (code, out)
}

/// xmllint's status and output for `file`.
fn xmllint(bin: &Path, lib: &Path, file: &Path, dtdattr: bool) -> (i32, Vec<u8>) {
    let mut c = Command::new(bin);
    c.env("LD_LIBRARY_PATH", lib)
        .args(["--noent", "--nocdata", "--dropdtd", "--nonet"]);
    if dtdattr {
        c.arg("--dtdattr");
    }
    let o = c.arg(file).output().unwrap();
    (o.status.code().unwrap_or(-1), o.stdout)
}

/// The document's text as best it can be read: UTF-16 after a byte order mark, else UTF-8.
fn text(bytes: &[u8]) -> String {
    let utf16 = |be: bool| {
        let units: Vec<u16> = bytes[2..]
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&c| {
                if be {
                    u16::from_be_bytes(c)
                } else {
                    u16::from_le_bytes(c)
                }
            })
            .collect();
        String::from_utf16_lossy(&units)
    };
    match bytes {
        [0xFF, 0xFE, ..] => utf16(false),
        [0xFE, 0xFF, ..] => utf16(true),
        _ => String::from_utf8_lossy(bytes).into_owned(),
    }
}

/// Whether the document refers to an external DTD or declares an external parameter entity,
/// which xmllint's `--dtdattr` loads.
fn loads_something(bytes: &[u8]) -> bool {
    let t = text(bytes);
    let declares_external = |start: &str, at: usize| {
        let rest = &t[at + start.len()..];
        let end = rest.find(['>', '[']).unwrap_or(rest.len());
        let head = &rest[..end];
        head.contains("SYSTEM") || head.contains("PUBLIC")
    };
    let doctype = t
        .match_indices("<!DOCTYPE")
        .any(|(i, s)| declares_external(s, i));
    let pe = t.match_indices("<!ENTITY").any(|(i, s)| {
        let rest = t[i + s.len()..].trim_start();
        rest.starts_with('%') && declares_external(s, i)
    });
    doctype || pe
}

/// `d` with what writing cannot keep made uniform: every attribute specified, and an XML
/// declaration without `standalone` where there was none.
fn uniform(mut d: Doc) -> Doc {
    if d.standalone == -1 {
        d.standalone = -2;
    }
    let mut stack: Vec<&mut Node> = d.children.iter_mut().collect();
    while let Some(n) = stack.pop() {
        if let Node::Element(e) = n {
            for a in &mut e.attributes {
                a.specified = true;
            }
            stack.extend(e.children.iter_mut());
        }
    }
    d
}

fn tree_of(bytes: &[u8], dtdattr: bool) -> Doc {
    match parse_checked(bytes, DEFAULT_BUDGET) {
        Ok(OutcomeX::Accepted(d)) => build(&d, dtdattr).unwrap(),
        _ => panic!("not accepted"),
    }
}

/// The two checks over one pass, `--dtdattr` or not: the number of documents compared with
/// xmllint, and the differences not allowed.
fn pass(suite: &Path, bin: &Path, lib: &Path, dtdattr: bool) -> (usize, Vec<String>) {
    let files = xml_files(suite);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let chunks: Vec<&[PathBuf]> = files.chunks(files.len().div_ceil(threads)).collect();
    let results: Vec<(usize, Vec<String>)> = std::thread::scope(|s| {
        let handles: Vec<_> = chunks
            .iter()
            .map(|chunk| {
                s.spawn(move || {
                    let mut compared = 0;
                    let mut bad = Vec::new();
                    for f in *chunk {
                        let rel = f
                            .strip_prefix(suite)
                            .unwrap()
                            .to_string_lossy()
                            .into_owned();
                        let bytes = std::fs::read(f).unwrap();
                        if dtdattr && loads_something(&bytes) {
                            continue;
                        }
                        let (pc, pout) = pruvo(f, dtdattr);
                        if pc != status::OK {
                            continue;
                        }
                        // Against the parser: the output reads back as the same tree.
                        if uniform(tree_of(&pout, true)) != uniform(tree_of(&bytes, dtdattr)) {
                            bad.push(format!("{rel}: reads back as another tree"));
                        }
                        // Against libxml2, where it accepts the document too.
                        let (xc, xout) = xmllint(bin, lib, f, dtdattr);
                        if xc != 0 {
                            continue;
                        }
                        compared += 1;
                        let allowed = ALLOWED.iter().any(|(p, _)| *p == rel);
                        if (xout == pout) == allowed {
                            bad.push(if allowed {
                                format!("{rel}: allowed to differ, but now the same")
                            } else {
                                format!("{rel}: differs from xmllint")
                            });
                        }
                    }
                    (compared, bad)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    results
        .into_iter()
        .fold((0, Vec::new()), |(n, mut b), (m, mut c)| {
            b.append(&mut c);
            (n + m, b)
        })
}

#[test]
fn output_is_xmllints() {
    let suite = root().join("oracle/xmlts");
    let bin = root().join("ffi/libxml2/bin/xmllint");
    let lib = root().join("ffi/libxml2/lib");
    if !suite.join("xmlconf.xml").is_file() {
        skip("the W3C suite is not fetched (scripts/fetch-xmlts.sh)");
        return;
    }
    if !bin.is_file() {
        skip("xmllint is not built (scripts/fetch-libxml2.sh)");
        return;
    }
    for dtdattr in [false, true] {
        let (compared, bad) = pass(&suite, &bin, &lib, dtdattr);
        eprintln!("dtdattr {dtdattr}: {compared} documents compared with xmllint");
        assert!(
            bad.is_empty(),
            "with dtdattr {dtdattr}: {} of {compared}:\n{}",
            bad.len(),
            bad.join("\n")
        );
        // Most of the suite's accepted documents are compared, so the test cannot pass by
        // comparing none.
        assert!(
            compared > 1500,
            "only {compared} compared, dtdattr {dtdattr}"
        );
    }
}

#[test]
fn allowances_are_unique() {
    for (i, (p, _)) in ALLOWED.iter().enumerate() {
        assert!(ALLOWED[i + 1..].iter().all(|(q, _)| q != p), "{p} twice");
    }
}
