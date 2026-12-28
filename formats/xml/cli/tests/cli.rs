//! `pruvo-xmllint`'s verdicts, messages and exit statuses (decision 0025, item 5).

use pruvo_xml_cli::{run, status};
use std::ffi::OsString;
use std::path::PathBuf;

/// Runs with `args`, standard input `stdin`: the exit status, standard output and standard error.
fn lint(args: &[&str], stdin: &[u8]) -> (i32, String, String) {
    let args: Vec<OsString> = args.iter().map(OsString::from).collect();
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let code = run(&args, &mut &stdin[..], &mut out, &mut err);
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

/// A file holding `text` under the test's temporary directory.
fn file(name: &str, text: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("cli");
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::write(&p, text).unwrap();
    p.to_string_lossy().into_owned()
}

#[test]
fn accepted_with_noout() {
    let f = file("ok.xml", "<a x='1'><b/>&amp;</a>");
    assert_eq!(
        lint(&["--noout", &f], b""),
        (status::OK, "".into(), "".into())
    );
    assert_eq!(
        lint(&["--stream", &f], b""),
        (status::OK, "".into(), "".into())
    );
}

#[test]
fn rejected_names_the_rule() {
    let f = file("bad.xml", "<a></b>");
    let (code, out, err) = lint(&["--noout", &f], b"");
    assert_eq!(code, status::RDFILE);
    assert_eq!(out, "");
    assert_eq!(
        err,
        format!("{f}: parser error : pruvo: WFC-ELEMENT-TYPE-MATCH\n")
    );
}

#[test]
fn standard_input() {
    let (code, _, err) = lint(&["--noout", "-"], b"<a>");
    assert_eq!(code, status::RDFILE);
    assert!(err.starts_with("-: parser error : pruvo: "), "{err}");
    assert_eq!(lint(&["--noout", "-"], b"<a/>").0, status::OK);
}

#[test]
fn a_resource_limit_is_named() {
    let f = file(
        "laughs.xml",
        "<!DOCTYPE a [<!ENTITY a 'xx'><!ENTITY b '&a;&a;&a;'>]><a>&b;</a>",
    );
    let (code, _, err) = lint(&["--noout", "--budget", "64,2,1000", &f], b"");
    assert_eq!(code, status::RDFILE);
    assert_eq!(
        err,
        format!("{f}: parser error : pruvo: resource limit: entity expansion count\n")
    );
    assert_eq!(lint(&["--noout", &f], b"").0, status::OK);
}

#[test]
fn the_gate_refuses_a_budget_too_large() {
    let f = file("small.xml", "<a/>");
    let (code, _, err) = lint(&["--noout", "--budget", "64,100,99999999999", &f], b"");
    assert_eq!(code, status::RDFILE);
    assert!(err.contains("budget field max_size"), "{err}");
}

#[test]
fn a_missing_file() {
    let (code, _, err) = lint(&["--noout", "/nonexistent/pruvo.xml"], b"");
    assert_eq!(code, status::RDFILE);
    assert_eq!(
        err,
        "I/O error : failed to load \"/nonexistent/pruvo.xml\": No such file or directory\n"
    );
}

/// As xmllint's: the status is that of the last file that failed.
#[test]
fn the_last_failure_decides() {
    let ok = file("ok2.xml", "<a/>");
    let bad = file("bad2.xml", "<a>");
    assert_eq!(lint(&["--noout", &bad, &ok], b"").0, status::RDFILE);
    assert_eq!(lint(&["--noout", &ok, &ok], b"").0, status::OK);
}

#[test]
fn refused_and_unknown_options() {
    let f = file("ok3.xml", "<a/>");
    let (code, _, err) = lint(&["--valid", &f], b"");
    assert_eq!(code, status::UNCLASS);
    assert!(err.contains("--valid: not supported"), "{err}");
    let (code, _, err) = lint(&["--bogus", &f], b"");
    assert_eq!(code, status::UNCLASS);
    assert!(err.starts_with("Unknown option --bogus\nUsage :"), "{err}");
    assert_eq!(lint(&[], b"").0, status::UNCLASS);
}

#[test]
fn options_with_nothing_to_do() {
    let f = file("ok4.xml", "<a/>");
    assert_eq!(
        lint(
            &["--noout", "--noent", "--nonet", "-nocdata", "--dropdtd", &f],
            b""
        )
        .0,
        status::OK
    );
}

#[test]
fn version() {
    let (code, _, err) = lint(&["--version"], b"");
    assert_eq!(code, status::OK);
    assert!(err.starts_with("pruvo-xmllint: pruvo "), "{err}");
}

#[test]
fn writes_an_accepted_document() {
    let f = file("w.xml", "<a b='1'>x&amp;</a>");
    assert_eq!(
        lint(&[&f], b""),
        (
            status::OK,
            "<?xml version=\"1.0\"?>\n<a b=\"1\">x&amp;</a>\n".into(),
            "".into()
        )
    );
}

#[test]
fn output_to_a_file() {
    let f = file("o.xml", "<a/>");
    let out = file("o.out", "");
    assert_eq!(
        lint(&["-o", &out, &f], b""),
        (status::OK, "".into(), "".into())
    );
    assert_eq!(
        std::fs::read_to_string(&out).unwrap(),
        "<?xml version=\"1.0\"?>\n<a/>\n"
    );
    let (code, _, err) = lint(&["--output", "/nonexistent/dir/o.xml", &f], b"");
    assert_eq!(code, status::OUT);
    assert_eq!(
        err,
        "failed to save to /nonexistent/dir/o.xml: No such file or directory\n"
    );
}

/// A document that declares UTF-16 is written in UTF-16, little-endian, after a byte order
/// mark, as xmllint writes it.
#[test]
fn utf16_out() {
    let text = "<?xml version=\"1.0\" encoding=\"UTF-16\"?><a>\u{e9}</a>";
    let mut input = vec![0xFF, 0xFE];
    for u in text.encode_utf16() {
        input.extend_from_slice(&u.to_le_bytes());
    }
    let args = vec![OsString::from("-")];
    let (mut out, mut err) = (Vec::new(), Vec::new());
    assert_eq!(run(&args, &mut &input[..], &mut out, &mut err), status::OK);
    let expected = "<?xml version=\"1.0\" encoding=\"UTF-16\"?>\n<a>\u{e9}</a>\n";
    let mut want = vec![0xFF, 0xFE];
    for u in expected.encode_utf16() {
        want.extend_from_slice(&u.to_le_bytes());
    }
    assert_eq!(out, want);
}

#[test]
fn format_is_refused() {
    let f = file("f.xml", "<a/>");
    let (code, _, err) = lint(&["--format", &f], b"");
    assert_eq!(code, status::UNCLASS);
    assert!(err.contains("--format: not supported"), "{err}");
}

/// As xmllint's: with `--stream`, a document not well-formed exits with status 1, and an
/// unreadable file still with 4.
#[test]
fn stream_statuses() {
    let bad = file("sbad.xml", "<a>");
    assert_eq!(lint(&["--stream", &bad], b"").0, status::UNCLASS);
    assert_eq!(lint(&["--noout", &bad], b"").0, status::RDFILE);
    assert_eq!(
        lint(&["--stream", "/nonexistent/pruvo.xml"], b"").0,
        status::RDFILE
    );
}

/// A document that declares UTF-16LE or UTF-16BE is written in that byte order, without a byte
/// order mark, as xmllint writes it.
#[test]
fn utf16le_and_be_out() {
    for (name, big) in [("UTF-16LE", false), ("utf-16be", true)] {
        let text = format!("<?xml version=\"1.0\" encoding=\"{name}\"?><a>\u{e9}</a>");
        let enc = |t: &str| -> Vec<u8> {
            t.encode_utf16()
                .flat_map(|u| {
                    if big {
                        u.to_be_bytes()
                    } else {
                        u.to_le_bytes()
                    }
                })
                .collect()
        };
        let input = enc(&text);
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let args = vec![OsString::from("-")];
        assert_eq!(
            run(&args, &mut &input[..], &mut out, &mut err),
            status::OK,
            "{name}"
        );
        let expected = format!("<?xml version=\"1.0\" encoding=\"{name}\"?>\n<a>\u{e9}</a>\n");
        assert_eq!(out, enc(&expected), "{name}");
    }
}

/// `--output -` is standard output, as xmllint's.
#[test]
fn output_dash_is_stdout() {
    let f = file("dash.xml", "<a/>");
    assert_eq!(
        lint(&["--output", "-", &f], b""),
        (
            status::OK,
            "<?xml version=\"1.0\"?>\n<a/>\n".into(),
            "".into()
        )
    );
    assert!(!std::path::Path::new("-").exists());
}

/// `--repeat` parses and writes the document 100 times, as xmllint's.
#[test]
fn repeat_writes_each_time() {
    let f = file("rep.xml", "<a/>");
    let (code, out, _) = lint(&["--repeat", &f], b"");
    assert_eq!(code, status::OK);
    assert_eq!(out.matches("<a/>").count(), 100);
    let (code, out, _) = lint(&["--repeat", "--noout", &f], b"");
    assert_eq!((code, out.as_str()), (status::OK, ""));
}
