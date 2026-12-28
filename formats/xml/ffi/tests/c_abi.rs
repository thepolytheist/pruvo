//! C programs using the shim as a C caller would (decision 0023, item 10): compiled against the
//! pinned libxml2 headers and `formats/xml/ffi/include/pruvo_xml.h`, linked against `libpruvo_xml_ffi`. Skipped,
//! like the layout test, when the pinned libxml2 or the W3C suite has not been fetched, unless
//! `PRUVO_REQUIRE_FFI_DEPS` is set, as in CI, where a missing one fails the test.

use std::path::{Path, PathBuf};
use std::process::Command;

/// Skips the test with `why`, or fails it when `PRUVO_REQUIRE_FFI_DEPS` is set.
fn skip(why: &str) {
    assert!(
        std::env::var_os("PRUVO_REQUIRE_FFI_DEPS").is_none(),
        "{why}, and PRUVO_REQUIRE_FFI_DEPS is set"
    );
    eprintln!("{why}; skipped");
}

/// The shared library `lib<name>` of `package`, built here (`cargo test` builds only the Rust
/// library), as cargo reports the artifact, so the path is right whatever the target directory
/// and target.
fn shared_lib(package: &str, name: &str) -> PathBuf {
    let cargo = std::env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let out = Command::new(cargo)
        .args(["build", "-p", package, "--lib", "--message-format=json"])
        .stderr(std::process::Stdio::inherit())
        .output()
        .expect("cargo");
    assert!(out.status.success(), "building lib{name} failed");
    // The `filenames` of cargo's compiler-artifact messages, each a JSON string, decoded; the one
    // wanted is the shared library.
    let text = String::from_utf8_lossy(&out.stdout);
    let lib = json_strings(&text)
        .into_iter()
        .find(|s| {
            let n = Path::new(s).file_name().and_then(|n| n.to_str());
            n == Some(&format!("lib{name}.so")) || n == Some(&format!("lib{name}.dylib"))
        })
        .unwrap_or_else(|| panic!("cargo reports lib{name}"));
    PathBuf::from(lib)
}

/// The directory of `libpruvo_xml_ffi`.
fn lib_dir() -> PathBuf {
    shared_lib("pruvo-xml-ffi", "pruvo_xml_ffi")
        .parent()
        .unwrap()
        .to_path_buf()
}

/// Every JSON string literal in `text`, decoded: `\\`, `\"`, `\/`, the control escapes and `\u`
/// escapes, surrogate pairs included (serde_json, which cargo uses, writes control characters as
/// `\u00XX`).
fn json_strings(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c != '"' {
            continue;
        }
        let mut s = String::new();
        while let Some(c) = chars.next() {
            match c {
                '"' => break,
                '\\' => match chars.next() {
                    Some('n') => s.push('\n'),
                    Some('t') => s.push('\t'),
                    Some('r') => s.push('\r'),
                    Some('b') => s.push('\u{8}'),
                    Some('f') => s.push('\u{c}'),
                    Some('u') => {
                        let hex = |chars: &mut std::str::Chars| -> u32 {
                            let h: String = chars.by_ref().take(4).collect();
                            u32::from_str_radix(&h, 16).unwrap_or(0xFFFD)
                        };
                        let mut u = hex(&mut chars);
                        if (0xD800..0xDC00).contains(&u) {
                            // A high surrogate, then `\u` and the low one.
                            let rest: String = chars.by_ref().take(2).collect();
                            let lo = if rest == "\\u" { hex(&mut chars) } else { 0 };
                            u = if (0xDC00..0xE000).contains(&lo) {
                                0x10000 + ((u - 0xD800) << 10) + (lo - 0xDC00)
                            } else {
                                0xFFFD
                            };
                        }
                        s.push(char::from_u32(u).unwrap_or('\u{FFFD}'));
                    }
                    Some(e) => s.push(e),
                    None => break,
                },
                c => s.push(c),
            }
        }
        out.push(s);
    }
    out
}

#[test]
fn json_strings_are_decoded() {
    let t = r#"{"filenames":["C:\\t\\a\"b\\libpruvo_xml_ffi.so","x"]}"#;
    assert_eq!(
        json_strings(t),
        ["filenames", "C:\\t\\a\"b\\libpruvo_xml_ffi.so", "x"]
    );
    let u = r#"["/t\u0001d/a\u00e9\ud83d\ude00/libpruvo_xml_ffi.so"]"#;
    assert_eq!(
        json_strings(u),
        ["/t\u{1}d/a\u{e9}\u{1f600}/libpruvo_xml_ffi.so"]
    );
}

#[test]
fn a_c_program_links_and_runs() {
    let ffi = Path::new(env!("CARGO_MANIFEST_DIR"));
    let inc = ffi.join("libxml2/include");
    if !inc.join("libxml/tree.h").is_file() {
        skip("libxml2 headers not fetched (scripts/fetch-libxml2.sh)");
        return;
    }
    let lib = lib_dir();
    assert!(
        lib.join("libpruvo_xml_ffi.so").is_file() || lib.join("libpruvo_xml_ffi.dylib").is_file(),
        "no libpruvo_xml_ffi in {}",
        lib.display()
    );
    let exe = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("smoke");
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let st = Command::new(cc)
        .args(["-std=c99", "-Wall", "-Werror", "-I"])
        .arg(&inc)
        .arg("-I")
        .arg(ffi.join("include"))
        .arg("-o")
        .arg(&exe)
        .arg(ffi.join("tests/c/smoke.c"))
        .arg("-L")
        .arg(&lib)
        .arg(format!("-Wl,-rpath,{}", lib.display()))
        .arg("-lpruvo_xml_ffi")
        .status()
        .expect("a C compiler (cc, or $CC)");
    assert!(st.success(), "compiling smoke.c failed");
    let out = Command::new(&exe).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && text.trim() == "ok", "{text}");
}

/// Decision 0024, item 5: a rejection and a refusal set the context's `wellFormed`, `errNo` and
/// `lastError`, call its error handler, and set the thread's last error, as lxml reads them
/// (`formats/xml/ffi/tests/c/preload_errors.c`, built against libxml2 and run with the preload loaded).
#[test]
fn preload_errors_go_where_lxml_looks() {
    let ffi = Path::new(env!("CARGO_MANIFEST_DIR"));
    let libxml2 = ffi.join("libxml2/lib");
    if !libxml2.join("libxml2.so").is_file() {
        skip("libxml2 not built (scripts/fetch-libxml2.sh)");
        return;
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("c_abi");
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("preload-errors");
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let st = Command::new(cc)
        .args([
            "-std=c99",
            "-Wall",
            "-Werror",
            "-Wno-deprecated-declarations",
            "-I",
        ])
        .arg(ffi.join("libxml2/include"))
        .arg("-o")
        .arg(&exe)
        .arg(ffi.join("tests/c/preload_errors.c"))
        .arg("-L")
        .arg(&libxml2)
        .arg(format!("-Wl,-rpath,{}", libxml2.display()))
        .arg("-lxml2")
        .status()
        .expect("a C compiler (cc, or $CC)");
    assert!(st.success(), "compiling preload_errors.c failed");
    let out = Command::new(&exe)
        .env(
            "LD_PRELOAD",
            shared_lib("pruvo-xml-preload", "pruvo_preload"),
        )
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && text.trim() == "ok", "{text}");
}

/// Decision 0024: libxml2 loaded with `RTLD_LOCAL`, as Python loads lxml's extension and its
/// libraries, is out of the global search order. The preload must still find it, and a parse in
/// the locally loaded library must still go through the preload
/// (`formats/xml/ffi/tests/c/preload_local_lib.c`, loaded by `formats/xml/ffi/tests/c/preload_local.c`).
#[test]
fn preload_finds_libxml2_loaded_locally() {
    let ffi = Path::new(env!("CARGO_MANIFEST_DIR"));
    let libxml2 = ffi.join("libxml2/lib");
    if !libxml2.join("libxml2.so").is_file() {
        skip("libxml2 not built (scripts/fetch-libxml2.sh)");
        return;
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("c_abi");
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("libpreload_local.so");
    let exe = dir.join("preload-local");
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let st = Command::new(&cc)
        .args(["-std=c99", "-Wall", "-Werror", "-shared", "-fPIC", "-I"])
        .arg(ffi.join("libxml2/include"))
        .arg("-o")
        .arg(&lib)
        .arg(ffi.join("tests/c/preload_local_lib.c"))
        .arg("-L")
        .arg(&libxml2)
        .arg(format!("-Wl,-rpath,{}", libxml2.display()))
        .arg("-lxml2")
        .status()
        .expect("a C compiler (cc, or $CC)");
    assert!(st.success(), "compiling preload_local_lib.c failed");
    let st = Command::new(&cc)
        .args(["-std=c99", "-Wall", "-Werror", "-o"])
        .arg(&exe)
        .arg(ffi.join("tests/c/preload_local.c"))
        .arg("-ldl")
        .status()
        .expect("a C compiler (cc, or $CC)");
    assert!(st.success(), "compiling preload_local.c failed");
    let out = Command::new(&exe)
        .arg(&lib)
        .env(
            "LD_PRELOAD",
            shared_lib("pruvo-xml-preload", "pruvo_preload"),
        )
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && text.trim() == "ok", "{text}");
}

/// Decision 0024: a program that sets libxml2's allocator and refers to the `xmlFree` variable,
/// which copies it into the executable; the preload must free and grow libxml2's blocks with the
/// allocator libxml2 uses (`formats/xml/ffi/tests/c/preload_mem.c`).
#[test]
fn preload_uses_libxml2s_allocator() {
    run_preload_program("preload_mem");
}

/// libxml2's streaming reader, which pushes data until the context has nothing left to parse,
/// reads a document through the preload and stops (decision 0024).
#[test]
fn preload_reader_stops() {
    run_preload_program("preload_reader");
}

/// Compiles `formats/xml/ffi/tests/c/<name>.c` against the pinned libxml2 and runs it with the preload; it
/// must print `ok`.
fn run_preload_program(name: &str) {
    let ffi = Path::new(env!("CARGO_MANIFEST_DIR"));
    let libxml2 = ffi.join("libxml2/lib");
    if !libxml2.join("libxml2.so").is_file() {
        skip("libxml2 not built (scripts/fetch-libxml2.sh)");
        return;
    }
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("c_abi");
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join(name);
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let st = Command::new(cc)
        .args(["-std=gnu99", "-Wall", "-Werror", "-I"])
        .arg(ffi.join("libxml2/include"))
        .arg("-o")
        .arg(&exe)
        .arg(ffi.join(format!("tests/c/{name}.c")))
        .arg("-L")
        .arg(&libxml2)
        .arg(format!("-Wl,-rpath,{}", libxml2.display()))
        .arg("-lxml2")
        .status()
        .expect("a C compiler (cc, or $CC)");
    assert!(st.success(), "compiling {name}.c failed");
    let out = Command::new(&exe)
        .env(
            "LD_PRELOAD",
            shared_lib("pruvo-xml-preload", "pruvo_preload"),
        )
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success() && text.trim() == "ok",
        "{text} {:?}",
        out.status
    );
}

/// Compiles `formats/xml/ffi/tests/c/dump.c` against the pinned headers, linked with `-l<lib>` from `dir`.
fn dump_program(name: &str, dir: &Path, lib: &str) -> PathBuf {
    let ffi = Path::new(env!("CARGO_MANIFEST_DIR"));
    let exe = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let st = Command::new(cc)
        .args(["-std=c99", "-Wall", "-Werror", "-I"])
        .arg(ffi.join("libxml2/include"))
        .arg("-o")
        .arg(&exe)
        .arg(ffi.join("tests/c/dump.c"))
        // libxml2 has the context and push functions; the shim does not (decision 0023).
        .args((lib == "xml2").then_some("-DDUMP_MODES"))
        .arg("-L")
        .arg(dir)
        .arg(format!("-Wl,-rpath,{}", dir.display()))
        .arg(format!("-l{lib}"))
        .status()
        .expect("a C compiler (cc, or $CC)");
    assert!(st.success(), "compiling dump.c against {lib} failed");
    exe
}

/// The W3C suite's `.xml` files up to 64 KiB, but XML 1.1's (out of scope).
fn suite_files() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../oracle/xmlts");
    let mut out = Vec::new();
    let mut dirs = vec![root];
    while let Some(d) = dirs.pop() {
        let Ok(rd) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                if p.file_name().is_some_and(|n| n != "xml-1.1") {
                    dirs.push(p);
                }
            } else if p.extension().is_some_and(|x| x == "xml")
                && e.metadata().is_ok_and(|m| m.len() <= 64 * 1024)
            {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

/// Documents for what the suite has little of: namespaces redeclared, shadowed and undeclared,
/// defaults in the DTD, the `xml` prefix. Written under `CARGO_TARGET_TMPDIR/abi-sa/` so the
/// `XML_PARSE_DTDATTR` run includes them.
fn own_documents() -> Vec<PathBuf> {
    let docs = [
        "<a xmlns:p='urn:u'><b xmlns:p='urn:v'><c p:y='1' xmlns:q='urn:u' q:x='2'/></b></a>",
        "<p:a xmlns:p='urn:1' xmlns='urn:d'><b xmlns=''><p:c/><d xmlns='urn:d'/></b></p:a>",
        "<a xmlns='urn:d' xmlns:p='urn:d'><b p:x='1' y='2'/><p:c xmlns='urn:e'/></a>",
        "<a xml:lang='en' xmlns:x='urn:x'><x:b xml:space='preserve'>t<![CDATA[c]]><?p d?></x:b></a>",
        "<!DOCTYPE a [<!ATTLIST a xmlns:p CDATA 'urn:p' p:d CDATA 'v' e CDATA 'w'>\n\
         <!ATTLIST b xmlns CDATA 'urn:b' c CDATA #FIXED 'f'>]><a e='x'><b/><p:b/></a>",
        "<!DOCTYPE a [<!ENTITY e '<p:b xmlns:p=\"urn:p\">x&amp;y</p:b>'>]><a>1&e;2&e;</a>",
        "<a xmlns:a='urn:1' xmlns:b='urn:1'><c a:x='1'/></a>",
    ];
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("abi-sa");
    std::fs::create_dir_all(&dir).unwrap();
    docs.iter()
        .enumerate()
        .map(|(i, d)| {
            let f = dir.join(format!("ns{i}.xml"));
            std::fs::write(&f, d).unwrap();
            f
        })
        .collect()
}

/// Each file's dump, by file name.
fn run_dump(
    exe: &Path,
    options: i32,
    files: &[PathBuf],
    preload: Option<(&Path, &str)>,
) -> std::collections::BTreeMap<String, Vec<String>> {
    use std::io::Write;
    let mut cmd = Command::new(exe);
    cmd.arg(options.to_string());
    if let Some((p, mode)) = preload {
        cmd.env("LD_PRELOAD", p).arg(mode);
    }
    let mut child = cmd
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let list: String = files.iter().map(|f| format!("{}\n", f.display())).collect();
    let writer = std::thread::spawn(move || stdin.write_all(list.as_bytes()));
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap().unwrap();
    assert!(out.status.success(), "{} failed", exe.display());
    let mut m = std::collections::BTreeMap::new();
    let mut cur: Option<String> = None;
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        if let Some(name) = line.strip_prefix("== ") {
            cur = Some(name.to_string());
            m.insert(name.to_string(), Vec::new());
        } else if let Some(c) = &cur {
            m.get_mut(c).unwrap().push(line.to_string());
        }
    }
    m
}

/// A difference the ledger records in libxml2's tree, not the shim's: the document, the entry,
/// and the one change that turns the shim's line into libxml2's. Only that change is allowed in
/// that document; any other difference there still fails.
struct LedgerDiff {
    file: &'static str,
    entry: &'static str,
    shim: &'static str,
    lib: &'static str,
}

const LEDGER: &[LedgerDiff] = &[
    // libxml2 turns a CR from a character reference into a LF.
    LedgerDiff {
        file: "xmltest/valid/sa/068.xml",
        entry: "ledger 0035",
        shim: "\\x0d",
        lib: "\\x0a",
    },
    // libxml2 keeps a CR LF in an entity value as two line ends, so two spaces.
    LedgerDiff {
        file: "xmltest/valid/sa/108.xml",
        entry: "ledger 0039",
        shim: "[x y]",
        lib: "[x  y]",
    },
];

/// A line pair that differs only as decision 0023 and `formats/xml/ffi/README.md` allow: a PI with empty data
/// written with white space, `<?p ?>`, which libxml2 gives the content `""` and the shim none.
fn allowed(lib: &str, shim: &str) -> bool {
    lib.trim_start().starts_with("N7 ") && lib.replace("content=[]", "content=(null)") == shim
}

/// Decision 0023's ABI test (plan §7, step 2): one C program, built against libxml2 and against
/// the shim, dumps the tree and the accessors' results for every document of the W3C suite in
/// scope; where both accept a document, the dumps agree, but for the differences decision 0023
/// lists. The second line of a dump is the whole document's text, which in libxml2 includes the
/// DTD node's entity values; it is not compared (item 3). With `XML_PARSE_DTDATTR`, libxml2 also
/// reads the external DTD subset, so that run is over standalone documents (`.../sa/...`).
///
/// Decision 0024, item 7: the program built against libxml2 runs again with `libpruvo_preload`
/// preloaded, so libxml2's tree is built from the verified parser's replay: reading each file,
/// reading it through `xmlCtxtReadIO`, and feeding it to a push context in small chunks. Each
/// run's dumps are held to the same comparison, and its verdicts must be the shim's: all come
/// from the same verified parser.
#[test]
fn trees_and_accessors_match_libxml2() {
    let ffi = Path::new(env!("CARGO_MANIFEST_DIR"));
    let libxml2 = ffi.join("libxml2/lib");
    if !libxml2.join("libxml2.so").is_file() {
        skip("libxml2 not built (scripts/fetch-libxml2.sh)");
        return;
    }
    let mut files = suite_files();
    if files.is_empty() {
        skip("W3C suite not fetched (scripts/fetch-xmlts.sh)");
        return;
    }
    files.extend(own_documents());
    let lib_exe = dump_program("dump-libxml2", &libxml2, "xml2");
    let shim_exe = dump_program("dump-pruvo", &lib_dir(), "pruvo_xml_ffi");
    let preload = shared_lib("pruvo-xml-preload", "pruvo_preload");
    let sa: Vec<PathBuf> = files
        .iter()
        .filter(|f| {
            let p = f.to_string_lossy();
            p.contains("/sa/") || p.contains("/abi-sa/")
        })
        .cloned()
        .collect();
    let noent_nocdata = 2 | (1 << 14);
    let mut compared = 0;
    let mut wrong = Vec::new();
    for (options, set) in [(noent_nocdata, &files), (noent_nocdata | (1 << 3), &sa)] {
        let lib = run_dump(&lib_exe, options, set, None);
        let shim = run_dump(&shim_exe, options, set, None);
        let pre = run_dump(&lib_exe, options, set, Some((&preload, "file")));
        let pre_io = run_dump(&lib_exe, options, set, Some((&preload, "io")));
        let pre_push = run_dump(&lib_exe, options, set, Some((&preload, "push")));
        let rejected = |d: &Vec<String>| d.first().is_some_and(|l| l == "REJECT");
        for (who, other) in [
            ("the shim", &shim),
            ("the preload", &pre),
            ("the preload through xmlCtxtReadIO", &pre_io),
            ("the preload's push parser", &pre_push),
        ] {
            for (name, a) in &lib {
                let b = &other[name];
                // The documents of our own are well-formed: both must give a tree to compare.
                if name.contains("/abi-sa/") && (rejected(a) || rejected(b)) {
                    wrong.push(format!("{who}, options {options}: {name} rejected"));
                    continue;
                }
                if rejected(a) || rejected(b) {
                    continue;
                }
                compared += 1;
                let ledger = LEDGER.iter().find(|d| name.ends_with(d.file));
                let same = a.len() == b.len()
                    && a.iter().zip(b).enumerate().all(|(i, (x, y))| {
                        i == 1
                            || x == y
                            || allowed(x, y)
                            || ledger.is_some_and(|d| *x == y.replace(d.shim, d.lib))
                    });
                if !same {
                    let why = ledger.map_or(String::new(), |d| {
                        format!(" (beyond the difference of {})", d.entry)
                    });
                    wrong.push(format!("{who}, options {options}: {name}{why}"));
                }
            }
        }
        for (name, s) in &shim {
            for (how, p) in [("", &pre), (" (IO)", &pre_io), (" (push)", &pre_push)] {
                if rejected(s) != rejected(&p[name]) {
                    wrong.push(format!(
                        "options {options}: {name}: the shim and the preload{how} disagree on the verdict"
                    ));
                }
            }
        }
    }
    assert!(compared >= 6000, "only {compared} documents compared");
    let own = files
        .iter()
        .filter(|f| f.to_string_lossy().contains("/abi-sa/"))
        .count();
    assert_eq!(own, own_documents().len());
    assert!(
        wrong.is_empty(),
        "differs from libxml2:\n{}",
        wrong.join("\n")
    );
}
