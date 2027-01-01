//! Keeps every pinned version, commit and checksum in the repository in sync with PINS.md.
//!
//! If one of these fails, a pin was changed in one place but not the other. Update both
//! in the same commit (see the rules at the top of PINS.md).

use std::fs;
use std::path::{Path, PathBuf};

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn read(rel: &str) -> String {
    fs::read_to_string(root().join(rel)).unwrap_or_else(|e| panic!("reading {rel}: {e}"))
}

fn pins() -> String {
    read("PINS.md")
}

/// Files that carry pins, relative to the repository root.
fn pinned_files() -> Vec<String> {
    let mut files = vec![
        "Cargo.toml".to_string(),
        "rust-toolchain.toml".to_string(),
        ".clusterfuzzlite/Dockerfile".to_string(),
    ];
    for dir in ["scripts", ".github/workflows"] {
        files.extend(list(dir, |p| p.is_file()));
    }
    for image in list("formats/xml/oracle/docker", |p| p.is_dir()) {
        files.push(format!("{image}/Dockerfile"));
    }
    files.sort();
    files
}

fn list(dir: &str, keep: impl Fn(&Path) -> bool) -> Vec<String> {
    let mut out: Vec<String> = fs::read_dir(root().join(dir))
        .unwrap_or_else(|e| panic!("listing {dir}: {e}"))
        .map(|entry| entry.expect("directory entry").path())
        .filter(|p| keep(p))
        .map(|p| format!("{dir}/{}", p.file_name().unwrap().to_string_lossy()))
        .collect();
    out.sort();
    out
}

/// Maximal runs of lowercase hex digits that are exactly 40 (git commit) or 64 (SHA-256) long.
fn hashes(text: &str) -> Vec<&str> {
    let is_hex = |b: u8| b.is_ascii_digit() || (b'a'..=b'f').contains(&b);
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if is_hex(bytes[i]) && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric()) {
            let start = i;
            while i < bytes.len() && is_hex(bytes[i]) {
                i += 1;
            }
            let boundary = i == bytes.len() || !bytes[i].is_ascii_alphanumeric();
            if boundary && matches!(i - start, 40 | 64) {
                out.push(&text[start..i]);
            }
        } else {
            i += 1;
        }
    }
    out
}

/// Values of `NAME_VERSION=value` assignments (shell variables and Docker build args).
fn version_assignments(text: &str) -> Vec<(&str, &str)> {
    text.lines()
        .filter_map(|line| {
            let line = line.trim().trim_start_matches("ARG ").trim();
            let (name, value) = line.split_once('=')?;
            let ok = name.ends_with("_VERSION")
                && name.bytes().all(|b| b == b'_' || b.is_ascii_uppercase());
            ok.then_some((name, value.trim_matches('"')))
        })
        .collect()
}

#[test]
fn every_hash_is_recorded_in_pins() {
    let pins = pins();
    let mut missing = Vec::new();
    for file in pinned_files() {
        for hash in hashes(&read(&file)) {
            if !pins.contains(hash) {
                missing.push(format!("{file}: {hash}"));
            }
        }
    }
    assert!(
        missing.is_empty(),
        "hashes missing from PINS.md:\n{}",
        missing.join("\n")
    );
}

#[test]
fn every_version_is_recorded_in_pins() {
    let pins = pins();
    let mut missing = Vec::new();
    for file in pinned_files() {
        for (name, value) in version_assignments(&read(&file)) {
            if !pins.contains(&format!("`{value}`")) {
                missing.push(format!("{file}: {name}={value}"));
            }
        }
    }
    assert!(
        missing.is_empty(),
        "versions missing from PINS.md:\n{}",
        missing.join("\n")
    );
}

/// `(name, version, checksum)` of every package of a `Cargo.lock` that comes from crates.io.
fn locked_crates(lock: &str) -> Vec<(&str, &str, &str)> {
    lock.split("[[package]]")
        .filter_map(|package| {
            let field = |key: &str| {
                package.lines().find_map(|l| {
                    l.strip_prefix(key)?
                        .strip_prefix(" = \"")?
                        .strip_suffix('"')
                })
            };
            Some((field("name")?, field("version")?, field("checksum")?))
        })
        .collect()
}

/// The rows of PINS.md's tables about `name`: their first cell is the name, alone or followed by
/// a note.
fn pin_rows<'a>(pins: &'a str, name: &str) -> Vec<&'a str> {
    pins.lines()
        .filter(|l| {
            l.strip_prefix("| ")
                .and_then(|l| l.strip_prefix(name))
                .is_some_and(|rest| rest.starts_with(" |") || rest.starts_with(" ("))
        })
        .collect()
}

/// A crate pinned with `=` in `Cargo.toml` is in PINS.md, and every crate of `Cargo.lock` that
/// PINS.md names is there with its locked version and checksum.
#[test]
fn crates_match_pins() {
    let pins = pins();
    let manifest = read("Cargo.toml");
    let lock = read("Cargo.lock");
    let locked = locked_crates(&lock);
    assert!(!locked.is_empty(), "no crates found in Cargo.lock");
    let mut wrong = Vec::new();
    for line in manifest.lines().filter(|l| l.contains("\"=")) {
        let name = line.split('=').next().unwrap_or_default().trim();
        if pin_rows(&pins, name).is_empty() || !locked.iter().any(|(n, ..)| *n == name) {
            wrong.push(format!(
                "Cargo.toml: {name} is not in PINS.md and Cargo.lock"
            ));
        }
    }
    for (name, version, checksum) in locked {
        let rows = pin_rows(&pins, name);
        let recorded = |row: &&str| {
            row.contains(&format!("`{version}`")) && row.contains(&format!("`{checksum}`"))
        };
        if !rows.is_empty() && !rows.iter().any(recorded) {
            wrong.push(format!("Cargo.lock: {name} {version} {checksum}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "crates that PINS.md does not match:\n{}",
        wrong.join("\n")
    );
}

#[test]
fn rust_toolchain_matches_pins_and_cargo() {
    let toolchain = read("rust-toolchain.toml");
    let channel = toolchain
        .lines()
        .find_map(|l| l.trim().strip_prefix("channel = "))
        .expect("rust-toolchain.toml has a channel")
        .trim_matches('"');
    assert!(
        pins().contains(&format!("| Rust | `{channel}` |")),
        "Rust {channel} not in PINS.md"
    );
    assert!(
        read("Cargo.toml").contains(&format!("rust-version = \"{channel}\"")),
        "Cargo.toml rust-version should equal the toolchain channel {channel}"
    );
}

#[test]
fn vstd_tracks_the_pinned_verus_commit() {
    let pins = pins();
    let verus_row = pins
        .lines()
        .find(|l| l.starts_with("| Verus |"))
        .expect("Verus row in PINS.md");
    let commit = *hashes(verus_row)
        .iter()
        .find(|h| h.len() == 40)
        .expect("Verus commit in PINS.md");

    let manifest = read("Cargo.toml");
    let vstd = manifest
        .lines()
        .find(|l| l.starts_with("vstd = "))
        .expect("vstd in Cargo.toml");
    assert!(
        vstd.contains(commit),
        "vstd rev in Cargo.toml must be {commit}"
    );

    let lock = read("Cargo.lock");
    assert!(
        lock.contains(&format!("verus.git?rev={commit}#")),
        "Cargo.lock vstd must be at {commit}"
    );

    let install = read("scripts/install-verus.sh");
    assert!(
        install.contains(&format!(".{}\n", &commit[..7])),
        "VERUS_VERSION in scripts/install-verus.sh must end in {}",
        &commit[..7]
    );
}

#[test]
fn hash_scanner_finds_only_full_length_hashes() {
    let text = format!(
        "x{0} {0}y {0} {1} {2}",
        "a".repeat(40),
        "b".repeat(64),
        "c".repeat(41)
    );
    assert_eq!(hashes(&text), vec!["a".repeat(40), "b".repeat(64)]);
}

/// The serde_json driver (`formats/json/fuzz/refs/serde-json/`, outside the workspace) locks what
/// PINS.md records.
#[test]
fn serde_json_driver_matches_pins() {
    let pins = pins();
    let lock = read("formats/json/fuzz/refs/serde-json/Cargo.lock");
    let (_, version, checksum) = *locked_crates(&lock)
        .iter()
        .find(|(name, ..)| *name == "serde_json")
        .expect("serde_json in the driver's Cargo.lock");
    let rows = pin_rows(&pins, "serde_json").concat();
    assert!(rows.contains(&format!("| `{version}` | `{checksum}` |")));
}

/// The toml-rs and BurntSushi/toml drivers (`formats/toml/fuzz/refs/`, outside the workspace) lock what
/// PINS.md records.
#[test]
fn toml_reference_parsers_match_pins() {
    let pins = pins();
    let row = |name: &str| pin_rows(&pins, name).concat();
    let lock = read("formats/toml/fuzz/refs/toml-rs/Cargo.lock");
    let (_, version, checksum) = *locked_crates(&lock)
        .iter()
        .find(|(name, ..)| *name == "toml")
        .expect("toml in the driver's Cargo.lock");
    let version = version.split('+').next().unwrap();
    assert!(row("toml-rs").contains(&format!("| `{version}` | `{checksum}` |")));
    let sum = read("formats/toml/fuzz/refs/burntsushi/go.sum");
    let line = sum.lines().next().expect("go.sum has a line");
    let [_, version, hash] = line.split(' ').collect::<Vec<_>>()[..] else {
        panic!("unexpected line in go.sum: {line}");
    };
    assert!(row("BurntSushi/toml").contains(&format!("| `{version}` | `{hash}` |")));
}

/// The Vest, ciborium and fxamacker/cbor drivers (`formats/cbor/fuzz/refs/`, outside the workspace) lock
/// what PINS.md records.
#[test]
fn cbor_reference_parsers_match_pins() {
    let pins = pins();
    let row = |name: &str| pin_rows(&pins, name).concat();
    let lock = read("formats/cbor/fuzz/refs/rust/Cargo.lock");
    for (krate, item) in [("vest_lib", "Vest"), ("ciborium", "ciborium")] {
        let (_, version, checksum) = *locked_crates(&lock)
            .iter()
            .find(|(name, ..)| *name == krate)
            .expect("the crate in the driver's Cargo.lock");
        assert!(row(item).contains(&format!("| `{version}` | `{checksum}` |")));
    }
    let sum = read("formats/cbor/fuzz/refs/fxamacker/go.sum");
    let line = sum.lines().next().expect("go.sum has a line");
    let [_, version, hash] = line.split(' ').collect::<Vec<_>>()[..] else {
        panic!("unexpected line in go.sum: {line}");
    };
    assert!(row("fxamacker/cbor").contains(&format!("| `{version}` | `{hash}` |")));
}

/// The saphyr, eemeli/yaml and js-yaml drivers (`formats/yaml/fuzz/refs/`) lock what PINS.md records.
#[test]
fn yaml_reference_parsers_match_pins() {
    let pins = pins();
    let row = |name: &str| pin_rows(&pins, name).concat();
    let lock = read("formats/yaml/fuzz/refs/saphyr/Cargo.lock");
    let source = lock
        .lines()
        .find(|l| l.starts_with("source = \"git+https://github.com/saphyr-rs/saphyr"))
        .expect("saphyr in the driver's Cargo.lock");
    let commit = source.rsplit('#').next().unwrap().trim_end_matches('"');
    assert!(row("saphyr").contains(&format!("| `{commit}` |")));
    for (driver, package, item) in [
        ("eemeli", "yaml", "eemeli/yaml"),
        ("js-yaml", "js-yaml", "js-yaml (npm)"),
        ("js-yaml", "argparse", "argparse"),
    ] {
        let lock = read(&format!(
            "formats/yaml/fuzz/refs/{driver}/package-lock.json"
        ));
        let (_, package) = lock
            .split_once(&format!("\"node_modules/{package}\""))
            .expect("the package in the driver's package-lock.json");
        let field = |key: &str| {
            let line = package.lines().find(|l| l.trim().starts_with(key));
            line.unwrap().split('"').nth(3).unwrap()
        };
        let (version, hash) = (field("\"version\""), field("\"integrity\""));
        assert!(row(item).contains(&format!("| `{version}` | `{hash}` |")));
    }
}

/// The mutation fuzzer (`formats/xml/fuzz/mutation/`, outside the workspace) pins its own nightly toolchain
/// and libfuzzer-sys; both must be in PINS.md.
#[test]
fn fuzz_toolchain_and_libfuzzer_are_pinned() {
    let pins = pins();
    let toolchain = read("formats/xml/fuzz/mutation/rust-toolchain.toml");
    let channel = toolchain
        .lines()
        .find_map(|l| l.trim().strip_prefix("channel = "))
        .expect("formats/xml/fuzz/mutation/rust-toolchain.toml has a channel")
        .trim_matches('"');
    assert!(
        pins.contains(&format!("| Rust nightly | `{channel}`")),
        "fuzz toolchain {channel} not in PINS.md"
    );
    let manifest = read("formats/xml/fuzz/mutation/Cargo.toml");
    let libfuzzer = manifest
        .lines()
        .find_map(|l| l.trim().strip_prefix("libfuzzer-sys = \"="))
        .expect("libfuzzer-sys pinned with = in formats/xml/fuzz/mutation/Cargo.toml")
        .trim_end_matches('"');
    assert!(
        pins.contains(&format!("| libfuzzer-sys | `{libfuzzer}` |")),
        "libfuzzer-sys {libfuzzer} not in PINS.md"
    );
}
