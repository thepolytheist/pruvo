//! The W3C suite for the parser's agreement tests (decision 0018, section 7).

use std::path::{Path, PathBuf};

/// The suite's files with one of the extensions `exts`, up to `max` bytes each, with their
/// bytes; `None` when the suite has not been fetched (`scripts/fetch-xmlts.sh`).
///
/// A suite that is there must be complete: the fetch script writes its marker,
/// `.pinned-<version>`, only after the archive is fully extracted, and the version is read from
/// the script itself. A directory, entry or file that cannot be listed, examined or read fails
/// the test, as does a suite with no matching file.
pub fn suite_files(exts: &[&str], max: u64) -> Option<Vec<(PathBuf, Vec<u8>)>> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let root = repo.join("oracle/xmlts");
    match std::fs::metadata(&root) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("W3C suite not fetched; skipped");
            return None;
        }
        Err(e) => panic!("stat {}: {e}", root.display()),
        Ok(_) => {}
    }
    let script = repo.join("scripts/fetch-xmlts.sh");
    let text = std::fs::read_to_string(&script)
        .unwrap_or_else(|e| panic!("read {}: {e}", script.display()));
    let version = text
        .lines()
        .find_map(|l| l.strip_prefix("XMLTS_VERSION="))
        .unwrap_or_else(|| panic!("no XMLTS_VERSION in {}", script.display()))
        .trim();
    let marker = root.join(format!(".pinned-{version}"));
    assert!(
        marker.exists(),
        "{} is incomplete (no {}); rerun scripts/fetch-xmlts.sh",
        root.display(),
        marker.display()
    );
    let mut stack = vec![root];
    let mut files = Vec::new();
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
            } else if p.extension().is_some_and(|x| exts.iter().any(|w| x == *w))
                && meta.len() <= max
            {
                let x = std::fs::read(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()));
                files.push((p, x));
            }
        }
    }
    assert!(!files.is_empty(), "no suite files under oracle/xmlts");
    Some(files)
}
