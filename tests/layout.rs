//! Keeps README.md's "Repository layout" table and the root ELI5.md in sync with the directories
//! in the repository.
//!
//! If one of these fails, a directory was added, removed or renamed without its row or its line.
//! Fix the doc in the same PR, and check whether the README's status note and roadmap, and the
//! rest of the guide, need an update too (AGENTS.md, "Keeping the docs current").

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// The directories the table must list: each top-level one with a tracked file, except hidden
/// ones, and each format in `formats/` in place of `formats/` itself.
fn directories() -> BTreeSet<String> {
    let out = Command::new("git")
        .args(["ls-files", "-z"])
        .current_dir(root())
        .output()
        .expect("running git ls-files");
    assert!(out.status.success(), "git ls-files failed");
    let files = String::from_utf8(out.stdout).expect("UTF-8 paths");
    files
        .split('\0')
        .filter(|f| !f.starts_with('.'))
        .filter_map(|f| {
            let (top, rest) = f.split_once('/')?;
            if top != "formats" {
                return Some(format!("{top}/"));
            }
            let (format, _) = rest.split_once('/')?;
            Some(format!("formats/{format}/"))
        })
        .collect()
}

/// The first cell of each row of the layout table.
fn rows() -> BTreeSet<String> {
    let readme = fs::read_to_string(root().join("README.md")).expect("reading README.md");
    let (_, section) = readme
        .split_once("## Repository layout\n")
        .expect("README.md has a \"Repository layout\" section");
    let section = section.split("\n## ").next().unwrap_or(section);
    section
        .lines()
        .filter_map(|line| line.strip_prefix("| `")?.split_once("` |"))
        .map(|(dir, _)| dir.to_string())
        .collect()
}

#[test]
fn layout_table_lists_every_directory() {
    let (dirs, rows) = (directories(), rows());
    let missing: Vec<_> = dirs.difference(&rows).collect();
    let stale: Vec<_> = rows.difference(&dirs).collect();
    assert!(
        missing.is_empty() && stale.is_empty(),
        "README.md's layout table: directories without a row {missing:?}, rows without a directory {stale:?}"
    );
}

/// The guide may name a format's directory as `formats/` and the format: only the top level counts.
#[test]
fn root_guide_names_every_directory() {
    let guide = fs::read_to_string(root().join("ELI5.md")).expect("reading ELI5.md");
    let missing: Vec<_> = directories()
        .into_iter()
        .filter_map(|d| d.split('/').next().map(|top| format!("`{top}/`")))
        .filter(|name| !guide.contains(name.as_str()))
        .collect();
    assert!(missing.is_empty(), "ELI5.md does not name {missing:?}");
}
