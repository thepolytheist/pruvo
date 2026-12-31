//! The tree construction tests of the Web Platform Tests (`scripts/fetch-wpt.sh`): every run gives the tree
//! that the suite expects, but for those that need what this parser leaves out. Skipped when the suite has
//! not been fetched, unless `PRUVO_REQUIRE_HTML_SUITE` is set, as in CI.
//!
//! The suite's list of errors is informal, so the errors are not compared.

mod common;

use common::dump;
use pruvo_html::parse::{parse, parse_characters};
use pruvo_html::tree_result::{ContextX, LimitsX, OptionsX, ParsedX};
use pruvo_html_spec::document::Limit;
use pruvo_html_spec::outcome::Unsupported;
use pruvo_html_spec::quirks::Quirks;
use pruvo_html_spec::tree::Namespace;
use std::collections::BTreeMap;
use std::path::Path;

/// One test: the sections of a file from `#data` to the tree.
#[derive(Default)]
struct Test {
    data: Vec<String>,
    context: Option<String>,
    /// With scripting off, on or both.
    scripting: Vec<bool>,
    tree: Vec<String>,
}

fn tests(file: &str) -> Vec<Test> {
    let mut tests: Vec<Test> = Vec::new();
    let mut section = String::new();
    for line in file.split('\n') {
        // A blank line and `#data` end a tree. In every other section a line with `#` is the next one.
        let starts = line == "#data" && ["", "document", "description"].contains(&section.as_str());
        if starts {
            tests.push(Test::default());
            section = "data".to_string();
            continue;
        }
        if line == "#description" && ["", "document"].contains(&section.as_str()) {
            section = "description".to_string();
            continue;
        }
        let names = [
            "#errors",
            "#new-errors",
            "#document-fragment",
            "#document",
            "#script-off",
            "#script-on",
        ];
        if section != "document" && names.contains(&line) {
            section = line[1..].to_string();
            match line {
                "#script-off" => tests.last_mut().unwrap().scripting.push(false),
                "#script-on" => tests.last_mut().unwrap().scripting.push(true),
                _ => {}
            }
            continue;
        }
        let Some(test) = tests.last_mut() else {
            continue;
        };
        match section.as_str() {
            "data" => test.data.push(line.to_string()),
            "document" => test.tree.push(line.to_string()),
            "document-fragment" => test.context = Some(line.to_string()),
            _ => {}
        }
    }
    for test in &mut tests {
        while test.tree.last().is_some_and(|l| l.is_empty()) {
            test.tree.pop();
        }
        if test.scripting.is_empty() {
            test.scripting = vec![false, true];
        }
    }
    tests
}

fn options(context: Option<&str>, scripting: bool) -> OptionsX {
    OptionsX {
        scripting,
        fragment: context.map(|c| {
            let (namespace, name) = match c.split_once(' ') {
                Some(("svg", n)) => (Namespace::Svg, n),
                Some(("math", n)) => (Namespace::MathMl, n),
                _ => (Namespace::Html, c),
            };
            ContextX {
                namespace,
                name: name.chars().map(|c| c as u32).collect(),
                attributes: Vec::new(),
                in_form: false,
                quirks: Quirks::No,
            }
        }),
        limits: LimitsX {
            max_nesting: usize::MAX,
            max_size: usize::MAX,
        },
    }
}

#[test]
fn web_platform_tests() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../wpt");
    if !dir.is_dir() {
        assert!(
            std::env::var_os("PRUVO_REQUIRE_HTML_SUITE").is_none(),
            "{} is missing: run scripts/fetch-wpt.sh",
            dir.display()
        );
        eprintln!("skipped: run scripts/fetch-wpt.sh first");
        return;
    }
    let mut runs = 0;
    let mut other: BTreeMap<String, usize> = BTreeMap::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|e| e != "dat") {
            continue;
        }
        let name = path.file_name().unwrap().to_str().unwrap().to_string();
        for test in tests(&std::fs::read_to_string(&path).unwrap()) {
            let data = test.data.join("\n");
            for &scripting in &test.scripting {
                runs += 1;
                let why = match parse(
                    data.as_bytes(),
                    &options(test.context.as_deref(), scripting),
                )
                .0
                {
                    ParsedX::Tree(t) => {
                        let mut tree = String::new();
                        dump(&t, t.root, 0, &mut tree);
                        if tree.trim_end_matches('\n') == test.tree.join("\n") {
                            continue;
                        }
                        name.clone()
                    }
                    ParsedX::Limit(l) => l.id().to_string(),
                    ParsedX::Unsupported(u) => u.id().to_string(),
                };
                *other.entry(why).or_default() += 1;
            }
        }
    }
    // The files need a script to run, and the browser fills a `selectedcontent` element with a copy of the
    // chosen option (record 0001, section 3).
    let expected = [
        ("OUT-OF-SCOPE-SELECTEDCONTENT", 8),
        ("scripted_adoption01.dat", 1),
        ("scripted_ark.dat", 1),
        ("scripted_foster01.dat", 2),
        ("scripted_webkit01.dat", 2),
    ];
    assert_eq!(other, expected.map(|(n, k)| (n.to_string(), k)).into());
    assert_eq!(runs, 3904);
}

fn tree(r: ParsedX) -> String {
    let ParsedX::Tree(t) = r else {
        panic!("no tree");
    };
    let mut s = String::new();
    dump(&t, t.root, 0, &mut s);
    s
}

/// The tests' strings are bytes. As characters, they give the same.
#[test]
fn characters() {
    let s = "<p title='é'>\u{1F600}&amp;<table>x</p>";
    let c: Vec<u32> = s.chars().map(|c| c as u32).collect();
    let o = options(None, false);
    assert_eq!(
        tree(parse(s.as_bytes(), &o).0),
        tree(parse_characters(&c, &o).0)
    );
}

/// A character reference gives a U+000D, which is whitespace to the tree builder (ledger 0011).
#[test]
fn carriage_return() {
    let page = |x: &str| tree(parse(x.as_bytes(), &options(None, false)).0);
    let empty = "| <html>\n|   <head>\n|   <body>\n";
    assert_eq!(page("&#13;"), empty);
    assert_eq!(
        page("<head>&#13;</head>&#xD;"),
        "| <html>\n|   <head>\n|     \"\r\"\n|   \"\r\"\n|   <body>\n"
    );
    assert_eq!(
        page("<table>&#13;<tr>"),
        format!("{empty}|     <table>\n|       \"\r\"\n|       <tbody>\n|         <tr>\n")
    );
    assert_eq!(
        page("<p>&#13;<frameset>"),
        "| <html>\n|   <head>\n|   <frameset>\n"
    );
}

#[test]
fn limits() {
    let run = |s: &str, max_nesting: usize, max_size: usize| {
        let mut o = options(None, false);
        o.limits = LimitsX {
            max_nesting,
            max_size,
        };
        parse(s.as_bytes(), &o).0
    };
    // `html`, `body` and three more are open at once.
    let s = "<div><div><div>";
    assert!(matches!(run(s, 5, 1000), ParsedX::Tree(_)));
    assert!(matches!(
        run(s, 4, 1000),
        ParsedX::Limit(Limit::NestingDepth)
    ));
    let ParsedX::Tree(t) = run(s, 5, 1000) else {
        panic!("no tree");
    };
    assert!(matches!(run(s, 5, t.size), ParsedX::Tree(_)));
    assert!(matches!(
        run(s, 5, t.size - 1),
        ParsedX::Limit(Limit::TreeSize)
    ));
    // The document alone passes these.
    assert!(matches!(
        run("", 0, 1000),
        ParsedX::Limit(Limit::NestingDepth)
    ));
    assert!(matches!(run("", 5, 0), ParsedX::Limit(Limit::TreeSize)));
}

#[test]
fn unsupported() {
    let run = |s: &[u8]| parse(s, &options(None, false)).0;
    assert!(matches!(
        run(b"\xFF\xFEa\0"),
        ParsedX::Unsupported(Unsupported::Encoding)
    ));
    let s = b"<select><button><selectedcontent>";
    assert!(matches!(
        run(s),
        ParsedX::Unsupported(Unsupported::SelectedContent)
    ));
    let s = b"<?marker name=x><template for=x>";
    assert!(matches!(run(s), ParsedX::Unsupported(Unsupported::Patch)));
}
