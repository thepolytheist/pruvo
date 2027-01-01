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
    // These need a script to run (record 0001, section 3).
    let expected = [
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

/// Each error of the tree builder that a page is known to give, at its shortest. A line of `tree-errors.tsv` is a
/// page, with `\0` for U+0000 and `\1` for U+0001, and its errors.
#[test]
fn errors() {
    let mut seen = std::collections::BTreeSet::new();
    for line in include_str!("tree-errors.tsv").lines() {
        let (page, expected) = line.split_once('\t').unwrap();
        let page = page.replace("\\0", "\0").replace("\\1", "\u{1}");
        let ParsedX::Tree(t) = parse(page.as_bytes(), &options(None, false)).0 else {
            panic!("no tree");
        };
        let found: Vec<String> = t
            .tree_errors
            .iter()
            .map(|e| format!("{}/{}", e.place.id(), e.kind.id()))
            .collect();
        assert_eq!(found.join(" "), expected, "{page:?}");
        seen.extend(found);
    }
    assert_eq!(seen.len(), 133);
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
}

/// The texts of a file, and their trees. A line has the context of a fragment, or nothing for a page, then the
/// text, and its tree.
fn texts(file: &str) {
    for line in file.lines() {
        let [context, text, expected] = line.split('\t').collect::<Vec<_>>()[..] else {
            panic!("{line:?}");
        };
        let context = (!context.is_empty()).then_some(context);
        let text = text.replace("\\n", "\n");
        let found = tree(parse(text.as_bytes(), &options(context, false)).0);
        assert_eq!(
            found.trim_end_matches('\n').replace('\n', "\\n"),
            expected,
            "{text:?}"
        );
    }
}

/// Patching. The first 90 texts are from the Web Platform Tests' pages on `<template for>`, which are not files
/// that a parser can run, and the checks there accept the trees, but where the standard's text says otherwise:
/// where the input ends before the end tag (ledger 0044), and with `shadowrootmode` (ledger 0045).
#[test]
fn patches() {
    let file = include_str!("patches.tsv");
    texts(file);
    assert_eq!(file.lines().count(), 159);
}

/// `<selectedcontent>`. Chrome 159 gives the same trees, but where its rules are older (ledger 0047), for
/// `size=0` (ledger 0049), and where a template patches the page, which it does not do.
#[test]
fn selects() {
    let file = include_str!("selects.tsv");
    texts(file);
    assert_eq!(file.lines().count(), 112);
}

/// Copies double with each `<select>` in a template in an option of another, and count for the limit on size.
#[test]
fn copies() {
    let page = |levels: usize, max_size: usize| {
        let mut o = options(None, false);
        o.limits.max_size = max_size;
        let level =
            "<select><button><selectedcontent></selectedcontent></button><option><template>";
        parse((level.repeat(levels) + "x").as_bytes(), &o).0
    };
    let size = |levels: usize| {
        let ParsedX::Tree(t) = page(levels, usize::MAX) else {
            panic!("no tree");
        };
        assert!(matches!(page(levels, t.size), ParsedX::Tree(_)));
        assert!(matches!(
            page(levels, t.size - 1),
            ParsedX::Limit(Limit::TreeSize)
        ));
        t.size
    };
    for levels in 2..8 {
        assert!(size(levels + 1) > 2 * size(levels));
    }
    // So a short page can ask for a tree that no memory holds. The limit is found at once.
    assert!(matches!(
        page(200, 1_000_000),
        ParsedX::Limit(Limit::TreeSize)
    ));
}

/// Where the other parsers depart from the standard, by the ledger entry.
#[test]
fn the_ledger() {
    let page =
        |x: &str, context: Option<&str>| tree(parse(x.as_bytes(), &options(context, false)).0);
    let body = |x: &str| {
        let t = page(x, None);
        let (_, b) = t.split_once("|   <body>\n").expect("no body");
        b.lines().map(|l| l[6..].to_string()).collect::<Vec<_>>()
    };
    // 0012
    assert_eq!(
        page(
            "<!DOCTYPE html PUBLIC \"-//W3C//DTD HTML 4.01 Frameset//EN\" \"\">",
            None
        ),
        "| <!DOCTYPE html \"-//W3C//DTD HTML 4.01 Frameset//EN\" \"\">\n| <html>\n|   <head>\n|   <body>\n"
    );
    // 0013
    assert_eq!(body("<svg><sup>"), ["<svg svg>", "<sup>"]);
    // 0014
    assert_eq!(
        body("<svg></body><title><!--c-->"),
        ["<svg svg>", "  <svg title>", "    <!-- c -->"]
    );
    // 0015
    assert_eq!(
        body("<table><colgroup><!DOCTYPE html>&#32;"),
        ["<table>", "  <colgroup>", "    \" \""]
    );
    // 0016
    assert_eq!(
        body("<table>\t<!DOCTYPE>x"),
        ["\"x\"", "<table>", "  \"\t\""]
    );
    // 0017
    assert_eq!(page("<input>", Some("select")), "");
    // 0018
    assert_eq!(
        page("<form><form>", Some("template")),
        "| <form>\n|   <form>\n"
    );
    // 0018
    assert_eq!(
        page("<template><table><form>", None),
        "| <html>\n|   <head>\n|     <template>\n|       content\n|         <table>\n|           <form>\n|   <body>\n"
    );
    // 0019
    assert_eq!(
        body("<dd><svg><title><dd>"),
        ["<dd>", "  <svg svg>", "    <svg title>", "      <dd>"]
    );
    // 0019
    assert_eq!(
        body("<b><math><annotation-xml></b>x"),
        [
            "<b>",
            "  <math math>",
            "    <math annotation-xml>",
            "      \"x\""
        ]
    );
    // 0020
    assert_eq!(body("<pre></>\n"), ["<pre>"]);
    // 0021
    assert_eq!(
        page("<template></template><p><frameset>", None),
        "| <html>\n|   <head>\n|     <template>\n|       content\n|   <frameset>\n"
    );
    // 0022
    assert_eq!(body("\0<!--c-->"), ["<!-- c -->"]);
    // 0022
    assert_eq!(page("\0", Some("title")), "| \"�\"\n");
    // 0023
    assert_eq!(body("<svg>\0\0"), ["<svg svg>", "  \"��\""]);
    // 0024
    assert_eq!(
        body("<span><dialog></span>x"),
        ["<span>", "  <dialog>", "\"x\""]
    );
    // 0025
    assert_eq!(page("<form>", Some("form")), "");
    // 0026
    assert_eq!(page("<b>", Some("noscript")), "| <b>\n");
    // 0027
    assert_eq!(body("<select><p>"), ["<select>", "  <p>"]);
    // 0027
    assert_eq!(page("<p>", Some("select")), "| <p>\n");
    // 0028
    assert_eq!(body("<b><search></b>"), ["<b>", "<search>", "  <b>"]);
    // 0029
    assert_eq!(
        body("<math><mi><![CDATA[x]]>"),
        ["<math math>", "  <math mi>", "    \"x\""]
    );
    // 0030
    assert_eq!(body("</br><frameset>"), ["<br>"]);
    // 0030
    assert_eq!(
        body("<svg><desc></p>"),
        ["<svg svg>", "  <svg desc>", "    <p>"]
    );
    // 0031
    assert_eq!(
        page("<template><tr><a></tr> ", None),
        "| <html>\n|   <head>\n|     <template>\n|       content\n|         <tr>\n|         <a>\n|         \" \"\n|   <body>\n"
    );
    // 0031
    assert_eq!(
        page("<template><tr><template><td><tr>", None),
        "| <html>\n|   <head>\n|     <template>\n|       content\n|         <tr>\n|           <template>\n|             content\n|               <td>\n|   <body>\n"
    );
    // 0032
    assert_eq!(body("<p> x<frameset>"), ["<p>", "  \" x\""]);
    // 0032
    assert_eq!(
        body("<table><b><table><p> "),
        ["<b>", "<table>", "<p>", "  <b>", "    \" \"", "<table>"]
    );
    // 0033
    assert_eq!(
        body("<select></body><!--c-->"),
        ["<select>", "  <!-- c -->"]
    );
    // 0034
    assert_eq!(
        body("<form><math><option></form>x"),
        [
            "<form>",
            "  <math math>",
            "    <math option>",
            "      \"x\""
        ]
    );
    // 0035
    assert_eq!(
        body("<table><tr></thead><td>"),
        ["<table>", "  <tbody>", "    <tr>", "      <td>"]
    );
    // 0036
    assert_eq!(
        page("<input type=HIDDEN><frameset>", None),
        "| <html>\n|   <head>\n|   <frameset>\n"
    );
    // 0036
    assert_eq!(
        body("<table><input type=text type=hidden>"),
        ["<input>", "  type=\"text\"", "<table>"]
    );
    // 0037
    assert_eq!(
        page("<div><s></div><n></s><s>", Some("svg g")),
        "| <div>\n|   <s>\n| <svg n>\n| <s>\n"
    );
    // 0037
    assert_eq!(
        page("<big><button></big><button>", Some("math annotation-xml")),
        "| <big>\n| <button>\n|   <big>\n| <button>\n"
    );
    // 0038
    assert_eq!(
        body("<table><caption><math><mi><table></table></table>x"),
        [
            "<table>",
            "  <caption>",
            "    <math math>",
            "      <math mi>",
            "        <table>",
            "\"x\""
        ]
    );
    // 0039
    assert_eq!(
        body("<b><i><div><div><div><div><div><div><div><div></b></div>x"),
        [
            "<b>",
            "  <i>",
            "<i>",
            "  <div>",
            "    <b>",
            "    <div>",
            "      <b>",
            "      <div>",
            "        <b>",
            "        <div>",
            "          <b>",
            "          <div>",
            "            <b>",
            "            <div>",
            "              <b>",
            "              <div>",
            "                <b>",
            "                <div>",
            "                  <b>",
            "                <b>",
            "                  \"x\""
        ]
    );
    // 0040
    assert_eq!(
        body("<svg><feDropShadow>"),
        ["<svg svg>", "  <svg feDropShadow>"]
    );
    // 0041
    assert_eq!(body("<a><isindex><a>"), ["<a>", "  <isindex>", "<a>"]);
    // 0042
    assert_eq!(
        body("<table><td><table><thead></tbody>x"),
        [
            "<table>",
            "  <tbody>",
            "    <tr>",
            "      <td>",
            "        \"x\"",
            "        <table>",
            "          <thead>"
        ]
    );
}
