//! html5lib-tests (`scripts/fetch-html5lib-tests.sh`), its tokenizer tests: every run gives the tokens
//! and the parse errors that the suite expects, the errors in order. Skipped when the suite has not been
//! fetched, unless `PRUVO_REQUIRE_HTML_SUITE` is set, as in CI.
//!
//! The tests are JSON, which the verified JSON parser reads.

use pruvo_html::result::{OutcomeX, StartX, TokenX};
use pruvo_html::tokenize::tokenize_characters;
use pruvo_html_spec::outcome::Content;
use pruvo_json::result::{OutcomeX as JsonOutcome, ValueX as Json};
use std::path::Path;

/// Deeper than any file nests.
const MAX_DEPTH: usize = 1000;

fn text(c: &[u32]) -> String {
    c.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

fn characters(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn get<'a>(v: &'a Json, name: &str) -> Option<&'a Json> {
    match v {
        Json::Object(ms) => ms.iter().find(|m| text(&m.name) == name).map(|m| &m.value),
        _ => None,
    }
}

fn items(v: Option<&Json>) -> &[Json] {
    match v {
        Some(Json::Array(xs)) => xs,
        None => &[],
        _ => panic!("not an array"),
    }
}

fn string(v: &Json) -> &[u32] {
    match v {
        Json::String(s) => s,
        _ => panic!("not a string"),
    }
}

/// The string with each `\uXXXX` in it as that character, for a test that is `doubleEscaped`.
fn unescape(s: &[u32], double: bool) -> Vec<u32> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < s.len() {
        if double && s[i] == '\\' as u32 && s.get(i + 1) == Some(&('u' as u32)) {
            out.push(u32::from_str_radix(&text(&s[i + 2..i + 6]), 16).unwrap());
            i += 6;
        } else {
            out.push(s[i]);
            i += 1;
        }
    }
    out
}

/// A token as the suite writes one.
#[derive(Debug, PartialEq)]
enum Token {
    /// The correctness flag is the last, and is the force-quirks flag's opposite.
    Doctype([Option<Vec<u32>>; 3], bool),
    /// The attributes in the order of their names: the suite has them in an object.
    StartTag(Vec<u32>, Vec<(Vec<u32>, Vec<u32>)>, bool),
    EndTag(Vec<u32>),
    Comment(Vec<u32>),
    ProcessingInstruction(Vec<u32>, Vec<u32>),
    Text(Vec<u32>),
}

fn expected(v: &Json, double: bool) -> Token {
    let v = items(Some(v));
    let s = |i: usize| unescape(string(&v[i]), double);
    let optional = |i: usize| match &v[i] {
        Json::Null => None,
        _ => Some(s(i)),
    };
    match text(string(&v[0])).as_str() {
        "DOCTYPE" => {
            let correct = matches!(v[4], Json::Bool(true));
            Token::Doctype([optional(1), optional(2), optional(3)], correct)
        }
        "StartTag" => {
            let Json::Object(ms) = &v[2] else {
                panic!("the attributes are not an object")
            };
            let mut attributes: Vec<_> = ms
                .iter()
                .map(|m| {
                    (
                        unescape(&m.name, double),
                        unescape(string(&m.value), double),
                    )
                })
                .collect();
            attributes.sort();
            Token::StartTag(s(1), attributes, matches!(v.get(3), Some(Json::Bool(true))))
        }
        "EndTag" => Token::EndTag(s(1)),
        "Comment" => Token::Comment(s(1)),
        "ProcessingInstruction" => Token::ProcessingInstruction(s(1), s(2)),
        "Character" => Token::Text(s(1)),
        other => panic!("no such token: {other}"),
    }
}

/// The tokens without the end of the file, which must be the last one, and with text runs joined.
fn given(tokens: Vec<TokenX>) -> Vec<Token> {
    let mut out = Vec::new();
    let n = tokens.len();
    for (i, t) in tokens.into_iter().enumerate() {
        assert_eq!(matches!(t, TokenX::EndOfFile), i + 1 == n);
        let token = match t {
            TokenX::Doctype(d) => Token::Doctype([d.name, d.public, d.system], !d.force_quirks),
            TokenX::StartTag(t) => {
                let mut attributes: Vec<_> = t
                    .attributes
                    .into_iter()
                    .map(|a| (a.name, a.value))
                    .collect();
                attributes.sort();
                Token::StartTag(t.name, attributes, t.self_closing)
            }
            TokenX::EndTag(t) => Token::EndTag(t.name),
            TokenX::Comment(s) => Token::Comment(s),
            TokenX::ProcessingInstruction { target, data } => {
                Token::ProcessingInstruction(target, data)
            }
            TokenX::Text(s) => {
                if let Some(Token::Text(before)) = out.last_mut() {
                    before.extend(s);
                    continue;
                }
                Token::Text(s)
            }
            TokenX::EndOfFile => continue,
        };
        out.push(token);
    }
    out
}

fn content(state: &str) -> Content {
    match state {
        "Data state" => Content::Data,
        "RCDATA state" => Content::Rcdata,
        "RAWTEXT state" => Content::Rawtext,
        "Script data state" => Content::ScriptData,
        "PLAINTEXT state" => Content::Plaintext,
        "CDATA section state" => Content::CdataSection,
        other => panic!("no such state: {other}"),
    }
}

#[test]
fn html5lib_tests() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../html5lib-tests/tokenizer");
    if !dir.is_dir() {
        assert!(
            std::env::var_os("PRUVO_REQUIRE_HTML_SUITE").is_none(),
            "{} is missing: run scripts/fetch-html5lib-tests.sh",
            dir.display()
        );
        eprintln!("skipped: run scripts/fetch-html5lib-tests.sh first");
        return;
    }
    let (mut runs, mut errors) = (0, 0);
    let mut wrong = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|e| e != "test") {
            continue;
        }
        let json = std::fs::read(&path).unwrap();
        let JsonOutcome::Accepted(file) = pruvo_json::parse::parse(&json, MAX_DEPTH).0 else {
            panic!("{} is not JSON", path.display());
        };
        for test in items(get(&file, "tests")) {
            let double = matches!(get(test, "doubleEscaped"), Some(Json::Bool(true)));
            let input = unescape(string(get(test, "input").unwrap()), double);
            let want: Vec<Token> = items(get(test, "output"))
                .iter()
                .map(|t| expected(t, double))
                .collect();
            let want_errors: Vec<String> = items(get(test, "errors"))
                .iter()
                .map(|e| text(string(get(e, "code").unwrap())))
                .collect();
            let states = match get(test, "initialStates") {
                Some(s) => items(Some(s)).iter().map(|s| text(string(s))).collect(),
                None => vec!["Data state".to_string()],
            };
            for state in states {
                runs += 1;
                errors += want_errors.len();
                let start = StartX {
                    content: content(&state),
                    last_start_tag: get(test, "lastStartTag").map(|s| string(s).to_vec()),
                    foreign: false,
                };
                let OutcomeX::Tokens(tokens, es) = tokenize_characters(&input, &start).0 else {
                    panic!("no tokens");
                };
                let es: Vec<String> = es.iter().map(|e| e.id().to_string()).collect();
                if given(tokens) != want || es != want_errors {
                    wrong.push(format!("{}: {input:?}, {state}", path.display()));
                }
            }
        }
    }
    assert_eq!(wrong, Vec::<String>::new());
    assert_eq!(runs, 7046);
    println!("{errors} errors");
}

/// The suite's strings are characters. As bytes, they give the same.
#[test]
fn bytes() {
    let start = StartX {
        content: Content::Data,
        last_start_tag: None,
        foreign: false,
    };
    let s = "<p title='é'>\u{1F600}&amp;</p>";
    let OutcomeX::Tokens(a, _) = pruvo_html::tokenize::tokenize(s.as_bytes(), &start).0 else {
        panic!("no tokens");
    };
    let OutcomeX::Tokens(b, _) = tokenize_characters(&characters(s), &start).0 else {
        panic!("no tokens");
    };
    assert_eq!(given(a), given(b));
}
