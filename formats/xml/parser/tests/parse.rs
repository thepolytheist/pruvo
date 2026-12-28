//! The whole parser, exact (`parse::parse_exact`): the decode stage, line-end normalization and
//! the document stage, from bytes, agree with the spec's checker of the bytes
//! (`interp::outcome::bytes_result`) in every case, and the entry point with T4b's bound
//! (`parse::parse`), which repeats those steps, gives the same outcome. On hand-picked inputs and
//! the W3C suite once it has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_xml::parse::{parse, parse_exact};
use pruvo_xml_spec::expansion::Budget;
use pruvo_xml_spec::interp::docmodel::{DocumentX, MiscX};
use pruvo_xml_spec::interp::namespaces::MEventX;
use pruvo_xml_spec::interp::outcome::{OutcomeX, bytes_result};

const BUDGET: Budget = Budget {
    max_depth: 64,
    max_count: 100_000,
    max_size: 10_000_000,
};

/// A string, quoted with its quotes and backslashes escaped, so that no two strings or lists of
/// them render alike; code points that are not characters as a list of numbers.
fn s(v: &[u32]) -> String {
    match v
        .iter()
        .map(|&c| char::from_u32(c))
        .collect::<Option<String>>()
    {
        Some(t) => format!("{t:?}"),
        None => format!("{v:?}"),
    }
}

/// An optional string: `-` for none, which no quoted string renders as.
fn o(v: &Option<Vec<u32>>) -> String {
    v.as_deref().map(s).unwrap_or_else(|| "-".into())
}

fn miscs(v: &[MiscX]) -> String {
    v.iter()
        .map(|m| match m {
            MiscX::Comment(c) => format!("C({})", s(c)),
            MiscX::Pi(t, d) => format!("P({}|{})", s(t), s(d)),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn name(n: &pruvo_xml_spec::interp::namespaces::NameX) -> String {
    format!(
        "{{{}}}{}:{}",
        o(&n.namespace.as_deref().cloned()),
        o(&n.prefix),
        s(&n.local)
    )
}

fn ev(e: &MEventX) -> String {
    match e {
        MEventX::Start(n, a, d, b) => {
            let atts = |v: &[pruvo_xml_spec::interp::namespaces::AttributeX]| {
                v.iter()
                    .map(|x| format!("{}={}{}", name(&x.name), s(&x.value), x.specified))
                    .collect::<Vec<_>>()
                    .join(" ")
            };
            let sc: Vec<String> = b
                .iter()
                .map(|(p, ns)| format!("{}={}", o(p), s(ns)))
                .collect();
            format!(
                "<{} [{}] [{}] [{}]>",
                name(n),
                atts(a),
                atts(d),
                sc.join(" ")
            )
        }
        MEventX::End => "</>".into(),
        MEventX::Text(t) => format!("T({})", s(t)),
        MEventX::Comment(c) => format!("C({})", s(c)),
        MEventX::Pi(t, d) => format!("P({}|{})", s(t), s(d)),
    }
}

/// A document model, every field written out.
fn key(d: &DocumentX) -> String {
    let decl = match &d.xml_declaration {
        None => "-".to_string(),
        Some(x) => format!("{}/{}/{:?}", s(&x.version), o(&x.encoding), x.standalone),
    };
    let root: Vec<String> = d.root.iter().map(ev).collect();
    format!(
        "{decl} ; {} ; {} ; {}",
        miscs(&d.misc_before),
        root.join(""),
        miscs(&d.misc_after)
    )
}

fn outcome(r: &OutcomeX) -> String {
    match r {
        OutcomeX::Accepted(d) => format!("accept {}", key(d)),
        OutcomeX::NotWellFormed(rule) => format!("reject {}", rule.id()),
        OutcomeX::Unsupported(rule) => format!("unsupported {}", rule.id()),
        OutcomeX::ResourceLimit(l) => format!(
            "limit {}",
            match l {
                pruvo_xml_spec::model::Limit::EntityExpansionDepth => "EntityExpansionDepth",
                pruvo_xml_spec::model::Limit::EntityExpansionSize => "EntityExpansionSize",
                pruvo_xml_spec::model::Limit::EntityExpansionCount => "EntityExpansionCount",
            }
        ),
    }
}

/// The parser's outcome of the bytes `x`, checked against the spec's checker, and the entry
/// point's (`parse`) checked against it.
fn agree(x: &[u8], b: Budget) -> String {
    let (got, _) = parse_exact(x, b);
    let want = bytes_result(x, b);
    assert_eq!(
        outcome(&got),
        outcome(&want),
        "input {:?}",
        String::from_utf8_lossy(x)
    );
    let (entry, _) = parse(x, b);
    assert_eq!(
        outcome(&entry),
        outcome(&got),
        "parse and parse_exact differ on input {:?}",
        String::from_utf8_lossy(x)
    );
    outcome(&got)
}

fn utf16le(t: &str) -> Vec<u8> {
    let mut v = vec![0xFF, 0xFE];
    for c in t.encode_utf16() {
        v.extend_from_slice(&c.to_le_bytes());
    }
    v
}

#[test]
fn hand_picked() {
    let cases: Vec<(Vec<u8>, &str)> = vec![
        (
            b"<a/>".to_vec(),
            r#"accept - ;  ; <{-}-:"a" [] [] ["xml"="http://www.w3.org/XML/1998/namespace"]></> ; "#,
        ),
        (
            b"<a>\r\n</a>".to_vec(),
            r#"accept - ;  ; <{-}-:"a" [] [] ["xml"="http://www.w3.org/XML/1998/namespace"]>T("\n")</> ; "#,
        ),
        (b"<a>".to_vec(), "reject P-1-DOCUMENT"),
        (b"<a>\xFF</a>".to_vec(), "reject ENC-ILLEGAL-BYTE-SEQUENCE"),
        (
            b"<?xml version='1.0' encoding='latin1'?><a/>".to_vec(),
            "unsupported OUT-OF-SCOPE-ENCODING",
        ),
        (
            utf16le("<a/>"),
            r#"accept - ;  ; <{-}-:"a" [] [] ["xml"="http://www.w3.org/XML/1998/namespace"]></> ; "#,
        ),
    ];
    for (x, want) in cases {
        assert_eq!(
            agree(&x, BUDGET),
            want,
            "input {:?}",
            String::from_utf8_lossy(&x)
        );
    }
}

/// The W3C suite documents up to 2 KiB, from their bytes.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut accepted) = (0, 0);
    for (_, x) in &files {
        seen += 1;
        accepted += agree(x, BUDGET).starts_with("accept") as usize;
    }
    assert!(seen > 0);
    eprintln!("the parser agrees with the spec's checker on {seen} inputs ({accepted} accepted)");
}
