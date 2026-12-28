//! The parser's outcome for a whole document (`docresult::document_x`) agrees with the spec's
//! checker (`interp::outcome::document_result`) in every case: the same rule or limit on a
//! rejection, the same model on an acceptance. On hand-picked documents and the W3C suite once it
//! has been fetched (`scripts/fetch-xmlts.sh`).

mod common;

use pruvo_xml::docresult::document_x;
use pruvo_xml_spec::expansion::Budget;
use pruvo_xml_spec::interp::docmodel::{DocumentX, MiscX};
use pruvo_xml_spec::interp::namespaces::MEventX;
use pruvo_xml_spec::interp::outcome::{OutcomeX, document_result};
use vstd::prelude::Ghost;

const BUDGET: Budget = Budget {
    max_depth: 64,
    max_count: 100_000,
    max_size: 10_000_000,
};

fn u(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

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

/// The parser's outcome of `t`, checked against the spec's checker.
fn agree(t: &[u32], b: Budget) -> String {
    let (got, _, _, _) = document_x(t, b, Ghost::assume_new());
    let want = document_result(t, b);
    assert_eq!(outcome(&got), outcome(&want), "document {}", s(t));
    outcome(&got)
}

#[test]
fn hand_picked() {
    let cases: Vec<(&str, &str)> = vec![
        (
            "<a/>",
            r#"accept - ;  ; <{-}-:"a" [] [] ["xml"="http://www.w3.org/XML/1998/namespace"]></> ; "#,
        ),
        ("<a>", "reject P-1-DOCUMENT"),
        ("<a></b>", "reject WFC-ELEMENT-TYPE-MATCH"),
        ("<p:a/>", "reject NSC-PREFIX-DECLARED"),
        ("<a xmlns:p=''/>", "reject NSC-NO-PREFIX-UNDECLARING"),
        (
            "<!DOCTYPE a [<!ENTITY e '&e;'>]><a>&e;</a>",
            "reject WFC-NO-RECURSION",
        ),
        ("<a:b:c/>", "reject NS-P-7-QNAME"),
    ];
    for (doc, want) in cases {
        assert_eq!(agree(&u(doc), BUDGET), want, "document {doc}");
    }
    let small = Budget {
        max_depth: 64,
        max_count: 100_000,
        max_size: 2,
    };
    assert_eq!(
        agree(
            &u("<!DOCTYPE r [<!ATTLIST a x CDATA ''>]><r><a/><a/><a/></r>"),
            small
        ),
        "limit EntityExpansionSize"
    );
}

/// The W3C suite documents up to 2 KiB.
#[test]
fn w3c_suite() {
    let Some(files) = common::suite_files(&["xml"], 2048) else {
        return;
    };
    let (mut seen, mut accepted) = (0, 0);
    for (_, x) in &files {
        if let (Ok((t, cr)), _) = pruvo_xml::decl::decode(x) {
            let (t, _) = pruvo_xml::normalize::le_norm_in_place(t, cr);
            seen += 1;
            accepted += agree(&t, BUDGET).starts_with("accept") as usize;
        }
    }
    assert!(seen > 0);
    eprintln!(
        "the parser's outcome agrees with the spec's checker on {seen} documents ({accepted} accepted)"
    );
}
