//! Tests for the document model (decision 0012, point 6): the XML declaration's values, the
//! comments and processing instructions around the document element, and the document element
//! after namespace processing.

use pruvo_spec::interp::docmodel::{DocumentX, MiscX, document_model};
use pruvo_spec::interp::namespaces::MEventX;

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn text(v: &[u32]) -> String {
    v.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

fn miscs(v: &[MiscX]) -> String {
    v.iter()
        .map(|m| match m {
            MiscX::Comment(c) => format!("<!--{}-->", text(c)),
            MiscX::Pi(t, d) => format!("<?{}|{}?>", text(t), text(d)),
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// The document `s`, as `decl ; before ; root name ; after`.
fn doc(s: &str) -> Option<String> {
    document_model(&cps(s), 8, 8).map(|d: DocumentX| {
        let decl = match &d.xml_declaration {
            None => "-".to_string(),
            Some(x) => format!(
                "{}/{}/{}",
                text(&x.version),
                x.encoding
                    .as_deref()
                    .map(text)
                    .unwrap_or_else(|| "-".into()),
                match x.standalone {
                    None => "-",
                    Some(true) => "yes",
                    Some(false) => "no",
                }
            ),
        };
        let root = match d.root.first() {
            Some(MEventX::Start(n, _, _, _)) => text(&n.local),
            _ => "?".into(),
        };
        format!(
            "{decl} ; {} ; {root} ; {}",
            miscs(&d.misc_before),
            miscs(&d.misc_after)
        )
    })
}

#[test]
fn documents() {
    let cases: &[(&str, &str)] = &[
        ("<a/>", "- ;  ; a ; "),
        ("<?xml version='1.0'?><a/>", "1.0/-/- ;  ; a ; "),
        (
            "<?xml version=\"1.1\" encoding='UTF-8' standalone=\"yes\" ?>\n<a/>",
            "1.1/UTF-8/yes ;  ; a ; ",
        ),
        (
            "<?xml version='1.0' standalone='no'?><a/>",
            "1.0/-/no ;  ; a ; ",
        ),
        // Comments and PIs on both sides of the document type declaration are one run.
        (
            "<!--x--><?p  q r?><!DOCTYPE a [<!ENTITY e 'v'>]> <!--y--><a/>",
            "- ; <!--x--> <?p|q r?> <!--y--> ; a ; ",
        ),
        // A comment can hold text that looks like a document type declaration.
        (
            "<!-- <!DOCTYPE b> --><a/>",
            "- ; <!-- <!DOCTYPE b> --> ; a ; ",
        ),
        // After the document element; white space is not reported.
        ("<a/> <!--z--> <?t?>\n", "- ;  ; a ; <!--z--> <?t|?>"),
        // Line ends are normalized first.
        ("<!--1\r\n2--><a/>", "- ; <!--1\n2--> ; a ; "),
    ];
    for (s, want) in cases {
        assert_eq!(doc(s).as_deref(), Some(*want), "{s:?}");
    }
    // Not a document.
    assert_eq!(doc("<a>"), None);
}
