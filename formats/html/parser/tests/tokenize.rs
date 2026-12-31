//! The tokenizer run on small inputs. The proofs cover every input; these show that the compiled
//! tokenizer and the spec mean what a reader expects.

use pruvo_html::result::{AttributeX, OutcomeX, StartX, TokenX};
use pruvo_html::tokenize::tokenize;
use pruvo_html_spec::outcome::Content;

fn text(c: &[u32]) -> String {
    c.iter().map(|&c| char::from_u32(c).unwrap()).collect()
}

fn optional(s: &Option<Vec<u32>>) -> String {
    s.as_ref().map_or("-".into(), |s| format!("{:?}", text(s)))
}

fn attributes(xs: &[AttributeX]) -> String {
    xs.iter()
        .map(|a| format!(" {}={:?}", text(&a.name), text(&a.value)))
        .collect()
}

/// The tokens in a short form, without the end of the file, and the errors.
fn show(
    x: &[u8],
    content: Content,
    last: Option<&str>,
    foreign: bool,
) -> (String, Vec<&'static str>) {
    let start = StartX {
        content,
        last_start_tag: last.map(|s| s.chars().map(|c| c as u32).collect()),
        foreign,
    };
    let (tokens, errors) = match tokenize(x, &start).0 {
        OutcomeX::Tokens(tokens, errors) => (tokens, errors),
        OutcomeX::Unsupported(u) => return (u.id().into(), Vec::new()),
    };
    let tokens: Vec<String> = tokens
        .iter()
        .map(|t| match t {
            TokenX::Doctype(d) => format!(
                "!{} {} {}{}",
                optional(&d.name),
                optional(&d.public),
                optional(&d.system),
                if d.force_quirks { " quirks" } else { "" }
            ),
            TokenX::StartTag(t) => format!(
                "<{}{}{}>",
                text(&t.name),
                attributes(&t.attributes),
                if t.self_closing { "/" } else { "" }
            ),
            TokenX::EndTag(t) => format!("</{}{}>", text(&t.name), attributes(&t.attributes)),
            TokenX::Comment(s) => format!("comment {:?}", text(s)),
            TokenX::ProcessingInstruction { target, data } => {
                format!("?{} {:?}", text(target), text(data))
            }
            TokenX::Text(s) => format!("{:?}", text(s)),
            TokenX::EndOfFile => ".".into(),
        })
        .collect();
    (tokens.join(" "), errors.iter().map(|e| e.id()).collect())
}

fn data(x: &str) -> (String, Vec<&'static str>) {
    show(x.as_bytes(), Content::Data, None, false)
}

#[test]
fn a_page() {
    let (tokens, errors) =
        data("<!DOCTYPE html>\r\n<P Class=a id='b'>x &amp; y<br/></P><!-- c -->");
    assert_eq!(
        tokens,
        r#"!"html" - - "\n" <p class="a" id="b"> "x & y" <br/> </p> comment " c " ."#
    );
    assert_eq!(errors, Vec::<&str>::new());
}

#[test]
fn no_input_is_rejected() {
    assert_eq!(data("").0, ".");
    assert_eq!(data("<").0, "\"<\" .");
    assert_eq!(data("<a").0, ".");
    assert_eq!(data("<a").1, ["eof-in-tag"]);
    assert_eq!(data("<!x>").0, "comment \"x\" .");
}

#[test]
fn character_references() {
    // The longest name wins, with or without a semicolon.
    assert_eq!(data("&notit; &notin; &not;").0, "\"¬it; ∉ ¬\" .");
    assert_eq!(data("&nosuch; &").0, "\"&nosuch; &\" .");
    // In an attribute, an old name that goes on is not a reference.
    assert_eq!(data("<a b='&copy=1&copy;'>").0, "<a b=\"&copy=1©\"> .");
    assert_eq!(
        data("&#x41;&#128;&#0;&#99999999999;").0,
        "\"A€\u{FFFD}\u{FFFD}\" ."
    );
}

/// `script` ends only at its own end tag.
#[test]
fn script_data() {
    let x = b"if (a</b>) </scriptx></script>c";
    let (tokens, _) = show(x, Content::ScriptData, Some("script"), false);
    assert_eq!(tokens, "\"if (a</b>) </scriptx>\" </script> \"c\" .");
}

#[test]
fn cdata_only_in_foreign_content() {
    let x = b"<![CDATA[a]]>";
    assert_eq!(show(x, Content::Data, None, true).0, "\"a\" .");
    assert_eq!(
        show(x, Content::Data, None, false).0,
        "comment \"[CDATA[a]]\" ."
    );
}

#[test]
fn encodings() {
    assert_eq!(
        show(b"\xEF\xBB\xBFa\xFFb", Content::Data, None, false).0,
        "\"a\u{FFFD}b\" ."
    );
    let utf16 = show(b"\xFF\xFEa\0", Content::Data, None, false).0;
    assert_eq!(utf16, "OUT-OF-SCOPE-ENCODING");
}

/// The first of the attributes with one name stays. From the eighth on, an index finds them.
#[test]
fn repeated_attributes() {
    let (tokens, errors) = data("<a b=1 B=2 c>");
    assert_eq!(tokens, "<a b=\"1\" c=\"\"> .");
    assert_eq!(errors, ["duplicate-attribute"]);

    let names: String = (0..3000).map(|i| format!(" n{i}={i}")).collect();
    let again: String = (0..3000).map(|i| format!(" N{i}=x")).collect();
    let (once, none) = data(&format!("<a{names}>"));
    let (twice, errors) = data(&format!("<a{names}{again}>"));
    assert_eq!(none.len(), 0);
    assert_eq!(once, twice);
    assert_eq!(errors.len(), 3000);
}

/// Processing instructions, with the two errors that html5lib-tests has no test for.
#[test]
fn processing_instructions() {
    let (_, errors) = data("<?a b?>");
    assert_eq!(errors.len(), 0);
    assert_eq!(
        data("<?xml version='1.0'?>").1,
        ["disallowed-processing-instruction-target"]
    );
    assert_eq!(data("<?a<b>").1, ["invalid-processing-instruction-target"]);
}

/// Texts that other tokenizers read differently (`formats/html/ledger/`, 0004 to 0008).
#[test]
fn the_ledger() {
    assert_eq!(
        data("<a b b= >").1,
        ["duplicate-attribute", "missing-attribute-value"]
    );
    assert_eq!(data("&#65;&#").0, "\"A&#\" .");
    assert_eq!(
        show(b"<![C", Content::Data, None, true).0,
        "comment \"[C\" ."
    );
    assert_eq!(data("<a b='&c;'>").1, ["unknown-named-character-reference"]);
    assert_eq!(data("<!DOCTYPE system SYSTEM 'a'>").1.len(), 0);
}
