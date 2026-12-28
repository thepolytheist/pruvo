//! The canonical form (`canonical::canonical`, decision 0013), through its checker
//! `interp::canonical::canonical_x` on the documents `interp::outcome::document_result` accepts.
//! The expected outputs are expat's `xmlwf -d` (decision 0013's table) and James Clark's form as
//! the W3C suite's output files have it.

use pruvo_xml_spec::expansion::DEFAULT_BUDGET;
use pruvo_xml_spec::interp::canonical::canonical_x;
use pruvo_xml_spec::interp::outcome::{OutcomeX, document_result};

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(|c| c as u32).collect()
}

fn canon(s: &str) -> String {
    match document_result(&cps(s), DEFAULT_BUDGET) {
        OutcomeX::Accepted(d) => canonical_x(&d)
            .into_iter()
            .map(|c| char::from_u32(c).unwrap())
            .collect(),
        _ => panic!("not accepted: {s}"),
    }
}

#[test]
fn expat_table() {
    assert_eq!(
        canon(
            "<a z=\"1\" b=\"2\" xmlns:p=\"u\" p:c=\"3\" a=\"&#9;&#10;&#13;&quot;&lt;&gt;&amp;'\">\
             <?pi?><?q  d  ?>t&#9;&#13;&#10;\"&gt;'<p:e/></a>"
        ),
        "<a a=\"&#9;&#10;&#13;&quot;&lt;&gt;&amp;'\" b=\"2\" p:c=\"3\" xmlns:p=\"u\" z=\"1\">\
         <?pi ?><?q d  ?>t&#9;&#13;&#10;&quot;&gt;'<p:e></p:e></a>"
    );
    assert_eq!(
        canon(
            "<!DOCTYPE a [<!NOTATION n SYSTEM \"s\"><!ATTLIST a d CDATA \"dv\">]>\
             <?b x?><!--c--><a/><?c y?>"
        ),
        "<?b x?><a d=\"dv\"></a><?c y?>"
    );
    assert_eq!(
        canon("<a \u{10000}=\"1\" \u{FF61}=\"2\" \u{E9}=\"3\"/>"),
        "<a \u{E9}=\"3\" \u{FF61}=\"2\" \u{10000}=\"1\"></a>"
    );
}

#[test]
fn declaration_comments_and_line_ends() {
    // The XML declaration and comments are dropped; CR LF and lone CR become LF (§2.11) and LF is
    // written as `&#10;`; attribute values are normalized (§3.3.3).
    assert_eq!(
        canon("<?xml version=\"1.0\"?>\r\n<!--x--><doc a=\"x\ny\">l1\r\nl2\rl3<!--y--></doc>\n"),
        "<doc a=\"x y\">l1&#10;l2&#10;l3</doc>"
    );
    // A PI's data is written as it is, LF included.
    assert_eq!(canon("<doc><?pi a\nb?></doc>"), "<doc><?pi a\nb?></doc>");
}

#[test]
fn entities_and_cdata() {
    // As the W3C suite's valid/sa/out files write them: references replaced, CDATA as text.
    assert_eq!(
        canon("<!DOCTYPE doc [<!ENTITY e \"<b>&amp;x</b>\">]><doc>&e;<![CDATA[<&>]]></doc>"),
        "<doc><b>&amp;x</b>&lt;&amp;&gt;</doc>"
    );
    // An NMTOKENS default is normalized and written; a declared namespace attribute too.
    assert_eq!(
        canon(
            "<!DOCTYPE doc [<!ATTLIST doc t NMTOKENS \"  a   b \" xmlns:q CDATA \"v\">]>\
             <doc q:x=\"1\"/>"
        ),
        "<doc q:x=\"1\" t=\"a b\" xmlns:q=\"v\"></doc>"
    );
}

#[test]
fn nesting() {
    assert_eq!(
        canon("<a><b><c/></b><b>x</b></a>"),
        "<a><b><c></c></b><b>x</b></a>"
    );
}

#[test]
fn w3c_suite_sample() {
    // xmltest/valid/sa/044.xml and out/044.xml: defaults, sorted, and line ends as `&#10;`.
    assert_eq!(
        canon(
            "<!DOCTYPE doc [\r\n<!ELEMENT doc (e*)>\r\n<!ELEMENT e EMPTY>\r\n\
             <!ATTLIST e a1 CDATA \"v1\" a2 CDATA \"v2\" a3 CDATA #IMPLIED>\r\n]>\r\n\
             <doc>\r\n<e a3=\"v3\"/>\r\n<e a1=\"w1\"/>\r\n<e a2=\"w2\" a3=\"v3\"/>\r\n</doc>\r\n"
        ),
        "<doc>&#10;<e a1=\"v1\" a2=\"v2\" a3=\"v3\"></e>&#10;<e a1=\"w1\" a2=\"v2\"></e>&#10;\
         <e a1=\"v1\" a2=\"w2\" a3=\"v3\"></e>&#10;</doc>"
    );
    // xmltest/valid/sa/098.xml: an LF in a PI, written as itself.
    assert_eq!(
        canon("<!DOCTYPE doc [\r\n<!ELEMENT doc (#PCDATA)>\r\n]>\r\n<doc><?pi x\r\ny?></doc>\r\n"),
        "<doc><?pi x\ny?></doc>"
    );
    // xmltest/valid/sa/108.xml: an entity's line end, normalized in an attribute value.
    assert_eq!(
        canon(
            "<!DOCTYPE doc [\r\n<!ELEMENT doc (#PCDATA)>\r\n<!ENTITY e \"\r\n\">\r\n\
             <!ATTLIST doc a CDATA #IMPLIED>\r\n]>\r\n<doc a=\"x&e;y\"></doc>\r\n"
        ),
        "<doc a=\"x y\"></doc>"
    );
}

#[test]
fn ledger_cases() {
    // Ledger 0033: a PI in the internal subset is not in the model (Infoset §2.1), so not written.
    assert_eq!(canon("<!DOCTYPE a [<?p d?>]><a/>"), "<a></a>");
    // Ledgers 0034 and 0035: a CR from `&#13;` in an entity value stays a CR, in text as `&#13;`
    // (as the suite's valid-sa-068 has it) and in PI data as itself.
    assert_eq!(
        canon("<!DOCTYPE a [<!ENTITY e '<b>x&#13;y</b>'>]><a>&e;</a>"),
        "<a><b>x&#13;y</b></a>"
    );
    assert_eq!(
        canon("<!DOCTYPE a [<!ENTITY e '<?pi x&#13;y?>'>]><a>&e;</a>"),
        "<a><?pi x\ry?></a>"
    );
    // xmltest/valid/sa/068.xml.
    assert_eq!(
        canon(
            "<!DOCTYPE doc [\r\n<!ELEMENT doc (#PCDATA)>\r\n<!ENTITY e \"&#13;\">\r\n]>\r\n<doc>&e;</doc>\r\n"
        ),
        "<doc>&#13;</doc>"
    );
}
