//! Tests for XML 1.0 (Fifth Edition) §4.1 WFC: Entity Declared on the document element.

use pruvo_xml_spec::interp::entities::{
    check_entity_declared, check_no_external_entity_references, check_no_lt_in_attribute_values,
    check_parsed_entity, is_entity_declared, is_no_external_entity_references,
    is_no_lt_in_attribute_values, is_parsed_entity,
};
use pruvo_xml_spec::rules::{Rule, WfResult};

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

#[test]
fn entity_declared() {
    let accept = [
        "<a/>",
        "<a>&amp;&lt;&gt;&apos;&quot;&#65;&#x41;</a>",
        "<a x='&amp;' y=\"&quot;\"/>",
        "<!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;</a>",
        "<!DOCTYPE a [<!ENTITY e 'x'>]><a x='&e;'/>",
        "<!DOCTYPE a [<!ENTITY e 'x'><!ENTITY f \"y\">]><a>&f;<b>&e;</b></a>",
        "<!DOCTYPE a [ <!ENTITY  e\n'x' > ]><a>&e;</a>",
        "<!DOCTYPE a [<!ENTITY e SYSTEM 'x.ent'>]><a>&e;</a>",
        "<!DOCTYPE a [<!ELEMENT a ANY><!ENTITY e ''><!-- c -->]><!-- d --><a>&e;</a><?p?>",
        "<?xml version='1.0'?><!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;</a>",
        // An external subset or a parameter entity reference, without standalone='yes': the
        // constraint does not apply (decision 0005).
        "<!DOCTYPE a SYSTEM 'x.dtd'><a>&e;</a>",
        "<!DOCTYPE a PUBLIC 'p' 'x.dtd' [<!ENTITY f 'y'>]><a>&e;</a>",
        "<!DOCTYPE a [<!ENTITY % p ''> %p;]><a>&e;</a>",
        "<?xml version='1.0' standalone='no'?><!DOCTYPE a SYSTEM 'x'><a>&e;</a>",
        // standalone='yes': the internal subset's declarations count.
        "<?xml version='1.0' standalone='yes'?><!DOCTYPE a SYSTEM 'x' [<!ENTITY e 'x'>]><a>&e;</a>",
    ];
    let reject = [
        "<a>&e;</a>",
        "<a x='&e;'/>",
        "<a><b><c x='&e;'/></b></a>",
        "<!DOCTYPE a><a>&e;</a>",
        "<!DOCTYPE a []><a>&e;</a>",
        "<!DOCTYPE a [<!ENTITY f 'x'>]><a>&e;</a>",
        "<!DOCTYPE a [<!ENTITY ee 'x'>]><a>&e;</a>",
        "<!DOCTYPE a [<!ENTITY e 'x'>]><a>&ee;</a>",
        "<!DOCTYPE a [<!ENTITY % e 'x'>]><a>&e;</a>",
        "<!DOCTYPE a [<!-- <!ENTITY e 'x'> -->]><a>&e;</a>",
        "<!DOCTYPE a [<?p <!ENTITY e 'x'>?>]><a>&e;</a>",
        "<?xml version='1.0' standalone='yes'?><!DOCTYPE a SYSTEM 'x'><a>&e;</a>",
        "<?xml version='1.0' standalone=\"yes\"?><a>&e;</a>",
    ];
    for s in accept {
        assert!(is_entity_declared(&cps(s)), "should accept {s:?}");
    }
    for s in reject {
        assert!(!is_entity_declared(&cps(s)), "should reject {s:?}");
    }
}

#[test]
fn verdicts() {
    let wf = |s: &str| check_entity_declared(&cps(s));
    assert_eq!(
        wf("<!DOCTYPE a [<!ENTITY e 'x'>]><a>&e;</a>"),
        WfResult::WellFormed
    );
    assert_eq!(
        wf("<a>&e;</a>"),
        WfResult::NotWellFormed(Rule::WfcEntityDeclared)
    );
    assert_eq!(wf("<a>&e</a>"), WfResult::NotWellFormed(Rule::P1Document));
    assert_eq!(wf(""), WfResult::NotWellFormed(Rule::P1Document));
}

fn check(f: fn(&[u32]) -> bool, accept: &[&str], reject: &[&str]) {
    for s in accept {
        assert!(f(&cps(s)), "should accept {s:?}");
    }
    for s in reject {
        assert!(!f(&cps(s)), "should reject {s:?}");
    }
}

const NOTATION: &str = "<!NOTATION n SYSTEM 'n'>";

#[test]
fn parsed_entity() {
    let u = format!("<!DOCTYPE a [{NOTATION}<!ENTITY u SYSTEM 'u' NDATA n>]>");
    let ok1 = format!("{u}<a/>");
    let ok2 = format!("{u}<a x='u'/>");
    let ok3 =
        format!("<!DOCTYPE a [{NOTATION}<!ENTITY u 'x'><!ENTITY u SYSTEM 'u' NDATA n>]><a>&u;</a>");
    let bad1 = format!("{u}<a>&u;</a>");
    let bad2 = format!("{u}<a x='&u;'/>");
    let bad3 = format!("{u}<a><b>t&u;</b></a>");
    let bad4 =
        format!("<!DOCTYPE a [{NOTATION}<!ENTITY u SYSTEM 'u' NDATA n><!ENTITY u 'x'>]><a>&u;</a>");
    let bad5 =
        format!("<!DOCTYPE a SYSTEM 'x' [{NOTATION}<!ENTITY u PUBLIC 'p' 'u' NDATA n>]><a>&u;</a>");
    check(
        is_parsed_entity,
        &[
            &ok1,
            &ok2,
            &ok3,
            "<a>&e;</a>",
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'e'>]><a>&e;</a>",
        ],
        &[&bad1, &bad2, &bad3, &bad4, &bad5],
    );
    assert_eq!(
        check_parsed_entity(&cps(&bad1)),
        WfResult::NotWellFormed(Rule::WfcParsedEntity)
    );
    assert_eq!(check_parsed_entity(&cps(&ok1)), WfResult::WellFormed);
}

#[test]
fn no_external_entity_references() {
    check(
        is_no_external_entity_references,
        &[
            "<a x='&amp;'/>",
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'e'>]><a>&e;</a>",
            "<!DOCTYPE a [<!ENTITY e 'x'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY e 'x'><!ENTITY e SYSTEM 'e'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY f SYSTEM 'f'>]><a x='&e;'/>",
        ],
        &[
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'e'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY e PUBLIC 'p' 'e'>]><a><b x=\"y&e;z\"/></a>",
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'e'><!ENTITY e 'x'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!NOTATION n SYSTEM 'n'><!ENTITY e SYSTEM 'e' NDATA n>]><a x='&e;'/>",
        ],
    );
    assert_eq!(
        check_no_external_entity_references(&cps(
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'e'>]><a x='&e;'/>"
        )),
        WfResult::NotWellFormed(Rule::WfcNoExternalEntityReferences)
    );
}

#[test]
fn no_lt_in_attribute_values() {
    check(
        is_no_lt_in_attribute_values,
        &[
            "<a x='&lt;'/>",
            "<!DOCTYPE a [<!ENTITY e '<'>]><a>&e;</a>",
            "<!DOCTYPE a [<!ENTITY e 'x>'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY e 'a&#38;#60;b'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY e 'x'><!ENTITY e '<'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY e '&#61;'>]><a x='&e;'/>",
            // A `<` reached through another entity is step 3 (decision 0005).
            "<!DOCTYPE a [<!ENTITY f '<'><!ENTITY e '&f;'>]><a x='&e;'/>",
        ],
        &[
            "<!DOCTYPE a [<!ENTITY e '<'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY e \"a<b\">]><a><b x='&e;'/></a>",
            "<!DOCTYPE a [<!ENTITY e '&#60;'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY e '&#x3c;'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY e '&#x003C;'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY e '<'><!ENTITY e 'x'>]><a x='&e;'/>",
            "<!DOCTYPE a [<!ENTITY % p ''> %p; <!ENTITY e '<'>]><a x='&e;'/>",
            "<!DOCTYPE a SYSTEM 'x.dtd' [<!ENTITY e '<'>]><a x='&e;'/>",
        ],
    );
    assert_eq!(
        check_no_lt_in_attribute_values(&cps("<!DOCTYPE a [<!ENTITY e '<'>]><a x='&e;'/>")),
        WfResult::NotWellFormed(Rule::WfcNoLtInAttributeValues)
    );
}

/// A subset of many declarations: the tables of `interp::entities` (decision 0005, large
/// internal subsets) must still find each binding declaration.
#[test]
fn many_declarations() {
    let mut x = String::from(NOTATION);
    for i in 0..12 {
        x.push_str(&format!(
            "<!ENTITY e{i} 'v{i}'> <!-- <!ENTITY c{i} 'v'> -->"
        ));
    }
    // `e3` is bound to the first declaration; `u` is unparsed, declared last.
    x.push_str(
        "<!ENTITY e3 SYSTEM 'x' NDATA n><?p <!ENTITY p 'v'>?><!ENTITY u SYSTEM 'u' NDATA n>",
    );
    let doc = |body: &str| format!("<!DOCTYPE a [{x}]>{body}");
    check(
        is_entity_declared,
        &[&doc("<a>&e0;&e11;&u;</a>"), &doc("<a x='&e3;'/>")],
        &[
            &doc("<a>&c1;</a>"),
            &doc("<a>&p;</a>"),
            &doc("<a>&e12;</a>"),
        ],
    );
    check(
        is_parsed_entity,
        &[&doc("<a>&e3;&e11;</a>")],
        &[&doc("<a>&u;</a>")],
    );
}

#[test]
fn dtd_as_read() {
    // Declarations read from a parameter entity bind (ledger 0015).
    let pe = |decl: &str, body: &str| {
        format!("<!DOCTYPE a [{NOTATION}<!ENTITY % p '{decl}'>%p;]>{body}")
    };
    let unp = "<!ENTITY u SYSTEM \"u\" NDATA n>";
    let ext = "<!ENTITY u SYSTEM \"u\">";
    let lt = "<!ENTITY u \"&#60;\">";
    check(
        is_parsed_entity,
        &[&pe(unp, "<a/>"), &pe(ext, "<a>&u;</a>")],
        &[&pe(unp, "<a>&u;</a>")],
    );
    check(
        is_no_external_entity_references,
        &[&pe(ext, "<a>&u;</a>")],
        &[&pe(ext, "<a x='&u;'/>")],
    );
    check(
        is_no_lt_in_attribute_values,
        &[&pe(lt, "<a>&u;</a>")],
        &[&pe(lt, "<a x='&u;'/>")],
    );
}
