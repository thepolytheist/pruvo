//! Tests for XML 1.0 (Fifth Edition) §4.1 WFC: Entity Declared on the document element.

use pruvo_spec::interp::entities::{check_entity_declared, is_entity_declared};
use pruvo_spec::rules::{Rule, WfResult};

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
