//! Tests for entity expansion (decision 0006): the replacement text of an entity value,
//! XML 1.0 (Fifth Edition) §4.5.

use pruvo_xml_spec::interp::expansion::replacement_text_of;

fn cps(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

fn rt(v: &str) -> Option<String> {
    replacement_text_of(&cps(v))
        .map(|r| r.into_iter().map(|c| char::from_u32(c).unwrap()).collect())
}

#[test]
fn replacement_text() {
    let cases: &[(&str, Option<&str>)] = &[
        ("''", Some("")),
        ("'abc'", Some("abc")),
        ("\"a'b\"", Some("a'b")),
        ("'a\"b'", Some("a\"b")),
        // Character references are replaced (§4.4.5, Included in Literal).
        ("\"a&#60;b\"", Some("a<b")),
        ("'&#x3C;&#x3c;&#0060;'", Some("<<<")),
        ("'&#38;#60;'", Some("&#60;")),
        ("'&#x10FFFF;'", Some("\u{10FFFF}")),
        // Entity references are bypassed (§4.4.7).
        ("'x&e;y'", Some("x&e;y")),
        ("'&amp;&lt;'", Some("&amp;&lt;")),
        // No replacement text: a parameter-entity reference (WFC PEs in Internal Subset), a
        // reference to an illegal character (WFC Legal Character, ledger 0010), or not an
        // entity value at all.
        ("'%p;'", None),
        ("'&#0;'", None),
        ("'&#xD800;'", None),
        ("'&#x110000;'", None),
        ("'&#99999999999;'", None),
        ("'a&b'", None),
        ("'a&#;'", None),
        ("'a", None),
        ("abc", None),
        ("", None),
    ];
    for (v, want) in cases {
        assert_eq!(rt(v).as_deref(), *want, "replacement text of {v:?}");
    }
}

use pruvo_xml_spec::interp::refscan::{element_refs_of, rt_refs_of};

fn refs(v: Option<Vec<(bool, Vec<u32>)>>) -> Option<Vec<(bool, String)>> {
    v.map(|ns| {
        ns.into_iter()
            .map(|(a, n)| {
                (
                    a,
                    n.into_iter().map(|c| char::from_u32(c).unwrap()).collect(),
                )
            })
            .collect()
    })
}

fn owned(v: &[(bool, &str)]) -> Option<Vec<(bool, String)>> {
    Some(v.iter().map(|(a, n)| (*a, n.to_string())).collect())
}

/// The references of an element and of replacement texts: only real ones, in order, with their
/// context (decision 0006).
#[test]
fn references() {
    let el = |s: &str| refs(element_refs_of(&cps(s)));
    assert_eq!(
        el(
            "<a x='&e;' y=\"&#60;&f;\">t&g;<![CDATA[&no;]]><!-- &no; --><?p &no;?><b z='&lt;'>&h;</b>&#x41;</a>"
        ),
        owned(&[
            (true, "e"),
            (true, "f"),
            (false, "g"),
            (true, "lt"),
            (false, "h")
        ])
    );
    assert_eq!(el("<a/>"), owned(&[]));
    assert_eq!(
        el("<a>&e;&e;&e;</a>"),
        owned(&[(false, "e"), (false, "e"), (false, "e")])
    );
    assert_eq!(el("<a>&e</a>"), None);
    // Matching names are WFC Element Type Match, not grammar: [39] alone accepts this.
    assert_eq!(el("<a></b>"), owned(&[]));
    let content = |s: &str| refs(rt_refs_of(false, &cps(s)));
    assert_eq!(
        content("a&e;<b x='&f;'/>&#38;"),
        owned(&[(false, "e"), (true, "f")])
    );
    assert_eq!(content(""), owned(&[]));
    assert_eq!(content("<b>"), None);
    assert_eq!(content("a]]>b"), None);
    let att = |s: &str| refs(rt_refs_of(true, &cps(s)));
    assert_eq!(att("a'\"&e;&#60;"), owned(&[(true, "e")]));
    assert_eq!(att("a<b"), None);
    assert_eq!(att("a&b"), None);
    assert_eq!(att("]]>"), owned(&[]));
}

use pruvo_xml_spec::interp::refscan::{element_char_refs_of, rt_char_refs_of};

/// The character references of an element and of replacement texts: only those read as
/// references, in order, each the whole `CharRef` (decision 0010).
#[test]
fn char_references() {
    let el = |s: &str| refs(element_char_refs_of(&cps(s)));
    assert_eq!(
        el(
            "<a x='&#0;&e;' y=\"&#x3C;\">t&#65;&g;<![CDATA[&#1;]]><!-- &#2; --><?p &#3;?><b z='&#xD800;'>&#x110000;</b></a>"
        ),
        owned(&[
            (false, "&#0;"),
            (false, "&#x3C;"),
            (false, "&#65;"),
            (false, "&#xD800;"),
            (false, "&#x110000;")
        ])
    );
    assert_eq!(el("<a>&e;</a>"), owned(&[]));
    assert_eq!(el("<a>&#;</a>"), None);
    let content = |s: &str| refs(rt_char_refs_of(false, &cps(s)));
    assert_eq!(
        content("&#0;<b x='&#1;'/>&e;<!--&#2;-->"),
        owned(&[(false, "&#0;"), (false, "&#1;")])
    );
    assert_eq!(content("&#38;#0;"), owned(&[(false, "&#38;")]));
    // Two readings: the entity value '&#38;#0;' has replacement text `&#0;`, whose reference
    // is then read as a reference (§4.4.5, then §4.4.2).
    assert_eq!(
        content(&rt("'&#38;#0;'").unwrap()),
        owned(&[(false, "&#0;")])
    );
    assert_eq!(content("<b>"), None);
    let att = |s: &str| refs(rt_char_refs_of(true, &cps(s)));
    assert_eq!(att("a'&e;&#60;"), owned(&[(false, "&#60;")]));
    assert_eq!(att("a<b"), None);
}

use pruvo_xml_spec::interp::entities::internal_entities_of;

/// The replacement texts of a subset's internal entities: one per binding declaration
/// (decision 0006).
#[test]
fn internal_entities() {
    let ents = |x: &str| {
        let (ns, rs) = internal_entities_of(&cps(x));
        assert_eq!(ns.len(), rs.len());
        let s =
            |v: Vec<u32>| -> String { v.into_iter().map(|c| char::from_u32(c).unwrap()).collect() };
        ns.into_iter()
            .map(s)
            .zip(rs.into_iter().map(s))
            .collect::<Vec<_>>()
    };
    let pairs = |v: &[(&str, &str)]| {
        v.iter()
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        ents(
            "<!ENTITY a 'x&#60;y'><!ENTITY b \"&a;\"><!ENTITY a 'second'><!ENTITY c SYSTEM 'c'><!-- <!ENTITY d 'no'> -->"
        ),
        pairs(&[("a", "x<y"), ("b", "&a;")])
    );
    assert_eq!(ents("<!ENTITY\n e \t 'v' >"), pairs(&[("e", "v")]));
    assert_eq!(ents("<!ENTITY e \"it's\">"), pairs(&[("e", "it's")]));
    // An illegal character reference: no replacement text (ledger 0010).
    assert_eq!(ents("<!ENTITY e '&#0;'>"), pairs(&[]));
    assert_eq!(ents("<!ENTITY % p 'x'>"), pairs(&[]));
    assert_eq!(ents("<?p <!ENTITY e 'x'>?>"), pairs(&[]));
    assert_eq!(ents(""), pairs(&[]));
}

use pruvo_xml_spec::interp::entities::check_expansion_constraints;
use pruvo_xml_spec::rules::Rule;

#[test]
fn expansion_constraints() {
    let check = |d: &str| check_expansion_constraints(&cps(d));
    let cases: &[(&str, Option<Rule>)] = &[
        // Fine: entities referenced in content and in attribute values, nested, predefined.
        ("<d/>", None),
        ("<!DOCTYPE d [<!ENTITY e 'v'>]><d a='&e;'>&e;</d>", None),
        (
            "<!DOCTYPE d [<!ENTITY e '&f;&f;'><!ENTITY f '<x>&lt;</x>'>]><d>&e;</d>",
            None,
        ),
        (
            "<!DOCTYPE d [<!ENTITY q '\"'><!ENTITY e '&q;&lt;&amp;'>]><d a=\"&e;\"/>",
            None,
        ),
        (
            "<!DOCTYPE d [<!ENTITY a 'x'><!ENTITY b '&a;&a;'><!ENTITY c '&b;&b;'>]><d>&c;&c;</d>",
            None,
        ),
        // Not a document: nothing to check here ([1] is checked on its own).
        ("<d>", None),
        ("<!DOCTYPE d [<!ENTITY a '&a;'>]><d>&a;", None),
        // No Recursion: directly, indirectly, through an attribute value.
        (
            "<!DOCTYPE d [<!ENTITY a '&a;'>]><d>&a;</d>",
            Some(Rule::WfcNoRecursion),
        ),
        (
            "<!DOCTYPE d [<!ENTITY a 'x&b;'><!ENTITY b '<y>&a;</y>'>]><d>&a;</d>",
            Some(Rule::WfcNoRecursion),
        ),
        (
            "<!DOCTYPE d [<!ENTITY a '&b;'><!ENTITY b '&a;'>]><d x='&a;'/>",
            Some(Rule::WfcNoRecursion),
        ),
        (
            "<!DOCTYPE d [<!ENTITY a '&b;'><!ENTITY b '&a;'><!ENTITY c '&a;'>]><d>&c;</d>",
            Some(Rule::WfcNoRecursion),
        ),
        // ... but only for the entities the document references.
        ("<!DOCTYPE d [<!ENTITY a '&a;'>]><d/>", None),
        // Legal Character in an entity value (ledger 0010).
        (
            "<!DOCTYPE d [<!ENTITY e '&#0;'>]><d>&e;</d>",
            Some(Rule::WfcLegalCharacter),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '&f;'><!ENTITY f 'x&#xD800;'>]><d a='&e;'/>",
            Some(Rule::WfcLegalCharacter),
        ),
        // ... in every entity value of the internal subset, referenced or not, general or
        // parameter (ledger 0011), but not in a comment.
        (
            "<!DOCTYPE d [<!ENTITY e '&#0;'>]><d/>",
            Some(Rule::WfcLegalCharacter),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e 'x'><!ENTITY e '&#0;'>]><d>&e;</d>",
            Some(Rule::WfcLegalCharacter),
        ),
        (
            "<!DOCTYPE d [<!ENTITY % p \"&#xFFFE;\">]><d/>",
            Some(Rule::WfcLegalCharacter),
        ),
        ("<!DOCTYPE d [<!-- <!ENTITY e '&#0;'> -->]><d/>", None),
        ("<!DOCTYPE d [<!ENTITY e '&#38;#0;'>]><d/>", None),
        // ... and on every character reference read as a reference, in the document element and
        // in the replacement texts it reaches, but not in CDATA sections, comments and PIs
        // (decision 0010, ledger 0025).
        ("<d>&#0;</d>", Some(Rule::WfcLegalCharacter)),
        ("<d a='&#0;'/>", Some(Rule::WfcLegalCharacter)),
        ("<d><e>&#xD800;</e></d>", Some(Rule::WfcLegalCharacter)),
        ("<d>&#x110000;</d>", Some(Rule::WfcLegalCharacter)),
        ("<d>&#60;&#x10FFFF;</d>", None),
        ("<d><![CDATA[&#0;]]><!-- &#0; --><?p &#0;?></d>", None),
        (
            "<!DOCTYPE d [<!ENTITY e '&#38;#0;'>]><d>&e;</d>",
            Some(Rule::WfcLegalCharacter),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '&#38;#0;'>]><d a='&e;'/>",
            Some(Rule::WfcLegalCharacter),
        ),
        (
            "<!DOCTYPE d [<!ENTITY f '&#38;#0;'><!ENTITY e '&f;'>]><d>&e;</d>",
            Some(Rule::WfcLegalCharacter),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '<b a=\"&#38;#0;\"/>'>]><d>&e;</d>",
            Some(Rule::WfcLegalCharacter),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '<![CDATA[&#38;#0;]]>'>]><d>&e;</d>",
            None,
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '&#38;#0;'><!ATTLIST d a CDATA '&e;'>]><d/>",
            Some(Rule::WfcLegalCharacter),
        ),
        // The replacement text of an entity referenced in content is `content` (§4.3.2).
        (
            "<!DOCTYPE d [<!ENTITY e '<a>'>]><d>&e;</d>",
            Some(Rule::P43Content),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '&#38;'>]><d>&e;</d>",
            Some(Rule::P43Content),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '<a>&f;</a>'><!ENTITY f '</a>'>]><d>&e;</d>",
            Some(Rule::P43Content),
        ),
        // No < in an attribute value, directly or indirectly.
        (
            "<!DOCTYPE d [<!ENTITY e '<a/>'>]><d x='&e;'/>",
            Some(Rule::WfcNoLtInAttributeValues),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '&f;'><!ENTITY f '&#60;'>]><d x='&e;'/>",
            Some(Rule::WfcNoLtInAttributeValues),
        ),
        // The same entity is fine in content.
        (
            "<!DOCTYPE d [<!ENTITY e '&f;'><!ENTITY f '&#60;b/>'>]><d>&e;</d>",
            None,
        ),
        // The replacement text read in an attribute value is attribute value text.
        (
            "<!DOCTYPE d [<!ENTITY e '&#38;'>]><d x='&e;'/>",
            Some(Rule::P10AttValue),
        ),
        // The first broken constraint is reported, in the order of `spec_expansion_result`.
        (
            "<!DOCTYPE d [<!ENTITY a '&a;'><!ENTITY e '&#0;'>]><d>&e;&a;</d>",
            Some(Rule::WfcNoRecursion),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '&#0;'><!ENTITY f '<a>'>]><d>&f;&e;</d>",
            Some(Rule::WfcLegalCharacter),
        ),
    ];
    for (d, want) in cases {
        assert_eq!(check(d), *want, "step-3 constraints of {d:?}");
    }
}

use pruvo_xml_spec::expansion::{Budget, DEFAULT_BUDGET, ExpansionResult};
use pruvo_xml_spec::interp::entities::check_expansion;
use pruvo_xml_spec::model::Limit;

fn outcome(d: &str, b: Budget) -> String {
    match check_expansion(&cps(d), b) {
        ExpansionResult::WithinBudget => "within".to_string(),
        ExpansionResult::NotWellFormed(r) => r.id().to_string(),
        ExpansionResult::ResourceLimit(Limit::EntityExpansionDepth) => "depth".to_string(),
        ExpansionResult::ResourceLimit(Limit::EntityExpansionCount) => "count".to_string(),
        ExpansionResult::ResourceLimit(Limit::EntityExpansionSize) => "size".to_string(),
    }
}

fn budget(max_depth: u64, max_count: u64, max_size: u64) -> Budget {
    Budget {
        max_depth,
        max_count,
        max_size,
    }
}

#[test]
fn expansion_budget() {
    // `b` expands to `&a;&a;` (6 characters) and each `a` to `xx`: depth 2, count 3, size 10.
    let doc = "<!DOCTYPE d [<!ENTITY a 'xx'><!ENTITY b '&a;&a;'>]><d>&b;</d>";
    assert_eq!(outcome(doc, budget(2, 3, 10)), "within");
    assert_eq!(outcome(doc, budget(1, 3, 10)), "depth");
    assert_eq!(outcome(doc, budget(2, 2, 10)), "count");
    assert_eq!(outcome(doc, budget(2, 3, 9)), "size");
    // Depth is checked before count, and count before size.
    assert_eq!(outcome(doc, budget(0, 0, 0)), "depth");
    assert_eq!(outcome(doc, budget(5, 0, 0)), "count");
    // References in attribute values count; two roots add up.
    let att = "<!DOCTYPE d [<!ENTITY a 'xx'>]><d x='&a;'>&a;</d>";
    assert_eq!(outcome(att, budget(1, 2, 4)), "within");
    assert_eq!(outcome(att, budget(1, 1, 4)), "count");
    assert_eq!(outcome(att, budget(1, 2, 3)), "size");
    // Predefined and character references expand nothing here.
    assert_eq!(outcome("<d>&lt;&#65;</d>", budget(0, 0, 0)), "within");
    // An entity declared but not referenced costs nothing.
    assert_eq!(
        outcome("<!DOCTYPE d [<!ENTITY a 'xxxx'>]><d/>", budget(0, 0, 0)),
        "within"
    );
    // A billion laughs, nine levels of ten: count over a billion, caught by the budget.
    let mut lol = String::from("<!DOCTYPE d [<!ENTITY l0 'lol'>");
    for i in 1..10 {
        let refs = format!("&l{};", i - 1).repeat(10);
        lol.push_str(&format!("<!ENTITY l{i} '{refs}'>"));
    }
    lol.push_str("]><d>&l9;</d>");
    assert_eq!(outcome(&lol, budget(64, 1_000_000, 1_000_000_000)), "count");
    assert_eq!(
        outcome(&lol, budget(64, 2_000_000_000, 1_000_000_000)),
        "size"
    );
    assert_eq!(outcome(&lol, budget(9, u64::MAX, u64::MAX)), "depth");
    assert_eq!(outcome(&lol, budget(10, u64::MAX, u64::MAX)), "within");
    // The default budget stops the billion laughs at the count, and lets the small tree through.
    assert_eq!(outcome(&lol, DEFAULT_BUDGET), "count");
    assert_eq!(outcome(doc, DEFAULT_BUDGET), "within");
    // The earlier outcomes come first.
    assert_eq!(outcome("<d>", budget(0, 0, 0)), "P-1-DOCUMENT");
    assert_eq!(
        outcome(
            "<!DOCTYPE d [<!ENTITY a '&a;'>]><d>&a;</d>",
            budget(0, 0, 0)
        ),
        "WFC-NO-RECURSION"
    );
    assert_eq!(
        outcome(
            "<!DOCTYPE d [<!ENTITY a '<x>'>]><d>&a;</d>",
            budget(0, 0, 0)
        ),
        "P-43-CONTENT"
    );
    // The rules of steps 1 and 2 on references reached through replacement texts (ledger
    // 0013), after the five step-3 constraints and before the budget.
    assert_eq!(
        outcome(
            "<!DOCTYPE d [<!ENTITY e '&u;'>]><d>&e;</d>",
            budget(0, 0, 0)
        ),
        "WFC-ENTITY-DECLARED"
    );
    assert_eq!(
        outcome(
            "<!DOCTYPE d [<!NOTATION n SYSTEM 'n'><!ENTITY u SYSTEM 'u' NDATA n><!ENTITY e '&u;'>]><d>&e;</d>",
            DEFAULT_BUDGET
        ),
        "WFC-PARSED-ENTITY"
    );
    assert_eq!(
        outcome(
            "<!DOCTYPE d [<!ENTITY x SYSTEM 'x.xml'><!ENTITY e '&x;'>]><d a='&e;'/>",
            DEFAULT_BUDGET
        ),
        "WFC-NO-EXTERNAL-ENTITY-REFERENCES"
    );
    assert_eq!(
        outcome(
            "<!DOCTYPE d [<!ENTITY e '&u;<x>'>]><d>&e;</d>",
            DEFAULT_BUDGET
        ),
        "P-43-CONTENT"
    );
    // Where Entity Declared does not apply, the reference stays as it is.
    assert_eq!(
        outcome(
            "<!DOCTYPE d SYSTEM 'x' [<!ENTITY e '&u;'>]><d>&e;</d>",
            DEFAULT_BUDGET
        ),
        "within"
    );
}

use pruvo_xml_spec::interp::entities::check_entity_refs;

#[test]
fn entity_refs() {
    let check = |d: &str| check_entity_refs(&cps(d));
    let cases: &[(&str, Option<Rule>)] = &[
        ("<d/>", None),
        ("<!DOCTYPE d [<!ENTITY e 'v'>]><d a='&e;'>&e;&lt;</d>", None),
        // Entity Declared, directly and through a replacement text.
        ("<!DOCTYPE d []><d>&u;</d>", Some(Rule::WfcEntityDeclared)),
        ("<d a='&u;'/>", Some(Rule::WfcEntityDeclared)),
        (
            "<!DOCTYPE d [<!ENTITY e '&u;'>]><d>&e;</d>",
            Some(Rule::WfcEntityDeclared),
        ),
        (
            "<!DOCTYPE d [<!ENTITY e '&u;'>]><d a='&e;'/>",
            Some(Rule::WfcEntityDeclared),
        ),
        // ... only for the entities the document references; predefined and later
        // declarations count.
        ("<!DOCTYPE d [<!ENTITY e '&u;'>]><d/>", None),
        ("<!DOCTYPE d [<!ENTITY e '&lt;'>]><d>&e;</d>", None),
        (
            "<!DOCTYPE d [<!ENTITY e '&f;'><!ENTITY f 'x'>]><d>&e;</d>",
            None,
        ),
        // ... and only where it applies: not with an external subset, unless standalone.
        (
            "<!DOCTYPE d SYSTEM 'x' [<!ENTITY e '&u;'>]><d>&e;</d>",
            None,
        ),
        (
            "<?xml version='1.0' standalone='yes'?><!DOCTYPE d SYSTEM 'x' [<!ENTITY e '&u;'>]><d>&e;</d>",
            Some(Rule::WfcEntityDeclared),
        ),
        // Parsed Entity: an unparsed entity reached through a replacement text.
        (
            "<!DOCTYPE d [<!NOTATION n SYSTEM 'n'><!ENTITY u SYSTEM 'u' NDATA n><!ENTITY e '&u;'>]><d>&e;</d>",
            Some(Rule::WfcParsedEntity),
        ),
        (
            "<!DOCTYPE d [<!NOTATION n SYSTEM 'n'><!ENTITY u SYSTEM 'u' NDATA n><!ENTITY e '&u;'>]><d/>",
            None,
        ),
        // No External Entity References: in an attribute value only.
        (
            "<!DOCTYPE d [<!ENTITY x SYSTEM 'x.xml'><!ENTITY e '&x;'>]><d a='&e;'/>",
            Some(Rule::WfcNoExternalEntityReferences),
        ),
        (
            "<!DOCTYPE d [<!ENTITY x SYSTEM 'x.xml'><!ENTITY e '&x;'>]><d>&e;</d>",
            None,
        ),
        // The first broken rule, in this order.
        (
            "<!DOCTYPE d [<!NOTATION n SYSTEM 'n'><!ENTITY u SYSTEM 'u' NDATA n><!ENTITY e '&u;&z;'>]><d>&e;</d>",
            Some(Rule::WfcEntityDeclared),
        ),
        // Not a document: nothing to check here.
        ("<d>&u;", None),
    ];
    for (d, want) in cases {
        assert_eq!(check(d), *want, "entity references of {d:?}");
    }
}

#[test]
fn dtd_as_read() {
    let w = DEFAULT_BUDGET;
    // A declaration from a parameter entity binds its entity (ledger 0015): it expands, and
    // its replacement text is checked like any other.
    let pe = |decl: &str, body: &str| format!("<!DOCTYPE d [<!ENTITY % p '{decl}'>%p;]>{body}");
    assert_eq!(outcome(&pe("<!ENTITY e \"x\">", "<d>&e;</d>"), w), "within");
    // Its inclusion counts too (decision 0008): one expansion copying 15 characters, then two
    // of `e` copying one each.
    assert_eq!(
        outcome(&pe("<!ENTITY e \"x\">", "<d>&e;&e;</d>"), budget(1, 3, 17)),
        "within"
    );
    assert_eq!(
        outcome(&pe("<!ENTITY e \"x\">", "<d>&e;&e;</d>"), budget(1, 2, 17)),
        "count"
    );
    assert_eq!(
        outcome(&pe("<!ENTITY a \"&a;\">", "<d>&a;</d>"), w),
        "WFC-NO-RECURSION"
    );
    assert_eq!(
        outcome(&pe("<!ENTITY e \"&#0;\">", "<d>&e;</d>"), w),
        "WFC-LEGAL-CHARACTER"
    );
    assert_eq!(
        outcome(&pe("<!ENTITY e \"&#60;x\">", "<d>&e;</d>"), w),
        "P-43-CONTENT"
    );
    // Entity Declared does not apply once the subset references a parameter entity.
    assert_eq!(
        outcome("<!DOCTYPE d [<!ENTITY % p ''>%p;]><d>&e;</d>", w),
        "within"
    );
    // An undeclared parameter entity is not a well-formedness error, in a standalone document
    // either (ledger 0063): it is not read, and the declarations after it still bind. A general
    // entity must still be declared there.
    let sa = "<?xml version='1.0' standalone='yes'?>";
    assert_eq!(outcome(&format!("{sa}<!DOCTYPE d [%q;]><d/>"), w), "within");
    assert_eq!(
        outcome(
            &format!("{sa}<!DOCTYPE d [%q;<!ENTITY e 'x'>]><d>&e;</d>"),
            w
        ),
        "within"
    );
    assert_eq!(
        outcome(&format!("{sa}<!DOCTYPE d [%q;]><d>&e;</d>"), w),
        "WFC-ENTITY-DECLARED"
    );
    // Reading failures name their rule: a recursive parameter entity (its text names it through
    // a character reference), and one whose text is not whole declarations.
    assert_eq!(
        outcome("<!DOCTYPE d [<!ENTITY % p '&#37;p;'>%p;]><d/>", w),
        "WFC-NO-RECURSION"
    );
    assert_eq!(
        outcome(&pe("<!ENTITY e", "<d/>"), w),
        "WFC-PE-BETWEEN-DECLARATIONS"
    );
    // Whole declarations, but with a reference within one (ledger 0066).
    assert_eq!(
        outcome(
            "<!DOCTYPE d [<!ENTITY % p '<!ENTITY e \"&#37;q;\">'>%p;]><d/>",
            w
        ),
        "WFC-PES-IN-INTERNAL-SUBSET"
    );
    // A subset that breaks WFC PEs in Internal Subset is not read; its own declarations bind.
    assert_eq!(
        outcome(
            "<!DOCTYPE r [<!ENTITY e '<x>'><!ENTITY z '%q;'>]><r>&e;</r>",
            w
        ),
        "P-43-CONTENT"
    );
    // Entity Declared follows the subset's own declarations: a reference inside a parameter
    // entity is not subject to it (§4.1), even where that entity's declaration binds.
    let sa = "<?xml version='1.0' standalone='yes'?>";
    assert_eq!(
        outcome(
            &format!(
                "{sa}<!DOCTYPE d [<!ENTITY % p '<!ENTITY e \"&#38;u;\"><!ENTITY u \"ok\">'>%p;<!ENTITY e 'plain'>]><d>&e;</d>"
            ),
            w
        ),
        "within"
    );
    assert_eq!(
        outcome(
            &format!(
                "{sa}<!DOCTYPE d [<!ENTITY % p '<!ENTITY u \"ok\">'>%p;<!ENTITY e '&u;'>]><d>&e;</d>"
            ),
            w
        ),
        "WFC-ENTITY-DECLARED"
    );
    // The steps 1-2 rules on references follow the DTD as read too.
    let unp = pe("<!ENTITY u SYSTEM \"u\" NDATA n>", "<d>&e;</d>").replace(
        "[<!ENTITY % p",
        "[<!NOTATION n SYSTEM 'n'><!ENTITY e '&u;'><!ENTITY % p",
    );
    assert_eq!(check_entity_refs(&cps(&unp)), Some(Rule::WfcParsedEntity));
}

#[test]
fn dtd_budget() {
    // The reading of the DTD and the expansion of the element share one budget (decision
    // 0008): depth is the deeper of the two, counts and sizes add up. Here the reading includes
    // `p` once (depth 1, count 1, size 16) and the element expands `e` once (1, 1, 2).
    let doc = "<!DOCTYPE d [<!ENTITY % p '<!ENTITY e \"xx\">'>%p;]><d>&e;</d>";
    assert_eq!(outcome(doc, budget(1, 2, 18)), "within");
    assert_eq!(outcome(doc, budget(0, 2, 18)), "depth");
    assert_eq!(outcome(doc, budget(1, 1, 18)), "count");
    assert_eq!(outcome(doc, budget(1, 2, 17)), "size");
    // The reading's first event decides: a limit reached while reading hides a later failure,
    // and a failure reached first is reported whatever the budget.
    let late = "<!DOCTYPE d [<!ENTITY % a '<?p?>'>%a;%a;<!ENTITY % r '&#37;r;'>%r;]><d/>";
    assert_eq!(outcome(late, DEFAULT_BUDGET), "WFC-NO-RECURSION");
    assert_eq!(outcome(late, budget(5, 2, 100)), "count");
    let early = "<!DOCTYPE d [<!ENTITY % r '&#37;r;'>%r;<!ENTITY % a '<?p?>'>%a;%a;]><d/>";
    assert_eq!(outcome(early, budget(5, 1, 100)), "WFC-NO-RECURSION");
    // A doubling chain of parameter entities stops at the count limit while it is read,
    // instead of reading 2^39 declarations.
    let mut chain = String::from("<!DOCTYPE d [<!ENTITY % a0 '<!ENTITY e \"x\">'>");
    for k in 1..40 {
        chain.push_str(&format!(
            "<!ENTITY % a{k} '&#37;a{};&#37;a{};'>",
            k - 1,
            k - 1
        ));
    }
    chain.push_str("%a39;]><d>&e;</d>");
    assert_eq!(outcome(&chain, budget(64, 20, 10_000_000)), "count");
}

use pruvo_xml_spec::interp::expansion::{is_attlist_decl_legal, is_int_subset_legal_chars_a};
use pruvo_xml_spec::interp::refscan::attlist_default_refs_of;

/// The references of an attribute-list declaration's default values, in order, all in an
/// attribute value (decision 0009).
#[test]
fn attlist_default_refs() {
    let al = |s: &str| refs(attlist_default_refs_of(&cps(s)));
    assert_eq!(
        al("<!ATTLIST d a CDATA '&e;x&#60;&f;' b CDATA #FIXED \"&g;\" c CDATA #IMPLIED>"),
        owned(&[(true, "e"), (true, "f"), (true, "g")])
    );
    assert_eq!(
        al("<!ATTLIST d a (x|y) 'x' b ID #REQUIRED c NOTATION (n) 'n'>"),
        owned(&[])
    );
    assert_eq!(al("<!ATTLIST d>"), owned(&[]));
    assert_eq!(
        al("<!ATTLIST d a CDATA '&lt;&amp;'>"),
        owned(&[(true, "lt"), (true, "amp")])
    );
    // Not an AttlistDecl: a `<` in a default value, a bare `&`, a missing default.
    assert_eq!(al("<!ATTLIST d a CDATA '<'>"), None);
    assert_eq!(al("<!ATTLIST d a CDATA '&'>"), None);
    assert_eq!(al("<!ATTLIST d a CDATA>"), None);
    assert_eq!(al("<!ENTITY e 'x'>"), None);
}

/// Legal Character in default values: every character reference in a default value names a
/// [2] `Char` (§4.1, decision 0009).
#[test]
fn attlist_legal_chars() {
    let ok = |s: &str| is_attlist_decl_legal(&cps(s));
    assert!(ok(
        "<!ATTLIST d a CDATA '&#60;&#x41;&e;' b CDATA #FIXED \"&#x10FFFF;\">"
    ));
    assert!(ok("<!ATTLIST d a CDATA #REQUIRED b CDATA #IMPLIED>"));
    assert!(ok("<!ATTLIST d>"));
    assert!(!ok("<!ATTLIST d a CDATA '&#0;'>"));
    assert!(!ok("<!ATTLIST d a CDATA 'x' b CDATA #FIXED '&#xD800;'>"));
    assert!(!ok("<!ATTLIST d a CDATA '&#x110000;'>"));
    assert!(!ok("<!ATTLIST d a CDATA '<'>"));
    let subset = |s: &str| is_int_subset_legal_chars_a(&cps(s));
    assert!(subset(
        "<!ENTITY e '&#60;'><!ATTLIST d a CDATA '&e;&#38;'> %p;"
    ));
    assert!(!subset("<!ENTITY e 'x'><!ATTLIST d a CDATA '&#0;'>"));
    assert!(!subset("<!ENTITY e '&#0;'><!ATTLIST d a CDATA 'x'>"));
}

/// Entity references in attribute-list default values (decision 0009, ledger 0021): each default
/// value is a root of the constraints, whether or not the document uses its element type, and
/// its references bind among the declarations read before its declaration.
#[test]
fn default_values() {
    let doc = |pre: &str, ext: &str, x: &str| {
        outcome(&format!("{pre}<!DOCTYPE d{ext} [{x}]><d/>"), DEFAULT_BUDGET)
    };
    let sa = "<?xml version='1.0' standalone='yes'?>";
    let ext = " SYSTEM 'x'";
    let cases: &[(&str, &str)] = &[
        // No < in Attribute Values: a used or unused element type, #FIXED, a second attribute,
        // indirectly, and through a declaration read from a parameter entity.
        (
            "<!ENTITY e '&#60;'><!ATTLIST d a CDATA '&e;'>",
            "WFC-NO-LT-IN-ATTRIBUTE-VALUES",
        ),
        (
            "<!ENTITY e '&#60;'><!ATTLIST x a CDATA '&e;'>",
            "WFC-NO-LT-IN-ATTRIBUTE-VALUES",
        ),
        (
            "<!ENTITY e '&#60;'><!ATTLIST d a CDATA #FIXED '&e;'>",
            "WFC-NO-LT-IN-ATTRIBUTE-VALUES",
        ),
        (
            "<!ENTITY e '&#60;'><!ATTLIST d b CDATA 'y' a CDATA '&e;'>",
            "WFC-NO-LT-IN-ATTRIBUTE-VALUES",
        ),
        (
            "<!ENTITY f '&#60;'><!ENTITY e '&f;'><!ATTLIST d a CDATA '&e;'>",
            "WFC-NO-LT-IN-ATTRIBUTE-VALUES",
        ),
        (
            "<!ENTITY % p '<!ENTITY e \"&#38;#60;\">'>%p;<!ATTLIST d a CDATA '&e;'>",
            "WFC-NO-LT-IN-ATTRIBUTE-VALUES",
        ),
        // The other constraints.
        (
            "<!ENTITY e SYSTEM 'x'><!ATTLIST d a CDATA '&e;'>",
            "WFC-NO-EXTERNAL-ENTITY-REFERENCES",
        ),
        (
            "<!NOTATION n SYSTEM 'n'><!ENTITY e SYSTEM 'x' NDATA n><!ATTLIST d a CDATA '&e;'>",
            "WFC-PARSED-ENTITY",
        ),
        (
            "<!ENTITY e '&e;'><!ATTLIST d a CDATA '&e;'>",
            "WFC-NO-RECURSION",
        ),
        (
            "<!ENTITY e 'a&#38;b'><!ATTLIST d a CDATA '&e;'>",
            "P-10-ATTVALUE",
        ),
        ("<!ATTLIST d a CDATA '&#0;'>", "WFC-LEGAL-CHARACTER"),
        (
            "<!ATTLIST d a CDATA 'x' b CDATA '&#xD800;'>",
            "WFC-LEGAL-CHARACTER",
        ),
        // Entity Declared: declared after the declaration, directly or indirectly, or never.
        (
            "<!ATTLIST d a CDATA '&e;'><!ENTITY e 'x'>",
            "WFC-ENTITY-DECLARED",
        ),
        (
            "<!ENTITY e '&f;'><!ATTLIST d a CDATA '&e;'><!ENTITY f 'x'>",
            "WFC-ENTITY-DECLARED",
        ),
        ("<!ATTLIST d a CDATA '&u;'>", "WFC-ENTITY-DECLARED"),
        // Fine: the first declaration binds, and it binds before the AttlistDecl.
        (
            "<!ENTITY e 'x'><!ATTLIST d a CDATA '&e;'><!ENTITY e '&#60;'>",
            "within",
        ),
        ("<!ATTLIST d a CDATA '&#60;' b CDATA '&lt;'>", "within"),
        ("<!ENTITY e 'x'><!ATTLIST d a CDATA '&e;'>", "within"),
        // §5.1: after an unread reference, the declarations are not processed.
        ("%u;<!ENTITY e '&#60;'><!ATTLIST d a CDATA '&e;'>", "within"),
    ];
    for (x, want) in cases {
        assert_eq!(doc("", "", x), *want, "{x}");
    }
    // With an external subset, an undeclared name may be declared there (Entity Declared does
    // not apply), unless the document is standalone.
    assert_eq!(
        doc("", ext, "<!ATTLIST d a CDATA '&e;'><!ENTITY e 'x'>"),
        "within"
    );
    assert_eq!(doc("", ext, "<!ATTLIST d a CDATA '&u;'>"), "within");
    assert_eq!(
        doc(sa, ext, "<!ATTLIST d a CDATA '&u;'>"),
        "WFC-ENTITY-DECLARED"
    );
    assert_eq!(
        doc("", ext, "<!ATTLIST d a CDATA '&e;'><!ENTITY e '&#60;'>"),
        "within"
    );
    // Standalone: a declaration in a parameter entity does not declare for Entity Declared.
    assert_eq!(
        doc(
            sa,
            "",
            "<!ENTITY % p '<!ENTITY e \"x\">'>%p;<!ATTLIST d a CDATA '&e;'>"
        ),
        "WFC-ENTITY-DECLARED"
    );
    // A default in a parameter entity is exempt from Entity Declared ("occurs within a
    // parameter entity").
    assert_eq!(
        doc(
            sa,
            "",
            "<!ENTITY % p '<!ATTLIST d a CDATA \"&#38;u;\">'>%p;"
        ),
        "within"
    );
}

/// Default values are expanded when their declaration is processed, so their expansions count
/// in the budget with the DTD's and the document element's (decision 0009, ledger 0022).
#[test]
fn default_values_budget() {
    // `b` expands to `&a;&a;` (6 characters) and each `a` to `xx`: depth 2, count 3, size 10,
    // here in a default value of an element type the document does not use.
    let doc = "<!DOCTYPE d [<!ENTITY a 'xx'><!ENTITY b '&a;&a;'><!ATTLIST x z CDATA '&b;'>]><d/>";
    assert_eq!(outcome(doc, budget(2, 3, 10)), "within");
    assert_eq!(outcome(doc, budget(1, 3, 10)), "depth");
    assert_eq!(outcome(doc, budget(2, 2, 10)), "count");
    assert_eq!(outcome(doc, budget(2, 3, 9)), "size");
    // Two default values add up, with each other and with the document element.
    let two = "<!DOCTYPE d [<!ENTITY a 'xx'><!ATTLIST x z CDATA '&a;'><!ATTLIST y z CDATA '&a;&a;'>]><d>&a;</d>";
    assert_eq!(outcome(two, budget(1, 4, 8)), "within");
    assert_eq!(outcome(two, budget(1, 3, 8)), "count");
    assert_eq!(outcome(two, budget(1, 4, 7)), "size");
    // With a parameter entity's inclusion, which counts as one more.
    let pe =
        "<!DOCTYPE d [<!ENTITY a 'xx'><!ENTITY % p '<!ATTLIST x z CDATA \"&#38;a;\">'>%p;]><d/>";
    let pe_text = "<!ATTLIST x z CDATA \"&a;\">".chars().count() as u64;
    assert_eq!(outcome(pe, budget(1, 2, pe_text + 2)), "within");
    assert_eq!(outcome(pe, budget(1, 1, pe_text + 2)), "count");
    // A billion laughs hidden in an unused default value is stopped.
    let mut lol = String::from("<!DOCTYPE d [<!ENTITY a0 'lol'>");
    for k in 1..=20 {
        lol.push_str(&format!("<!ENTITY a{k} '&a{p};&a{p};'>", p = k - 1));
    }
    lol.push_str("<!ATTLIST x z CDATA '&a20;'>]><d/>");
    assert_eq!(outcome(&lol, DEFAULT_BUDGET), "count");
    // A default value read after the §5.1 cutoff is not processed, so it costs nothing.
    // `a` is declared before the cutoff, so the skipped default would cost something if
    // it were counted; without the cutoff it is.
    let cut = "<!DOCTYPE d [<!ENTITY a 'xx'>%u;<!ATTLIST x z CDATA '&a;'>]><d/>";
    assert_eq!(outcome(cut, budget(0, 0, 0)), "within");
    let kept = "<!DOCTYPE d [<!ENTITY a 'xx'><!ATTLIST x z CDATA '&a;'>]><d/>";
    assert_eq!(outcome(kept, budget(0, 0, 0)), "depth");
}
