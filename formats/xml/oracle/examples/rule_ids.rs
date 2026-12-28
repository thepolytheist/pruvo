//! Prints every rule ID of `pruvo_xml_spec::rules::Rule`, one per line, in declaration order: the
//! rule inventory for the coverage reports (`formats/xml/oracle/spike/xmlts_run.py`; plan §5.3, gate G2).
//!
//! The list comes from the compiled crate, not from the source text. `index` matches on every
//! variant, so adding a variant to `Rule` does not compile until it is listed here, and `main`
//! checks that `rule` and `index` agree before printing anything.

use pruvo_xml_spec::rules::Rule;

/// The position of each rule in the inventory. Exhaustive: a new variant is a compile error.
fn index(r: Rule) -> usize {
    match r {
        Rule::P39Element => 0,
        Rule::WfcElementTypeMatch => 1,
        Rule::P66CharRef => 2,
        Rule::WfcLegalCharacter => 3,
        Rule::P28bIntSubset => 4,
        Rule::WfcPEsInInternalSubset => 5,
        Rule::WfcUniqueAttSpec => 6,
        Rule::P1Document => 7,
        Rule::WfcEntityDeclared => 8,
        Rule::WfcParsedEntity => 9,
        Rule::WfcNoExternalEntityReferences => 10,
        Rule::WfcNoLtInAttributeValues => 11,
        Rule::WfcNoRecursion => 12,
        Rule::P43Content => 13,
        Rule::P10AttValue => 14,
        Rule::WfcPeBetweenDeclarations => 15,
        Rule::OutOfScopeUnreadEntity => 16,
        Rule::NscReservedPrefixesAndNamespaceNames => 17,
        Rule::NscPrefixDeclared => 18,
        Rule::NscNoPrefixUndeclaring => 19,
        Rule::NscAttributesUnique => 20,
        Rule::NsP7QName => 21,
        Rule::NsP4NcName => 22,
        Rule::OutOfScopeEncoding => 23,
        Rule::EncDeclarationMismatch => 24,
        Rule::EncIllegalByteSequence => 25,
    }
}

/// The rule at each position, or `None` past the end.
fn rule(i: usize) -> Option<Rule> {
    Some(match i {
        0 => Rule::P39Element,
        1 => Rule::WfcElementTypeMatch,
        2 => Rule::P66CharRef,
        3 => Rule::WfcLegalCharacter,
        4 => Rule::P28bIntSubset,
        5 => Rule::WfcPEsInInternalSubset,
        6 => Rule::WfcUniqueAttSpec,
        7 => Rule::P1Document,
        8 => Rule::WfcEntityDeclared,
        9 => Rule::WfcParsedEntity,
        10 => Rule::WfcNoExternalEntityReferences,
        11 => Rule::WfcNoLtInAttributeValues,
        12 => Rule::WfcNoRecursion,
        13 => Rule::P43Content,
        14 => Rule::P10AttValue,
        15 => Rule::WfcPeBetweenDeclarations,
        16 => Rule::OutOfScopeUnreadEntity,
        17 => Rule::NscReservedPrefixesAndNamespaceNames,
        18 => Rule::NscPrefixDeclared,
        19 => Rule::NscNoPrefixUndeclaring,
        20 => Rule::NscAttributesUnique,
        21 => Rule::NsP7QName,
        22 => Rule::NsP4NcName,
        23 => Rule::OutOfScopeEncoding,
        24 => Rule::EncDeclarationMismatch,
        25 => Rule::EncIllegalByteSequence,
        _ => return None,
    })
}

fn main() {
    let all: Vec<Rule> = (0..).map_while(rule).collect();
    for (i, r) in all.iter().enumerate() {
        assert_eq!(index(*r), i, "rule and index disagree at {i}");
    }
    let mut ids: Vec<&str> = all.iter().map(|r| r.id()).collect();
    for id in &ids {
        println!("{id}");
    }
    ids.sort_unstable();
    ids.dedup();
    assert_eq!(ids.len(), all.len(), "two rules share an ID");
}
