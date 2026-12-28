//! Stable rule IDs. Every rejection names exactly one of these.
//!
//! IDs are part of the public contract: never rename, renumber, remove or reuse one.
//! Productions use `P-<number>` and the production name; constraints use the W3C constraint
//! name. Appending a new variant (with its ID string) counts as adding a new spec item, not
//! as changing an existing one (`AGENTS.md`).

use vstd::prelude::*;

verus! {

/// A rule that stops a document. Breaking one makes the document not well-formed, or not
/// namespace-well-formed, except for the two `OUT-OF-SCOPE` rules: those say v1 does not read the
/// document, and their outcome is `Unsupported` (`outcome::rejected`, decision 0031).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rule {
    /// The input does not match production [39] `element`.
    P39Element,
    /// Well-formedness constraint: Element Type Match, XML 1.0 (Fifth Edition) §3.
    WfcElementTypeMatch,
    /// The input does not match production [66] `CharRef`.
    P66CharRef,
    /// Well-formedness constraint: Legal Character, XML 1.0 (Fifth Edition) §4.1.
    WfcLegalCharacter,
    /// The input does not match production [28b] `intSubset`.
    P28bIntSubset,
    /// Well-formedness constraint: PEs in Internal Subset, XML 1.0 (Fifth Edition) §2.8.
    WfcPEsInInternalSubset,
    /// Well-formedness constraint: Unique Att Spec, XML 1.0 (Fifth Edition) §3.1.
    WfcUniqueAttSpec,
    /// The input does not match production [1] `document`.
    P1Document,
    /// Well-formedness constraint: Entity Declared, XML 1.0 (Fifth Edition) §4.1.
    WfcEntityDeclared,
    /// Well-formedness constraint: Parsed Entity, XML 1.0 (Fifth Edition) §4.1.
    WfcParsedEntity,
    /// Well-formedness constraint: No External Entity References, XML 1.0 (Fifth Edition)
    /// §3.1.
    WfcNoExternalEntityReferences,
    /// Well-formedness constraint: No < in Attribute Values, XML 1.0 (Fifth Edition) §3.1.
    WfcNoLtInAttributeValues,
    /// Well-formedness constraint: No Recursion, XML 1.0 (Fifth Edition) §4.1.
    WfcNoRecursion,
    /// The replacement text of an internal entity referenced in content does not match
    /// production [43] `content`, XML 1.0 (Fifth Edition) §4.3.2.
    P43Content,
    /// The replacement text of an internal entity referenced in an attribute value is not text
    /// that production [10] `AttValue` allows, XML 1.0 (Fifth Edition) §3.3.3, §4.4.5.
    P10AttValue,
    /// Well-formedness constraint: PE Between Declarations, XML 1.0 (Fifth Edition) §2.8: the
    /// replacement text of a parameter entity included in a [28a] `DeclSep` is not whole
    /// declarations (decision 0007).
    WfcPeBetweenDeclarations,
    /// The document reads an entity reference that has no replacement text: an external parsed
    /// entity, which v1 does not fetch, or an undeclared name where WFC Entity Declared does not
    /// apply. Outside v1 (decision 0012, point 5), not a well-formedness error.
    OutOfScopeUnreadEntity,
    /// NSC Reserved Prefixes and Namespace Names, Namespaces in XML 1.0 (Third Edition) §3.
    NscReservedPrefixesAndNamespaceNames,
    /// NSC Prefix Declared, Namespaces in XML 1.0 (Third Edition) §5.
    NscPrefixDeclared,
    /// NSC No Prefix Undeclaring, Namespaces in XML 1.0 (Third Edition) §5.
    NscNoPrefixUndeclaring,
    /// NSC Attributes Unique, Namespaces in XML 1.0 (Third Edition) §6.3.
    NscAttributesUnique,
    /// NS-P-7-QNAME: element and attribute names match [7] `QName`, Namespaces in XML 1.0
    /// (Third Edition) §7 (decision 0011, point 2).
    NsP7QName,
    /// NS-P-4-NCNAME: the other names XML 1.0 requires for well-formedness match [4] `NCName`,
    /// Namespaces in XML 1.0 (Third Edition) §7 (decision 0011, point 2).
    NsP4NcName,
    /// The document's encoding is one v1 does not read: UCS-4 or EBCDIC by its first bytes, or
    /// a declared name other than UTF-8, UTF-16, UTF-16BE and UTF-16LE without a byte order mark
    /// (a declared UTF-16BE or UTF-16LE that the bytes contradict is `EncDeclarationMismatch`).
    /// XML 1.0 (Fifth Edition) §4.3.3 makes an encoding the processor cannot process a fatal
    /// error; outside v1 (decision 0014, point 6).
    OutOfScopeEncoding,
    /// The encoding declaration names an encoding other than the one the first bytes determine,
    /// or is missing where they require one: a fatal error of XML 1.0 (Fifth Edition) §4.3.3
    /// (decision 0014, points 5 and 6).
    EncDeclarationMismatch,
    /// The bytes (after the byte order mark, if there is one) are not legal in the detected
    /// encoding: a fatal error of XML 1.0 (Fifth Edition) §4.3.3 (decision 0014, points 3 and
    /// 6).
    EncIllegalByteSequence,
}

/// Outcome of a well-formedness check.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WfResult {
    WellFormed,
    NotWellFormed(Rule),
}

} // verus!

impl Rule {
    /// The stable, human-readable rule ID used in error messages, the ledger and
    /// `formats/xml/docs/traceability.md`.
    pub fn id(self) -> &'static str {
        match self {
            Rule::P39Element => "P-39-ELEMENT",
            Rule::WfcElementTypeMatch => "WFC-ELEMENT-TYPE-MATCH",
            Rule::P66CharRef => "P-66-CHARREF",
            Rule::WfcLegalCharacter => "WFC-LEGAL-CHARACTER",
            Rule::P28bIntSubset => "P-28B-INTSUBSET",
            Rule::WfcPEsInInternalSubset => "WFC-PES-IN-INTERNAL-SUBSET",
            Rule::WfcUniqueAttSpec => "WFC-UNIQUE-ATT-SPEC",
            Rule::P1Document => "P-1-DOCUMENT",
            Rule::WfcEntityDeclared => "WFC-ENTITY-DECLARED",
            Rule::WfcParsedEntity => "WFC-PARSED-ENTITY",
            Rule::WfcNoExternalEntityReferences => "WFC-NO-EXTERNAL-ENTITY-REFERENCES",
            Rule::WfcNoLtInAttributeValues => "WFC-NO-LT-IN-ATTRIBUTE-VALUES",
            Rule::WfcNoRecursion => "WFC-NO-RECURSION",
            Rule::P43Content => "P-43-CONTENT",
            Rule::P10AttValue => "P-10-ATTVALUE",
            Rule::WfcPeBetweenDeclarations => "WFC-PE-BETWEEN-DECLARATIONS",
            Rule::OutOfScopeUnreadEntity => "OUT-OF-SCOPE-UNREAD-ENTITY",
            Rule::NscReservedPrefixesAndNamespaceNames => {
                "NSC-RESERVED-PREFIXES-AND-NAMESPACE-NAMES"
            }
            Rule::NscPrefixDeclared => "NSC-PREFIX-DECLARED",
            Rule::NscNoPrefixUndeclaring => "NSC-NO-PREFIX-UNDECLARING",
            Rule::NscAttributesUnique => "NSC-ATTRIBUTES-UNIQUE",
            Rule::NsP7QName => "NS-P-7-QNAME",
            Rule::NsP4NcName => "NS-P-4-NCNAME",
            Rule::OutOfScopeEncoding => "OUT-OF-SCOPE-ENCODING",
            Rule::EncDeclarationMismatch => "ENC-DECLARATION-MISMATCH",
            Rule::EncIllegalByteSequence => "ENC-ILLEGAL-BYTE-SEQUENCE",
        }
    }
}
