//! What the C functions report, as libxml2 does (decision 0023, items 4, 5 and 7): the error
//! code of each rule, and what each parser option means here. Safe code; `capi` turns these into
//! `xmlError`s.

use crate::types::*;
use pruvo_xml_spec::expansion::{Budget, DEFAULT_BUDGET};
use pruvo_xml_spec::model::Limit;
use pruvo_xml_spec::rules::Rule;
use std::os::raw::c_int;

/// The libxml2 error a rule is reported as.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Code {
    /// `XML_FROM_PARSER`, or `XML_FROM_NAMESPACE` for a rule of Namespaces in XML.
    pub domain: c_int,
    pub code: c_int,
    /// Where the code comes from: the code the pinned libxml2 reports for the example in
    /// `formats/xml/ffi/tests/codes.rs` (`Observed`), or one chosen from the rule's family because libxml2
    /// accepts the document, or reports a code that depends on where the grammar fails, or the rule
    /// is never a document's outcome (`Chosen`).
    pub source: Source,
}

/// Where a [`Code`] comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    Observed,
    Chosen,
}

const fn parser(code: c_int, source: Source) -> Code {
    Code {
        domain: XML_FROM_PARSER,
        code,
        source,
    }
}

const fn ns(code: c_int, source: Source) -> Code {
    Code {
        domain: XML_FROM_NAMESPACE,
        code,
        source,
    }
}

/// The error each rule is reported as. One arm per rule and no wildcard, so a rule added to
/// `Rule` does not compile until it has a code here.
pub fn rule_code(r: Rule) -> Code {
    use Source::{Chosen, Observed};
    match r {
        // Grammar: libxml2's code depends on where the text stops matching, which the outcome
        // does not say; [39], [66] and [28b] are never a document's outcome ([1] is).
        Rule::P1Document => parser(XML_ERR_DOCUMENT_END, Chosen),
        Rule::P39Element => parser(XML_ERR_GT_REQUIRED, Chosen),
        Rule::P66CharRef => parser(XML_ERR_INVALID_CHAR, Chosen),
        Rule::P28bIntSubset => parser(XML_ERR_INT_SUBSET_NOT_FINISHED, Chosen),
        Rule::WfcElementTypeMatch => parser(XML_ERR_TAG_NAME_MISMATCH, Observed),
        Rule::WfcLegalCharacter => parser(XML_ERR_INVALID_CHAR, Observed),
        Rule::WfcPEsInInternalSubset => parser(XML_ERR_ENTITY_PE_INTERNAL, Observed),
        Rule::WfcUniqueAttSpec => parser(XML_ERR_ATTRIBUTE_REDEFINED, Observed),
        Rule::WfcEntityDeclared => parser(XML_ERR_UNDECLARED_ENTITY, Observed),
        Rule::WfcParsedEntity => parser(XML_ERR_UNPARSED_ENTITY, Observed),
        Rule::WfcNoExternalEntityReferences => parser(XML_ERR_ENTITY_IS_EXTERNAL, Observed),
        Rule::WfcNoLtInAttributeValues => parser(XML_ERR_LT_IN_ATTRIBUTE, Observed),
        Rule::WfcNoRecursion => parser(XML_ERR_ENTITY_LOOP, Observed),
        Rule::P43Content => parser(XML_ERR_TAG_NOT_FINISHED, Observed),
        Rule::P10AttValue => parser(XML_ERR_ENTITYREF_SEMICOL_MISSING, Observed),
        Rule::WfcPeBetweenDeclarations => parser(XML_ERR_INT_SUBSET_NOT_FINISHED, Observed),
        // libxml2 accepts the document: it skips the unread declarations.
        Rule::OutOfScopeUnreadEntity => parser(XML_ERR_UNDECLARED_ENTITY, Chosen),
        // libxml2 reports these as namespace errors and keeps the document.
        Rule::NscReservedPrefixesAndNamespaceNames => ns(XML_NS_ERR_XML_NAMESPACE, Observed),
        Rule::NscPrefixDeclared => ns(XML_NS_ERR_UNDEFINED_NAMESPACE, Observed),
        Rule::NscNoPrefixUndeclaring => ns(XML_NS_ERR_XML_NAMESPACE, Observed),
        Rule::NscAttributesUnique => ns(XML_NS_ERR_ATTRIBUTE_REDEFINED, Observed),
        Rule::NsP7QName => ns(XML_NS_ERR_QNAME, Observed),
        Rule::NsP4NcName => ns(XML_NS_ERR_COLON, Observed),
        // libxml2 supports the encoding; the spec does not (decision 0014).
        Rule::OutOfScopeEncoding => parser(XML_ERR_UNSUPPORTED_ENCODING, Chosen),
        Rule::EncDeclarationMismatch => parser(XML_ERR_XMLDECL_NOT_FINISHED, Observed),
        Rule::EncIllegalByteSequence => parser(XML_ERR_INVALID_ENCODING, Observed),
    }
}

/// The name a resource limit is reported under.
pub fn limit_name(l: Limit) -> &'static str {
    match l {
        Limit::EntityExpansionDepth => "entity expansion depth",
        Limit::EntityExpansionCount => "entity expansion count",
        Limit::EntityExpansionSize => "entity expansion size",
    }
}

/// What the options of a call ask for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Options {
    /// `XML_PARSE_DTDATTR`: keep defaulted attributes.
    pub dtdattr: bool,
    /// The budget: [`DEFAULT_BUDGET`], or every field 2^24 with `XML_PARSE_HUGE`.
    pub budget: Budget,
}

/// Options the shim honors (decision 0023, item 4).
pub const HONORED: c_int =
    XML_PARSE_DTDATTR | XML_PARSE_HUGE | XML_PARSE_NOENT | XML_PARSE_NOCDATA | XML_PARSE_NODICT;

/// Options accepted with nothing to do: warnings, SAX, the network, XInclude nodes,
/// catalogs and ID tables, none of which the shim has.
pub const ACCEPTED: c_int = XML_PARSE_NOERROR
    | XML_PARSE_NOWARNING
    | XML_PARSE_PEDANTIC
    | XML_PARSE_SAX1
    | XML_PARSE_OLDSAX
    | XML_PARSE_NONET
    | XML_PARSE_NO_XXE
    | XML_PARSE_COMPACT
    | XML_PARSE_NOXINCNODE
    | XML_PARSE_NOBASEFIX
    | XML_PARSE_BIG_LINES
    | XML_PARSE_NO_SYS_CATALOG
    | XML_PARSE_SKIP_IDS;

/// The options as the shim reads them, or the lowest bit it refuses: one of `RECOVER`, `DTDLOAD`,
/// `DTDVALID`, `XINCLUDE`, `NOBLANKS`, `NSCLEAN`, `OLD10`, `IGNORE_ENC`, `UNZIP`, `CATALOG_PI`, or
/// a bit libxml2 2.15.4 does not define.
pub fn options(opts: c_int) -> Result<Options, c_int> {
    let refused = opts & !(HONORED | ACCEPTED);
    if refused != 0 {
        return Err(refused.isolate_lowest_one());
    }
    let max = crate::entry::MAX_BUDGET;
    Ok(Options {
        dtdattr: opts & XML_PARSE_DTDATTR != 0,
        budget: if opts & XML_PARSE_HUGE != 0 {
            Budget {
                max_depth: max,
                max_count: max,
                max_size: max,
            }
        } else {
            DEFAULT_BUDGET
        },
    })
}

/// The name of an option bit, for the message of a refusal.
pub fn option_name(bit: c_int) -> &'static str {
    match bit {
        XML_PARSE_RECOVER => "XML_PARSE_RECOVER",
        XML_PARSE_DTDLOAD => "XML_PARSE_DTDLOAD",
        XML_PARSE_DTDVALID => "XML_PARSE_DTDVALID",
        XML_PARSE_XINCLUDE => "XML_PARSE_XINCLUDE",
        XML_PARSE_NOBLANKS => "XML_PARSE_NOBLANKS",
        XML_PARSE_NSCLEAN => "XML_PARSE_NSCLEAN",
        XML_PARSE_OLD10 => "XML_PARSE_OLD10",
        XML_PARSE_IGNORE_ENC => "XML_PARSE_IGNORE_ENC",
        XML_PARSE_UNZIP => "XML_PARSE_UNZIP",
        XML_PARSE_CATALOG_PI => "XML_PARSE_CATALOG_PI",
        _ => "an option libxml2 2.15.4 does not define",
    }
}
