//! libxml2 2.15.4's public structs and constants, field for field (decision 0023, item 1).
//!
//! The names are libxml2's, so each item can be read against `include/libxml/tree.h` and
//! `xmlerror.h`. Enumerations are `c_int` fields with the values as constants, so no value
//! written by C can make a Rust enum invalid. `formats/xml/ffi/tests/layout.rs` compiles a C program against
//! the pinned headers (`scripts/fetch-libxml2.sh`) and checks every field's offset, every
//! struct's size and every constant here.

#![allow(non_camel_case_types, non_snake_case, non_upper_case_globals)]

use std::os::raw::{c_char, c_int, c_long, c_uint, c_ulong, c_ushort, c_void};

/// `xmlChar` (`xmlstring.h`): one byte of UTF-8.
pub type xmlChar = u8;

/// `xmlElementType` (`tree.h`), an `int`-sized enumeration.
pub type xmlElementType = c_int;
/// `xmlNsType` (`tree.h`): the same type as `xmlElementType`.
pub type xmlNsType = xmlElementType;

pub const XML_ELEMENT_NODE: xmlElementType = 1;
pub const XML_ATTRIBUTE_NODE: xmlElementType = 2;
pub const XML_TEXT_NODE: xmlElementType = 3;
pub const XML_CDATA_SECTION_NODE: xmlElementType = 4;
pub const XML_ENTITY_REF_NODE: xmlElementType = 5;
pub const XML_PI_NODE: xmlElementType = 7;
pub const XML_COMMENT_NODE: xmlElementType = 8;
pub const XML_DOCUMENT_NODE: xmlElementType = 9;
pub const XML_DTD_NODE: xmlElementType = 14;
pub const XML_NAMESPACE_DECL: xmlElementType = 18;
/// `XML_LOCAL_NAMESPACE`, the `type` of every `xmlNs`.
pub const XML_LOCAL_NAMESPACE: xmlNsType = XML_NAMESPACE_DECL;

/// `struct _xmlNs`.
#[repr(C)]
pub struct xmlNs {
    pub next: *mut xmlNs,
    pub type_: xmlNsType,
    pub href: *const xmlChar,
    pub prefix: *const xmlChar,
    pub _private: *mut c_void,
    pub context: *mut xmlDoc,
}

/// `struct _xmlAttr`.
#[repr(C)]
pub struct xmlAttr {
    pub _private: *mut c_void,
    pub type_: xmlElementType,
    pub name: *const xmlChar,
    pub children: *mut xmlNode,
    pub last: *mut xmlNode,
    pub parent: *mut xmlNode,
    pub next: *mut xmlAttr,
    pub prev: *mut xmlAttr,
    pub doc: *mut xmlDoc,
    pub ns: *mut xmlNs,
    /// `xmlAttributeType`, an `int`-sized enumeration; the shim leaves it `0`.
    pub atype: c_int,
    pub psvi: *mut c_void,
    /// `struct _xmlID *`; the shim builds no ID table.
    pub id: *mut c_void,
}

/// `struct _xmlNode`.
#[repr(C)]
pub struct xmlNode {
    pub _private: *mut c_void,
    pub type_: xmlElementType,
    pub name: *const xmlChar,
    pub children: *mut xmlNode,
    pub last: *mut xmlNode,
    pub parent: *mut xmlNode,
    pub next: *mut xmlNode,
    pub prev: *mut xmlNode,
    pub doc: *mut xmlDoc,
    pub ns: *mut xmlNs,
    pub content: *mut xmlChar,
    pub properties: *mut xmlAttr,
    pub nsDef: *mut xmlNs,
    pub psvi: *mut c_void,
    pub line: c_ushort,
    pub extra: c_ushort,
}

/// `struct _xmlDoc`.
#[repr(C)]
pub struct xmlDoc {
    pub _private: *mut c_void,
    pub type_: xmlElementType,
    pub name: *mut c_char,
    pub children: *mut xmlNode,
    pub last: *mut xmlNode,
    pub parent: *mut xmlNode,
    pub next: *mut xmlNode,
    pub prev: *mut xmlNode,
    pub doc: *mut xmlDoc,
    pub compression: c_int,
    /// `1` for `standalone="yes"`, `0` for `"no"`, `-1` without an XML declaration, `-2` for a
    /// declaration without `standalone`.
    pub standalone: c_int,
    /// `struct _xmlDtd *`; null, the shim builds no DTD node (decision 0023, item 3).
    pub intSubset: *mut c_void,
    /// `struct _xmlDtd *`; null.
    pub extSubset: *mut c_void,
    pub oldNs: *mut xmlNs,
    pub version: *mut xmlChar,
    pub encoding: *mut xmlChar,
    pub ids: *mut c_void,
    pub refs: *mut c_void,
    pub URL: *mut xmlChar,
    pub charset: c_int,
    /// `struct _xmlDict *`; null, no dictionary (decision 0023, item 8).
    pub dict: *mut c_void,
    pub psvi: *mut c_void,
    pub parseFlags: c_int,
    pub properties: c_int,
}

/// `xmlErrorLevel` (`xmlerror.h`).
pub type xmlErrorLevel = c_int;
pub const XML_ERR_NONE: xmlErrorLevel = 0;
pub const XML_ERR_WARNING: xmlErrorLevel = 1;
pub const XML_ERR_ERROR: xmlErrorLevel = 2;
pub const XML_ERR_FATAL: xmlErrorLevel = 3;

/// `xmlErrorDomain` values the shim reports (`xmlerror.h`).
pub const XML_FROM_NONE: c_int = 0;
pub const XML_FROM_PARSER: c_int = 1;
pub const XML_FROM_NAMESPACE: c_int = 3;

/// `struct _xmlError`.
#[repr(C)]
pub struct xmlError {
    pub domain: c_int,
    pub code: c_int,
    pub message: *mut c_char,
    pub level: xmlErrorLevel,
    pub file: *mut c_char,
    pub line: c_int,
    pub str1: *mut c_char,
    pub str2: *mut c_char,
    pub str3: *mut c_char,
    pub int1: c_int,
    pub int2: c_int,
    pub ctxt: *mut c_void,
    pub node: *mut c_void,
}

/// `xmlParserOption` bits (`parser.h`), every one libxml2 2.15.4 defines; decision 0023, item 4,
/// puts each in a class.
pub const XML_PARSE_RECOVER: c_int = 1 << 0;
pub const XML_PARSE_NOENT: c_int = 1 << 1;
pub const XML_PARSE_DTDLOAD: c_int = 1 << 2;
pub const XML_PARSE_DTDATTR: c_int = 1 << 3;
pub const XML_PARSE_DTDVALID: c_int = 1 << 4;
pub const XML_PARSE_NOERROR: c_int = 1 << 5;
pub const XML_PARSE_NOWARNING: c_int = 1 << 6;
pub const XML_PARSE_PEDANTIC: c_int = 1 << 7;
pub const XML_PARSE_NOBLANKS: c_int = 1 << 8;
pub const XML_PARSE_SAX1: c_int = 1 << 9;
pub const XML_PARSE_XINCLUDE: c_int = 1 << 10;
pub const XML_PARSE_NONET: c_int = 1 << 11;
pub const XML_PARSE_NODICT: c_int = 1 << 12;
pub const XML_PARSE_NSCLEAN: c_int = 1 << 13;
pub const XML_PARSE_NOCDATA: c_int = 1 << 14;
pub const XML_PARSE_NOXINCNODE: c_int = 1 << 15;
pub const XML_PARSE_COMPACT: c_int = 1 << 16;
pub const XML_PARSE_OLD10: c_int = 1 << 17;
pub const XML_PARSE_NOBASEFIX: c_int = 1 << 18;
pub const XML_PARSE_HUGE: c_int = 1 << 19;
pub const XML_PARSE_OLDSAX: c_int = 1 << 20;
pub const XML_PARSE_IGNORE_ENC: c_int = 1 << 21;
pub const XML_PARSE_BIG_LINES: c_int = 1 << 22;
pub const XML_PARSE_NO_XXE: c_int = 1 << 23;
pub const XML_PARSE_UNZIP: c_int = 1 << 24;
pub const XML_PARSE_NO_SYS_CATALOG: c_int = 1 << 25;
pub const XML_PARSE_CATALOG_PI: c_int = 1 << 26;
pub const XML_PARSE_SKIP_IDS: c_int = 1 << 27;

/// `xmlParserErrors` values the shim reports (`xmlerror.h`).
/// `xmlParserInputState`'s `XML_PARSER_EOF`: nothing is left to parse.
pub const XML_PARSER_EOF: c_int = -1;

pub const XML_ERR_OK: c_int = 0;
pub const XML_ERR_INTERNAL_ERROR: c_int = 1;
pub const XML_ERR_NO_MEMORY: c_int = 2;
pub const XML_ERR_DOCUMENT_EMPTY: c_int = 4;
pub const XML_ERR_DOCUMENT_END: c_int = 5;
pub const XML_ERR_INVALID_CHAR: c_int = 9;
pub const XML_ERR_ENTITYREF_SEMICOL_MISSING: c_int = 23;
pub const XML_ERR_UNDECLARED_ENTITY: c_int = 26;
pub const XML_ERR_UNPARSED_ENTITY: c_int = 28;
pub const XML_ERR_ENTITY_IS_EXTERNAL: c_int = 29;
pub const XML_ERR_UNSUPPORTED_ENCODING: c_int = 32;
pub const XML_ERR_LT_IN_ATTRIBUTE: c_int = 38;
pub const XML_ERR_ATTRIBUTE_REDEFINED: c_int = 42;
pub const XML_ERR_XMLDECL_NOT_FINISHED: c_int = 57;
pub const XML_ERR_GT_REQUIRED: c_int = 73;
pub const XML_ERR_TAG_NAME_MISMATCH: c_int = 76;
pub const XML_ERR_TAG_NOT_FINISHED: c_int = 77;
pub const XML_ERR_INVALID_ENCODING: c_int = 81;
pub const XML_ERR_ENTITY_PE_INTERNAL: c_int = 88;
pub const XML_ERR_ENTITY_LOOP: c_int = 89;
pub const XML_ERR_RESOURCE_LIMIT: c_int = 114;
pub const XML_ERR_ARGUMENT: c_int = 115;
pub const XML_ERR_SYSTEM: c_int = 116;
pub const XML_ERR_INT_SUBSET_NOT_FINISHED: c_int = 118;
pub const XML_NS_ERR_XML_NAMESPACE: c_int = 200;
pub const XML_NS_ERR_UNDEFINED_NAMESPACE: c_int = 201;
pub const XML_NS_ERR_QNAME: c_int = 202;
pub const XML_NS_ERR_ATTRIBUTE_REDEFINED: c_int = 203;
pub const XML_NS_ERR_COLON: c_int = 205;
pub const XML_IO_LOAD_ERROR: c_int = 1549;
/// The `xmlParserErrors` codes for I/O errors that a loader gives for a file (`xmlerror.h`).
pub const XML_IO_UNKNOWN: c_int = 1500;
pub const XML_IO_EACCES: c_int = 1501;
pub const XML_IO_EISDIR: c_int = 1517;
pub const XML_IO_ENAMETOOLONG: c_int = 1521;
pub const XML_IO_ENOENT: c_int = 1524;
pub const XML_IO_ENOTDIR: c_int = 1530;
pub const XML_IO_NETWORK_ATTEMPT: c_int = 1543;
/// `xmlResourceType` `XML_RESOURCE_MAIN_DOCUMENT` (`parser.h`).
pub const XML_RESOURCE_MAIN_DOCUMENT: c_int = 1;
/// `xmlParserInputFlags` (`parser.h`).
pub const XML_INPUT_UNZIP: c_int = 1 << 3;
pub const XML_INPUT_NETWORK: c_int = 1 << 4;
/// `xmlErrorDomain` `XML_FROM_IO` (`xmlerror.h`).
pub const XML_FROM_IO: c_int = 8;

// The parser context and what it holds (`parser.h`, `valid.h`), as the preload library reads
// and writes them (decision 0024, item 3). Fields it never touches are still listed, each with a
// type of its size, so every offset is libxml2's.

/// `XML_SAX2_MAGIC` (`parser.h`): `xmlSAXHandler.initialized` of a SAX2 handler.
pub const XML_SAX2_MAGIC: u32 = 0xDEED_BEAF;
/// `XML_COMPLETE_ATTRS` (`parser.h`): `xmlParserCtxt.loadsubset` when defaulted attributes are
/// kept (`XML_PARSE_DTDATTR`).
pub const XML_COMPLETE_ATTRS: c_int = 4;
/// `XML_INPUT_BUF_STATIC` (`parser.h`): the input's memory outlives the input.
pub const XML_INPUT_BUF_STATIC: c_int = 1 << 1;
/// `XML_SKIP_IDS` (`parser.h`): `xmlParserCtxt.loadsubset` when IDs are not registered.
pub const XML_SKIP_IDS: c_int = 8;
/// `XML_ATTRIBUTE_ID` (`tree.h`): `xmlAttr.atype` of an attribute registered as an ID.
pub const XML_ATTRIBUTE_ID: c_int = 2;

/// `startElementNsSAX2Func`.
pub type startElementNsSAX2Func = unsafe extern "C" fn(
    ctx: *mut c_void,
    localname: *const xmlChar,
    prefix: *const xmlChar,
    URI: *const xmlChar,
    nb_namespaces: c_int,
    namespaces: *mut *const xmlChar,
    nb_attributes: c_int,
    nb_defaulted: c_int,
    attributes: *mut *const xmlChar,
);
/// `endElementNsSAX2Func`.
pub type endElementNsSAX2Func = unsafe extern "C" fn(
    ctx: *mut c_void,
    localname: *const xmlChar,
    prefix: *const xmlChar,
    URI: *const xmlChar,
);
/// `startDocumentSAXFunc` and `endDocumentSAXFunc`.
pub type documentSAXFunc = unsafe extern "C" fn(ctx: *mut c_void);
/// `charactersSAXFunc`.
pub type charactersSAXFunc = unsafe extern "C" fn(ctx: *mut c_void, ch: *const xmlChar, len: c_int);
/// `commentSAXFunc`.
pub type commentSAXFunc = unsafe extern "C" fn(ctx: *mut c_void, value: *const xmlChar);
/// `processingInstructionSAXFunc`.
pub type processingInstructionSAXFunc =
    unsafe extern "C" fn(ctx: *mut c_void, target: *const xmlChar, data: *const xmlChar);
/// `xmlStructuredErrorFunc`.
pub type xmlStructuredErrorFunc =
    unsafe extern "C" fn(userData: *mut c_void, error: *const xmlError);

/// `struct _xmlSAXHandler`.
#[repr(C)]
pub struct xmlSAXHandler {
    pub internalSubset: *mut c_void,
    pub isStandalone: *mut c_void,
    pub hasInternalSubset: *mut c_void,
    pub hasExternalSubset: *mut c_void,
    pub resolveEntity: *mut c_void,
    pub getEntity: *mut c_void,
    pub entityDecl: *mut c_void,
    pub notationDecl: *mut c_void,
    pub attributeDecl: *mut c_void,
    pub elementDecl: *mut c_void,
    pub unparsedEntityDecl: *mut c_void,
    pub setDocumentLocator: *mut c_void,
    pub startDocument: Option<documentSAXFunc>,
    pub endDocument: Option<documentSAXFunc>,
    pub startElement: *mut c_void,
    pub endElement: *mut c_void,
    pub reference: *mut c_void,
    pub characters: Option<charactersSAXFunc>,
    pub ignorableWhitespace: *mut c_void,
    pub processingInstruction: Option<processingInstructionSAXFunc>,
    pub comment: Option<commentSAXFunc>,
    pub warning: *mut c_void,
    pub error: *mut c_void,
    pub fatalError: *mut c_void,
    pub getParameterEntity: *mut c_void,
    pub cdataBlock: *mut c_void,
    pub externalSubset: *mut c_void,
    pub initialized: u32,
    pub _private: *mut c_void,
    pub startElementNs: Option<startElementNsSAX2Func>,
    pub endElementNs: Option<endElementNsSAX2Func>,
    pub serror: Option<xmlStructuredErrorFunc>,
}

/// `struct _xmlParserInput`.
#[repr(C)]
pub struct xmlParserInput {
    pub buf: *mut c_void,
    pub filename: *const c_char,
    pub directory: *const c_char,
    pub base: *const xmlChar,
    pub cur: *const xmlChar,
    pub end: *const xmlChar,
    pub length: c_int,
    pub line: c_int,
    pub col: c_int,
    pub consumed: c_ulong,
    pub free: *mut c_void,
    pub encoding: *const xmlChar,
    pub version: *const xmlChar,
    pub flags: c_int,
    pub id: c_int,
    pub parentConsumed: c_ulong,
    pub entity: *mut c_void,
}

/// `struct _xmlParserInputBuffer` (`xmlIO.h`): where a parser input's bytes come from.
#[repr(C)]
pub struct xmlParserInputBuffer {
    pub context: *mut c_void,
    pub readcallback: Option<unsafe extern "C" fn(*mut c_void, *mut c_char, c_int) -> c_int>,
    pub closecallback: Option<unsafe extern "C" fn(*mut c_void) -> c_int>,
    pub encoder: *mut c_void,
    pub buffer: *mut c_void,
    pub raw: *mut c_void,
    pub compressed: c_int,
    pub error: c_int,
    pub rawconsumed: c_ulong,
}

/// `struct _xmlValidCtxt` (`valid.h`), held by value in the parser context.
#[repr(C)]
pub struct xmlValidCtxt {
    pub userData: *mut c_void,
    pub error: *mut c_void,
    pub warning: *mut c_void,
    pub node: *mut xmlNode,
    pub nodeNr: c_int,
    pub nodeMax: c_int,
    pub nodeTab: *mut *mut xmlNode,
    pub flags: c_uint,
    pub doc: *mut xmlDoc,
    pub valid: c_int,
    pub vstate: *mut c_void,
    pub vstateNr: c_int,
    pub vstateMax: c_int,
    pub vstateTab: *mut c_void,
    pub am: *mut c_void,
    pub state: *mut c_void,
}

/// `struct _xmlParserNodeInfoSeq`, held by value in the parser context.
#[repr(C)]
pub struct xmlParserNodeInfoSeq {
    pub maximum: c_ulong,
    pub length: c_ulong,
    pub buffer: *mut c_void,
}

/// `struct _xmlParserCtxt`.
#[repr(C)]
pub struct xmlParserCtxt {
    pub sax: *mut xmlSAXHandler,
    pub userData: *mut c_void,
    pub myDoc: *mut xmlDoc,
    pub wellFormed: c_int,
    pub replaceEntities: c_int,
    pub version: *mut xmlChar,
    pub encoding: *mut xmlChar,
    pub standalone: c_int,
    pub html: c_int,
    pub input: *mut xmlParserInput,
    pub inputNr: c_int,
    pub inputMax: c_int,
    pub inputTab: *mut *mut xmlParserInput,
    pub node: *mut xmlNode,
    pub nodeNr: c_int,
    pub nodeMax: c_int,
    pub nodeTab: *mut *mut xmlNode,
    pub record_info: c_int,
    pub node_seq: xmlParserNodeInfoSeq,
    pub errNo: c_int,
    pub hasExternalSubset: c_int,
    pub hasPErefs: c_int,
    pub external: c_int,
    pub valid: c_int,
    pub validate: c_int,
    pub vctxt: xmlValidCtxt,
    pub instate: c_int,
    pub token: c_int,
    pub directory: *mut c_char,
    pub name: *const xmlChar,
    pub nameNr: c_int,
    pub nameMax: c_int,
    pub nameTab: *mut *const xmlChar,
    pub nbChars: c_long,
    pub checkIndex: c_long,
    pub keepBlanks: c_int,
    pub disableSAX: c_int,
    pub inSubset: c_int,
    pub intSubName: *const xmlChar,
    pub extSubURI: *mut xmlChar,
    pub extSubSystem: *mut xmlChar,
    pub space: *mut c_int,
    pub spaceNr: c_int,
    pub spaceMax: c_int,
    pub spaceTab: *mut c_int,
    pub depth: c_int,
    pub entity: *mut xmlParserInput,
    pub charset: c_int,
    pub nodelen: c_int,
    pub nodemem: c_int,
    pub pedantic: c_int,
    pub _private: *mut c_void,
    pub loadsubset: c_int,
    pub linenumbers: c_int,
    pub catalogs: *mut c_void,
    pub recovery: c_int,
    pub progressive: c_int,
    pub dict: *mut c_void,
    pub atts: *mut *const xmlChar,
    pub maxatts: c_int,
    pub docdict: c_int,
    pub str_xml: *const xmlChar,
    pub str_xmlns: *const xmlChar,
    pub str_xml_ns: *const xmlChar,
    pub sax2: c_int,
    pub nsNr: c_int,
    pub nsMax: c_int,
    pub nsTab: *mut *const xmlChar,
    pub attallocs: *mut c_uint,
    pub pushTab: *mut c_void,
    pub attsDefault: *mut c_void,
    pub attsSpecial: *mut c_void,
    pub nsWellFormed: c_int,
    pub options: c_int,
    pub dictNames: c_int,
    pub freeElemsNr: c_int,
    pub freeElems: *mut xmlNode,
    pub freeAttrsNr: c_int,
    pub freeAttrs: *mut xmlAttr,
    pub lastError: xmlError,
    pub parseMode: c_int,
    pub nbentities: c_ulong,
    pub sizeentities: c_ulong,
    pub nodeInfo: *mut c_void,
    pub nodeInfoNr: c_int,
    pub nodeInfoMax: c_int,
    pub nodeInfoTab: *mut c_void,
    pub input_id: c_int,
    pub sizeentcopy: c_ulong,
    pub endCheckState: c_int,
    pub nbErrors: c_ushort,
    pub nbWarnings: c_ushort,
    pub maxAmpl: c_uint,
    pub nsdb: *mut c_void,
    pub attrHashMax: c_uint,
    pub attrHash: *mut c_void,
    pub errorHandler: Option<xmlStructuredErrorFunc>,
    pub errorCtxt: *mut c_void,
    pub resourceLoader: *mut c_void,
    pub resourceCtxt: *mut c_void,
    pub convImpl: *mut c_void,
    pub convCtxt: *mut c_void,
}
