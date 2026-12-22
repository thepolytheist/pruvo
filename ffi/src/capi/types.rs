//! libxml2 2.15.4's public structs and constants, field for field (decision 0023, item 1).
//!
//! The names are libxml2's, so each item can be read against `include/libxml/tree.h` and
//! `xmlerror.h`. Enumerations are `c_int` fields with the values as constants, so no value
//! written by C can make a Rust enum invalid. `ffi/tests/layout.rs` compiles a C program against
//! the pinned headers (`scripts/fetch-libxml2.sh`) and checks every field's offset, every
//! struct's size and every constant here.

#![allow(non_camel_case_types, non_snake_case, non_upper_case_globals)]

use std::os::raw::{c_char, c_int, c_ushort, c_void};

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
    pub line: c_ushort,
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
