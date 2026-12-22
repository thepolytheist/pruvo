//! The accessors of decision 0023, item 11, each following libxml2 2.15.4's `tree.c` over the
//! node types the shim builds: `xmlHasProp`, `xmlGetProp`, `xmlGetNsProp`, `xmlNodeGetContent`,
//! `xmlSearchNs` and `xmlSearchNsByHref`.
//!
//! The one difference: with no DTD node (`intSubset` is null, item 3), `xmlHasProp`, `xmlGetProp`
//! and `xmlGetNsProp` never fall back to an attribute's default in the DTD. With
//! `XML_PARSE_DTDATTR` the defaults are on the element, and the results agree.

use super::libc;
use super::types::*;
use crate::tree::XML_NAMESPACE;
use std::ffi::CStr;
use std::os::raw::c_char;
use std::ptr::null_mut;

/// `xmlStrEqual`: both null, or equal C strings.
///
/// # Safety
/// `a` and `b` are null or NUL-terminated.
unsafe fn str_eq(a: *const xmlChar, b: *const xmlChar) -> bool {
    if a == b {
        return true;
    }
    if a.is_null() || b.is_null() {
        return false;
    }
    // SAFETY: the caller's contract.
    unsafe { CStr::from_ptr(a.cast()) == CStr::from_ptr(b.cast()) }
}

/// `xmlStrdup`: a `malloc`ed copy, or null for null.
///
/// # Safety
/// `s` is null or NUL-terminated.
unsafe fn dup(s: *const xmlChar) -> *mut xmlChar {
    if s.is_null() {
        return null_mut();
    }
    // SAFETY: the caller's contract.
    unsafe { libc::strdup(s.cast::<c_char>()) }.cast()
}

/// `xmlAttrPtr xmlHasProp(const xmlNode *node, const xmlChar *name)`: the attribute of `node`
/// named `name`, in any namespace, or null.
///
/// # Safety
/// `node` is null or a node of a document the shim returned; `name` is null or NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlHasProp(node: *const xmlNode, name: *const xmlChar) -> *mut xmlAttr {
    if node.is_null() || name.is_null() {
        return null_mut();
    }
    // SAFETY: the caller's contract; an element's properties are a valid list.
    unsafe {
        if (*node).type_ != XML_ELEMENT_NODE {
            return null_mut();
        }
        let mut p = (*node).properties;
        while !p.is_null() {
            if str_eq((*p).name, name) {
                return p;
            }
            p = (*p).next;
        }
    }
    null_mut()
}

/// `xmlChar *xmlGetProp(const xmlNode *node, const xmlChar *name)`: a copy of the value of
/// `xmlHasProp(node, name)`, to free with `xmlFree`, or null.
///
/// # Safety
/// As for [`xmlHasProp`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlGetProp(node: *const xmlNode, name: *const xmlChar) -> *mut xmlChar {
    // SAFETY: the caller's contract; an attribute is a node for `xmlNodeGetContent`.
    unsafe {
        let p = xmlHasProp(node, name);
        if p.is_null() {
            return null_mut();
        }
        xmlNodeGetContent(p.cast::<xmlNode>())
    }
}

/// `xmlChar *xmlGetNsProp(const xmlNode *node, const xmlChar *name, const xmlChar *nameSpace)`:
/// a copy of the value of the attribute of `node` with local name `name` in the namespace
/// `nameSpace` (null: in no namespace), or null.
///
/// # Safety
/// As for [`xmlHasProp`]; `nameSpace` is null or NUL-terminated.
#[unsafe(no_mangle)]
#[allow(non_snake_case)]
pub unsafe extern "C" fn xmlGetNsProp(
    node: *const xmlNode,
    name: *const xmlChar,
    nameSpace: *const xmlChar,
) -> *mut xmlChar {
    if node.is_null() || name.is_null() {
        return null_mut();
    }
    // SAFETY: the caller's contract; an element's properties and their `ns` are valid.
    unsafe {
        if (*node).type_ != XML_ELEMENT_NODE {
            return null_mut();
        }
        let mut p = (*node).properties;
        while !p.is_null() {
            let ns = (*p).ns;
            let in_ns = if nameSpace.is_null() {
                ns.is_null()
            } else {
                !ns.is_null() && str_eq((*ns).href, nameSpace)
            };
            if in_ns && str_eq((*p).name, name) {
                return xmlNodeGetContent(p.cast::<xmlNode>());
            }
            p = (*p).next;
        }
    }
    null_mut()
}

/// `xmlChar *xmlNodeGetContent(const xmlNode *cur)`: a copy of the node's text, to free with
/// `xmlFree`: for a text, comment or PI its content (`""` for none); for an element, an attribute
/// or the document, its descendant text nodes', in document order; for an `xmlNs`, its `href`.
/// Null for null.
///
/// # Safety
/// `cur` is null, or a node, attribute, `xmlNs` or document of a document the shim returned.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlNodeGetContent(cur: *const xmlNode) -> *mut xmlChar {
    if cur.is_null() {
        return null_mut();
    }
    // SAFETY: the caller's contract. Every kind of struct here starts with a pointer then its
    // `int` type (an `xmlNs` with `next` then `type`), so `type_` is read at the same offset;
    // each is then read as its own struct.
    unsafe {
        let ty = (*cur).type_;
        match ty {
            XML_TEXT_NODE | XML_CDATA_SECTION_NODE | XML_COMMENT_NODE | XML_PI_NODE => {
                let c = (*cur).content;
                dup(if c.is_null() { c"".as_ptr().cast() } else { c })
            }
            XML_NAMESPACE_DECL => dup((*cur.cast::<xmlNs>()).href),
            XML_ELEMENT_NODE | XML_ATTRIBUTE_NODE | XML_DOCUMENT_NODE => {
                let first = match ty {
                    XML_ATTRIBUTE_NODE => (*cur.cast::<xmlAttr>()).children,
                    XML_DOCUMENT_NODE => (*cur.cast::<xmlDoc>()).children,
                    _ => (*cur).children,
                };
                child_text(cur, first)
            }
            _ => null_mut(),
        }
    }
}

/// The text of the descendants of `tree`, whose first child is `first`, as libxml2's
/// `xmlBufGetChildContent` walks them: in document order, without a stack.
///
/// # Safety
/// `tree` is a node, attribute or document the shim built, and `first` its first child.
unsafe fn child_text(tree: *const xmlNode, first: *mut xmlNode) -> *mut xmlChar {
    let mut out: Vec<u8> = Vec::new();
    let mut cur = first;
    // SAFETY: the caller's contract: the children, `next` and `parent` links are the tree's.
    unsafe {
        while !cur.is_null() {
            match (*cur).type_ {
                XML_TEXT_NODE | XML_CDATA_SECTION_NODE => {
                    if !(*cur).content.is_null() {
                        let b = CStr::from_ptr((*cur).content.cast()).to_bytes();
                        // As libxml2 returns null when its buffer cannot grow, rather than abort.
                        if out.try_reserve(b.len()).is_err() {
                            return null_mut();
                        }
                        out.extend_from_slice(b);
                    }
                }
                _ => {
                    if !(*cur).children.is_null() {
                        cur = (*cur).children;
                        continue;
                    }
                }
            }
            while (*cur).next.is_null() {
                cur = (*cur).parent;
                if cur.cast_const() == tree {
                    return to_c(&out);
                }
            }
            cur = (*cur).next;
        }
    }
    to_c(&out)
}

/// A `malloc`ed, NUL-terminated copy of `b`, or null.
fn to_c(b: &[u8]) -> *mut xmlChar {
    // SAFETY: `malloc` has no preconditions.
    let p: *mut u8 = unsafe { libc::malloc(b.len() + 1) }.cast();
    if !p.is_null() {
        // SAFETY: `p` is a fresh block of `b.len() + 1` bytes.
        unsafe {
            std::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len());
            p.add(b.len()).write(0);
        }
    }
    p
}

/// libxml2's `xmlTreeEnsureXMLDecl`: the document's `xml` namespace, made if it has none.
///
/// # Safety
/// `doc` is a document the shim returned.
unsafe fn xml_ns(doc: *mut xmlDoc) -> *mut xmlNs {
    // SAFETY: the caller's contract; a new `xmlNs` is linked as the document's `oldNs`, which
    // `xmlFreeDoc` frees.
    unsafe {
        if !(*doc).oldNs.is_null() {
            return (*doc).oldNs;
        }
        let ns: *mut xmlNs = libc::calloc(1, size_of::<xmlNs>()).cast();
        if ns.is_null() {
            return null_mut();
        }
        let href = to_c(XML_NAMESPACE.as_bytes());
        let prefix = to_c(b"xml");
        if href.is_null() || prefix.is_null() {
            libc::free(href.cast());
            libc::free(prefix.cast());
            libc::free(ns.cast());
            return null_mut();
        }
        (*ns).type_ = XML_LOCAL_NAMESPACE;
        (*ns).href = href;
        (*ns).prefix = prefix;
        (*doc).oldNs = ns;
        ns
    }
}

/// The element `node` is or is in (an attribute's or text's parent), or null.
///
/// # Safety
/// `node` is a node or attribute the shim built.
unsafe fn element_of(mut node: *mut xmlNode) -> *mut xmlNode {
    // SAFETY: the caller's contract; an attribute's `parent` is read as an `xmlAttr`'s.
    unsafe {
        while (*node).type_ != XML_ELEMENT_NODE {
            node = if (*node).type_ == XML_ATTRIBUTE_NODE {
                (*node.cast::<xmlAttr>()).parent
            } else {
                (*node).parent
            };
            if node.is_null() {
                return null_mut();
            }
        }
    }
    node
}

/// `xmlNsPtr xmlSearchNs(xmlDocPtr doc, xmlNodePtr node, const xmlChar *nameSpace)`: the
/// innermost declaration in scope at `node` of the prefix `nameSpace` (null: the default
/// namespace), or null. `"xml"` gives the document's `xml` namespace. `doc` is not used.
///
/// # Safety
/// `node` is null or a node or attribute of a document the shim returned; `nameSpace` is null or
/// NUL-terminated.
#[unsafe(no_mangle)]
#[allow(non_snake_case)]
pub unsafe extern "C" fn xmlSearchNs(
    _doc: *mut xmlDoc,
    node: *mut xmlNode,
    nameSpace: *const xmlChar,
) -> *mut xmlNs {
    if node.is_null() {
        return null_mut();
    }
    // SAFETY: the caller's contract.
    unsafe {
        if (*node).type_ == XML_NAMESPACE_DECL {
            return null_mut();
        }
        let doc = (*node).doc;
        if !doc.is_null() && !nameSpace.is_null() && str_eq(nameSpace, c"xml".as_ptr().cast()) {
            return xml_ns(doc);
        }
        let orig = node;
        let mut n = element_of(node);
        while !n.is_null() && (*n).type_ == XML_ELEMENT_NODE {
            let mut c = (*n).nsDef;
            while !c.is_null() {
                if str_eq((*c).prefix, nameSpace) && !(*c).href.is_null() {
                    return c;
                }
                c = (*c).next;
            }
            if n != orig {
                let c = (*n).ns;
                if !c.is_null() && str_eq((*c).prefix, nameSpace) && !(*c).href.is_null() {
                    return c;
                }
            }
            n = (*n).parent;
        }
    }
    null_mut()
}

/// libxml2's `xmlNsInScope`: no element from `node` up to, not including, `ancestor` declares
/// `prefix`.
///
/// # Safety
/// `node` is null or a node the shim built; `ancestor` is one of its ancestors.
unsafe fn in_scope(mut node: *mut xmlNode, ancestor: *mut xmlNode, prefix: *const xmlChar) -> bool {
    // SAFETY: the caller's contract.
    unsafe {
        while !node.is_null() && node != ancestor {
            if (*node).type_ == XML_ELEMENT_NODE {
                let mut t = (*node).nsDef;
                while !t.is_null() {
                    if (*t).prefix.is_null() == prefix.is_null() && str_eq((*t).prefix, prefix) {
                        return false;
                    }
                    t = (*t).next;
                }
            }
            node = if (*node).type_ == XML_ATTRIBUTE_NODE {
                (*node.cast::<xmlAttr>()).parent
            } else {
                (*node).parent
            };
        }
    }
    node == ancestor
}

/// `xmlNsPtr xmlSearchNsByHref(xmlDocPtr doc, xmlNodePtr node, const xmlChar *href)`: the
/// innermost declaration in scope at `node` of the namespace name `href` whose prefix is not
/// redeclared below it (for an attribute, a prefixed one), or null. The `xml` namespace gives the
/// document's. `doc` is not used.
///
/// # Safety
/// As for [`xmlSearchNs`]; `href` is null or NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn xmlSearchNsByHref(
    _doc: *mut xmlDoc,
    node: *mut xmlNode,
    href: *const xmlChar,
) -> *mut xmlNs {
    if node.is_null() {
        return null_mut();
    }
    // SAFETY: the caller's contract.
    unsafe {
        if (*node).type_ == XML_NAMESPACE_DECL {
            return null_mut();
        }
        let doc = (*node).doc;
        let xml: *const xmlChar = c"http://www.w3.org/XML/1998/namespace".as_ptr().cast();
        if !doc.is_null() && str_eq(href, xml) {
            return xml_ns(doc);
        }
        let is_attr = (*node).type_ == XML_ATTRIBUTE_NODE;
        let orig = node;
        let mut n = element_of(node);
        let ok = |c: *mut xmlNs, at: *mut xmlNode| {
            str_eq((*c).href, href)
                && (!is_attr || !(*c).prefix.is_null())
                && in_scope(orig, at, (*c).prefix)
        };
        while !n.is_null() && (*n).type_ == XML_ELEMENT_NODE {
            let mut c = (*n).nsDef;
            while !c.is_null() {
                if ok(c, n) {
                    return c;
                }
                c = (*c).next;
            }
            if n != orig {
                let c = (*n).ns;
                if !c.is_null() && ok(c, n) {
                    return c;
                }
            }
            n = (*n).parent;
        }
    }
    null_mut()
}
