//! The safe tree (`crate::tree`) copied into `malloc`ed libxml2 structs (decision 0023, items 2
//! and 8), with an explicit stack, so a deep document cannot overflow the call stack.
//!
//! Every struct is linked into the document as soon as it is allocated, so when an allocation
//! fails, `xmlFreeDoc` of the partial document frees everything allocated so far.

use super::free::xmlFreeDoc;
use super::libc;
use super::types::*;
use crate::tree::{self, Doc, Node, NsRef, XML_NAMESPACE};
use std::ffi::CStr;
use std::os::raw::c_int;
use std::ptr::null_mut;

/// An allocation failed.
#[derive(Debug)]
pub(crate) struct OutOfMemory;

/// `libxml2`'s `doc->properties` for a document it parsed without validation: well-formed,
/// namespace-valid and (as libxml2 sets it when it did not validate) DTD-valid.
const DOC_PROPERTIES: c_int = 1 | 2 | 8;

/// `XML_CHAR_ENCODING_UTF8`, libxml2's `doc->charset` for every parsed document.
const CHARSET_UTF8: c_int = 1;

/// A zeroed `T`, or null. Zero is a valid value of every libxml2 struct here: null pointers and
/// zero integers.
fn zeroed<T>() -> *mut T {
    // SAFETY: `calloc` has no preconditions; it returns null or a zeroed block of the size of `T`,
    // aligned for any type.
    unsafe { libc::calloc(1, size_of::<T>()) }.cast()
}

/// A `malloc`ed, NUL-terminated copy of `s`, failing on null.
fn c_str_or(s: &str) -> Result<*mut xmlChar, OutOfMemory> {
    c_bytes_or(s.as_bytes())
}

/// A `malloc`ed, NUL-terminated copy of `b`, which holds no NUL, failing on null. The caller's
/// URL is copied this way, byte for byte, whatever its encoding.
fn c_bytes_or(b: &[u8]) -> Result<*mut xmlChar, OutOfMemory> {
    // SAFETY: `malloc` has no preconditions.
    let p: *mut u8 = unsafe { libc::malloc(b.len() + 1) }.cast();
    if p.is_null() {
        return Err(OutOfMemory);
    }
    // SAFETY: `p` is a fresh block of `b.len() + 1` bytes, which does not overlap `b`.
    unsafe {
        std::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len());
        p.add(b.len()).write(0);
    }
    Ok(p)
}

/// Where children are appended.
#[derive(Clone, Copy)]
enum Parent {
    Doc(*mut xmlDoc),
    Node(*mut xmlNode),
}

impl Parent {
    fn as_node(self) -> *mut xmlNode {
        match self {
            Parent::Doc(d) => d.cast(),
            Parent::Node(n) => n,
        }
    }
}

/// Appends `child` to `parent`'s children.
///
/// # Safety
/// `parent` and `child` are valid, `child` is not linked anywhere, and `doc` is the document.
unsafe fn append(parent: Parent, child: *mut xmlNode, doc: *mut xmlDoc) {
    // SAFETY: the caller's contract: every pointer here is a valid struct of the document.
    unsafe {
        let (first, last) = match parent {
            Parent::Doc(d) => (&raw mut (*d).children, &raw mut (*d).last),
            Parent::Node(n) => (&raw mut (*n).children, &raw mut (*n).last),
        };
        (*child).parent = parent.as_node();
        (*child).doc = doc;
        if (*last).is_null() {
            *first = child;
        } else {
            (**last).next = child;
            (*child).prev = *last;
        }
        *last = child;
    }
}

/// A new node of `type_`, appended to `parent`, with `name` and `content`.
///
/// # Safety
/// As for [`append`].
unsafe fn new_node(
    parent: Parent,
    doc: *mut xmlDoc,
    type_: xmlElementType,
    name: &str,
    content: Option<&str>,
) -> Result<*mut xmlNode, OutOfMemory> {
    let n: *mut xmlNode = zeroed();
    if n.is_null() {
        return Err(OutOfMemory);
    }
    // SAFETY: `n` is a fresh, zeroed node; the caller's contract covers `parent` and `doc`.
    unsafe {
        (*n).type_ = type_;
        append(parent, n, doc);
        (*n).name = c_str_or(name)?;
        if let Some(c) = content {
            (*n).content = c_str_or(c)?;
        }
    }
    Ok(n)
}

/// An element being filled: its node, its remaining children, and its `xmlNs` declarations.
struct Frame {
    node: Parent,
    children: std::vec::IntoIter<Node>,
    ns_defs: Vec<*mut xmlNs>,
}

/// The C document of `t`, or `OutOfMemory` after an allocation failure, with nothing left
/// allocated. `options` is recorded in `parseFlags`, as libxml2 does.
pub(crate) fn doc_to_c(
    t: Doc,
    url: Option<&CStr>,
    options: c_int,
) -> Result<*mut xmlDoc, OutOfMemory> {
    let doc: *mut xmlDoc = zeroed();
    if doc.is_null() {
        return Err(OutOfMemory);
    }
    let r = fill(doc, t, url, options);
    if r.is_err() {
        // SAFETY: `doc` and everything linked into it were allocated here, and nothing else
        // holds them.
        unsafe { xmlFreeDoc(doc) };
    }
    r.map(|()| doc)
}

fn fill(
    doc: *mut xmlDoc,
    mut t: Doc,
    url: Option<&CStr>,
    options: c_int,
) -> Result<(), OutOfMemory> {
    // SAFETY: `doc` is a fresh, zeroed document; every pointer stored in it below is fresh.
    unsafe {
        (*doc).type_ = XML_DOCUMENT_NODE;
        (*doc).doc = doc;
        (*doc).compression = -1;
        (*doc).standalone = t.standalone;
        (*doc).charset = CHARSET_UTF8;
        (*doc).parseFlags = options;
        (*doc).properties = DOC_PROPERTIES;
        (*doc).version = c_str_or(&t.version)?;
        if let Some(e) = &t.encoding {
            (*doc).encoding = c_str_or(e)?;
        }
        if let Some(u) = url {
            (*doc).URL = c_bytes_or(u.to_bytes())?;
        }
        if t.uses_xml_ns {
            let ns: *mut xmlNs = zeroed();
            if ns.is_null() {
                return Err(OutOfMemory);
            }
            (*doc).oldNs = ns;
            (*ns).type_ = XML_LOCAL_NAMESPACE;
            (*ns).href = c_str_or(XML_NAMESPACE)?;
            (*ns).prefix = c_str_or("xml")?;
        }
    }
    let mut stack = vec![Frame {
        node: Parent::Doc(doc),
        children: std::mem::take(&mut t.children).into_iter(),
        ns_defs: Vec::new(),
    }];
    while let Some(top) = stack.last_mut() {
        let Some(n) = top.children.next() else {
            stack.pop();
            continue;
        };
        let parent = top.node;
        // SAFETY: `parent` is a node of `doc` (or `doc`), and each node is new.
        unsafe {
            match n {
                Node::Text(s) => {
                    new_node(parent, doc, XML_TEXT_NODE, "text", Some(&s))?;
                }
                Node::Comment(s) => {
                    new_node(parent, doc, XML_COMMENT_NODE, "comment", Some(&s))?;
                }
                Node::Pi(target, data) => {
                    new_node(parent, doc, XML_PI_NODE, &target, data.as_deref())?;
                }
                Node::Element(e) => {
                    let frame = element(parent, doc, e, &stack)?;
                    stack.push(frame);
                }
            }
        }
    }
    Ok(())
}

/// The `xmlNs` a reference names, from the element's own declarations (`own`) and its
/// ancestors' (`stack`, outermost first).
fn resolve(r: Option<NsRef>, doc: *mut xmlDoc, own: &[*mut xmlNs], stack: &[Frame]) -> *mut xmlNs {
    match r {
        None => null_mut(),
        // SAFETY: `doc` is valid; its `oldNs` was made when the tree said it uses the `xml` prefix.
        Some(NsRef::Xml) => unsafe { (*doc).oldNs },
        Some(NsRef::Decl { up: 0, index }) => own.get(index).copied().unwrap_or(null_mut()),
        Some(NsRef::Decl { up, index }) => stack
            .len()
            .checked_sub(up)
            .and_then(|i| stack.get(i))
            .and_then(|f| f.ns_defs.get(index).copied())
            .unwrap_or(null_mut()),
    }
}

/// An element node appended to `parent`, with its namespace declarations, namespace and
/// attributes; its frame, for its children.
///
/// # Safety
/// As for [`append`]; `stack` holds the frames of `parent` and its ancestors.
unsafe fn element(
    parent: Parent,
    doc: *mut xmlDoc,
    mut e: tree::Element,
    stack: &[Frame],
) -> Result<Frame, OutOfMemory> {
    // SAFETY: the caller's contract.
    let n = unsafe { new_node(parent, doc, XML_ELEMENT_NODE, &e.name, None)? };
    let mut own: Vec<*mut xmlNs> = Vec::with_capacity(e.ns_defs.len());
    for d in &e.ns_defs {
        let ns: *mut xmlNs = zeroed();
        if ns.is_null() {
            return Err(OutOfMemory);
        }
        // SAFETY: `n` is the new element; `ns` is fresh and linked at the end of its `nsDef`.
        unsafe {
            match own.last() {
                Some(&prev) => (*prev).next = ns,
                None => (*n).nsDef = ns,
            }
            (*ns).type_ = XML_LOCAL_NAMESPACE;
            (*ns).href = c_str_or(&d.href)?;
            if let Some(p) = &d.prefix {
                (*ns).prefix = c_str_or(p)?;
            }
        }
        own.push(ns);
    }
    // The innermost ancestor is the last frame; `up` counts from the element itself.
    // SAFETY: `n` is the new element.
    unsafe { (*n).ns = resolve(e.ns, doc, &own, stack) };
    let mut last: *mut xmlAttr = null_mut();
    for a in &e.attributes {
        let at: *mut xmlAttr = zeroed();
        if at.is_null() {
            return Err(OutOfMemory);
        }
        // SAFETY: `n` is the new element; `at` is fresh and linked at the end of its properties.
        unsafe {
            (*at).type_ = XML_ATTRIBUTE_NODE;
            (*at).parent = n;
            (*at).doc = doc;
            if last.is_null() {
                (*n).properties = at;
            } else {
                (*last).next = at;
                (*at).prev = last;
            }
            last = at;
            (*at).name = c_str_or(&a.name)?;
            (*at).ns = resolve(a.ns, doc, &own, stack);
            let text: *mut xmlNode = zeroed();
            if text.is_null() {
                return Err(OutOfMemory);
            }
            (*text).type_ = XML_TEXT_NODE;
            (*text).parent = at.cast();
            (*text).doc = doc;
            (*at).children = text;
            (*at).last = text;
            (*text).name = c_str_or("text")?;
            (*text).content = c_str_or(&a.value)?;
        }
    }
    Ok(Frame {
        node: Parent::Node(n),
        children: std::mem::take(&mut e.children).into_iter(),
        ns_defs: own,
    })
}
