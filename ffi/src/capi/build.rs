//! The C tree built from the model (decision 0029): the sink of `crate::tree::walk` that
//! allocates libxml2's structs with `malloc` and links them (decision 0023, items 2 and 8). The
//! walk does all of the tree's logic in safe Rust; this sink only allocates, encodes into its
//! allocations and links, with an explicit stack, so a deep document cannot overflow the call
//! stack.
//!
//! Every struct is linked into the document as soon as it is allocated, so when an allocation
//! fails, `xmlFreeDoc` of the partial document frees everything allocated so far.

use super::free::xmlFreeDoc;
use super::libc;
use super::names::{Names, ShimDoc};
use super::types::*;
use crate::tree::{self, Chars, NsDecl, NsRef, Sink, TreeError, XML_NAMESPACE};
use pruvo_spec::interp::docmodel::DocumentX;
use std::ffi::CStr;
use std::os::raw::c_int;
use std::ptr::null_mut;

/// An allocation failed.
#[derive(Debug)]
pub(crate) struct OutOfMemory;

/// Why the C tree was not built: an allocation failed, or the model broke an invariant the walk
/// checks.
#[derive(Debug)]
pub(crate) enum BuildError {
    OutOfMemory,
    Tree(TreeError),
}

impl From<TreeError> for BuildError {
    fn from(e: TreeError) -> BuildError {
        BuildError::Tree(e)
    }
}

impl From<OutOfMemory> for BuildError {
    fn from(_: OutOfMemory) -> BuildError {
        BuildError::OutOfMemory
    }
}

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

/// A `malloc`ed, NUL-terminated UTF-8 encoding of `c`, failing on null. The model's strings hold
/// no NUL (the spec's `Char` excludes it).
pub(super) fn c_chars_or(c: Chars<'_>) -> Result<*mut xmlChar, OutOfMemory> {
    let n = c.utf8_len();
    // SAFETY: `malloc` has no preconditions.
    let p: *mut u8 = unsafe { libc::malloc(n + 1) }.cast();
    if p.is_null() {
        return Err(OutOfMemory);
    }
    // SAFETY: `p` is a fresh block of `n + 1` bytes; its first `n` are zeroed, so initialized,
    // before they are made a slice that nothing else refers to while it lives.
    let out = unsafe {
        std::ptr::write_bytes(p, 0, n);
        std::slice::from_raw_parts_mut(p, n)
    };
    let written = c.encode_into(out);
    // SAFETY: `written <= n`, inside the block; `encode_into` wrote `n` bytes, since `out` is
    // `c.utf8_len()` long, so the string ends at the NUL.
    unsafe { p.add(written).write(0) };
    Ok(p)
}

/// A `malloc`ed, NUL-terminated copy of `b`, which holds no NUL, failing on null. The caller's
/// URL is copied this way, byte for byte, whatever its encoding.
pub(super) fn c_bytes_or(b: &[u8]) -> Result<*mut xmlChar, OutOfMemory> {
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

/// A node's name: a fixed one (`"text"`, `"comment"`) or one of the model's.
#[derive(Clone, Copy)]
enum Name<'a> {
    Fixed(&'static CStr),
    Model(Chars<'a>),
}

/// A new node of `type_`, appended to `parent`, with `name` and `content`.
///
/// # Safety
/// As for [`append`].
unsafe fn new_node(
    names: &mut Names,
    parent: Parent,
    doc: *mut xmlDoc,
    type_: xmlElementType,
    name: Name<'_>,
    content: Option<Chars<'_>>,
) -> Result<*mut xmlNode, OutOfMemory> {
    let n: *mut xmlNode = zeroed();
    if n.is_null() {
        return Err(OutOfMemory);
    }
    // SAFETY: `n` is a fresh, zeroed node; the caller's contract covers `parent` and `doc`.
    unsafe {
        (*n).type_ = type_;
        append(parent, n, doc);
        (*n).name = match name {
            Name::Fixed(s) => names.fixed(s)?,
            Name::Model(c) => names.model(c)?,
        };
        if let Some(c) = content {
            (*n).content = c_chars_or(c)?;
        }
    }
    Ok(n)
}

/// An element open in the walk: its node, its `xmlNs` declarations, and its last attribute.
struct Frame {
    node: *mut xmlNode,
    ns_defs: Vec<*mut xmlNs>,
    last_attr: *mut xmlAttr,
}

/// The sink that builds the C document (decision 0029, item 3).
struct CSink {
    doc: *mut xmlDoc,
    names: Names,
    /// The open elements, outermost first.
    stack: Vec<Frame>,
}

impl CSink {
    /// Where the next child goes: the innermost open element, or the document.
    fn parent(&self) -> Parent {
        match self.stack.last() {
            Some(f) => Parent::Node(f.node),
            None => Parent::Doc(self.doc),
        }
    }

    /// The `xmlNs` a reference names, `up` levels out from the innermost open element.
    fn resolve(&self, r: Option<NsRef>) -> *mut xmlNs {
        match r {
            None => null_mut(),
            // SAFETY: `doc` is valid; the walk made its `oldNs` before the first reference to it.
            Some(NsRef::Xml) => unsafe { (*self.doc).oldNs },
            Some(NsRef::Decl { up, index }) => self
                .stack
                .len()
                .checked_sub(up + 1)
                .and_then(|i| self.stack.get(i))
                .and_then(|f| f.ns_defs.get(index).copied())
                .unwrap_or(null_mut()),
        }
    }
}

impl Sink for CSink {
    type Error = BuildError;

    fn document(
        &mut self,
        version: Chars<'_>,
        encoding: Option<Chars<'_>>,
        standalone: i32,
    ) -> Result<(), BuildError> {
        // SAFETY: `doc` is the valid, zeroed document `doc_to_c` made.
        unsafe {
            (*self.doc).standalone = standalone;
            (*self.doc).version = c_chars_or(version)?;
            if let Some(e) = encoding {
                (*self.doc).encoding = c_chars_or(e)?;
            }
        }
        Ok(())
    }

    fn xml_namespace(&mut self) -> Result<(), BuildError> {
        let ns: *mut xmlNs = zeroed();
        if ns.is_null() {
            return Err(BuildError::OutOfMemory);
        }
        // SAFETY: `doc` is valid and `ns` fresh; the walk calls this once, so `oldNs` was null.
        unsafe {
            (*self.doc).oldNs = ns;
            (*ns).type_ = XML_LOCAL_NAMESPACE;
            (*ns).href = c_str_or(XML_NAMESPACE)?;
            (*ns).prefix = c_str_or("xml")?;
        }
        Ok(())
    }

    fn start_element(
        &mut self,
        name: Chars<'_>,
        ns: Option<NsRef>,
        ns_defs: &[NsDecl<'_>],
        _atts: usize,
    ) -> Result<(), BuildError> {
        // SAFETY: the parent is the document or an open element of it; the node is fresh.
        let n = unsafe {
            let parent = self.parent();
            new_node(
                &mut self.names,
                parent,
                self.doc,
                XML_ELEMENT_NODE,
                Name::Model(name),
                None,
            )?
        };
        let mut own: Vec<*mut xmlNs> = Vec::with_capacity(ns_defs.len());
        for d in ns_defs {
            let x: *mut xmlNs = zeroed();
            if x.is_null() {
                return Err(BuildError::OutOfMemory);
            }
            // SAFETY: `n` is the new element; `x` is fresh and linked at the end of its `nsDef`.
            unsafe {
                match own.last() {
                    Some(&prev) => (*prev).next = x,
                    None => (*n).nsDef = x,
                }
                (*x).type_ = XML_LOCAL_NAMESPACE;
                (*x).href = c_chars_or(d.href)?;
                if let Some(p) = d.prefix {
                    (*x).prefix = c_chars_or(p)?;
                }
            }
            own.push(x);
        }
        self.stack.push(Frame {
            node: n,
            ns_defs: own,
            last_attr: null_mut(),
        });
        // `up` counts from the element itself, now the innermost frame.
        let r = self.resolve(ns);
        // SAFETY: `n` is the new element.
        unsafe { (*n).ns = r };
        Ok(())
    }

    fn attribute(
        &mut self,
        name: Chars<'_>,
        ns: Option<NsRef>,
        value: Chars<'_>,
        _specified: bool,
    ) -> Result<(), BuildError> {
        let r = self.resolve(ns);
        let doc = self.doc;
        let f = self.stack.last_mut().ok_or(TreeError::Unbalanced)?;
        let at: *mut xmlAttr = zeroed();
        if at.is_null() {
            return Err(BuildError::OutOfMemory);
        }
        // SAFETY: `f.node` is the element last started; `at` is fresh and linked at the end of its
        // properties, after `f.last_attr`, the last one linked.
        unsafe {
            (*at).type_ = XML_ATTRIBUTE_NODE;
            (*at).parent = f.node;
            (*at).doc = doc;
            if f.last_attr.is_null() {
                (*f.node).properties = at;
            } else {
                (*f.last_attr).next = at;
                (*at).prev = f.last_attr;
            }
            f.last_attr = at;
            (*at).name = self.names.model(name)?;
            (*at).ns = r;
            let text: *mut xmlNode = zeroed();
            if text.is_null() {
                return Err(BuildError::OutOfMemory);
            }
            (*text).type_ = XML_TEXT_NODE;
            (*text).parent = at.cast();
            (*text).doc = doc;
            (*at).children = text;
            (*at).last = text;
            (*text).name = self.names.fixed(c"text")?;
            (*text).content = c_chars_or(value)?;
        }
        Ok(())
    }

    fn end_element(&mut self) -> Result<(), BuildError> {
        self.stack.pop().ok_or(TreeError::Unbalanced)?;
        Ok(())
    }

    fn text(&mut self, t: Chars<'_>) -> Result<(), BuildError> {
        // SAFETY: the parent is the document or an open element of it; the node is fresh.
        unsafe {
            let parent = self.parent();
            new_node(
                &mut self.names,
                parent,
                self.doc,
                XML_TEXT_NODE,
                Name::Fixed(c"text"),
                Some(t),
            )?
        };
        Ok(())
    }

    fn comment(&mut self, c: Chars<'_>) -> Result<(), BuildError> {
        // SAFETY: as for `text`.
        unsafe {
            let parent = self.parent();
            new_node(
                &mut self.names,
                parent,
                self.doc,
                XML_COMMENT_NODE,
                Name::Fixed(c"comment"),
                Some(c),
            )?
        };
        Ok(())
    }

    fn pi(&mut self, target: Chars<'_>, data: Option<Chars<'_>>) -> Result<(), BuildError> {
        // SAFETY: as for `text`.
        unsafe {
            let parent = self.parent();
            new_node(
                &mut self.names,
                parent,
                self.doc,
                XML_PI_NODE,
                Name::Model(target),
                data,
            )?
        };
        Ok(())
    }
}

/// The C document of the model `d`, keeping defaulted attributes only when `dtdattr`, or why
/// not, with nothing left allocated. `options` is recorded in `parseFlags`, as libxml2 does.
pub(crate) fn doc_to_c(
    d: &DocumentX,
    dtdattr: bool,
    url: Option<&CStr>,
    options: c_int,
) -> Result<*mut xmlDoc, BuildError> {
    let whole: *mut ShimDoc = zeroed();
    if whole.is_null() {
        return Err(BuildError::OutOfMemory);
    }
    // The document is the first field of its `ShimDoc`, so their addresses are the same.
    let doc: *mut xmlDoc = whole.cast();
    let r = fill(doc, d, dtdattr, url, options);
    if r.is_err() {
        // SAFETY: `doc` is the partial document, every struct of it linked.
        unsafe { xmlFreeDoc(doc) };
    }
    r.map(|()| doc)
}

fn fill(
    doc: *mut xmlDoc,
    d: &DocumentX,
    dtdattr: bool,
    url: Option<&CStr>,
    options: c_int,
) -> Result<(), BuildError> {
    // SAFETY: `doc` is the fresh, zeroed document.
    unsafe {
        (*doc).type_ = XML_DOCUMENT_NODE;
        (*doc).doc = doc;
        (*doc).compression = -1;
        (*doc).charset = CHARSET_UTF8;
        (*doc).parseFlags = options;
        (*doc).properties = DOC_PROPERTIES;
        if let Some(u) = url {
            (*doc).URL = c_bytes_or(u.to_bytes())?;
        }
    }
    let mut sink = CSink {
        doc,
        // SAFETY: `doc` is the first field of the `ShimDoc` that `doc_to_c` made, which outlives
        // the sink, and nothing else touches its other fields meanwhile.
        names: unsafe { Names::new(doc.cast(), options & XML_PARSE_NODICT == 0) },
        stack: Vec::new(),
    };
    tree::walk(d, dtdattr, &mut sink)
}
