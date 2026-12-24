//! The tree the C functions return, built in safe Rust from the verified parser's model
//! (decision 0023, items 2, 3 and 9). `capi` copies it into libxml2's structs; nothing here
//! touches C memory.
//!
//! The mapping, as the pinned libxml2 builds its tree with `XML_PARSE_NOENT | XML_PARSE_NOCDATA`:
//!
//! - The document's children are the comments and PIs before the document element, the document
//!   element, and those after it. There is no DTD node (item 3).
//! - An element's name is its local name. Its namespace declarations, specified then defaulted
//!   as the model lists them, are its `ns_defs`: libxml2 applies a defaulted declaration with or
//!   without `XML_PARSE_DTDATTR`, and leaves out a declaration of the `xml` prefix.
//! - An element or attribute with a prefix, or an element in a default namespace, refers to the
//!   innermost declaration of its prefix ([`NsRef::Decl`]), or to the document's one `xml`
//!   namespace ([`NsRef::Xml`]). An unprefixed attribute, or an element in no namespace, has none.
//! - Defaulted attributes are kept only with `XML_PARSE_DTDATTR`, after the specified ones.

use pruvo_spec::interp::docmodel::{DocumentX, MiscX, XmlDeclX};
use pruvo_spec::interp::namespaces::{AttributeX, MEventX, NameX};
use std::collections::HashMap;
use std::fmt;

/// The namespace name of the `xml` prefix (Namespaces in XML 1.0, §3).
pub const XML_NAMESPACE: &str = "http://www.w3.org/XML/1998/namespace";

/// A document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Doc {
    /// The XML declaration's version, or `"1.0"` without one.
    pub version: String,
    /// The XML declaration's encoding name, if it has one.
    pub encoding: Option<String>,
    /// libxml2's `standalone`: `1` yes, `0` no, `-2` a declaration without it, `-1` none.
    pub standalone: i32,
    /// Whether some element or attribute refers to [`NsRef::Xml`], so the document needs its
    /// `oldNs`.
    pub uses_xml_ns: bool,
    /// The children: comments and PIs, the document element, comments and PIs.
    pub children: Vec<Node>,
}

/// A node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Node {
    Element(Element),
    Text(String),
    Comment(String),
    /// A processing instruction: its target and its data, `None` when the data is empty.
    Pi(String, Option<String>),
}

/// An element.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Element {
    pub name: String,
    pub ns: Option<NsRef>,
    pub ns_defs: Vec<NsDef>,
    pub attributes: Vec<Attr>,
    pub children: Vec<Node>,
}

/// Dropping takes the descendants apart with an explicit stack, so dropping a deep tree cannot
/// overflow the call stack.
impl Drop for Element {
    fn drop(&mut self) {
        let mut stack: Vec<Node> = std::mem::take(&mut self.children);
        while let Some(n) = stack.pop() {
            if let Node::Element(mut e) = n {
                stack.append(&mut e.children);
            }
        }
    }
}

/// A namespace declaration: `prefix` is `None` for the default namespace; `href` is empty for
/// `xmlns=""`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NsDef {
    pub prefix: Option<String>,
    pub href: String,
}

/// The `xmlNs` a name refers to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NsRef {
    /// The document's `xml` namespace (`oldNs`).
    Xml,
    /// `ns_defs[index]` of the element `up` levels above the one that holds the name (`0`: that
    /// element itself).
    Decl { up: usize, index: usize },
}

/// An attribute.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Attr {
    pub name: String,
    pub ns: Option<NsRef>,
    pub value: String,
    /// Whether the start tag specifies it, rather than a DTD default supplying it. Defaulted
    /// attributes come after the specified ones; libxml2's SAX2 interface counts them as
    /// `nb_defaulted` (decision 0024).
    pub specified: bool,
}

/// Why a model could not be turned into a tree. Every case is a broken invariant of the
/// verified parser's output, never a property of the input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TreeError {
    /// A string holds a value that is not a Unicode scalar value.
    NotAChar(u32),
    /// The document element's events are not one balanced element.
    Unbalanced,
    /// A prefixed name, or a name in a default namespace, has no declaration in scope.
    Undeclared,
    /// A namespace declaration whose name is not `xmlns` or `xmlns:p`.
    BadDeclaration,
}

impl fmt::Display for TreeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TreeError::NotAChar(c) => write!(f, "{c:#x} is not a character"),
            TreeError::Unbalanced => write!(f, "the document element's events are unbalanced"),
            TreeError::Undeclared => write!(f, "a name's namespace has no declaration in scope"),
            TreeError::BadDeclaration => write!(f, "a namespace declaration has a bad name"),
        }
    }
}

impl std::error::Error for TreeError {}

/// A string from the model's code points.
pub fn chars(v: &[u32]) -> Result<String, TreeError> {
    // Sized up front: most text is ASCII, one byte per code point.
    let mut s = String::with_capacity(v.len());
    for &c in v {
        s.push(char::from_u32(c).ok_or(TreeError::NotAChar(c))?);
    }
    Ok(s)
}

fn opt_chars(v: &Option<Vec<u32>>) -> Result<Option<String>, TreeError> {
    v.as_deref().map(chars).transpose()
}

/// The tree of a document, keeping defaulted attributes only when `dtdattr`
/// (`XML_PARSE_DTDATTR`).
pub fn build(d: &DocumentX, dtdattr: bool) -> Result<Doc, TreeError> {
    let (version, encoding, standalone) = match &d.xml_declaration {
        Some(XmlDeclX {
            version,
            encoding,
            standalone,
        }) => (
            chars(version)?,
            opt_chars(encoding)?,
            match standalone {
                Some(true) => 1,
                Some(false) => 0,
                None => -2,
            },
        ),
        None => ("1.0".to_string(), None, -1),
    };
    let mut uses_xml_ns = false;
    let mut children = Vec::with_capacity(d.misc_before.len() + 1 + d.misc_after.len());
    for m in &d.misc_before {
        children.push(misc(m)?);
    }
    children.push(Node::Element(element(&d.root, dtdattr, &mut uses_xml_ns)?));
    for m in &d.misc_after {
        children.push(misc(m)?);
    }
    Ok(Doc {
        version,
        encoding,
        standalone,
        uses_xml_ns,
        children,
    })
}

fn misc(m: &MiscX) -> Result<Node, TreeError> {
    match m {
        MiscX::Comment(c) => Ok(Node::Comment(chars(c)?)),
        MiscX::Pi(t, d) => pi(t, d),
    }
}

fn pi(target: &[u32], data: &[u32]) -> Result<Node, TreeError> {
    let data = if data.is_empty() {
        None
    } else {
        Some(chars(data)?)
    };
    Ok(Node::Pi(chars(target)?, data))
}

/// The element of a balanced run of events, built with an explicit stack, so a deep document
/// cannot overflow the call stack.
fn element(evs: &[MEventX], dtdattr: bool, uses_xml: &mut bool) -> Result<Element, TreeError> {
    let mut stack: Vec<Element> = Vec::new();
    let mut scope = Scope::default();
    let mut done: Option<Element> = None;
    for e in evs {
        if done.is_some() {
            return Err(TreeError::Unbalanced);
        }
        match e {
            MEventX::Start(name, atts, decls, _in_scope) => {
                let ns_defs = decls
                    .iter()
                    .filter_map(|a| ns_def(a).transpose())
                    .collect::<Result<Vec<_>, _>>()?;
                let mut el = Element {
                    name: chars(&name.local)?,
                    ns: None,
                    ns_defs,
                    attributes: Vec::with_capacity(atts.len()),
                    children: Vec::new(),
                };
                let depth = stack.len();
                scope.open(&el.ns_defs, depth);
                el.ns = ns_ref(name, true, &scope, depth, uses_xml)?;
                for a in atts.iter().filter(|a| dtdattr || a.specified) {
                    let ns = ns_ref(&a.name, false, &scope, depth, uses_xml)?;
                    el.attributes.push(Attr {
                        name: chars(&a.name.local)?,
                        ns,
                        value: chars(&a.value)?,
                        specified: a.specified,
                    });
                }
                stack.push(el);
            }
            MEventX::End => {
                let el = stack.pop().ok_or(TreeError::Unbalanced)?;
                scope.close(&el.ns_defs);
                match stack.last_mut() {
                    Some(parent) => parent.children.push(Node::Element(el)),
                    None => done = Some(el),
                }
            }
            MEventX::Text(t) => top(&mut stack)?.children.push(Node::Text(chars(t)?)),
            MEventX::Comment(c) => top(&mut stack)?.children.push(Node::Comment(chars(c)?)),
            MEventX::Pi(t, d) => {
                let n = pi(t, d)?;
                top(&mut stack)?.children.push(n)
            }
        }
    }
    done.ok_or(TreeError::Unbalanced)
}

fn top(stack: &mut [Element]) -> Result<&mut Element, TreeError> {
    stack.last_mut().ok_or(TreeError::Unbalanced)
}

/// The declaration a namespace attribute makes, or `None` for one of the `xml` prefix, which
/// libxml2 leaves out of `nsDef`.
fn ns_def(a: &AttributeX) -> Result<Option<NsDef>, TreeError> {
    let local = chars(&a.name.local)?;
    let prefix = match opt_chars(&a.name.prefix)?.as_deref() {
        None if local == "xmlns" => None,
        Some("xmlns") => Some(local),
        _ => return Err(TreeError::BadDeclaration),
    };
    if prefix.as_deref() == Some("xml") {
        return Ok(None);
    }
    Ok(Some(NsDef {
        prefix,
        href: chars(&a.value)?,
    }))
}

/// The namespace declarations in scope: for each prefix, the elements that declare it, innermost
/// last, each as its depth and the declaration's index in its `ns_defs`. A lookup is one step, so
/// a deep document's names cost no more than its shallow ones.
#[derive(Default)]
struct Scope {
    by_prefix: HashMap<Option<String>, Vec<(usize, usize)>>,
}

impl Scope {
    /// The declarations of the element at `depth`.
    fn open(&mut self, defs: &[NsDef], depth: usize) {
        for (index, d) in defs.iter().enumerate() {
            self.by_prefix
                .entry(d.prefix.clone())
                .or_default()
                .push((depth, index));
        }
    }

    /// The end of the element whose declarations are `defs`: each prefix's innermost binding is
    /// the one it shadowed again.
    fn close(&mut self, defs: &[NsDef]) {
        for d in defs {
            if let Some(v) = self.by_prefix.get_mut(&d.prefix) {
                v.pop();
            }
        }
    }
}

/// The `xmlNs` a name of the element at `depth` refers to. An element in a default namespace
/// refers to the innermost default declaration; an unprefixed attribute never has one.
fn ns_ref(
    n: &NameX,
    is_element: bool,
    scope: &Scope,
    depth: usize,
    uses_xml: &mut bool,
) -> Result<Option<NsRef>, TreeError> {
    let prefix = opt_chars(&n.prefix)?;
    if n.namespace.is_none() || (prefix.is_none() && !is_element) {
        return Ok(None);
    }
    if prefix.as_deref() == Some("xml") {
        *uses_xml = true;
        return Ok(Some(NsRef::Xml));
    }
    match scope.by_prefix.get(&prefix).and_then(|v| v.last()) {
        Some(&(at, index)) => Ok(Some(NsRef::Decl {
            up: depth - at,
            index,
        })),
        None => Err(TreeError::Undeclared),
    }
}
