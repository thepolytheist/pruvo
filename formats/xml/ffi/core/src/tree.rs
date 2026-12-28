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

use pruvo_xml_spec::interp::docmodel::{DocumentX, MiscX, XmlDeclX};
use pruvo_xml_spec::interp::namespaces::{AttributeX, MEventX, NameX};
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

/// A string of the model, its code points checked to be characters, with its UTF-8 length.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Chars<'a> {
    cps: &'a [u32],
    utf8_len: usize,
}

impl<'a> Chars<'a> {
    /// `v` as a string, or the first value in it that is not a Unicode scalar value.
    pub fn new(v: &'a [u32]) -> Result<Chars<'a>, TreeError> {
        // Without a branch per character, so the compiler checks several at a time. Most strings
        // are ASCII: no code point has a bit above the seventh.
        if v.iter().fold(0, |bits, &c| bits | c) < 0x80 {
            return Ok(Chars {
                cps: v,
                utf8_len: v.len(),
            });
        }
        let mut utf8_len = 0;
        for &c in v {
            utf8_len += char::from_u32(c).ok_or(TreeError::NotAChar(c))?.len_utf8();
        }
        Ok(Chars { cps: v, utf8_len })
    }

    /// The code points.
    pub fn code_points(&self) -> &'a [u32] {
        self.cps
    }

    /// The length of the UTF-8 encoding, in bytes.
    pub fn utf8_len(&self) -> usize {
        self.utf8_len
    }

    /// Whether the string is empty.
    pub fn is_empty(&self) -> bool {
        self.cps.is_empty()
    }

    /// Writes the UTF-8 encoding into the start of `out`, as much of it as fits, and returns the
    /// number of bytes written: [`Chars::utf8_len`] when `out` is that long or longer.
    pub fn encode_into(&self, out: &mut [u8]) -> usize {
        if self.utf8_len == self.cps.len() {
            // ASCII: one byte per code point, each below 0x80.
            let n = self.cps.len().min(out.len());
            for (o, &c) in out[..n].iter_mut().zip(self.cps) {
                *o = c as u8;
            }
            return n;
        }
        let mut at = 0;
        for &c in self.cps {
            // Checked in `new`; the replacement character is never written.
            let ch = char::from_u32(c).unwrap_or(char::REPLACEMENT_CHARACTER);
            let n = ch.len_utf8();
            let Some(dst) = out.get_mut(at..at + n) else {
                break;
            };
            ch.encode_utf8(dst);
            at += n;
        }
        at
    }

    /// The string as an owned `String`.
    pub fn to_owned_string(&self) -> String {
        if self.utf8_len == self.cps.len() {
            // ASCII: one byte per code point, each below 0x80.
            let b: Vec<u8> = self.cps.iter().map(|&c| c as u8).collect();
            return String::from_utf8(b).unwrap_or_default();
        }
        let mut s = String::with_capacity(self.utf8_len);
        for &c in self.cps {
            s.push(char::from_u32(c).unwrap_or(char::REPLACEMENT_CHARACTER));
        }
        s
    }

    /// Whether the string is `lit`, which is ASCII.
    fn is(&self, lit: &str) -> bool {
        self.cps.len() == lit.len()
            && self
                .cps
                .iter()
                .zip(lit.bytes())
                .all(|(&c, b)| c == u32::from(b))
    }
}

/// A string from the model's code points.
pub fn chars(v: &[u32]) -> Result<String, TreeError> {
    Ok(Chars::new(v)?.to_owned_string())
}

/// The version libxml2 sets without an XML declaration.
const VERSION_1_0: [u32; 3] = [0x31, 0x2E, 0x30];

/// A namespace declaration as the walk hands it on: `prefix` is `None` for the default
/// namespace; `href` is empty for `xmlns=""`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NsDecl<'a> {
    pub prefix: Option<Chars<'a>>,
    pub href: Chars<'a>,
}

/// What the walk hands on (decision 0029), in document order: the document's values first,
/// then each node. An element's start comes with its namespace declarations, then each of its
/// attributes kept, then its children, then its end. [`Sink::xml_namespace`] comes once, before
/// the first start or attribute that refers to [`NsRef::Xml`]. Every string has been checked to
/// be characters, and the starts and ends balance; a sink's error stops the walk.
pub trait Sink {
    type Error: From<TreeError>;

    /// The XML declaration's version, or `"1.0"` without one; its encoding name; libxml2's
    /// `standalone`: `1` yes, `0` no, `-2` a declaration without it, `-1` none.
    fn document(
        &mut self,
        version: Chars<'_>,
        encoding: Option<Chars<'_>>,
        standalone: i32,
    ) -> Result<(), Self::Error>;
    /// The first use of the document's `xml` namespace.
    fn xml_namespace(&mut self) -> Result<(), Self::Error>;
    /// An element's start: its local name, the `xmlNs` it refers to, its namespace declarations,
    /// and at most how many attributes follow.
    fn start_element(
        &mut self,
        name: Chars<'_>,
        ns: Option<NsRef>,
        ns_defs: &[NsDecl<'_>],
        atts: usize,
    ) -> Result<(), Self::Error>;
    /// An attribute of the element last started.
    fn attribute(
        &mut self,
        name: Chars<'_>,
        ns: Option<NsRef>,
        value: Chars<'_>,
        specified: bool,
    ) -> Result<(), Self::Error>;
    /// The end of the element last started and not yet ended.
    fn end_element(&mut self) -> Result<(), Self::Error>;
    /// A text node.
    fn text(&mut self, t: Chars<'_>) -> Result<(), Self::Error>;
    /// A comment.
    fn comment(&mut self, c: Chars<'_>) -> Result<(), Self::Error>;
    /// A processing instruction: its target and its data, `None` when the data is empty.
    fn pi(&mut self, target: Chars<'_>, data: Option<Chars<'_>>) -> Result<(), Self::Error>;
}

/// Walks a document, keeping defaulted attributes only when `dtdattr` (`XML_PARSE_DTDATTR`),
/// and hands each node to `sink` (decision 0029). The checks and the order are
/// [`build`]'s: they are the same walk.
pub fn walk<S: Sink>(d: &DocumentX, dtdattr: bool, sink: &mut S) -> Result<(), S::Error> {
    match &d.xml_declaration {
        Some(XmlDeclX {
            version,
            encoding,
            standalone,
        }) => {
            let v = Chars::new(version)?;
            let e = encoding.as_deref().map(Chars::new).transpose()?;
            let st = match standalone {
                Some(true) => 1,
                Some(false) => 0,
                None => -2,
            };
            sink.document(v, e, st)?;
        }
        None => sink.document(Chars::new(&VERSION_1_0)?, None, -1)?,
    }
    let mut uses_xml = false;
    for m in &d.misc_before {
        walk_misc(m, sink)?;
    }
    walk_element(&d.root, dtdattr, &mut uses_xml, sink)?;
    for m in &d.misc_after {
        walk_misc(m, sink)?;
    }
    Ok(())
}

fn walk_misc<S: Sink>(m: &MiscX, sink: &mut S) -> Result<(), S::Error> {
    match m {
        MiscX::Comment(c) => sink.comment(Chars::new(c)?),
        MiscX::Pi(t, d) => walk_pi(t, d, sink),
    }
}

fn walk_pi<S: Sink>(target: &[u32], data: &[u32], sink: &mut S) -> Result<(), S::Error> {
    let (target, data) = pi_parts(target, data)?;
    sink.pi(target, data)
}

/// A PI's target and data, `None` when the data is empty: the data checked first, then the target.
fn pi_parts<'a>(
    target: &'a [u32],
    data: &'a [u32],
) -> Result<(Chars<'a>, Option<Chars<'a>>), TreeError> {
    let data = if data.is_empty() {
        None
    } else {
        Some(Chars::new(data)?)
    };
    Ok((Chars::new(target)?, data))
}

/// A prefix as the scope keys it: its code points, `None` for the default namespace.
type Prefix<'a> = Option<&'a [u32]>;

/// A declaration in scope: the depth of the element that makes it, and its index among that
/// element's own.
type At = (usize, usize);

/// How many declarations in scope are searched one by one.
const FEW: usize = 16;

/// The namespace declarations in scope. Documents seldom have more than a few at once, and then
/// the innermost of a prefix is found by looking at each, faster than by hashing. From the first
/// time there are more than [`FEW`], a map gives it in one step, so no document makes a lookup slow.
#[derive(Default)]
struct Scope<'a> {
    /// Every declaration in scope, innermost last.
    all: Vec<(Prefix<'a>, At)>,
    /// For each prefix, its declarations in scope, innermost last.
    map: Option<HashMap<Prefix<'a>, Vec<At>>>,
}

impl<'a> Scope<'a> {
    fn push(&mut self, k: Prefix<'a>, at: At) {
        self.all.push((k, at));
        if let Some(m) = &mut self.map {
            m.entry(k).or_default().push(at);
        } else if self.all.len() > FEW {
            let mut m: HashMap<Prefix<'a>, Vec<At>> = HashMap::new();
            for &(k, at) in &self.all {
                m.entry(k).or_default().push(at);
            }
            self.map = Some(m);
        }
    }

    /// Takes the innermost declaration out of scope.
    fn pop(&mut self) {
        if let Some((k, _)) = self.all.pop()
            && let Some(v) = self.map.as_mut().and_then(|m| m.get_mut(&k))
        {
            v.pop();
        }
    }

    /// The innermost declaration of `k`.
    fn get(&self, k: Prefix<'_>) -> Option<At> {
        match &self.map {
            Some(m) => m.get(&k)?.last().copied(),
            None => self.all.iter().rev().find(|(p, _)| *p == k).map(|d| d.1),
        }
    }
}

/// The events of the document element: a balanced run, walked with an explicit stack of
/// declarations, so a deep document cannot overflow the call stack.
fn walk_element<S: Sink>(
    evs: &[MEventX],
    dtdattr: bool,
    uses_xml: &mut bool,
    sink: &mut S,
) -> Result<(), S::Error> {
    let mut scope = Scope::default();
    // For each open element, how many declarations it has in `scope`.
    let mut open: Vec<usize> = Vec::new();
    let mut defs: Vec<NsDecl<'_>> = Vec::new();
    let mut done = false;
    for e in evs {
        if done {
            return Err(TreeError::Unbalanced.into());
        }
        match e {
            MEventX::Start(name, atts, decls, _in_scope) => {
                defs.clear();
                let depth = open.len();
                for a in decls {
                    if let Some((k, d)) = ns_decl(a)? {
                        let index = defs.len();
                        scope.push(k, (depth, index));
                        defs.push(d);
                    }
                }
                open.push(defs.len());
                let local = Chars::new(&name.local)?;
                let ns = ns_ref(name, true, &scope, depth, uses_xml, sink)?;
                sink.start_element(local, ns, &defs, atts.len())?;
                for a in atts.iter().filter(|a| dtdattr || a.specified) {
                    let ns = ns_ref(&a.name, false, &scope, depth, uses_xml, sink)?;
                    sink.attribute(
                        Chars::new(&a.name.local)?,
                        ns,
                        Chars::new(&a.value)?,
                        a.specified,
                    )?;
                }
            }
            MEventX::End => {
                let n = open.pop().ok_or(TreeError::Unbalanced)?;
                for _ in 0..n {
                    scope.pop();
                }
                sink.end_element()?;
                done = open.is_empty();
            }
            MEventX::Text(t) => {
                in_element(&open)?;
                sink.text(Chars::new(t)?)?;
            }
            MEventX::Comment(c) => {
                in_element(&open)?;
                sink.comment(Chars::new(c)?)?;
            }
            MEventX::Pi(t, d) => {
                // The PI's strings are checked before its place, as the builder before the walk
                // did.
                let (target, data) = pi_parts(t, d)?;
                in_element(&open)?;
                sink.pi(target, data)?;
            }
        }
    }
    if done {
        Ok(())
    } else {
        Err(TreeError::Unbalanced.into())
    }
}

/// A text, comment or PI of the document element is inside an element.
fn in_element(open: &[usize]) -> Result<(), TreeError> {
    if open.is_empty() {
        Err(TreeError::Unbalanced)
    } else {
        Ok(())
    }
}

/// The declaration a namespace attribute makes, with its scope key, or `None` for one of the
/// `xml` prefix, which libxml2 leaves out of `nsDef`.
fn ns_decl(a: &AttributeX) -> Result<Option<(Prefix<'_>, NsDecl<'_>)>, TreeError> {
    let local = Chars::new(&a.name.local)?;
    let pre = a.name.prefix.as_deref().map(Chars::new).transpose()?;
    let prefix = match pre {
        None if local.is("xmlns") => None,
        Some(p) if p.is("xmlns") => Some(local),
        _ => return Err(TreeError::BadDeclaration),
    };
    if prefix.is_some_and(|p| p.is("xml")) {
        return Ok(None);
    }
    let k = prefix.map(|p| p.code_points());
    Ok(Some((
        k,
        NsDecl {
            prefix,
            href: Chars::new(&a.value)?,
        },
    )))
}

/// The `xmlNs` a name of the element at `depth` refers to. An element in a default namespace
/// refers to the innermost default declaration; an unprefixed attribute never has one.
fn ns_ref<S: Sink>(
    n: &NameX,
    is_element: bool,
    scope: &Scope<'_>,
    depth: usize,
    uses_xml: &mut bool,
    sink: &mut S,
) -> Result<Option<NsRef>, S::Error> {
    let prefix = n.prefix.as_deref().map(Chars::new).transpose()?;
    if n.namespace.is_none() || (prefix.is_none() && !is_element) {
        return Ok(None);
    }
    if prefix.is_some_and(|p| p.is("xml")) {
        if !*uses_xml {
            *uses_xml = true;
            sink.xml_namespace()?;
        }
        return Ok(Some(NsRef::Xml));
    }
    match scope.get(prefix.map(|p| p.code_points())) {
        Some((at, index)) => Ok(Some(NsRef::Decl {
            up: depth - at,
            index,
        })),
        None => Err(TreeError::Undeclared.into()),
    }
}

/// The sink that builds the owned tree.
#[derive(Default)]
struct TreeSink {
    doc: Option<Doc>,
    stack: Vec<Element>,
}

impl TreeSink {
    fn doc(&mut self) -> Result<&mut Doc, TreeError> {
        self.doc.as_mut().ok_or(TreeError::Unbalanced)
    }

    /// Appends `n` to the open element, or to the document outside the document element.
    fn push(&mut self, n: Node) -> Result<(), TreeError> {
        match self.stack.last_mut() {
            Some(e) => e.children.push(n),
            None => self.doc()?.children.push(n),
        }
        Ok(())
    }
}

impl Sink for TreeSink {
    type Error = TreeError;

    fn document(
        &mut self,
        version: Chars<'_>,
        encoding: Option<Chars<'_>>,
        standalone: i32,
    ) -> Result<(), TreeError> {
        self.doc = Some(Doc {
            version: version.to_owned_string(),
            encoding: encoding.map(|e| e.to_owned_string()),
            standalone,
            uses_xml_ns: false,
            children: Vec::new(),
        });
        Ok(())
    }

    fn xml_namespace(&mut self) -> Result<(), TreeError> {
        self.doc()?.uses_xml_ns = true;
        Ok(())
    }

    fn start_element(
        &mut self,
        name: Chars<'_>,
        ns: Option<NsRef>,
        ns_defs: &[NsDecl<'_>],
        atts: usize,
    ) -> Result<(), TreeError> {
        self.stack.push(Element {
            name: name.to_owned_string(),
            ns,
            ns_defs: ns_defs
                .iter()
                .map(|d| NsDef {
                    prefix: d.prefix.map(|p| p.to_owned_string()),
                    href: d.href.to_owned_string(),
                })
                .collect(),
            attributes: Vec::with_capacity(atts),
            children: Vec::new(),
        });
        Ok(())
    }

    fn attribute(
        &mut self,
        name: Chars<'_>,
        ns: Option<NsRef>,
        value: Chars<'_>,
        specified: bool,
    ) -> Result<(), TreeError> {
        let e = self.stack.last_mut().ok_or(TreeError::Unbalanced)?;
        e.attributes.push(Attr {
            name: name.to_owned_string(),
            ns,
            value: value.to_owned_string(),
            specified,
        });
        Ok(())
    }

    fn end_element(&mut self) -> Result<(), TreeError> {
        let e = self.stack.pop().ok_or(TreeError::Unbalanced)?;
        self.push(Node::Element(e))
    }

    fn text(&mut self, t: Chars<'_>) -> Result<(), TreeError> {
        self.push(Node::Text(t.to_owned_string()))
    }

    fn comment(&mut self, c: Chars<'_>) -> Result<(), TreeError> {
        self.push(Node::Comment(c.to_owned_string()))
    }

    fn pi(&mut self, target: Chars<'_>, data: Option<Chars<'_>>) -> Result<(), TreeError> {
        self.push(Node::Pi(
            target.to_owned_string(),
            data.map(|d| d.to_owned_string()),
        ))
    }
}

/// The tree of a document, keeping defaulted attributes only when `dtdattr`
/// (`XML_PARSE_DTDATTR`): [`walk`] with a sink that builds it.
pub fn build(d: &DocumentX, dtdattr: bool) -> Result<Doc, TreeError> {
    let mut s = TreeSink::default();
    walk(d, dtdattr, &mut s)?;
    if !s.stack.is_empty() {
        return Err(TreeError::Unbalanced);
    }
    s.doc.ok_or(TreeError::Unbalanced)
}

#[cfg(test)]
mod tests;
