//! The SAX2 events a document is replayed as (decision 0024, item 3), worked out in safe Rust
//! from the tree of `pruvo_xml_ffi_core::tree`: every name, prefix and namespace name as a C string,
//! each element's namespace declarations and attributes in order, and the declaration each
//! element and attribute name refers to, so that the element handlers of `sys` can point the
//! node at its `xmlNs` without a search.

use pruvo_xml_ffi_core::tree::{Doc, Element, Node, NsDef, NsRef, XML_NAMESPACE};
use std::ffi::CString;
use std::fmt;

/// What a document is replayed as.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    /// The XML declaration's version; `None` without a declaration, where libxml2 leaves the
    /// context's `version` null.
    pub version: Option<CString>,
    /// The XML declaration's encoding name, if it has one.
    pub encoding: Option<CString>,
    /// libxml2's `standalone`: `1` yes, `0` no, `-2` a declaration without it, `-1` none.
    pub standalone: i32,
    /// The events between `startDocument` and `endDocument`, in document order.
    pub events: Vec<Event>,
}

/// One SAX2 call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Event {
    /// `startElementNs`.
    Start(Start),
    /// `endElementNs`, with the same names as its start.
    End(QName),
    /// `characters`: UTF-8, never empty.
    Text(Vec<u8>),
    /// `comment`.
    Comment(CString),
    /// `processingInstruction`: the target, and the data or `None` when it is empty.
    Pi(CString, Option<CString>),
}

/// A name as `startElementNs` passes it: the local name, the prefix, and the namespace name,
/// with the declaration the name refers to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QName {
    pub local: CString,
    pub prefix: Option<CString>,
    pub uri: Option<CString>,
    /// The `xmlNs` the node points at: the document's `xml` namespace, or a declaration counted
    /// from the element that holds the name (`up` 0) towards the document element.
    pub ns: Option<NsRef>,
}

/// The arguments of one `startElementNs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Start {
    pub name: QName,
    /// The element's namespace declarations: the prefix (`None` for the default namespace) and
    /// the namespace name, in order.
    pub decls: Vec<(Option<CString>, CString)>,
    /// The attributes: specified ones first, then defaulted ones.
    pub attrs: Vec<Attribute>,
    /// How many of `attrs`, at the end, are defaulted.
    pub nb_defaulted: usize,
}

/// One attribute of a start tag.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Attribute {
    pub name: QName,
    pub value: CString,
    pub specified: bool,
}

/// Why a tree could not be planned. Both cases are broken invariants of the tree, never a
/// property of the input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlanError {
    /// A string holds a NUL, which the spec's `Char` excludes.
    Nul,
    /// A name refers to a declaration that is not in scope.
    BadRef,
}

impl fmt::Display for PlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PlanError::Nul => write!(f, "a string holds a NUL"),
            PlanError::BadRef => write!(f, "a name refers to a declaration not in scope"),
        }
    }
}

impl std::error::Error for PlanError {}

fn c(s: &str) -> Result<CString, PlanError> {
    CString::new(s).map_err(|_| PlanError::Nul)
}

/// The plan of a document.
pub fn plan(doc: &Doc) -> Result<Plan, PlanError> {
    let declared = doc.standalone != -1;
    let mut events = Vec::new();
    for n in &doc.children {
        match leaf(n)? {
            Some(ev) => events.push(ev),
            None => {
                if let Node::Element(e) = n {
                    element(e, &mut events)?;
                }
            }
        }
    }
    Ok(Plan {
        version: declared.then(|| c(&doc.version)).transpose()?,
        encoding: doc.encoding.as_deref().map(c).transpose()?,
        standalone: doc.standalone,
        events,
    })
}

/// The event of a text, comment or PI; `None` for an element, which [`element`] replays.
fn leaf(n: &Node) -> Result<Option<Event>, PlanError> {
    Ok(Some(match n {
        Node::Text(t) => Event::Text(c(t)?.into_bytes()),
        Node::Comment(s) => Event::Comment(c(s)?),
        Node::Pi(t, d) => Event::Pi(c(t)?, d.as_deref().map(c).transpose()?),
        Node::Element(_) => return Ok(None),
    }))
}

/// The events of an element and its descendants, with an explicit stack, so a deep document
/// cannot overflow the call stack. `open[i]` is the `i`-th element from the top down; a name's
/// `up` counts back from the last.
fn element(root: &Element, events: &mut Vec<Event>) -> Result<(), PlanError> {
    let mut open: Vec<(&Element, usize)> = vec![(root, 0)];
    events.push(Event::Start(start(root, &open)?));
    while let Some(&mut (el, ref mut next)) = open.last_mut() {
        let Some(child) = el.children.get(*next) else {
            events.push(Event::End(qname(&el.name, el.ns, &open)?));
            open.pop();
            continue;
        };
        *next += 1;
        match leaf(child)? {
            Some(ev) => events.push(ev),
            None => {
                if let Node::Element(c) = child {
                    open.push((c, 0));
                    events.push(Event::Start(start(c, &open)?));
                }
            }
        }
    }
    Ok(())
}

/// The start event of the last element of `open`.
fn start(el: &Element, open: &[(&Element, usize)]) -> Result<Start, PlanError> {
    let decls = el
        .ns_defs
        .iter()
        .map(|d: &NsDef| Ok((d.prefix.as_deref().map(c).transpose()?, c(&d.href)?)))
        .collect::<Result<Vec<_>, PlanError>>()?;
    let attrs = el
        .attributes
        .iter()
        .map(|a| {
            Ok(Attribute {
                name: qname(&a.name, a.ns, open)?,
                value: c(&a.value)?,
                specified: a.specified,
            })
        })
        .collect::<Result<Vec<_>, PlanError>>()?;
    let nb_defaulted = attrs.iter().filter(|a| !a.specified).count();
    Ok(Start {
        name: qname(&el.name, el.ns, open)?,
        decls,
        attrs,
        nb_defaulted,
    })
}

/// The prefix and namespace name of a name of the last element of `open`.
fn qname(local: &str, ns: Option<NsRef>, open: &[(&Element, usize)]) -> Result<QName, PlanError> {
    let (prefix, uri) = match ns {
        None => (None, None),
        Some(NsRef::Xml) => (Some(c("xml")?), Some(c(XML_NAMESPACE)?)),
        Some(NsRef::Decl { up, index }) => {
            let holder = open
                .len()
                .checked_sub(1 + up)
                .and_then(|i| open.get(i))
                .ok_or(PlanError::BadRef)?
                .0;
            let d = holder.ns_defs.get(index).ok_or(PlanError::BadRef)?;
            (d.prefix.as_deref().map(c).transpose()?, Some(c(&d.href)?))
        }
    };
    Ok(QName {
        local: c(local)?,
        prefix,
        uri,
        ns,
    })
}
