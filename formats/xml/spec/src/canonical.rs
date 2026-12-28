//! The canonical form of a document (decision 0013): James Clark's first canonical form, the form
//! of the W3C XML Conformance Test Suite's output files and of expat's `xmlwf -d`, written from
//! the `model::Document` of an accepted document.
//!
//! It has no XML declaration, no document type declaration and no comments. An element is its
//! start tag, its content and its end tag, even when empty. The attributes, namespace
//! declarations among them, are sorted by name as written, in code point order. Seven characters
//! are escaped in text and attribute values. A PI is `<?`, its target, one space, its data and
//! `?>`.

#[cfg(verus_only)]
use crate::grammar::str;
#[cfg(verus_only)]
use crate::model::{Attribute, Document, Element, Misc, Name, Node};
use vstd::prelude::*;

verus! {

// --- Characters ---------------------------------------------------------------------------------

/// One character of text or of an attribute value, escaped (decision 0013, point 1): `&`, `<`,
/// `>`, `"`, tab, LF and CR as `&amp;`, `&lt;`, `&gt;`, `&quot;`, `&#9;`, `&#10;` and `&#13;`;
/// every other character as itself.
pub open spec fn escape_char(c: u32) -> Seq<u32> {
    if c == 0x26 {
        str("&amp;")
    } else if c == 0x3C {
        str("&lt;")
    } else if c == 0x3E {
        str("&gt;")
    } else if c == 0x22 {
        str("&quot;")
    } else if c == 0x09 {
        str("&#9;")
    } else if c == 0x0A {
        str("&#10;")
    } else if c == 0x0D {
        str("&#13;")
    } else {
        seq![c]
    }
}

/// Text or an attribute value, each character escaped.
pub open spec fn escape(s: Seq<u32>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        escape_char(s[0]) + escape(s.subrange(1, s.len() as int))
    }
}

// --- Names and attributes -----------------------------------------------------------------------

/// A name as written (Infoset §2.2 [prefix] and [local name]): its local part, after its prefix
/// and a colon when it has one.
pub open spec fn qname(n: Name) -> Seq<u32> {
    match n.prefix {
        Some(p) => p + seq![0x3Au32] + n.local,
        None => n.local,
    }
}

/// `a` comes strictly before `b` in code point order (decision 0013, point 2): at the first
/// position where they differ, `a` has the smaller code point, or `a` is a proper prefix of `b`.
pub open spec fn cp_lt(a: Seq<u32>, b: Seq<u32>) -> bool
    decreases a.len(),
{
    if b.len() == 0 {
        false
    } else if a.len() == 0 {
        true
    } else if a[0] != b[0] {
        a[0] < b[0]
    } else {
        cp_lt(a.subrange(1, a.len() as int), b.subrange(1, b.len() as int))
    }
}

/// The attribute `a` inserted into `s` before the first attribute whose name it comes before.
pub open spec fn insert_att(a: Attribute, s: Seq<Attribute>) -> Seq<Attribute>
    decreases s.len(),
{
    if s.len() == 0 {
        seq![a]
    } else if cp_lt(qname(a.name), qname(s[0].name)) {
        seq![a] + s
    } else {
        seq![s[0]] + insert_att(a, s.subrange(1, s.len() as int))
    }
}

/// The attributes `s` sorted by name as written, in code point order: an insertion sort
/// (decision 0013, point 2). `interp::canonical::lemma_sort_atts` shows the result is ordered and
/// holds the same attributes.
pub open spec fn sort_atts(s: Seq<Attribute>) -> Seq<Attribute>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        insert_att(s[0], sort_atts(s.subrange(1, s.len() as int)))
    }
}

/// One attribute: a space, its name, `="`, its escaped value and `"` (Infoset §2.3 [normalized
/// value]; [specified] is not written).
pub open spec fn att_out(a: Attribute) -> Seq<u32> {
    seq![0x20u32] + qname(a.name) + str("=\"") + escape(a.value) + str("\"")
}

/// Attributes, one after the other.
pub open spec fn atts_out(s: Seq<Attribute>) -> Seq<u32>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        att_out(s[0]) + atts_out(s.subrange(1, s.len() as int))
    }
}

// --- Comments and processing instructions --------------------------------------------------------

/// A comment or PI (Infoset §2.4, §2.7): a PI is `<?`, its target, one space, its data as
/// written and `?>`; a comment is not written.
pub open spec fn misc_out(m: Misc) -> Seq<u32> {
    match m {
        Misc::ProcessingInstruction { target, data } => str("<?") + target + seq![0x20u32] + data + str("?>"),
        Misc::Comment(_) => Seq::empty(),
    }
}

/// Comments and PIs, one after the other.
pub open spec fn miscs_out(ms: Seq<Misc>) -> Seq<u32>
    decreases ms.len(),
{
    if ms.len() == 0 {
        Seq::empty()
    } else {
        misc_out(ms[0]) + miscs_out(ms.subrange(1, ms.len() as int))
    }
}

// --- Elements ------------------------------------------------------------------------------------

/// The start tag of `e` (Infoset §2.2): `<`, its name, its attributes and namespace declarations
/// sorted by name, `>`.
pub open spec fn start_out(e: Element) -> Seq<u32> {
    str("<") + qname(e.name) + atts_out(sort_atts(e.attributes + e.namespace_attributes)) + str(">")
}

/// The end tag of `e`: `</`, its name, `>`. It is written even when `e` is empty.
pub open spec fn end_out(e: Element) -> Seq<u32> {
    str("</") + qname(e.name) + str(">")
}

/// A node: an element as its start tag, its content and its end tag; text escaped; a comment or
/// PI as `misc_out`.
pub open spec fn node_out(n: Node) -> Seq<u32>
    decreases n,
{
    match n {
        Node::Element(e) => start_out(e) + nodes_out(e.children) + end_out(e),
        Node::Text(t) => escape(t),
        Node::Misc(m) => misc_out(m),
    }
}

/// Nodes, one after the other.
pub open spec fn nodes_out(cs: Seq<Node>) -> Seq<u32>
    decreases cs,
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        node_out(cs[0]) + nodes_out(cs.drop_first())
    }
}

// --- The document --------------------------------------------------------------------------------

/// **The canonical form of the document `d`** (decision 0013, point 1): the PIs before the
/// document element, the document element, and the PIs after it, with nothing between them. The
/// XML declaration, the document type declaration and comments are not written.
pub open spec fn canonical(d: Document) -> Seq<u32> {
    miscs_out(d.misc_before_root) + node_out(Node::Element(d.root)) + miscs_out(d.misc_after_root)
}

} // verus!
