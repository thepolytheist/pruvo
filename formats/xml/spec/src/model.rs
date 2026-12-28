//! The data model: what a successful parse produces.
//!
//! A minimal subset of the XML Information Set (Second Edition), "Infoset" below, restricted
//! to what a non-validating, namespace-aware XML 1.0 processor reports for the v1 scope
//! (plan §2). Each type cites the Infoset section it models; properties the model drops are
//! listed in `formats/xml/docs/0002-data-model.md`.
//!
//! Text is a `Seq<u32>` of Unicode code points (decision 0001). The model fixes the *shape*
//! of the result and makes shapes that cannot come from a well-formed document
//! unrepresentable where it can (a document always has exactly one root element, by
//! construction). It is loose about lexical content inside text and names: it does not say
//! that names are `NCName`s or that text holds only `Char`s. The grammar guarantees those,
//! and a later theorem will show that every accepted document's model satisfies them.
//!
//! The exception is the XML declaration, whose values only mean anything as the productions
//! that define them: `inv_xml_declaration` ties them to [26] `VersionNum` and [81]
//! `EncName`, so the model cannot hold a version or encoding name the grammar forbids.

#[cfg(verus_only)]
use crate::encoding::p_enc_name;
#[cfg(verus_only)]
use crate::prolog::p_version_num;
use crate::rules::Rule;
use vstd::prelude::*;

verus! {

/// A sequence of Unicode code points.
pub type Chars = Seq<u32>;

/// An expanded name plus the prefix it was written with: the [namespace name],
/// [local name] and [prefix] properties of Infoset §2.2 and §2.3.
pub struct Name {
    /// `None` when the name is in no namespace.
    pub namespace: Option<Chars>,
    pub local: Chars,
    /// `None` when the name was written without a prefix.
    pub prefix: Option<Chars>,
}

/// Infoset §2.3 Attribute Information Items: [normalized value] and [specified].
pub struct Attribute {
    pub name: Name,
    /// The value after attribute-value normalization (XML 1.0 §3.3.3), with character and
    /// entity references replaced.
    pub value: Chars,
    /// `false` when the attribute came from a default in the internal DTD subset.
    pub specified: bool,
}

/// Infoset §2.11 Namespace Information Items: one in-scope prefix binding.
pub struct NamespaceBinding {
    /// `None` for the default namespace.
    pub prefix: Option<Chars>,
    pub namespace: Chars,
}

/// Infoset §2.2 Element Information Items.
pub struct Element {
    pub name: Name,
    /// [attributes]: every attribute except namespace declarations, in document order.
    /// Infoset attributes are unordered; order is kept so that output can be compared and
    /// serialized deterministically, and is ignored when comparing infosets.
    pub attributes: Seq<Attribute>,
    /// [namespace attributes]: the `xmlns` and `xmlns:*` attributes, in document order.
    pub namespace_attributes: Seq<Attribute>,
    /// [in-scope namespaces]: every binding in scope at this element, including the
    /// implicit `xml` prefix.
    pub in_scope_namespaces: Seq<NamespaceBinding>,
    /// [children], in document order.
    pub children: Seq<Node>,
}

/// Content that may appear outside the root element: Infoset §2.4 and §2.7.
/// Mirrors production [27] `Misc`, minus whitespace (which the Infoset does not report
/// outside the root element).
pub enum Misc {
    /// Infoset §2.4 Processing Instruction Information Items: [target] and [content].
    ProcessingInstruction { target: Chars, data: Chars },
    /// Infoset §2.7 Comment Information Items: [content].
    Comment(Chars),
}

/// A child of an element.
pub enum Node {
    Element(Element),
    /// A maximal run of Infoset §2.6 Character Information Items: character data after
    /// line-end normalization (XML 1.0 §2.11), with character and entity references
    /// replaced and CDATA sections merged into the surrounding text. See `inv_children`
    /// for what "maximal" means.
    Text(Chars),
    Misc(Misc),
}

/// Production [23] `XMLDecl`, XML 1.0 (Fifth Edition) §2.8, as values: Infoset §2.1
/// [version] and [standalone], plus the declared encoding name. `inv_xml_declaration`
/// requires `version` and `encoding` to match their productions.
pub struct XmlDeclaration {
    /// The [26] `VersionNum` from [24] `VersionInfo`, as written (for example `1.0`).
    pub version: Chars,
    /// The [81] `EncName` from [80] `EncodingDecl`, as written; `None` without one.
    pub encoding: Option<Chars>,
    /// [32] `SDDecl`: `Some(true)` for `standalone='yes'`, `Some(false)` for `'no'`, `None`
    /// without one.
    pub standalone: Option<bool>,
}

/// Infoset §2.1 The Document Information Item, following production [1]
/// `document ::= prolog element Misc*`. It has exactly one root element by construction.
///
/// The [22] `prolog` (`XMLDecl? Misc* (doctypedecl Misc*)?`) is not kept as one field. As in
/// the Infoset, its `XMLDecl` becomes document properties ([`Document::xml_declaration`]).
/// Its `doctypedecl` is omitted (decision 0002), so its two `Misc*` runs become one
/// sequence, [`Document::misc_before_root`]; where the document type declaration sat
/// between them is not recorded.
pub struct Document {
    /// The [23] `XMLDecl` of the prolog, if present.
    pub xml_declaration: Option<XmlDeclaration>,
    /// Comments and PIs before the root element, in document order: both `Misc*` runs of
    /// [22] `prolog`, with whitespace dropped.
    pub misc_before_root: Seq<Misc>,
    /// [document element].
    pub root: Element,
    /// Comments and PIs after the root element, in document order: the trailing `Misc*` of
    /// [1] `document`, with whitespace dropped.
    pub misc_after_root: Seq<Misc>,
}

/// Infoset §2.1 [children]: the comments and PIs before the root, the root element, and the
/// comments and PIs after it, in document order.
pub open spec fn document_children(d: Document) -> Seq<Node> {
    d.misc_before_root.map_values(|m: Misc| Node::Misc(m)) + seq![Node::Element(d.root)]
        + d.misc_after_root.map_values(|m: Misc| Node::Misc(m))
}

// --- Shape invariants ---------------------------------------------------------------------
//
// Written as mutual structural recursion, not as a `forall` over children: with a
// quantified recursive call Verus cannot prove that a given tree violates the invariant
// (decision 0002).

/// Every node in `n`'s subtree satisfies the shape invariant.
pub open spec fn inv_node(n: Node) -> bool
    decreases n,
{
    match n {
        Node::Element(e) => inv_children(e.children),
        Node::Text(t) => t.len() > 0,
        Node::Misc(_) => true,
    }
}

/// A child list is well-shaped: every child is, and text runs are maximal, meaning no two
/// `Text` nodes are adjacent (they would be one run).
pub open spec fn inv_children(cs: Seq<Node>) -> bool
    decreases cs,
{
    if cs.len() == 0 {
        true
    } else {
        &&& inv_node(cs[0])
        &&& !(cs.len() >= 2 && cs[0] is Text && cs[1] is Text)
        &&& inv_children(cs.drop_first())
    }
}

/// The XML declaration's values match their productions: [26] `VersionNum` and, if
/// present, [81] `EncName`.
pub open spec fn inv_xml_declaration(x: XmlDeclaration) -> bool {
    &&& p_version_num(x.version)
    &&& x.encoding matches Some(e) ==> p_enc_name(e)
}

/// A document is well-shaped when its XML declaration (if any) and its root element are.
pub open spec fn inv_document(d: Document) -> bool {
    &&& d.xml_declaration matches Some(x) ==> inv_xml_declaration(x)
    &&& inv_children(d.root.children)
}

// --- Outcomes -----------------------------------------------------------------------------

/// A resource budget that a parse can exhaust (plan §4 step 4, §6.1). Exceeding a budget is
/// a defined outcome of the spec, not an error of the implementation.
pub enum Limit {
    /// Entity references nested too deeply.
    EntityExpansionDepth,
    /// Too much text produced by entity expansion in total.
    EntityExpansionSize,
    /// Too many entity references expanded.
    EntityExpansionCount,
}

/// What the spec says about an input: plan §4 step 4,
/// `Ok(tree) | NotWellFormed(rule_id) | Unsupported(rule_id) | ResourceLimit(kind)`.
///
/// `Unsupported` is no verdict (decision 0031): v1 stopped at something it does not read, named by
/// an `OUT-OF-SCOPE` rule, and says neither that the document is well-formed nor that it is not.
/// Later checks have not run.
pub enum Outcome {
    Accepted(Document),
    NotWellFormed(Rule),
    Unsupported(Rule),
    ResourceLimit(Limit),
}

} // verus!
