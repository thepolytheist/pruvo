//! The document as a `model::Document` (decision 0012, point 6): the values of the XML
//! declaration, the comments and processing instructions before and after the document element,
//! and the document element after namespace processing (`namespaces::ns_root`).

#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::encoding::p_enc_name_grammar;
#[cfg(verus_only)]
use crate::entities::{doctypedecl_with, empty_when_empty};
#[cfg(verus_only)]
use crate::expansion::{doc_split_raw, nothing};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::model::{Document, Misc, XmlDeclaration};
#[cfg(verus_only)]
use crate::namespaces::ns_root;
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::prolog::{p_eq, p_version_num_grammar};
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::{RawElement, RawNode, comment_leaf, doc_tree, pi_leaf};
use vstd::prelude::*;

verus! {

// --- The XML declaration's values (§2.8, §2.9, §4.3.3) ----------------------------------------------

/// A quote: `'` or `"`.
pub open spec fn is_quote(q: Seq<u32>) -> bool {
    q == str("'") || q == str("\"")
}

/// `a` is `S name Eq` followed by `v` between matching quotes: the shape of [24] `VersionInfo`,
/// [80] `EncodingDecl` and [32] `SDDecl` with the keyword `name` and the value `v`.
pub open spec fn kv(a: Seq<u32>, name: Seq<u32>, v: Seq<u32>) -> bool {
    exists|sp: Seq<u32>, eq: Seq<u32>, q: Seq<u32>|
        #![trigger p_s()(sp), p_eq()(eq), is_quote(q)]
        p_s()(sp) && p_eq()(eq) && is_quote(q) && a == sp + name + eq + q + v + q
}

/// [24] `VersionInfo` with the [26] `VersionNum` `v`, XML 1.0 (Fifth Edition) §2.8.
pub open spec fn version_info_of(a: Seq<u32>, v: Seq<u32>) -> bool {
    p_version_num_grammar()(v) && kv(a, str("version"), v)
}

/// An optional [80] `EncodingDecl` with the [81] `EncName` `n`, XML 1.0 (Fifth Edition) §4.3.3:
/// empty for `None`.
pub open spec fn encoding_decl_of(b: Seq<u32>, n: Option<Seq<u32>>) -> bool {
    match n {
        None => b.len() == 0,
        Some(n) => p_enc_name_grammar()(n) && kv(b, str("encoding"), n),
    }
}

/// An optional [32] `SDDecl` with the value `sd`, XML 1.0 (Fifth Edition) §2.9: empty for `None`,
/// `'yes'` for `Some(true)` and `'no'` for `Some(false)`.
pub open spec fn sd_decl_of(c: Seq<u32>, sd: Option<bool>) -> bool {
    match sd {
        None => c.len() == 0,
        Some(true) => kv(c, str("standalone"), str("yes")),
        Some(false) => kv(c, str("standalone"), str("no")),
    }
}

/// The [23] `XMLDecl` `s` has the values `d` (Infoset §2.1 [version], [standalone], and the
/// declared encoding): `'<?xml' VersionInfo EncodingDecl? SDDecl? S? '?>'`, XML 1.0 (Fifth
/// Edition) §2.8.
pub open spec fn xml_decl_of(s: Seq<u32>, d: XmlDeclaration) -> bool {
    exists|a: Seq<u32>, b: Seq<u32>, c: Seq<u32>, e: Seq<u32>|
        #![trigger version_info_of(a, d.version), encoding_decl_of(b, d.encoding), sd_decl_of(c, d.standalone), opt(p_s())(e)]
        s == str("<?xml") + a + b + c + e + str("?>") && version_info_of(a, d.version) && encoding_decl_of(b, d.encoding)
            && sd_decl_of(c, d.standalone) && opt(p_s())(e)
}

// --- Comments and processing instructions (§2.8, production [27]) ----------------------------------

/// Production [27] `Misc` as a trace: a [15] `Comment` and a [16] `PI` give their nodes, as in the
/// tree (`tree::comment_leaf`, `tree::pi_leaf`); [3] `S` gives none (Infoset §2.1: white space
/// outside the document element is not reported).
pub open spec fn misc_t() -> Traced<RawNode> {
    t_alt(t_lang(p_comment(), comment_leaf()), t_alt(pi_leaf(), t_lang(p_s(), nothing())))
}

/// The model's `Misc` for a comment or processing instruction node.
pub open spec fn misc_of(n: RawNode) -> Misc {
    match n {
        RawNode::Pi(t, c) => Misc::ProcessingInstruction { target: t, data: c },
        RawNode::Comment(c) => Misc::Comment(c),
        _ => Misc::Comment(Seq::empty()),
    }
}

/// The model's `Misc`s for comment and processing instruction nodes.
pub open spec fn miscs_of(ns: Seq<RawNode>) -> Seq<Misc> {
    ns.map_values(|n: RawNode| misc_of(n))
}

// --- The prolog and the document ---------------------------------------------------------------------

/// The [22] `prolog` `s`, with the internal subset `x` (`entities::prolog_with`), has the XML
/// declaration `d` and, in its two `Misc*` runs, the comments and processing instructions `ms`, in
/// order (decision 0002: where the document type declaration sat is not recorded).
pub open spec fn prolog_model(x: Seq<u32>, s: Seq<u32>, d: Option<XmlDeclaration>, ms: Seq<RawNode>) -> bool {
    exists|i: int, j: int, k: int, m1: Seq<RawNode>, m2: Seq<RawNode>|
        #![trigger t_star(misc_t())(s.subrange(i, j), m1), t_star(misc_t())(s.subrange(k, s.len() as int), m2)]
        0 <= i <= j <= k <= s.len() && match d {
            None => i == 0,
            Some(d) => xml_decl_of(s.subrange(0, i), d),
        } && t_star(misc_t())(s.subrange(i, j), m1) && (
        (doctypedecl_with(x)(s.subrange(j, k)) && t_star(misc_t())(s.subrange(k, s.len() as int), m2)) || (j == k
            && k == s.len() && empty_when_empty(x)(Seq::empty()) && m2 == Seq::<RawNode>::empty())) && ms == m1 + m2
}

/// The document `s` as a `model::Document` `d` (decision 0012, point 6). It is read from the
/// line-end-normalized document, as its tree is (`tree::doc_tree`):
/// - the prolog gives the XML declaration and the comments and PIs before the document element
///   (`prolog_model`);
/// - the trailing `Misc*` of [1] `document` gives those after it;
/// - the document element is the raw tree after namespace processing (`namespaces::ns_root`).
pub open spec fn doc_model(s: Seq<u32>, d: Document) -> bool {
    let t = le_norm(s);
    exists|x: Seq<u32>, i: int, j: int, e: RawElement, xd: Option<XmlDeclaration>, mb: Seq<RawNode>, ma: Seq<RawNode>|
        #![trigger doc_split_raw(t, x, i, j), doc_tree(s, e), prolog_model(x, t.subrange(0, i), xd, mb), t_star(misc_t())(t.subrange(j, t.len() as int), ma)]
        doc_split_raw(t, x, i, j) && doc_tree(s, e) && prolog_model(x, t.subrange(0, i), xd, mb) && t_star(misc_t())(
            t.subrange(j, t.len() as int),
            ma,
        ) && d == Document { xml_declaration: xd, misc_before_root: miscs_of(mb), root: ns_root(e), misc_after_root: miscs_of(ma) }
}

} // verus!
