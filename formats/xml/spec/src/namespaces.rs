//! Namespaces in XML 1.0 (Third Edition): the productions (decision 0011, point 1) and the four
//! namespace constraints over the document's raw tree (decision 0011, point 3; decision 0012),
//! and namespace processing of that tree into `model::Element`s (decision 0012, point 6).
//!
//! "NS" below is Namespaces in XML 1.0 (Third Edition), W3C Recommendation 8 December 2009. Its
//! productions are named `ns_p_*` to keep them apart from XML 1.0's. The orphaned productions
//! [5] and [6] (NS appendix F) are not encoded, and the restated XML 1.0 productions [12] to
//! [21] are name constraints, not grammars (decision 0011, points 1 and 2).

#[cfg(verus_only)]
use crate::cdata::any_char;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::model::{Attribute, Element, Misc, Name, NamespaceBinding, Node};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::rules::Rule;
use crate::tree::RawAttribute;
#[cfg(verus_only)]
use crate::tree::{RawElement, RawNode};
use vstd::prelude::*;

verus! {

/// Production [4] `NCName`, NS §3.
///
/// `NCName ::= Name - (Char* ':' Char*)`: an XML `Name` without a colon.
pub open spec fn ns_p_nc_name() -> Lang {
    minus(p_name_grammar(), cat(star(class(any_char())), cat(lit(str(":")), star(class(any_char())))))
}

/// Production [3] `DefaultAttName`, NS §3.
///
/// `DefaultAttName ::= 'xmlns'`
pub open spec fn ns_p_default_att_name() -> Lang {
    lit(str("xmlns"))
}

/// Production [2] `PrefixedAttName`, NS §3.
///
/// `PrefixedAttName ::= 'xmlns:' NCName`. Its constraint, Reserved Prefixes and Namespace
/// Names, is stated over the document's tree (decision 0011, point 3).
pub open spec fn ns_p_prefixed_att_name() -> Lang {
    cat(lit(str("xmlns:")), ns_p_nc_name())
}

/// Production [1] `NSAttName`, NS §3.
///
/// `NSAttName ::= PrefixedAttName | DefaultAttName`
pub open spec fn ns_p_ns_att_name() -> Lang {
    alt(ns_p_prefixed_att_name(), ns_p_default_att_name())
}

/// Production [10] `Prefix`, NS §4.
///
/// `Prefix ::= NCName`
pub open spec fn ns_p_prefix() -> Lang {
    ns_p_nc_name()
}

/// Production [11] `LocalPart`, NS §4.
///
/// `LocalPart ::= NCName`
pub open spec fn ns_p_local_part() -> Lang {
    ns_p_nc_name()
}

/// Production [8] `PrefixedName`, NS §4.
///
/// `PrefixedName ::= Prefix ':' LocalPart`
pub open spec fn ns_p_prefixed_name() -> Lang {
    cat(ns_p_prefix(), cat(lit(str(":")), ns_p_local_part()))
}

/// Production [9] `UnprefixedName`, NS §4.
///
/// `UnprefixedName ::= LocalPart`
pub open spec fn ns_p_unprefixed_name() -> Lang {
    ns_p_local_part()
}

/// Production [7] `QName`, NS §4.
///
/// `QName ::= PrefixedName | UnprefixedName`
pub open spec fn ns_p_qname() -> Lang {
    alt(ns_p_prefixed_name(), ns_p_unprefixed_name())
}

/// The parts of the qualified name `q` (NS §4): `Some(p)` and `l` when `q` is a [8]
/// `PrefixedName` with [10] `Prefix` `p` and [11] `LocalPart` `l`; `None` and `l == q` when it
/// is a [9] `UnprefixedName`.
pub open spec fn qname_parts(q: Seq<u32>, p: Option<Seq<u32>>, l: Seq<u32>) -> bool {
    match p {
        Some(p) => ns_p_prefix()(p) && ns_p_local_part()(l) && q == p + str(":") + l,
        None => ns_p_unprefixed_name()(q) && l == q,
    }
}

// --- Declarations and scope (NS §3, §6.1, §6.2) ----------------------------------------------------

/// The namespace name bound to the prefix `xml` (NS §3).
pub open spec fn xml_ns() -> Seq<u32> {
    str("http://www.w3.org/XML/1998/namespace")
}

/// The namespace name bound to the prefix `xmlns` (NS §3).
pub open spec fn xmlns_ns() -> Seq<u32> {
    str("http://www.w3.org/2000/xmlns/")
}

/// A namespace binding: the prefix declared (`None` for the default namespace) and the
/// normalized value of the declaring attribute (NS §2.3, §3).
pub type Binding = (Option<Seq<u32>>, Seq<u32>);

/// The prefix that an attribute named `a` declares (NS §3): `Some(None)` for [3]
/// `DefaultAttName` (`xmlns`), `Some(Some(p))` for [2] `PrefixedAttName` (`xmlns:p`, with `p` an
/// `NCName`), and `None` for an attribute that is not a namespace declaration.
pub open spec fn ns_decl(a: Seq<u32>) -> Option<Option<Seq<u32>>> {
    if ns_p_default_att_name()(a) {
        Some(None)
    } else if ns_p_prefixed_att_name()(a) {
        Some(Some(a.subrange(6, a.len() as int)))
    } else {
        None
    }
}

/// The bindings that the attributes `atts` declare, in order. The raw tree holds an element's
/// specified attributes and its defaulted ones, so both declare (decision 0011, point 3).
pub open spec fn decls_of(atts: Seq<RawAttribute>) -> Seq<Binding>
    decreases atts.len(),
{
    if atts.len() == 0 {
        Seq::empty()
    } else {
        let r = decls_of(atts.drop_last());
        match ns_decl(atts.last().name) {
            Some(p) => r.push((p, atts.last().value)),
            None => r,
        }
    }
}

/// The value bound to the prefix `p` (`None` for the default namespace) in the bindings `env`:
/// the last binding of `p` wins, as an element's declarations override its ancestors' (NS
/// §6.1, §6.2). `None` when `p` is not bound, and when the default namespace's last binding is
/// `xmlns=""`, which means there is no default namespace (§6.2).
pub open spec fn lookup(env: Seq<Binding>, p: Option<Seq<u32>>) -> Option<Seq<u32>>
    decreases env.len(),
{
    if env.len() == 0 {
        None
    } else if env.last().0 == p {
        if p is None && env.last().1.len() == 0 {
            None
        } else {
            Some(env.last().1)
        }
    } else {
        lookup(env.drop_last(), p)
    }
}

/// The bindings in scope before any declaration: `xml`, bound by definition (NS §3).
pub open spec fn root_env() -> Seq<Binding> {
    seq![(Some(str("xml")), xml_ns())]
}

/// A check of one element: its name and attributes, given the bindings in scope at it,
/// including its own declarations.
pub type ElemCheck = spec_fn(Seq<Binding>, Seq<u32>, Seq<RawAttribute>) -> bool;

/// Every element in the tree of `e` passes `c`, where the bindings in scope at `e` before its
/// own declarations are `env` (NS §6.1: a declaration applies to its element and to the
/// elements in its content).
pub open spec fn elem_all(c: ElemCheck, env: Seq<Binding>, e: RawElement) -> bool
    decreases e, e.children.len() + 1,
{
    let env2 = env + decls_of(e.attributes);
    c(env2, e.name, e.attributes) && children_all(c, env2, e, e.children.len())
}

/// Every element in the trees of the first `k` children of `e` passes `c`, with the bindings
/// `env` in scope at `e`.
pub open spec fn children_all(c: ElemCheck, env: Seq<Binding>, e: RawElement, k: nat) -> bool
    decreases e, k,
{
    if k == 0 || k > e.children.len() {
        true
    } else {
        children_all(c, env, e, (k - 1) as nat) && match e.children[k - 1] {
            RawNode::Element(d) => elem_all(c, env, d),
            _ => true,
        }
    }
}

// --- The namespace constraints ------------------------------------------------------------------

/// The binding `b` respects NS §3: `xml` is bound only to its namespace name, which no other
/// prefix and not the default namespace is bound to; `xmlns` is never declared; and nothing is
/// bound to the `xmlns` namespace name.
pub open spec fn reserved_ok(b: Binding) -> bool {
    &&& b.0 == Some(str("xml")) ==> b.1 == xml_ns()
    &&& b.0 != Some(str("xml")) ==> b.1 != xml_ns()
    &&& b.0 != Some(str("xmlns"))
    &&& b.1 != xmlns_ns()
}

/// NSC Reserved Prefixes and Namespace Names, NS §3, at one element: its declarations respect
/// the reserved names, and its name does not have the prefix `xmlns`.
pub open spec fn nsc_reserved_at(env: Seq<Binding>, n: Seq<u32>, atts: Seq<RawAttribute>) -> bool {
    &&& forall|l: Seq<u32>| !#[trigger] qname_parts(n, Some(str("xmlns")), l)
    &&& forall|i: int| 0 <= i < decls_of(atts).len() ==> reserved_ok(#[trigger] decls_of(atts)[i])
}

/// The prefix of the name `q`, unless it is `xml` or `xmlns`, is bound in `env`.
pub open spec fn prefix_declared(env: Seq<Binding>, q: Seq<u32>) -> bool {
    forall|p: Seq<u32>, l: Seq<u32>|
        #[trigger] qname_parts(q, Some(p), l) && p != str("xml") && p != str("xmlns") ==> lookup(env, Some(p)) is Some
}

/// NSC Prefix Declared, NS §5, at one element: the prefixes of its name and of its attributes'
/// names are declared on it or on an ancestor.
pub open spec fn nsc_prefix_declared_at(env: Seq<Binding>, n: Seq<u32>, atts: Seq<RawAttribute>) -> bool {
    &&& prefix_declared(env, n)
    &&& forall|i: int| 0 <= i < atts.len() ==> prefix_declared(env, #[trigger] atts[i].name)
}

/// NSC No Prefix Undeclaring, NS §5, at one element: no `xmlns:p` declaration, specified or
/// defaulted, has an empty value. `xmlns=""` is allowed (§6.2).
pub open spec fn nsc_no_prefix_undeclaring_at(env: Seq<Binding>, n: Seq<u32>, atts: Seq<RawAttribute>) -> bool {
    forall|i: int| 0 <= i < decls_of(atts).len() && (#[trigger] decls_of(atts)[i]).0 is Some ==> decls_of(atts)[i].1.len() > 0
}

/// `x` is the expanded name (namespace name, local name) of an attribute named `q`, with the
/// bindings `env` in scope (NS §6.2: the default namespace does not apply to attributes). An
/// attribute whose prefix is not bound has none.
pub open spec fn att_expanded(env: Seq<Binding>, q: Seq<u32>, x: (Option<Seq<u32>>, Seq<u32>)) -> bool {
    exists|p: Option<Seq<u32>>, l: Seq<u32>|
        #[trigger] qname_parts(q, p, l) && match p {
            Some(p) => lookup(env, Some(p)) is Some && x == (lookup(env, Some(p)), l),
            None => x == (None::<Seq<u32>>, l),
        }
}

/// NSC Attributes Unique, NS §6.3, at one element: no two of its attributes, specified or
/// defaulted, other than namespace declarations, have the same expanded name. Namespace names
/// are compared as strings (§2.3).
pub open spec fn nsc_attributes_unique_at(env: Seq<Binding>, n: Seq<u32>, atts: Seq<RawAttribute>) -> bool {
    forall|i: int, j: int, x: (Option<Seq<u32>>, Seq<u32>)|
        0 <= i < j < atts.len() && ns_decl(atts[i].name) is None && ns_decl(atts[j].name) is None
            && #[trigger] att_expanded(env, atts[i].name, x) ==> !#[trigger] att_expanded(env, atts[j].name, x)
}

/// The per-element check of each namespace constraint, in the order of decision 0011, point 4:
/// 0, Reserved Prefixes and Namespace Names; 1, Prefix Declared; 2, No Prefix Undeclaring;
/// 3, Attributes Unique.
pub open spec fn nsc_check(w: u8) -> ElemCheck {
    |env: Seq<Binding>, n: Seq<u32>, atts: Seq<RawAttribute>|
        if w == 0 {
            nsc_reserved_at(env, n, atts)
        } else if w == 1 {
            nsc_prefix_declared_at(env, n, atts)
        } else if w == 2 {
            nsc_no_prefix_undeclaring_at(env, n, atts)
        } else {
            nsc_attributes_unique_at(env, n, atts)
        }
}

/// The rule of each namespace constraint, numbered as in `nsc_check`.
pub open spec fn nsc_rule(w: u8) -> Rule {
    if w == 0 {
        Rule::NscReservedPrefixesAndNamespaceNames
    } else if w == 1 {
        Rule::NscPrefixDeclared
    } else if w == 2 {
        Rule::NscNoPrefixUndeclaring
    } else {
        Rule::NscAttributesUnique
    }
}

/// The document element `e` and every element in it pass the namespace constraint `w`.
pub open spec fn nsc_holds(w: u8, e: RawElement) -> bool {
    elem_all(nsc_check(w), root_env(), e)
}

/// The first namespace constraint that the raw tree with document element `e` violates, in the
/// order of decision 0011, point 4; `None` when it passes all four.
pub open spec fn nsc_violation(e: RawElement) -> Option<Rule> {
    if !nsc_holds(0, e) {
        Some(nsc_rule(0))
    } else if !nsc_holds(1, e) {
        Some(nsc_rule(1))
    } else if !nsc_holds(2, e) {
        Some(nsc_rule(2))
    } else if !nsc_holds(3, e) {
        Some(nsc_rule(3))
    } else {
        None
    }
}

// --- Namespace processing (NS §6; decision 0012, point 6) --------------------------------------------

/// The model name of an element (`elem`) or attribute named `q`, with the bindings `env` in scope
/// (NS §6.2): a prefixed name is in the namespace its prefix is bound to; an unprefixed element
/// name is in the default namespace, if any; an unprefixed attribute name is in none. For a
/// tree that passes Prefix Declared, every prefix other than `xmlns` is bound.
pub open spec fn ns_name(env: Seq<Binding>, q: Seq<u32>, elem: bool) -> Name {
    if exists|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q, Some(p), l) {
        let (p, l) = choose|p: Seq<u32>, l: Seq<u32>| #[trigger] qname_parts(q, Some(p), l);
        Name { namespace: lookup(env, Some(p)), local: l, prefix: Some(p) }
    } else {
        Name { namespace: if elem { lookup(env, None) } else { None }, local: q, prefix: None }
    }
}

/// The model name of a namespace declaration attribute that declares `p` (NS §3): in the
/// `xmlns` namespace; `xmlns` itself has no prefix, and `xmlns:p` has local part `p` and
/// prefix `xmlns`.
pub open spec fn decl_name(p: Option<Seq<u32>>) -> Name {
    match p {
        None => Name { namespace: Some(xmlns_ns()), local: str("xmlns"), prefix: None },
        Some(p) => Name { namespace: Some(xmlns_ns()), local: p, prefix: Some(str("xmlns")) },
    }
}

/// The model attribute of the raw attribute `a`, with the bindings `env` in scope. Its value
/// is the raw tree's normalized value (§3.3.3); `specified` says whether the tag gave it.
pub open spec fn ns_attribute(env: Seq<Binding>, a: RawAttribute) -> Attribute {
    Attribute {
        name: match ns_decl(a.name) {
            Some(p) => decl_name(p),
            None => ns_name(env, a.name, false),
        },
        value: a.value,
        specified: a.specified,
    }
}

/// The attributes among `atts` that are not namespace declarations, as model attributes, in
/// order (Infoset §2.2 [attributes]).
pub open spec fn ns_attributes(env: Seq<Binding>, atts: Seq<RawAttribute>) -> Seq<Attribute>
    decreases atts.len(),
{
    if atts.len() == 0 {
        Seq::empty()
    } else {
        let r = ns_attributes(env, atts.drop_last());
        if ns_decl(atts.last().name) is None {
            r.push(ns_attribute(env, atts.last()))
        } else {
            r
        }
    }
}

/// The namespace declarations among `atts`, as model attributes, in order (Infoset §2.2
/// [namespace attributes]).
pub open spec fn ns_decl_attributes(env: Seq<Binding>, atts: Seq<RawAttribute>) -> Seq<Attribute>
    decreases atts.len(),
{
    if atts.len() == 0 {
        Seq::empty()
    } else {
        let r = ns_decl_attributes(env, atts.drop_last());
        if ns_decl(atts.last().name) is Some {
            r.push(ns_attribute(env, atts.last()))
        } else {
            r
        }
    }
}

/// The bindings in scope with the bindings `env` (Infoset §2.2 [in-scope namespaces]): one
/// per prefix bound in `env`, from the binding that wins (`lookup`), in the order of those
/// bindings; the default namespace only when its value is not empty (NS §6.2). The first is
/// `xml`, unless an element redeclares it.
pub open spec fn in_scope(env: Seq<Binding>) -> Seq<NamespaceBinding>
    decreases env.len(),
{
    if env.len() == 0 {
        Seq::empty()
    } else {
        let rest = in_scope(env.drop_first());
        let b = env[0];
        if (exists|j: int| 0 <= j < env.len() - 1 && #[trigger] env.drop_first()[j].0 == b.0) || (b.0 is None && b.1.len() == 0) {
            rest
        } else {
            seq![NamespaceBinding { prefix: b.0, namespace: b.1 }] + rest
        }
    }
}

/// The model element of the raw element `e`, with the bindings `env` in scope before its own
/// declarations (NS §6; decision 0012, point 6).
pub open spec fn ns_element(env: Seq<Binding>, e: RawElement) -> Element
    decreases e, e.children.len() + 1,
{
    let env2 = env + decls_of(e.attributes);
    Element {
        name: ns_name(env2, e.name, true),
        attributes: ns_attributes(env2, e.attributes),
        namespace_attributes: ns_decl_attributes(env2, e.attributes),
        in_scope_namespaces: in_scope(env2),
        children: ns_children(env2, e, e.children.len()),
    }
}

/// The model nodes of the first `k` children of `e`, with the bindings `env` in scope at `e`
/// (its own included). An empty text node is dropped: the model's text is never empty
/// (`model::inv_children`). A comment and a processing instruction become `Misc` nodes.
pub open spec fn ns_children(env: Seq<Binding>, e: RawElement, k: nat) -> Seq<Node>
    decreases e, k,
{
    if k == 0 || k > e.children.len() {
        Seq::empty()
    } else {
        let r = ns_children(env, e, (k - 1) as nat);
        match e.children[k - 1] {
            RawNode::Element(d) => r.push(Node::Element(ns_element(env, d))),
            RawNode::Text(t) => if t.len() == 0 {
                r
            } else {
                r.push(Node::Text(t))
            },
            RawNode::Comment(c) => r.push(Node::Misc(Misc::Comment(c))),
            RawNode::Pi(t, d) => r.push(Node::Misc(Misc::ProcessingInstruction { target: t, data: d })),
        }
    }
}

/// The model element of the document element `e`: namespace processing with only `xml` in
/// scope (`root_env`).
pub open spec fn ns_root(e: RawElement) -> Element {
    ns_element(root_env(), e)
}

// --- Names in the tree (NS §7; decision 0011, point 2) -------------------------------------------

/// NS §7 at one element of the raw tree: its name and the names of its attributes, specified or
/// defaulted, are [7] `QName`s. (Every [1] `NSAttName` is a `QName`.)
pub open spec fn qnames_at(env: Seq<Binding>, n: Seq<u32>, atts: Seq<RawAttribute>) -> bool {
    &&& ns_p_qname()(n)
    &&& forall|i: int| 0 <= i < atts.len() ==> ns_p_qname()(#[trigger] atts[i].name)
}

/// `qnames_at` as an element check.
pub open spec fn qnames_check() -> ElemCheck {
    |env: Seq<Binding>, n: Seq<u32>, atts: Seq<RawAttribute>| qnames_at(env, n, atts)
}

/// NS §7: every element and attribute name in the raw tree with document element `e` is a [7]
/// `QName`. The tree holds the elements of the document element and of the replacement texts it
/// reads (decision 0011, point 2).
pub open spec fn tree_qnames(e: RawElement) -> bool {
    elem_all(qnames_check(), root_env(), e)
}

/// NS §7: the target of every [16] `PI` in the content of `e` is a [4] `NCName`.
pub open spec fn tree_pi_targets(e: RawElement) -> bool
    decreases e, e.children.len() + 1,
{
    children_pi_targets(e, e.children.len())
}

/// NS §7: the target of every PI in the first `k` children of `e`, and in their content, is a
/// [4] `NCName`.
pub open spec fn children_pi_targets(e: RawElement, k: nat) -> bool
    decreases e, k,
{
    if k == 0 || k > e.children.len() {
        true
    } else {
        children_pi_targets(e, (k - 1) as nat) && match e.children[k - 1] {
            RawNode::Element(d) => tree_pi_targets(d),
            RawNode::Pi(t, _) => ns_p_nc_name()(t),
            _ => true,
        }
    }
}

/// NS §7: the target of every PI among the comments and PIs `ms` outside the document element is a
/// [4] `NCName`.
pub open spec fn misc_pi_targets(ms: Seq<Misc>) -> bool {
    forall|i: int| 0 <= i < ms.len() ==> match #[trigger] ms[i] {
        Misc::ProcessingInstruction { target, data } => ns_p_nc_name()(target),
        _ => true,
    }
}

} // verus!
