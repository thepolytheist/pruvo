//! The raw document tree (decision 0012, point 4): the document element of `le_norm(s)`, with
//! references in content replaced by the nodes of their replacement texts, attribute values
//! normalized (`att_norm`) and defaults applied (`att_default_of`). Names are as written:
//! namespace processing (decision 0012, point 6) turns this tree into a `model::Document`.
//!
//! The tree is the trace of a traced grammar for [39] `element` and [43] `content`
//! (`tree_element_t`) whose leaves emit nodes. An element wraps the trace of its content into
//! one node (`traced::t_wrap`). A reference that has no replacement text has no nodes, so the
//! document has no tree; `out_of_scope_unread` says when that happens (decision 0012, point 5).

#[cfg(verus_only)]
use crate::attlist::{p_att_def, p_att_type};
#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{p_att_value, p_s, space};
#[cfg(verus_only)]
use crate::defaults::{
    att_def_valued, att_default_of, has_default, ref_tags, tag_element_t, tags_at,
};
#[cfg(verus_only)]
use crate::element::{
    content_with, p_element, p_empty_elem_tag, p_etag, p_stag, wfc_element_type_match,
};
#[cfg(verus_only)]
use crate::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use crate::expansion::{
    att_value_t, doc_split_raw, element_refs, legal_char_ref, name_leaf, nothing, predefined_char,
    ref_name, ref_path, reference_t, rt_of,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::normalize::{att_def_for, att_norm, att_type_of, le_norm};
#[cfg(verus_only)]
use crate::params::{doc_standalone, dtd_roots, dtd_text};
#[cfg(verus_only)]
use crate::pi::{p_pi, p_pi_target, pi_content};
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::{char_ref_value, p_entity_ref};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

// --- The raw tree --------------------------------------------------------------------------------

/// An attribute of the raw tree: its name as written, its normalized value (§3.3.3), and
/// whether the tag specified it or a default supplied it (§3.3.2).
pub struct RawAttribute {
    pub name: Seq<u32>,
    pub value: Seq<u32>,
    pub specified: bool,
}

/// An element of the raw tree: its type as written, its attributes (the specified ones in
/// order, then the defaulted ones in declaration order), and its children.
pub struct RawElement {
    pub name: Seq<u32>,
    pub attributes: Seq<RawAttribute>,
    pub children: Seq<RawNode>,
}

/// A child of an element: an element, a maximal run of text (`merge_text`), a comment's
/// content, or a processing instruction's target and content.
pub enum RawNode {
    Element(RawElement),
    Text(Seq<u32>),
    Comment(Seq<u32>),
    Pi(Seq<u32>, Seq<u32>),
}

/// Adjacent text nodes merged into one, and empty ones dropped: the maximal runs of
/// `model::Node::Text`.
pub open spec fn merge_text(ns: Seq<RawNode>) -> Seq<RawNode>
    decreases ns.len(),
{
    if ns.len() == 0 {
        Seq::empty()
    } else {
        let rest = merge_text(ns.subrange(1, ns.len() as int));
        match ns[0] {
            RawNode::Text(t) => if t.len() == 0 {
                rest
            } else if rest.len() > 0 && rest[0] is Text {
                seq![RawNode::Text(t + rest[0]->Text_0)] + rest.subrange(1, rest.len() as int)
            } else {
                seq![RawNode::Text(t)] + rest
            },
            _ => seq![ns[0]] + rest,
        }
    }
}

// --- Leaves ----------------------------------------------------------------------------------------

/// Emits a text node of the string itself: [14] `CharData`.
pub open spec fn text_leaf() -> spec_fn(Seq<u32>) -> Seq<RawNode> {
    |s: Seq<u32>| seq![RawNode::Text(s)]
}

/// Emits a text node of the character a [66] `CharRef` refers to (§4.1).
pub open spec fn char_leaf() -> spec_fn(Seq<u32>) -> Seq<RawNode> {
    |s: Seq<u32>| seq![RawNode::Text(seq![char_ref_value(s) as u32])]
}

/// Emits a text node of the [20] `CData` of a [18] `CDSect`: between `<![CDATA[` and `]]>`.
pub open spec fn cdata_leaf() -> spec_fn(Seq<u32>) -> Seq<RawNode> {
    |s: Seq<u32>| seq![RawNode::Text(s.subrange(9, s.len() - 3))]
}

/// Emits a comment node of the content of a [15] `Comment`: between `<!--` and `-->`.
pub open spec fn comment_leaf() -> spec_fn(Seq<u32>) -> Seq<RawNode> {
    |s: Seq<u32>| seq![RawNode::Comment(s.subrange(4, s.len() - 3))]
}

/// A [16] `PI` with target `t` and content `c`: its `PITarget`, and what follows the white space
/// after it, up to `?>` (Infoset §2.4: the content excludes the target "and any white space
/// immediately following it").
pub open spec fn pi_parts(s: Seq<u32>, t: Seq<u32>, c: Seq<u32>) -> bool {
    exists|i: int, j: int|
        #![trigger s.subrange(2, i), s.subrange(j, s.len() - 2)]
        2 <= i <= j <= s.len() - 2 && t == s.subrange(2, i) && c == s.subrange(j, s.len() - 2) && p_pi_target()(t) && (
        (i == j && j == s.len() - 2) || (p_s()(s.subrange(i, j)) && pi_content()(c) && (j == s.len() - 2 || !space()(s[j]))))
}

/// A [16] `PI` as a node.
pub open spec fn pi_leaf() -> Traced<RawNode> {
    |s: Seq<u32>, o: Seq<RawNode>| p_pi()(s) && exists|t: Seq<u32>, c: Seq<u32>| #[trigger] pi_parts(s, t, c) && o == seq![RawNode::Pi(t, c)]
}

/// The nodes of a [68] `EntityRef` in content: those of its replacement text, given those of
/// names, `inner`.
pub open spec fn ref_nodes(inner: spec_fn(Seq<u32>, Seq<RawNode>) -> bool) -> Traced<RawNode> {
    |s: Seq<u32>, o: Seq<RawNode>| p_entity_ref()(s) && inner(ref_name(s), o)
}

// --- Attributes of an element ------------------------------------------------------------------

/// What the tree is read with: `standalone`, the internal subset `x0` as written (for the
/// attribute-list declarations, `dtd_roots`), and the DTD as read `x` (where references in content
/// and in specified attribute values bind).
pub struct TreeCtx {
    pub sa: bool,
    pub x0: Seq<u32>,
    pub x: Seq<u32>,
}

/// The parts of a [40] `STag` or [44] `EmptyElemTag`, traced: its element type, then each
/// attribute's name and [10] `AttValue` as written, in order.
pub open spec fn tag_parts_t() -> Traced<Seq<u32>> {
    t_cat(
        t_lang(lit(str("<")), nothing()),
        t_cat(
            t_lang(p_name_grammar(), |s: Seq<u32>| seq![s]),
            t_cat(
                t_star(
                    t_cat(
                        t_lang(p_s(), nothing()),
                        t_cat(
                            t_lang(p_name_grammar(), |s: Seq<u32>| seq![s]),
                            t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), |s: Seq<u32>| seq![s])),
                        ),
                    ),
                ),
                t_cat(t_opt(t_lang(p_s(), nothing())), t_alt(t_lang(lit(str(">")), nothing()), t_lang(lit(str("/>")), nothing()))),
            ),
        ),
    )
}

/// The `k`th `AttlistDecl` of the DTD as read gives the attribute `a` of the element type `n`
/// its default with the binding definition at `p`: where it starts in the declaration, to order
/// defaults by declaration (decision 0012, point 3).
pub open spec fn default_at(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, p: int) -> bool {
    let d = dtd_roots(ctx.sa, ctx.x0)[k].3;
    exists|v: Seq<u32>, t: Seq<u32>, e: int|
        #![trigger att_def_valued(a, t, v)(d.subrange(p, e))]
        att_default_of(ctx.sa, ctx.x0, n, a, k, v) && 0 <= p <= e <= d.len() && p_att_type()(t) && cat(
            lit(str("<!ATTLIST")),
            cat(p_s(), cat(lit(n), star(minus(p_att_def(), att_def_for(a))))),
        )(d.subrange(0, p)) && att_def_valued(a, t, v)(d.subrange(p, e)) && cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))(
            d.subrange(e, d.len() as int),
        )
}

/// The specified attribute `at`, named `a` with value `v` as written, of an element of type `n`:
/// specified, with its value normalized for its declared type (`att_norm`, `att_type_of`), its
/// references bound over the DTD as read.
pub open spec fn specified_att(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>, at: RawAttribute) -> bool {
    &&& at.name == a
    &&& at.specified
    &&& exists|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm(ctx.x, t, v, at.value)
}

/// The defaulted attribute `at` of an element of type `n`, from the `k`th `AttlistDecl`: not
/// specified, named `a`, with the default value normalized for its declared type, its references
/// bound over the declarations read before that `AttlistDecl` (decision 0009).
pub open spec fn defaulted_att(ctx: TreeCtx, n: Seq<u32>, a: Seq<u32>, k: int, at: RawAttribute) -> bool {
    &&& at.name == a
    &&& !at.specified
    &&& exists|v: Seq<u32>, t: Seq<u32>|
        #![trigger att_default_of(ctx.sa, ctx.x0, n, a, k, v), att_type_of(ctx.sa, ctx.x0, n, a, t)]
        att_default_of(ctx.sa, ctx.x0, n, a, k, v) && att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm(
            dtd_roots(ctx.sa, ctx.x0)[k].0,
            t,
            v,
            at.value,
        )
}

/// The attributes `ats` of the element whose start tag is `tag`, of type `n` (decision 0012,
/// points 2 and 3): first the specified ones, in order, then one for each attribute that has a
/// default and that the tag does not specify (and none for one it does), ordered by where their
/// binding definitions are
/// read (`default_at`: the `AttlistDecl`, then the place in it).
pub open spec fn tag_attributes(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>) -> bool {
    exists|ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>|
        #![trigger tag_parts_t()(tag, ps), ks.len(), pos.len()]
        {
            let m = ((ps.len() - 1) / 2) as int;
            let specified = Seq::new(m as nat, |i: int| ps[1 + 2 * i]);
            &&& tag_parts_t()(tag, ps)
            &&& ps.len() >= 1
            &&& ps[0] == n
            &&& m <= ats.len()
            &&& forall|i: int| 0 <= i < m ==> specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], #[trigger] ats[i])
            &&& ks.len() == ats.len() - m && pos.len() == ats.len() - m
            &&& forall|i: int| 0 <= i < ks.len() ==> !specified.contains(#[trigger] ats[m + i].name)
            &&& forall|i: int| 0 <= i < ks.len() ==> #[trigger] defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]) && default_at(
                ctx,
                n,
                ats[m + i].name,
                ks[i],
                pos[i],
            )
            &&& forall|a: Seq<u32>|
                has_default(ctx.sa, ctx.x0, n, a) && !specified.contains(a) ==> exists|i: int|
                    0 <= i < ks.len() && #[trigger] ats[m + i].name == a
            &&& forall|i: int, j: int|
                0 <= i < j < ks.len() ==> #[trigger] ks[i] < #[trigger] ks[j] || (ks[i] == ks[j] && pos[i] < pos[j])
        }
}

/// The element node `x` of a start tag `tag` whose content's nodes are `inner`: its type, its
/// attributes (`tag_attributes`), and its children, the content's nodes with text merged.
pub open spec fn element_node(ctx: TreeCtx, tag: Seq<u32>, inner: Seq<RawNode>, x: RawNode) -> bool {
    exists|e: RawElement|
        #![trigger tag_attributes(ctx, tag, e.name, e.attributes)]
        x == RawNode::Element(e) && tag_attributes(ctx, tag, e.name, e.attributes) && e.children == merge_text(inner)
}

// --- The tree grammar ------------------------------------------------------------------------------

/// Production [43] `content`, XML 1.0 (Fifth Edition) §3.1, traced to nodes, with `ec` for a
/// reference to an entity and the inner `element` as a parameter. A [66] `CharRef` is read only
/// when it refers to a legal character (§4.1, WFC Legal Character; `expansion::legal_char_ref`):
/// any other stands for no character, so a content holding one has no trace (ledger 0030, as
/// ledger 0010 for replacement texts).
pub open spec fn tree_content_with(ec: Traced<RawNode>, element: Traced<RawNode>) -> Traced<RawNode> {
    t_cat(
        t_opt(t_lang(p_char_data(), text_leaf())),
        t_star(
            t_cat(
                t_alt(
                    element,
                    t_alt(
                        t_alt(ec, t_lang(legal_char_ref(), char_leaf())),
                        t_alt(t_lang(p_cd_sect(), cdata_leaf()), t_alt(pi_leaf(), t_lang(p_comment(), comment_leaf()))),
                    ),
                ),
                t_opt(t_lang(p_char_data(), text_leaf())),
            ),
        ),
    )
}

/// Production [39] `element`, XML 1.0 (Fifth Edition) §3, traced to one element node, with the
/// inner `element` as a parameter (decision 0004).
pub open spec fn tree_element_with(ctx: TreeCtx, ec: Traced<RawNode>, element: Traced<RawNode>) -> Traced<RawNode> {
    t_alt(
        t_wrap(t_lang(p_empty_elem_tag(), nothing()), |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x)),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing()), t_cat(tree_content_with(ec, element), t_lang(p_etag(), nothing()))),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        ),
    )
}

/// Production [39], traced to nodes, nested at most `d` deep.
pub open spec fn tree_element_at(ctx: TreeCtx, ec: Traced<RawNode>, d: nat) -> Traced<RawNode>
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>, o: Seq<RawNode>| false
    } else {
        tree_element_with(ctx, ec, tree_element_at(ctx, ec, (d - 1) as nat))
    }
}

/// Production [39], traced to nodes, nested to any depth.
pub open spec fn tree_element_t(ctx: TreeCtx, ec: Traced<RawNode>) -> Traced<RawNode> {
    |s: Seq<u32>, o: Seq<RawNode>| exists|d: nat| #[trigger] tree_element_at(ctx, ec, d)(s, o)
}

/// Production [43], traced to nodes, elements nested to any depth.
pub open spec fn tree_content_t(ctx: TreeCtx, ec: Traced<RawNode>) -> Traced<RawNode> {
    |s: Seq<u32>, o: Seq<RawNode>| exists|d: nat| #[trigger] tree_content_with(ec, tree_element_at(ctx, ec, d))(s, o)
}

/// One level: the nodes `ns` a reference in content to `n` reads, given those of the references
/// in replacement texts, `inner`. An internal entity reads the nodes of its replacement text, as
/// [43] `content` (§4.4.2, Included); a predefined entity the DTD does not declare, a text node
/// of its character (§4.6). Any other reference has no nodes (decision 0012, point 5).
pub open spec fn nodes_with(ctx: TreeCtx, inner: spec_fn(Seq<u32>, Seq<RawNode>) -> bool) -> spec_fn(Seq<u32>, Seq<RawNode>) -> bool {
    |n: Seq<u32>, ns: Seq<RawNode>|
        if exists|r: Seq<u32>| rt_of(ctx.x, n, r) {
            exists|r: Seq<u32>| rt_of(ctx.x, n, r) && tree_content_t(ctx, ref_nodes(inner))(r, ns)
        } else {
            predefined_entity(n) && !ge_declared_in(ctx.x, n) && ns == seq![RawNode::Text(seq![predefined_char(n)])]
        }
}

/// The nodes read through references nested at most `f` deep.
pub open spec fn nodes_at(ctx: TreeCtx, f: nat) -> spec_fn(Seq<u32>, Seq<RawNode>) -> bool
    decreases f,
{
    if f == 0 {
        |n: Seq<u32>, ns: Seq<RawNode>| false
    } else {
        nodes_with(ctx, nodes_at(ctx, (f - 1) as nat))
    }
}

/// The context of the document `t` with internal subset `x0`.
pub open spec fn tree_ctx(t: Seq<u32>, x0: Seq<u32>) -> TreeCtx {
    TreeCtx { sa: doc_standalone(t), x0, x: dtd_text(t, x0) }
}

/// The raw tree `e` of the document `s` (decision 0012, points 1 and 4): the document element
/// of `le_norm(s)`, read with its DTD as read, as one element node.
pub open spec fn doc_tree(s: Seq<u32>, e: RawElement) -> bool {
    let t = le_norm(s);
    exists|x0: Seq<u32>, i: int, j: int, f: nat|
        #![trigger doc_split_raw(t, x0, i, j), nodes_at(tree_ctx(t, x0), f)]
        doc_split_raw(t, x0, i, j) && tree_element_t(tree_ctx(t, x0), ref_nodes(nodes_at(tree_ctx(t, x0), f)))(
            t.subrange(i, j),
            seq![RawNode::Element(e)],
        )
}

// --- References the tree cannot hold ---------------------------------------------------------------

/// A reference to `n`, bound over `x`, that has no replacement text and is not a predefined entity
/// that `x` does not declare: an external parsed entity, or an undeclared name (decision 0012,
/// point 5).
pub open spec fn unread_ref(x: Seq<u32>, n: Seq<u32>) -> bool {
    &&& !exists|r: Seq<u32>| rt_of(x, n, r)
    &&& !(predefined_entity(n) && !ge_declared_in(x, n))
}

/// The reference `(a, n)` is `(b, m)`, or reached from it through replacement texts, over `x`.
pub open spec fn reaches(x: Seq<u32>, b: bool, m: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    (b, m) == (a, n) || exists|k: nat| #[trigger] ref_path(x, b, m, a, n, k)
}

/// Rule `OUT-OF-SCOPE-UNREAD-ENTITY` (decision 0012, point 5): `le_norm(s)` reads a reference
/// that `unread_ref` holds of: in its document element (in content or in a specified attribute
/// value) or in a replacement text read from there, over the DTD as read; or in a default value
/// applied to one of its elements, or a replacement text read from it, over the declarations read
/// before that default's `AttlistDecl`.
pub open spec fn out_of_scope_unread(s: Seq<u32>) -> bool {
    let t = le_norm(s);
    exists|x0: Seq<u32>, i: int, j: int|
        #![trigger doc_split_raw(t, x0, i, j)]
        doc_split_raw(t, x0, i, j) && ({
            let x = dtd_text(t, x0);
            let sa = doc_standalone(t);
            ||| exists|ns: Seq<(bool, Seq<u32>)>, k: int, a: bool, n: Seq<u32>|
                #![trigger element_refs()(t.subrange(i, j), ns), ns[k], reaches(x, ns[k].0, ns[k].1, a, n)]
                element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len() && reaches(x, ns[k].0, ns[k].1, a, n) && unread_ref(x, n)
            ||| exists|f: nat, ts: Seq<Seq<u32>>, q: int, names: Seq<Seq<u32>>, att: Seq<u32>, kd: int, v: Seq<u32>, vs: Seq<(bool, Seq<u32>)>, kv: int, a: bool, n: Seq<u32>|
                #![trigger tag_element_t(ref_tags(tags_at(x, f)))(t.subrange(i, j), ts), crate::defaults::tag_names_t()(ts[q], names), att_default_of(sa, x0, names[0], att, kd, v), att_value_t(nothing(), nothing(), name_leaf(true))(v, vs), vs[kv], reaches(dtd_roots(sa, x0)[kd].0, vs[kv].0, vs[kv].1, a, n)]
                tag_element_t(ref_tags(tags_at(x, f)))(t.subrange(i, j), ts) && 0 <= q < ts.len() && crate::defaults::tag_names_t()(ts[q], names)
                    && names.len() >= 1 && !names.subrange(1, names.len() as int).contains(att) && att_default_of(sa, x0, names[0], att, kd, v)
                    && att_value_t(nothing(), nothing(), name_leaf(true))(v, vs) && 0 <= kv < vs.len() && reaches(
                    dtd_roots(sa, x0)[kd].0,
                    vs[kv].0,
                    vs[kv].1,
                    a,
                    n,
                ) && unread_ref(dtd_roots(sa, x0)[kd].0, n)
        })
}

// --- Element Type Match in replacement texts -------------------------------------------------------

/// WFC: Element Type Match, XML 1.0 (Fifth Edition) §3, in the replacement texts read in content
/// (§4.3.2: a parsed entity referenced in content is well-formed content; ledger 0042): at the
/// split of `le_norm(s)`, every replacement text that the document element reads in content,
/// directly or through other replacement texts, over the DTD as read, is [43] `content` whose
/// elements, at every depth, have an end tag with the start tag's `Name`
/// (`content_with(wfc_element_type_match())`). The document element as written is checked by
/// `wfc_element_type_match` itself; P-43-CONTENT checks [43] alone on replacement texts.
pub open spec fn entities_element_type_match(s: Seq<u32>) -> bool {
    let t = le_norm(s);
    forall|x0: Seq<u32>, i: int, j: int, ns: Seq<(bool, Seq<u32>)>, k: int, n: Seq<u32>, r: Seq<u32>|
        #![trigger doc_split_raw(t, x0, i, j), element_refs()(t.subrange(i, j), ns), ns[k], reaches(dtd_text(t, x0), ns[k].0, ns[k].1, false, n), rt_of(dtd_text(t, x0), n, r)]
        doc_split_raw(t, x0, i, j) && p_element()(t.subrange(i, j)) && element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len()
            && reaches(dtd_text(t, x0), ns[k].0, ns[k].1, false, n) && rt_of(dtd_text(t, x0), n, r) ==> content_with(
            wfc_element_type_match(),
        )(r)
}

} // verus!
