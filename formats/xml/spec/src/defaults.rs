//! Attribute defaults and the tree's measures: XML 1.0 (Fifth Edition) §3.3.2 (decision 0012,
//! point 3).
//!
//! An element receives, for each attribute its tag does not specify, the default value of the
//! attribute's binding definition in the DTD as read (`att_default_of`). Each such application
//! copies the value into the tree, so it is charged to the expansion budget, once per element
//! (`default_measure`). `tree_measures` adds these charges, over every start tag of the document
//! element and of the replacement texts it reads (`tag_element_t`), to the document's measures
//! (`doc_measures`).

#[cfg(verus_only)]
use crate::attlist::{p_att_def, p_att_type};
#[cfg(verus_only)]
use crate::common::{p_att_value, p_s};
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{
    att_value_t, combine_doc, combine_measures, content_t_with, doc_measures, doc_split_raw,
    measure_at, measures_of, name_leaf, nothing, ref_name, rt_of,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::normalize::{att_def_for, attlist_declares};
#[cfg(verus_only)]
use crate::params::{DefaultRoot, doc_standalone, dtd_roots, dtd_text};
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::p_entity_ref;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

// --- Default values, §3.3.2 ---------------------------------------------------------------------

/// Production [53] `AttDef`, XML 1.0 (Fifth Edition) §3.3, with its `Name` fixed to `a`, its [54]
/// `AttType` to `t`, and a [60] `DefaultDecl` that gives the default value `v`, a [10] `AttValue`,
/// plain or `#FIXED` (§3.3.2).
pub open spec fn att_def_valued(a: Seq<u32>, t: Seq<u32>, v: Seq<u32>) -> Lang {
    cat(
        p_s(),
        cat(lit(a), cat(p_s(), cat(lit(t), cat(p_s(), cat(opt(cat(lit(str("#FIXED")), p_s())), lit(v)))))),
    )
}

/// The [52] `AttlistDecl` `d` is for the element type `n`, and its first [53] `AttDef` for the
/// attribute `a` gives it the default value `v`: XML 1.0 (Fifth Edition) §3.3 (the first
/// definition binds) and §3.3.2. As `normalize::attlist_binds`, with the definition's
/// `DefaultDecl` a value.
pub open spec fn attlist_default(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, v: Seq<u32>) -> bool {
    &&& p_name_grammar()(n)
    &&& p_name_grammar()(a)
    &&& p_att_value()(v)
    &&& exists|t: Seq<u32>|
        #![trigger att_def_valued(a, t, v)]
        p_att_type()(t) && cat(
            lit(str("<!ATTLIST")),
            cat(
                p_s(),
                cat(
                    lit(n),
                    cat(
                        star(minus(p_att_def(), att_def_for(a))),
                        cat(att_def_valued(a, t, v), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))),
                    ),
                ),
            ),
        )(d)
}

/// The attribute `a` of the element type `n` has the default value `v`, from its binding
/// definition in the `k`th `AttlistDecl` of the DTD as read from the internal subset `x0`
/// (`dtd_roots`), with `sa` the document's `standalone`: XML 1.0 (Fifth Edition) §3.3.2. The
/// binding definition is the first, as for `normalize::att_type_of`; a declaration that is not
/// read and processed (§5.1) does not count.
pub open spec fn att_default_of(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>, k: int, v: Seq<u32>) -> bool {
    let rs = dtd_roots(sa, x0);
    &&& 0 <= k < rs.len()
    &&& attlist_default(rs[k].3, n, a, v)
    &&& forall|k2: int| 0 <= k2 < k ==> !#[trigger] attlist_declares(rs[k2].3, n, a)
}

/// The attribute `a` has a default value for the element type `n`.
pub open spec fn has_default(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>) -> bool {
    exists|k: int, v: Seq<u32>| #[trigger] att_default_of(sa, x0, n, a, k, v)
}

// --- What a tag specifies -----------------------------------------------------------------------

/// Emits the string itself, as one item.
pub open spec fn whole() -> spec_fn(Seq<u32>) -> Seq<Seq<u32>> {
    |s: Seq<u32>| seq![s]
}

/// The names of a [40] `STag` or [44] `EmptyElemTag`, XML 1.0 (Fifth Edition) §3.1, traced: its
/// element type, then the names of the attributes it specifies, in order. Each [41] `Attribute`
/// is `Name Eq AttValue`.
pub open spec fn tag_names_t() -> Traced<Seq<u32>> {
    t_cat(
        t_lang(lit(str("<")), nothing()),
        t_cat(
            t_lang(p_name_grammar(), whole()),
            t_cat(
                t_star(
                    t_cat(
                        t_lang(p_s(), nothing()),
                        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing()))),
                    ),
                ),
                t_cat(t_opt(t_lang(p_s(), nothing())), t_alt(t_lang(lit(str(">")), nothing()), t_lang(lit(str("/>")), nothing()))),
            ),
        ),
    )
}

// --- The measure of an application ----------------------------------------------------------------

/// The measure `m` of applying the default value `v`, declared in the `AttlistDecl` `r` of the
/// DTD as read, to one element (decision 0012, point 3): the depth and count of expanding its
/// references over the declarations read before `r` (where they bind, decision 0009), as
/// `expansion::root_measure` measures them, and as size the value as written between its quotes
/// plus every replacement text those expansions copy, plus one for the attribute it adds to the
/// element (ledger 0061). That bounds the applied value, before or after its spaces are collapsed,
/// and the work of expanding it again, and an empty default still costs its application.
pub open spec fn default_measure(r: DefaultRoot, v: Seq<u32>, m: (nat, nat, nat)) -> bool {
    exists|ns: Seq<(bool, Seq<u32>)>, f: nat, mm: (nat, nat, nat)|
        #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v, ns), measures_of(measure_at(r.0, f), ns, mm)]
        v.len() >= 2 && att_value_t(nothing(), nothing(), name_leaf(true))(v, ns) && measures_of(measure_at(r.0, f), ns, mm)
            && m == (mm.0, mm.1, (v.len() - 2) as nat + mm.2 + 1)
}

/// The measure `m` of applying the default value of the attribute `a` of the element type `n`
/// (§3.3.2): the `default_measure` of the value of its binding definition (`att_default_of`), in
/// the `AttlistDecl` of the DTD as read that holds it, with the name `a` the application copies
/// onto the element added to its size (ledger 0062).
pub open spec fn att_default_measure(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>, m: (nat, nat, nat)) -> bool {
    exists|k: int, v: Seq<u32>, dm: (nat, nat, nat)|
        #![trigger att_default_of(sa, x0, n, a, k, v), default_measure(dtd_roots(sa, x0)[k], v, dm)]
        att_default_of(sa, x0, n, a, k, v) && default_measure(dtd_roots(sa, x0)[k], v, dm) && m == (dm.0, dm.1, dm.2 + a.len())
}

/// The measure `m` of the defaults applied to the element whose start tag is `tag`: one
/// `default_measure` for each attribute that has a default value for its element type and that
/// the tag does not specify (§3.3.2), combined as references side by side are
/// (`combine_measures`). `as` lists those attributes once each, in any order: combining does not
/// depend on it.
pub open spec fn tag_default_measure(sa: bool, x0: Seq<u32>, tag: Seq<u32>, m: (nat, nat, nat)) -> bool {
    exists|names: Seq<Seq<u32>>, as_: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>|
        #![trigger tag_names_t()(tag, names), combine_measures(ms), as_.len()]
        {
            let n = names[0];
            let specified = names.subrange(1, names.len() as int);
            &&& tag_names_t()(tag, names)
            &&& names.len() >= 1
            &&& as_.no_duplicates()
            &&& forall|a: Seq<u32>| #[trigger] as_.contains(a) <==> (has_default(sa, x0, n, a) && !specified.contains(a))
            &&& ms.len() == as_.len()
            &&& forall|i: int| 0 <= i < as_.len() ==> #[trigger] att_default_measure(sa, x0, n, as_[i], ms[i])
            &&& m == combine_measures(ms)
        }
}

/// The measures `ms` of the defaults applied to the elements whose start tags are `tags`, one
/// each, combined.
pub open spec fn tags_measure(sa: bool, x0: Seq<u32>, tags: Seq<Seq<u32>>, m: (nat, nat, nat)) -> bool {
    exists|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == tags.len() && (forall|i: int| 0 <= i < tags.len() ==> tag_default_measure(sa, x0, tags[i], #[trigger] ms[i]))
            && m == combine_measures(ms)
}

// --- The start tags of the document ---------------------------------------------------------------
//
// Production [39] `element` and [43] `content` as a traced grammar whose trace is the start tags
// ([40] `STag` and [44] `EmptyElemTag`) in document order, with the start tags of each
// replacement text a reference in content reads in its place (§4.4.2, Included), at each depth.

/// Emits the start tags of the replacement text of a [68] `EntityRef` in content, given those
/// of names, `inner`.
pub open spec fn ref_tags(inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> Traced<Seq<u32>> {
    |s: Seq<u32>, o: Seq<Seq<u32>>| p_entity_ref()(s) && inner(ref_name(s), o)
}

/// Production [39] `element`, XML 1.0 (Fifth Edition) §3, with its start tag as one item and
/// the inner `element` as the parameter `element` (decision 0004).
pub open spec fn tag_element_t_with(ec: Traced<Seq<u32>>, element: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    t_alt(
        t_lang(p_empty_elem_tag(), whole()),
        t_cat(t_lang(p_stag(), whole()), t_cat(content_t_with(nothing(), nothing(), ec, element), t_lang(p_etag(), nothing()))),
    )
}

/// Production [39], with start tags as items, nested at most `d` deep.
pub open spec fn tag_element_t_at(ec: Traced<Seq<u32>>, d: nat) -> Traced<Seq<u32>>
    decreases d,
{
    if d == 0 {
        |s: Seq<u32>, o: Seq<Seq<u32>>| false
    } else {
        tag_element_t_with(ec, tag_element_t_at(ec, (d - 1) as nat))
    }
}

/// Production [39], with start tags as items, nested to any depth.
pub open spec fn tag_element_t(ec: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    |s: Seq<u32>, o: Seq<Seq<u32>>| exists|d: nat| #[trigger] tag_element_t_at(ec, d)(s, o)
}

/// Production [43] `content`, with start tags as items, elements nested to any depth.
pub open spec fn tag_content_t(ec: Traced<Seq<u32>>) -> Traced<Seq<u32>> {
    |s: Seq<u32>, o: Seq<Seq<u32>>| exists|d: nat| #[trigger] content_t_with(nothing(), nothing(), ec, tag_element_t_at(ec, d))(s, o)
}

/// One level: the start tags `ts` that a reference in content to `n` reads, given those of the
/// references in replacement texts, `inner`. An internal entity reads the start tags of its
/// replacement text, as [43] `content`; any other reference reads none (`expansion::exp_with`).
pub open spec fn tags_with(x: Seq<u32>, inner: spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool) -> spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool {
    |n: Seq<u32>, ts: Seq<Seq<u32>>|
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            exists|r: Seq<u32>| rt_of(x, n, r) && tag_content_t(ref_tags(inner))(r, ts)
        } else {
            ts.len() == 0
        }
}

/// The start tags read through references nested at most `f` deep.
pub open spec fn tags_at(x: Seq<u32>, f: nat) -> spec_fn(Seq<u32>, Seq<Seq<u32>>) -> bool
    decreases f,
{
    if f == 0 {
        |n: Seq<u32>, ts: Seq<Seq<u32>>| false
    } else {
        tags_with(x, tags_at(x, (f - 1) as nat))
    }
}

// --- The tree's measures ----------------------------------------------------------------------------

/// The measures `m` of the tree of the document `s` (decision 0012, point 3): its measures as a
/// document (`doc_measures`), combined with the measures of the defaults applied to every
/// element, those read through references in content included (`tags_measure` over the start
/// tags `ts` of its document element, `tag_element_t`, the references bound over the DTD as read).
pub open spec fn tree_measures(s: Seq<u32>, m: (nat, nat, nat)) -> bool {
    exists|x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>, md: (nat, nat, nat), mt: (nat, nat, nat)|
        #![trigger doc_split_raw(s, x0, i, j), tags_at(dtd_text(s, x0), f), tags_measure(doc_standalone(s), x0, ts, mt), doc_measures(s, md)]
        doc_split_raw(s, x0, i, j) && doc_measures(s, md) && tag_element_t(ref_tags(tags_at(dtd_text(s, x0), f)))(
            s.subrange(i, j),
            ts,
        ) && tags_measure(doc_standalone(s), x0, ts, mt) && m == combine_doc(md, mt)
}

} // verus!
