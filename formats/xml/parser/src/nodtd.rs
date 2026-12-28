//! Documents without a document type declaration (decision 0027): what the spec's outcome
//! (`outcome::spec_document_result`) reads of the DTD when the prolog holds no [28] `doctypedecl`.
//! The internal subset is empty, the DTD as read from it is empty, and so no general entity is
//! declared or bound: only the five predefined names are declared (`entities::declared_names`),
//! and no name is bound to an unparsed or external entity (`entities::not_bound`).
//!
//! From those facts, each step of the spec's cascade that reads the DTD is settled: the reading has
//! no event, expansion fails only by Legal Character or Entity Declared on the document element's
//! own references (`lemma_expansion_nodtd`), Element Type Match in replacement texts holds, the DTD
//! side of the namespace name rules is the element's reference names, `OUT-OF-SCOPE-UNREAD-ENTITY`
//! is a reference to a name other than the five, and no limit of expansion or of the tree is
//! reached. `nodtd_result` is the cascade with those steps settled, and `lemma_document_nodtd`
//! proves it equal to `spec_document_result`: the outcome the fused pass will be proven to give.

#![allow(unused_imports)]

#[cfg(verus_only)]
use crate::check::lemma_subset_of;
#[cfg(verus_only)]
use crate::skeleton::{Skeleton, skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::{
    att_default_measure, has_default, ref_tags, tag_default_measure, tag_element_t, tag_names_t,
    tags_at, tags_measure, tree_measures,
};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{p_int_subset, spec_int_subset_result, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::element_in;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{
    declared_names, ge_binds, ge_decl_def, ge_decl_named, ge_declared_in, int_subset_without_ge,
    not_bound, predefined_entity,
};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{Budget, budget_lim, doc_split_raw, dtd_fails, dtd_limit};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    combine_doc, combine_measures, dflt_measures, doc_measures, dtd_measure, exceeds, measure_at,
    measures_of, over, rt_of,
};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{element_refs, ref_edge, ref_path};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::split::lemma_doc_split_unique;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unread::{unread_a, unread_b};
#[cfg(verus_only)]
use pruvo_xml_spec::model::Limit;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{ns_p_nc_name, ns_p_qname};
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
#[cfg(verus_only)]
use pruvo_xml_spec::nsnames::{decls_n, dtd_ncnames, dtd_qnames, names_of};
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::split_at;
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::subset_of;
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::tree_exceeds;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{
    Read, ReadB, doc_standalone, dtd_read, dtd_read_at, dtd_read_b, dtd_text, read_text,
};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{dtd_roots, roots_text};
#[cfg(verus_only)]
use pruvo_xml_spec::rules::Rule;
use pruvo_xml_spec::rules::WfResult;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{out_of_scope_unread, reaches, unread_ref};
use vstd::prelude::*;

verus! {

/// The skeleton `s` of the document `t` has no document type declaration.
pub open spec fn no_doctype(t: Seq<u32>, s: Skeleton) -> bool {
    skeleton_ok(t, s) && s.doctype is None
}

/// Without a document type declaration, the internal subset is empty and meets [28b] and WFC PEs
/// in Internal Subset (`dtd::spec_int_subset_result`).
pub proof fn lemma_subset_empty(t: Seq<u32>, s: Skeleton)
    requires
        no_doctype(t, s),
    ensures
        subset_of(t) == Seq::<u32>::empty(),
        spec_int_subset_result(subset_of(t)) == WfResult::WellFormed,
{
    lemma_subset_of(t, s);
    assert(skel_subset(s) is None);
    assert(p_int_subset()(Seq::<u32>::empty()));
    assert(wfc_pes_in_internal_subset()(Seq::<u32>::empty()));
}

/// Reading an empty internal subset reads nothing, at any fuel.
proof fn lemma_read_empty(f: nat, sa: bool)
    ensures
        dtd_read_at(f, sa, Seq::<u32>::empty()) == Read::Ok(Seq::<u32>::empty(), false),
{
}

/// Reading an empty internal subset succeeds and reads nothing (`params::dtd_read`).
pub proof fn lemma_dtd_read_empty(sa: bool)
    ensures
        dtd_read(sa, Seq::<u32>::empty()) == Read::Ok(Seq::<u32>::empty(), false),
{
    let e = Seq::<u32>::empty();
    lemma_read_empty(0, sa);
    assert(!(dtd_read_at(0, sa, e) is Fuel));
    let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, e) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, e) is Fuel;
    if exists|f: nat| !(#[trigger] dtd_read_at(f, sa, e) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, e) is Fuel {
        lemma_read_empty(f, sa);
    } else {
        assert(forall|g: nat| g < 0 ==> dtd_read_at(g, sa, e) is Fuel);
    }
    assert(dtd_read(sa, e) == Read::Ok(e, false));
}

/// The DTD as read from an empty internal subset is empty (`params::dtd_text`).
pub proof fn lemma_dtd_text_empty(t: Seq<u32>)
    ensures
        dtd_text(t, Seq::<u32>::empty()) == Seq::<u32>::empty(),
{
    assert(wfc_pes_in_internal_subset()(Seq::<u32>::empty()));
    lemma_dtd_read_empty(doc_standalone(t));
}

/// No declaration matches the empty text: a [71] `GEDecl` starts with `<!ENTITY`.
proof fn lemma_no_decl_in_empty(n: Seq<u32>, def: Lang)
    ensures
        !ge_decl_def(n, def)(Seq::<u32>::empty()),
        !ge_decl_named(n)(Seq::<u32>::empty()),
{
    reveal_strlit("<!ENTITY");
    let e = Seq::<u32>::empty();
    assert(str("<!ENTITY").len() == 8);
    assert forall|i: int| 0 <= i <= e.len() implies !lit(str("<!ENTITY"))(#[trigger] e.subrange(0, i)) by {
        assert(e.subrange(0, i).len() == 0);
    }
}

/// An empty text declares no general entity, and binds none.
pub proof fn lemma_empty_declares_none(n: Seq<u32>, def: Lang)
    ensures
        !ge_declared_in(Seq::<u32>::empty(), n),
        !ge_binds(Seq::<u32>::empty(), n, def),
        declared_names(Seq::<u32>::empty())(n) == predefined_entity(n),
        not_bound(Seq::<u32>::empty(), def)(n),
{
    let e = Seq::<u32>::empty();
    lemma_no_decl_in_empty(n, def);
    assert forall|i: int| 0 <= i <= e.len() implies !(p_int_subset()(e.subrange(0, i)) && #[trigger] cat(ge_decl_named(n), p_int_subset())(
        e.subrange(i, e.len() as int),
    )) by {
        let r = e.subrange(i, e.len() as int);
        assert(r =~= e);
        assert forall|j: int| 0 <= j <= r.len() implies !(ge_decl_named(n)(#[trigger] r.subrange(0, j)) && p_int_subset()(r.subrange(j, r.len() as int))) by {
            assert(r.subrange(0, j) =~= e);
        }
    }
    assert forall|i: int| 0 <= i <= e.len() implies !(int_subset_without_ge(n)(e.subrange(0, i)) && #[trigger] cat(ge_decl_def(n, def), p_int_subset())(
        e.subrange(i, e.len() as int),
    )) by {
        let r = e.subrange(i, e.len() as int);
        assert(r =~= e);
        assert forall|j: int| 0 <= j <= r.len() implies !(ge_decl_def(n, def)(#[trigger] r.subrange(0, j)) && p_int_subset()(r.subrange(j, r.len() as int))) by {
            assert(r.subrange(0, j) =~= e);
        }
    }
}

/// Without a document type declaration the document splits one way, around the skeleton's
/// document element, with an empty internal subset.
pub proof fn lemma_split_nodtd(t: Seq<u32>, s: Skeleton, x0: Seq<u32>, i: int, j: int)
    requires
        no_doctype(t, s),
        doc_split_raw(t, x0, i, j),
        p_element()(t.subrange(i, j)),
    ensures
        x0 == Seq::<u32>::empty(),
        i == s.body.el_start,
        j == s.body.el_end,
{
    let x = sub_x(t, skel_subset(s));
    assert(split_at(t, x, s.body.el_start as int, s.body.el_end as int));
    lemma_doc_split_unique(t, x, s.body.el_start as int, s.body.el_end as int, x0, i, j);
}

/// The budgeted reading of an empty internal subset reads nothing and measures nothing
/// (`params::dtd_read_b`, decision 0008).
pub proof fn lemma_read_b_empty(sa: bool, lim: (nat, nat, nat))
    ensures
        dtd_read_b(sa, lim, Seq::<u32>::empty()) == ReadB::Ok(Seq::<u32>::empty(), false, (0nat, 0nat, 0nat)),
{
}

/// Without a document type declaration the budgeted reading neither fails nor reaches a limit
/// (`expansion::dtd_fails`, `dtd_limit`).
pub proof fn lemma_no_read_events(t: Seq<u32>, s: Skeleton, b: Budget)
    requires
        no_doctype(t, s),
    ensures
        forall|r: Rule| !#[trigger] dtd_fails(t, b, r),
        forall|l: Limit| !#[trigger] dtd_limit(t, b, l),
{
    let e = Seq::<u32>::empty();
    lemma_read_b_empty(doc_standalone(t), budget_lim(b));
    assert forall|r: Rule| !#[trigger] dtd_fails(t, b, r) by {
        if dtd_fails(t, b, r) {
            let (x0, i, j) = choose|x0: Seq<u32>, i: int, j: int|
                #[trigger] doc_split_raw(t, x0, i, j) && p_element()(t.subrange(i, j)) && dtd_read_b(doc_standalone(t), budget_lim(b), x0)
                    == ReadB::Fail(r);
            lemma_split_nodtd(t, s, x0, i, j);
        }
    }
    assert forall|l: Limit| !#[trigger] dtd_limit(t, b, l) by {
        if dtd_limit(t, b, l) {
            let (x0, i, j) = choose|x0: Seq<u32>, i: int, j: int|
                #[trigger] doc_split_raw(t, x0, i, j) && p_element()(t.subrange(i, j)) && dtd_read_b(doc_standalone(t), budget_lim(b), x0)
                    == ReadB::Limit(l);
            lemma_split_nodtd(t, s, x0, i, j);
        }
    }
}

/// Measures that are all zero combine to zero.
proof fn lemma_combine_zero(ms: Seq<(nat, nat, nat)>)
    requires
        forall|k: int| 0 <= k < ms.len() ==> #[trigger] ms[k] == (0nat, 0nat, 0nat),
    ensures
        combine_measures(ms) == (0nat, 0nat, 0nat),
    decreases ms.len(),
{
    if ms.len() > 0 {
        let r = ms.subrange(1, ms.len() as int);
        assert forall|k: int| 0 <= k < r.len() implies #[trigger] r[k] == (0nat, 0nat, 0nat) by {
            assert(r[k] == ms[k + 1]);
        }
        lemma_combine_zero(r);
    }
}

/// Over an empty DTD, every reference measures zero, and so do references in any number.
proof fn lemma_refs_measure_zero(f: nat, ns: Seq<(bool, Seq<u32>)>, me: (nat, nat, nat))
    requires
        measures_of(measure_at(Seq::<u32>::empty(), f), ns, me),
    ensures
        me == (0nat, 0nat, 0nat),
{
    let e = Seq::<u32>::empty();
    let ms = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> measure_at(e, f)(ns[i].0, ns[i].1, #[trigger] ms[i]))
            && me == combine_measures(ms);
    assert forall|k: int| 0 <= k < ms.len() implies #[trigger] ms[k] == (0nat, 0nat, 0nat) by {
        assert(measure_at(e, f)(ns[k].0, ns[k].1, ms[k]));
        assert(f > 0);
        assert forall|r: Seq<u32>| !rt_of(e, ns[k].1, r) by {}
    }
    lemma_combine_zero(ms);
}

/// The reading of an empty internal subset measures zero (`expansion::dtd_measure`).
proof fn lemma_md_zero(t: Seq<u32>, md: (nat, nat, nat))
    requires
        dtd_measure(t, Seq::<u32>::empty(), md),
    ensures
        md == (0nat, 0nat, 0nat),
{
    let sa = doc_standalone(t);
    let lim = choose|lim: (nat, nat, nat)|
        match #[trigger] dtd_read_b(sa, lim, Seq::<u32>::empty()) {
            ReadB::Ok(_, _, u) => u == md,
            _ => false,
        };
    lemma_read_b_empty(sa, lim);
}

/// An empty internal subset has no default values, so they measure zero
/// (`expansion::dflt_measures`).
proof fn lemma_mdf_zero(t: Seq<u32>, mdf: (nat, nat, nat))
    requires
        dflt_measures(t, Seq::<u32>::empty(), mdf),
    ensures
        mdf == (0nat, 0nat, 0nat),
{
    let e = Seq::<u32>::empty();
    let sa = doc_standalone(t);
    lemma_dtd_read_empty(sa);
    let fr = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, e) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, e) is Fuel;
    assert(roots_text(fr, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), e) =~= Seq::<pruvo_xml_spec::params::DefaultRoot>::empty());
    assert(dtd_roots(sa, e).len() == 0);
    let msd = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == dtd_roots(sa, e).len() && (forall|k: int|
            0 <= k < ms.len() ==> pruvo_xml_spec::expansion::root_measure(dtd_roots(sa, e)[k], #[trigger] ms[k])) && mdf == combine_measures(ms);
    lemma_combine_zero(msd);
}

/// A split of a document without a document type declaration whose element has references `ns`
/// has an empty internal subset.
proof fn lemma_split_refs(t: Seq<u32>, s: Skeleton, x0: Seq<u32>, i: int, j: int, ns: Seq<(bool, Seq<u32>)>)
    requires
        no_doctype(t, s),
        doc_split_raw(t, x0, i, j),
        pruvo_xml_spec::expansion::element_refs()(t.subrange(i, j), ns),
    ensures
        x0 == Seq::<u32>::empty(),
{
    pruvo_xml_spec::interp::refscan::lemma_refs_scan();
    lemma_split_nodtd(t, s, x0, i, j);
}

/// Without a document type declaration the document's measures are zero (`expansion::doc_measures`).
#[verifier::spinoff_prover]
pub proof fn lemma_doc_measures_zero(t: Seq<u32>, s: Skeleton)
    requires
        no_doctype(t, s),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] doc_measures(t, m) ==> m == (0nat, 0nat, 0nat),
{
    hide(pruvo_xml_spec::expansion::element_refs);
    hide(doc_split_raw);
    hide(dtd_measure);
    hide(dflt_measures);
    hide(measures_of);
    lemma_dtd_text_empty(t);
    assert forall|m: (nat, nat, nat)| #[trigger] doc_measures(t, m) implies m == (0nat, 0nat, 0nat) by {
        let (x0, i, j, ns, f, md, mdf, me) = choose|
            x0: Seq<u32>,
            i: int,
            j: int,
            ns: Seq<(bool, Seq<u32>)>,
            f: nat,
            md: (nat, nat, nat),
            mdf: (nat, nat, nat),
            me: (nat, nat, nat),
        |
            #![trigger doc_split_raw(t, x0, i, j), measures_of(measure_at(dtd_text(t, x0), f), ns, me), dtd_measure(t, x0, md), dflt_measures(t, x0, mdf)]
            doc_split_raw(t, x0, i, j) && dtd_measure(t, x0, md) && dflt_measures(t, x0, mdf) && pruvo_xml_spec::expansion::element_refs()(
                t.subrange(i, j),
                ns,
            ) && measures_of(measure_at(dtd_text(t, x0), f), ns, me) && m == combine_doc(combine_doc(md, mdf), me);
        lemma_split_refs(t, s, x0, i, j, ns);
        lemma_md_zero(t, md);
        lemma_mdf_zero(t, mdf);
        lemma_refs_measure_zero(f, ns, me);
    }
}

/// Without a document type declaration the document exceeds no limit of any budget
/// (`expansion::exceeds`, decision 0008).
pub proof fn lemma_no_exceeds(t: Seq<u32>, s: Skeleton, b: Budget)
    requires
        no_doctype(t, s),
    ensures
        forall|l: Limit| !#[trigger] exceeds(t, b, l),
{
    lemma_doc_measures_zero(t, s);
    assert forall|l: Limit| !#[trigger] exceeds(t, b, l) by {
        assert forall|m: (nat, nat, nat)| #[trigger] doc_measures(t, m) implies !over(l, m, b) by {}
    }
}

/// An empty internal subset gives no start tag a default value, so each adds nothing to the
/// tree's measures (`defaults::tag_default_measure`).
proof fn lemma_tag_zero(sa: bool, tag: Seq<u32>, m: (nat, nat, nat))
    requires
        tag_default_measure(sa, Seq::<u32>::empty(), tag, m),
    ensures
        m == (0nat, 0nat, 0nat),
{
    let e = Seq::<u32>::empty();
    lemma_no_roots(sa);
    let (names, as_, ms) = choose|names: Seq<Seq<u32>>, as_: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>|
        #![trigger tag_names_t()(tag, names), combine_measures(ms), as_.len()]
        {
            let n = names[0];
            let specified = names.subrange(1, names.len() as int);
            &&& tag_names_t()(tag, names)
            &&& names.len() >= 1
            &&& as_.no_duplicates()
            &&& forall|a: Seq<u32>| #[trigger] as_.contains(a) <==> (has_default(sa, e, n, a) && !specified.contains(a))
            &&& ms.len() == as_.len()
            &&& forall|i: int| 0 <= i < as_.len() ==> #[trigger] att_default_measure(sa, e, n, as_[i], ms[i])
            &&& m == combine_measures(ms)
        };
    if as_.len() > 0 {
        assert(as_.contains(as_[0]));
        assert(!has_default(sa, e, names[0], as_[0]));
    }
    assert(ms.len() == 0);
}

/// Without a document type declaration the tree's measures are zero, so it exceeds no limit of
/// any budget (`outcome::tree_exceeds`, decision 0012).
pub proof fn lemma_no_tree_exceeds(t: Seq<u32>, s: Skeleton, b: Budget)
    requires
        no_doctype(t, s),
    ensures
        forall|l: Limit| !#[trigger] tree_exceeds(t, b, l),
{
    lemma_doc_measures_zero(t, s);
    let sa = doc_standalone(t);
    assert forall|m: (nat, nat, nat)| #[trigger] tree_measures(t, m) implies m == (0nat, 0nat, 0nat) by {
        let (x0, i, j, f, ts, md, mt) = choose|x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>, md: (nat, nat, nat), mt: (nat, nat, nat)|
            #![trigger doc_split_raw(t, x0, i, j), tags_at(dtd_text(t, x0), f), tags_measure(doc_standalone(t), x0, ts, mt), doc_measures(t, md)]
            doc_split_raw(t, x0, i, j) && doc_measures(t, md) && tag_element_t(ref_tags(tags_at(dtd_text(t, x0), f)))(t.subrange(i, j), ts)
                && tags_measure(doc_standalone(t), x0, ts, mt) && m == combine_doc(md, mt);
        lemma_split_tags(t, s, x0, i, j, f, ts);
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ts.len() && (forall|k: int| 0 <= k < ts.len() ==> tag_default_measure(sa, x0, ts[k], #[trigger] ms[k])) && mt
                == combine_measures(ms);
        assert forall|k: int| 0 <= k < ms.len() implies #[trigger] ms[k] == (0nat, 0nat, 0nat) by {
            lemma_tag_zero(sa, ts[k], ms[k]);
        }
        lemma_combine_zero(ms);
    }
    assert forall|l: Limit| !#[trigger] tree_exceeds(t, b, l) by {
        assert forall|m: (nat, nat, nat)| #[trigger] tree_measures(t, m) implies !over(l, m, b) by {}
    }
}

/// A split of a document without a document type declaration whose element has start tags `ts`
/// has an empty internal subset.
proof fn lemma_split_tags(t: Seq<u32>, s: Skeleton, x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>)
    requires
        no_doctype(t, s),
        doc_split_raw(t, x0, i, j),
        tag_element_t(ref_tags(tags_at(dtd_text(t, x0), f)))(t.subrange(i, j), ts),
    ensures
        x0 == Seq::<u32>::empty(),
{
    let ec = ref_tags(tags_at(dtd_text(t, x0), f));
    let d = choose|d: nat| #[trigger] pruvo_xml_spec::defaults::tag_element_t_at(ec, d)(t.subrange(i, j), ts);
    pruvo_xml_spec::interp::treetags::lemma_tl_tag_at(ec, d);
    lemma_split_nodtd(t, s, x0, i, j);
}

/// Over an empty DTD no reference leads to another: every edge reads a replacement text.
proof fn lemma_no_path(a: bool, n: Seq<u32>, b: bool, m: Seq<u32>, k: nat)
    ensures
        !ref_path(Seq::<u32>::empty(), a, n, b, m, k),
        reaches(Seq::<u32>::empty(), a, n, b, m) == ((a, n) == (b, m)),
    decreases k,
{
    let e = Seq::<u32>::empty();
    assert forall|a2: bool, n2: Seq<u32>| !ref_edge(e, a, n, a2, n2) by {}
    if k > 1 {
        assert forall|a2: bool, n2: Seq<u32>| !(ref_edge(e, a, n, a2, n2) && ref_path(e, a2, n2, b, m, (k - 1) as nat)) by {}
    }
    assert forall|k2: nat| !#[trigger] ref_path(e, a, n, b, m, k2) by {
        if k2 > 1 {
            assert forall|a2: bool, n2: Seq<u32>| !(ref_edge(e, a, n, a2, n2) && ref_path(e, a2, n2, b, m, (k2 - 1) as nat)) by {}
        }
    }
}

/// An empty internal subset has no default values (`params::dtd_roots`).
pub proof fn lemma_no_roots(sa: bool)
    ensures
        dtd_roots(sa, Seq::<u32>::empty()).len() == 0,
{
    let e = Seq::<u32>::empty();
    lemma_dtd_read_empty(sa);
    let fr = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, e) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, e) is Fuel;
    assert(roots_text(fr, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), e) =~= Seq::<pruvo_xml_spec::params::DefaultRoot>::empty());
}

/// **Rule `OUT-OF-SCOPE-UNREAD-ENTITY` without a document type declaration**: it holds exactly
/// when a reference of the document element `ns` names no predefined entity. Over an empty DTD
/// nothing else is unread, nothing is reached through a replacement text, and no default value
/// applies. Entity Declared, earlier in the cascade, fails on exactly those documents.
pub proof fn lemma_oos_nodtd(s0: Seq<u32>, s: Skeleton, ns: Seq<RefT>)
    requires
        no_doctype(le_norm(s0), s),
        element_refs()(le_norm(s0).subrange(s.body.el_start as int, s.body.el_end as int), ns),
    ensures
        out_of_scope_unread(s0) == exists|k: int| 0 <= k < ns.len() && !predefined_entity(#[trigger] ns[k].1),
{
    let t = le_norm(s0);
    let e = Seq::<u32>::empty();
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    let sa = doc_standalone(t);
    lemma_subset_of(t, s);
    assert(split_at(t, e, i, j));
    crate::oosb::lemma_oos_split(s0, e, i, j);
    lemma_dtd_text_empty(t);
    lemma_no_roots(sa);
    assert(!unread_b(t, e, i, j));
    pruvo_xml_spec::interp::refscan::lemma_refs_scan();
    if unread_a(t, e, i, j) {
        let (ns2, k, a, n) = choose|ns2: Seq<RefT>, k: int, a: bool, n: Seq<u32>|
            #![trigger element_refs()(t.subrange(i, j), ns2), ns2[k], reaches(e, ns2[k].0, ns2[k].1, a, n)]
            element_refs()(t.subrange(i, j), ns2) && 0 <= k < ns2.len() && reaches(e, ns2[k].0, ns2[k].1, a, n) && unread_ref(e, n);
        crate::docroots::lemma_element_refs_unique(t.subrange(i, j), ns, ns2);
        lemma_no_path(ns2[k].0, ns2[k].1, a, n, 0);
        lemma_empty_declares_none(n, pruvo_xml_spec::entities::unparsed_def());
        assert(0 <= k < ns.len() && !predefined_entity(ns[k].1));
    }
    if exists|k: int| 0 <= k < ns.len() && !predefined_entity(#[trigger] ns[k].1) {
        let k = choose|k: int| 0 <= k < ns.len() && !predefined_entity(#[trigger] ns[k].1);
        lemma_no_path(ns[k].0, ns[k].1, ns[k].0, ns[k].1, 0);
        lemma_empty_declares_none(ns[k].1, pruvo_xml_spec::entities::unparsed_def());
        assert(unread_ref(e, ns[k].1));
        assert(reaches(e, ns[k].0, ns[k].1, ns[k].0, ns[k].1));
        assert(unread_a(t, e, i, j));
    }
}

/// **The DTD side of `NS-P-7-QNAME` and `NS-P-4-NCNAME` without a document type declaration**
/// (`nsnames::dtd_qnames`, `dtd_ncnames`): with no `doctypedecl` and an empty internal subset,
/// the first always holds, and the second is that the names of the document element's entity
/// references match [4] `NCName`.
pub proof fn lemma_ns_dtd_nodtd(t: Seq<u32>, s: Skeleton)
    requires
        no_doctype(t, s),
    ensures
        forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j) ==> dtd_qnames(t, x, i),
        forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j) ==> dtd_ncnames(t, x, i, j) == element_in(
            names_of(ns_p_nc_name()),
        )(t.subrange(s.body.el_start as int, s.body.el_end as int)),
{
    let e = Seq::<u32>::empty();
    let x1 = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    lemma_subset_of(t, s);
    assert(split_at(t, x1, s.body.el_start as int, s.body.el_end as int));
    lemma_split_nodtd(t, s, x1, s.body.el_start as int, s.body.el_end as int);
    crate::nsstage::lemma_prolog_qname(t, s, 0, 0);
    lemma_dtd_text_empty(t);
    assert(decls_n(ns_p_qname(), pruvo_xml_spec::names::p_name_grammar())(e));
    assert(decls_n(pruvo_xml_spec::names::p_name_grammar(), ns_p_nc_name())(e));
    assert forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j) implies dtd_qnames(t, x, i) && dtd_ncnames(t, x, i, j)
        == element_in(names_of(ns_p_nc_name()))(t.subrange(s.body.el_start as int, s.body.el_end as int)) by {
        lemma_split_nodtd(t, s, x, i, j);
    }
}

/// **Element Type Match in replacement texts without a document type declaration**
/// (`tree::entities_element_type_match`): over an empty DTD no replacement text is read.
pub proof fn lemma_etm_nodtd(s0: Seq<u32>, s: Skeleton)
    requires
        no_doctype(le_norm(s0), s),
    ensures
        pruvo_xml_spec::tree::entities_element_type_match(s0),
{
    let t = le_norm(s0);
    assert forall|x0: Seq<u32>, i: int, j: int, ns: Seq<RefT>, k: int, n: Seq<u32>, r: Seq<u32>|
        #![trigger doc_split_raw(t, x0, i, j), element_refs()(t.subrange(i, j), ns), ns[k], reaches(dtd_text(t, x0), ns[k].0, ns[k].1, false, n), rt_of(dtd_text(t, x0), n, r)]
        doc_split_raw(t, x0, i, j) && p_element()(t.subrange(i, j)) && element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len()
            && reaches(dtd_text(t, x0), ns[k].0, ns[k].1, false, n) && rt_of(dtd_text(t, x0), n, r) implies pruvo_xml_spec::element::content_with(
        pruvo_xml_spec::element::wfc_element_type_match(),
    )(r) by {
        lemma_split_nodtd(t, s, x0, i, j);
        lemma_dtd_text_empty(t);
        lemma_empty_declares_none(n, |v: Seq<u32>| pruvo_xml_spec::expansion::replacement_text(v, r));
    }
}

/// What constraint `w` of expansion (`interp::entities::constraint`, 0 to 7) asks of a document
/// without a document type declaration whose element has references `ns`: Legal Character (1)
/// that the element's character references are legal, Entity Declared (5) that its entity
/// references are predefined, and the others nothing.
pub open spec fn nd_ok(w: int, t: Seq<u32>, s: Skeleton, ns: Seq<RefT>) -> bool {
    if w == 1 {
        forall|cs: Seq<RefT>| #[trigger] pruvo_xml_spec::expansion::element_char_refs()(
            t.subrange(s.body.el_start as int, s.body.el_end as int),
            cs,
        ) ==> pruvo_xml_spec::interp::refgraph::cs_legal(cs)
    } else if w == 5 {
        forall|k: int| 0 <= k < ns.len() ==> predefined_entity(#[trigger] ns[k].1)
    } else {
        true
    }
}

/// Over an empty DTD the references reached from `ns` are `ns`'s own.
proof fn lemma_root_reach_empty(ns: Seq<RefT>, a: bool, n: Seq<u32>)
    ensures
        crate::docroots::root_reach(Seq::<u32>::empty(), ns, a, n) == exists|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (a, n),
{
    assert forall|k: int, kk: nat| !#[trigger] ref_path(Seq::<u32>::empty(), ns[k].0, ns[k].1, a, n, kk) by {
        lemma_no_path(ns[k].0, ns[k].1, a, n, kk);
    }
}

/// **The eight constraints of expansion without a document type declaration**: each is
/// `nd_ok`.
#[verifier::spinoff_prover]
pub proof fn lemma_constraints_nodtd(w: int, t: Seq<u32>, s: Skeleton, ns: Seq<RefT>)
    requires
        0 <= w < 8,
        no_doctype(t, s),
        element_refs()(t.subrange(s.body.el_start as int, s.body.el_end as int), ns),
    ensures
        pruvo_xml_spec::interp::entities::constraint(w)(t) == nd_ok(w, t, s, ns),
{
    let e = Seq::<u32>::empty();
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    let sa = doc_standalone(t);
    let x1 = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
    lemma_subset_of(t, s);
    lemma_split_nodtd(t, s, x1, i, j);
    assert(doc_split_raw(t, e, i, j));
    crate::splitok::lemma_parts_ok(w, t, e, i, j, ns);
    lemma_dtd_text_empty(t);
    lemma_no_roots(sa);
    let rs = dtd_roots(sa, e);
    assert(crate::dfltall::roots_ok(crate::splitok::dflt_c(w), rs, rs.len() as int));
    assert(crate::toproots::tops(rs) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty());
    assert(pruvo_xml_spec::expansion::int_subset_legal_chars()(e));
    assert forall|a: bool, n: Seq<u32>| #[trigger] crate::docroots::root_reach(e, ns, a, n) == exists|k: int|
        0 <= k < ns.len() && #[trigger] ns[k] == (a, n) by {
        lemma_root_reach_empty(ns, a, n);
    }
    assert forall|n: Seq<u32>, def: Lang| !#[trigger] ge_binds(e, n, def) && (declared_names(e)(n) == predefined_entity(n)) by {
        lemma_empty_declares_none(n, def);
    }
    if w == 0 {
        assert forall|a: bool, n: Seq<u32>, b: bool, k: nat| #[trigger] crate::docroots::root_reach(e, ns, a, n) implies !#[trigger] ref_path(
            e,
            a,
            n,
            b,
            n,
            k,
        ) by {
            lemma_no_path(a, n, b, n, k);
        }
    }
    if w == 5 {
        if nd_ok(w, t, s, ns) {
            assert forall|a: bool, m: Seq<u32>| #[trigger] crate::docroots::root_reach(e, ns, a, m) implies declared_names(e)(m) by {
                let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (a, m);
                assert(predefined_entity(ns[k].1));
            }
        }
        if crate::declchecks::declared_all(e, ns) {
            assert forall|k: int| 0 <= k < ns.len() implies predefined_entity(#[trigger] ns[k].1) by {
                assert(crate::docroots::root_reach(e, ns, ns[k].0, ns[k].1));
            }
        }
        crate::entexempt::lemma_prolog_decide(t, s);
    }
}

/// **The outcome of expansion without a document type declaration**
/// (`expansion::spec_expansion_result`): Legal Character on the document element's character
/// references, then Entity Declared on its entity references (only predefined entities are
/// declared), else within budget. Nothing else can fail and no limit can be reached.
#[verifier::spinoff_prover]
pub proof fn lemma_expansion_nodtd(t: Seq<u32>, s: Skeleton, b: Budget, ns: Seq<RefT>)
    requires
        no_doctype(t, s),
        element_refs()(t.subrange(s.body.el_start as int, s.body.el_end as int), ns),
    ensures
        pruvo_xml_spec::expansion::spec_expansion_result(t, b) == if !nd_ok(1, t, s, ns) {
            pruvo_xml_spec::expansion::ExpansionResult::NotWellFormed(Rule::WfcLegalCharacter)
        } else if !nd_ok(5, t, s, ns) {
            pruvo_xml_spec::expansion::ExpansionResult::NotWellFormed(Rule::WfcEntityDeclared)
        } else {
            pruvo_xml_spec::expansion::ExpansionResult::WithinBudget
        },
{
    use pruvo_xml_spec::expansion::*;
    use pruvo_xml_spec::interp::entities::constraint;
    hide(wfc_no_recursion);
    hide(entities_legal_characters);
    hide(entities_content);
    hide(entities_att_no_lt);
    hide(entities_att_text);
    hide(entities_declared);
    hide(entities_parsed);
    hide(entities_att_no_external);
    hide(dtd_fails);
    hide(dtd_limit);
    hide(exceeds);
    hide(nd_ok);
    hide(pruvo_xml_spec::document::p_document);
    hide(no_doctype);
    hide(element_refs);
    lemma_p_document(t, s);
    lemma_no_read_events(t, s, b);
    lemma_no_exceeds(t, s, b);
    lemma_constraints_nodtd(0, t, s, ns);
    lemma_constraints_nodtd(1, t, s, ns);
    lemma_constraints_nodtd(2, t, s, ns);
    lemma_constraints_nodtd(3, t, s, ns);
    lemma_constraints_nodtd(4, t, s, ns);
    lemma_constraints_nodtd(5, t, s, ns);
    lemma_constraints_nodtd(6, t, s, ns);
    lemma_constraints_nodtd(7, t, s, ns);
    lemma_constraint_names(t);
    lemma_nd_trivial(t, s, ns);
}

/// `nd_ok` asks nothing of the six constraints other than Legal Character and Entity Declared.
proof fn lemma_nd_trivial(t: Seq<u32>, s: Skeleton, ns: Seq<RefT>)
    ensures
        forall|w: int| w != 1 && w != 5 ==> #[trigger] nd_ok(w, t, s, ns),
{
}

/// The eight constraints of `interp::entities::constraint`, by name, at `t`.
proof fn lemma_constraint_names(t: Seq<u32>)
    ensures
        pruvo_xml_spec::interp::entities::constraint(0)(t) == pruvo_xml_spec::expansion::wfc_no_recursion()(t),
        pruvo_xml_spec::interp::entities::constraint(1)(t) == pruvo_xml_spec::expansion::entities_legal_characters()(t),
        pruvo_xml_spec::interp::entities::constraint(2)(t) == pruvo_xml_spec::expansion::entities_content()(t),
        pruvo_xml_spec::interp::entities::constraint(3)(t) == pruvo_xml_spec::expansion::entities_att_no_lt()(t),
        pruvo_xml_spec::interp::entities::constraint(4)(t) == pruvo_xml_spec::expansion::entities_att_text()(t),
        pruvo_xml_spec::interp::entities::constraint(5)(t) == pruvo_xml_spec::expansion::entities_declared()(t),
        pruvo_xml_spec::interp::entities::constraint(6)(t) == pruvo_xml_spec::expansion::entities_parsed()(t),
        pruvo_xml_spec::interp::entities::constraint(7)(t) == pruvo_xml_spec::expansion::entities_att_no_external()(t),
{
    use pruvo_xml_spec::expansion::*;
    hide(wfc_no_recursion);
    hide(entities_legal_characters);
    hide(entities_content);
    hide(entities_att_no_lt);
    hide(entities_att_text);
    hide(entities_declared);
    hide(entities_parsed);
    hide(entities_att_no_external);
    reveal(pruvo_xml_spec::interp::entities::constraint);
}

/// A document without a document type declaration splits at its skeleton, with an empty subset.
proof fn lemma_split_exists(t: Seq<u32>, sk: Skeleton)
    requires
        no_doctype(t, sk),
    ensures
        split_at(t, Seq::<u32>::empty(), sk.body.el_start as int, sk.body.el_end as int),
{
    lemma_subset_of(t, sk);
}

/// A document without a document type declaration is a [1] `document`.
proof fn lemma_p_document(t: Seq<u32>, s: Skeleton)
    requires
        no_doctype(t, s),
    ensures
        pruvo_xml_spec::document::p_document()(t),
{
    lemma_subset_of(t, s);
}

/// **The outcome of a document without a document type declaration**: the cascade of
/// `outcome::spec_document_result` with what an empty DTD settles taken out. No internal-subset
/// rule fails, expansion can fail only by Legal Character or Entity Declared on the document
/// element's own references `ns`, Element Type Match in replacement texts holds, the DTD side of
/// the namespace name rules is the element's reference names, and no limit of the tree is
/// reached. The skeleton `sk` is the document's (`no_doctype(le_norm(s), sk)`).
pub open spec fn nodtd_result(s: Seq<u32>, sk: Skeleton, b: Budget, ns: Seq<RefT>) -> pruvo_xml_spec::model::Outcome {
    use pruvo_xml_spec::model::Outcome;
    use pruvo_xml_spec::entities::*;
    let t = le_norm(s);
    let el = t.subrange(sk.body.el_start as int, sk.body.el_end as int);
    if !cat(pruvo_xml_spec::prolog::p_prolog(), cat(pruvo_xml_spec::element::wfc_element_type_match(), star(pruvo_xml_spec::prolog::p_misc())))(t) {
        Outcome::NotWellFormed(Rule::WfcElementTypeMatch)
    } else if !cat(pruvo_xml_spec::prolog::p_prolog(), cat(pruvo_xml_spec::element::wfc_unique_att_spec(), star(pruvo_xml_spec::prolog::p_misc())))(t) {
        Outcome::NotWellFormed(Rule::WfcUniqueAttSpec)
    } else if !wfc_entity_declared()(t) {
        Outcome::NotWellFormed(Rule::WfcEntityDeclared)
    } else if !wfc_parsed_entity()(t) {
        Outcome::NotWellFormed(Rule::WfcParsedEntity)
    } else if !wfc_no_external_entity_references()(t) {
        Outcome::NotWellFormed(Rule::WfcNoExternalEntityReferences)
    } else if !wfc_no_lt_in_attribute_values()(t) {
        Outcome::NotWellFormed(Rule::WfcNoLtInAttributeValues)
    } else if !nd_ok(1, t, sk, ns) {
        Outcome::NotWellFormed(Rule::WfcLegalCharacter)
    } else if !nd_ok(5, t, sk, ns) {
        Outcome::NotWellFormed(Rule::WfcEntityDeclared)
    } else if !(forall|e: pruvo_xml_spec::tree::RawElement| #[trigger] pruvo_xml_spec::tree::doc_tree(s, e) ==> pruvo_xml_spec::namespaces::tree_qnames(e)) {
        Outcome::NotWellFormed(Rule::NsP7QName)
    } else if !(element_in(names_of(ns_p_nc_name()))(el) && (forall|e: pruvo_xml_spec::tree::RawElement|
        #[trigger] pruvo_xml_spec::tree::doc_tree(s, e) ==> pruvo_xml_spec::namespaces::tree_pi_targets(e)) && (forall|d: pruvo_xml_spec::model::Document|
        #[trigger] pruvo_xml_spec::docmodel::doc_model(s, d) ==> pruvo_xml_spec::namespaces::misc_pi_targets(d.misc_before_root)
            && pruvo_xml_spec::namespaces::misc_pi_targets(d.misc_after_root))) {
        Outcome::NotWellFormed(Rule::NsP4NcName)
    } else if exists|k: int| 0 <= k < ns.len() && !predefined_entity(#[trigger] ns[k].1) {
        Outcome::Unsupported(Rule::OutOfScopeUnreadEntity)
    } else if pruvo_xml_spec::outcome::nsc_rule_of(s) is Some {
        Outcome::NotWellFormed(pruvo_xml_spec::outcome::nsc_rule_of(s)->Some_0)
    } else {
        Outcome::Accepted(pruvo_xml_spec::outcome::document_of(s))
    }
}

/// **`nodtd_result` is the spec's outcome** (`outcome::spec_document_result`) for a document
/// without a document type declaration.
#[verifier::spinoff_prover]
pub proof fn lemma_document_nodtd(s0: Seq<u32>, sk: Skeleton, b: Budget, ns: Seq<RefT>)
    requires
        no_doctype(le_norm(s0), sk),
        element_refs()(le_norm(s0).subrange(sk.body.el_start as int, sk.body.el_end as int), ns),
    ensures
        pruvo_xml_spec::outcome::spec_document_result(s0, b) == nodtd_result(s0, sk, b, ns),
{
    hide(no_doctype);
    hide(element_refs);
    hide(nd_ok);
    hide(pruvo_xml_spec::expansion::spec_expansion_result);
    hide(pruvo_xml_spec::tree::entities_element_type_match);
    hide(out_of_scope_unread);
    hide(pruvo_xml_spec::outcome::tree_exceeds);
    hide(dtd_qnames);
    hide(dtd_ncnames);
    hide(pruvo_xml_spec::outcome::nsc_rule_of);
    hide(pruvo_xml_spec::outcome::document_of);
    hide(pruvo_xml_spec::dtd::spec_int_subset_result);
    hide(pruvo_xml_spec::outcome::subset_of);
    hide(pruvo_xml_spec::document::p_document);
    hide(cat);
    hide(star);
    hide(pruvo_xml_spec::entities::wfc_entity_declared);
    hide(pruvo_xml_spec::entities::wfc_parsed_entity);
    hide(pruvo_xml_spec::entities::wfc_no_external_entity_references);
    hide(pruvo_xml_spec::entities::wfc_no_lt_in_attribute_values);
    hide(pruvo_xml_spec::tree::doc_tree);
    hide(pruvo_xml_spec::docmodel::doc_model);
    hide(pruvo_xml_spec::namespaces::tree_qnames);
    hide(pruvo_xml_spec::namespaces::tree_pi_targets);
    hide(pruvo_xml_spec::namespaces::misc_pi_targets);
    hide(element_in);
    hide(split_at);
    hide(le_norm);
    let t = le_norm(s0);
    lemma_p_document(t, sk);
    lemma_subset_empty(t, sk);
    lemma_expansion_nodtd(t, sk, b, ns);
    lemma_etm_nodtd(s0, sk);
    lemma_ns_dtd_nodtd(t, sk);
    lemma_oos_nodtd(s0, sk, ns);
    lemma_no_tree_exceeds(t, sk, b);
    lemma_split_exists(t, sk);
}

// --- The document-level entity constraints without a DTD -----------------------------------------

/// With every name allowed, an element whose entity references name entities in that set is an
/// element, nested `d` deep, in content and attribute values alike.
proof fn lemma_all_in_at(d: nat)
    ensures
        pruvo_xml_spec::entities::element_in_at(crate::entwalk::all_names(), d) =~= pruvo_xml_spec::element::element_at(d),
        pruvo_xml_spec::entities::element_att_in_at(crate::entwalk::all_names(), d) =~= pruvo_xml_spec::element::element_at(d),
    decreases d,
{
    use pruvo_xml_spec::entities::*;
    use pruvo_xml_spec::element::*;
    let a = crate::entwalk::all_names();
    let named = |n: Seq<u32>| pruvo_xml_spec::names::p_name_grammar()(n) && a(n);
    assert(named =~= pruvo_xml_spec::names::p_name_grammar());
    assert(entity_ref_in(a) == pruvo_xml_spec::references::p_entity_ref());
    assert(reference_in(a) == pruvo_xml_spec::references::p_reference());
    assert(att_value_in(a) == pruvo_xml_spec::common::p_att_value());
    assert(attribute_in(a) == p_attribute());
    assert(stag_in(a) == p_stag());
    assert(empty_elem_tag_in(a) == p_empty_elem_tag());
    if d > 0 {
        lemma_all_in_at((d - 1) as nat);
        let e = element_at((d - 1) as nat);
        assert(element_in_at(a, (d - 1) as nat) == e);
        assert(element_att_in_at(a, (d - 1) as nat) == e);
        assert(content_in_with(a, e) == content_with(e));
        assert(element_in_at(a, d) == element_in_with(a, e));
        assert(element_att_in_at(a, d) == element_att_in_with(a, e));
        assert(element_at(d) == element_with(e));
    }
}

/// With every name allowed, `entities::element_in` and `element_att_in` are [39] `element`.
pub proof fn lemma_all_in(ok: spec_fn(Seq<u32>) -> bool)
    requires
        forall|n: Seq<u32>| #[trigger] ok(n),
    ensures
        pruvo_xml_spec::entities::element_in(ok) =~= p_element(),
        pruvo_xml_spec::entities::element_att_in(ok) =~= p_element(),
{
    use pruvo_xml_spec::entities::{element_att_in_at, element_in_at};
    use pruvo_xml_spec::element::element_at;
    assert(ok =~= crate::entwalk::all_names());
    assert forall|w: Seq<u32>| #[trigger] pruvo_xml_spec::entities::element_in(ok)(w) == p_element()(w) by {
        if pruvo_xml_spec::entities::element_in(ok)(w) {
            let d = choose|d: nat| #[trigger] element_in_at(ok, d)(w);
            lemma_all_in_at(d);
            assert(element_at(d)(w));
        }
        if p_element()(w) {
            let d = choose|d: nat| #[trigger] element_at(d)(w);
            lemma_all_in_at(d);
            assert(element_in_at(ok, d)(w));
        }
    }
    assert forall|w: Seq<u32>| #[trigger] pruvo_xml_spec::entities::element_att_in(ok)(w) == p_element()(w) by {
        if pruvo_xml_spec::entities::element_att_in(ok)(w) {
            let d = choose|d: nat| #[trigger] element_att_in_at(ok, d)(w);
            lemma_all_in_at(d);
            assert(element_at(d)(w));
        }
        if p_element()(w) {
            let d = choose|d: nat| #[trigger] element_at(d)(w);
            lemma_all_in_at(d);
            assert(element_att_in_at(ok, d)(w));
        }
    }
}

/// The document `t` splits as `cat(prolog_with(e), cat(el, star(p_misc())))` at its skeleton, for any
/// `el` that holds of its document element.
#[verifier::spinoff_prover]
proof fn lemma_cat_at_skel(t: Seq<u32>, sk: Skeleton, el: Lang)
    requires
        no_doctype(t, sk),
        el(t.subrange(sk.body.el_start as int, sk.body.el_end as int)),
    ensures
        cat(pruvo_xml_spec::entities::prolog_with(Seq::<u32>::empty()), cat(el, star(pruvo_xml_spec::prolog::p_misc())))(t),
{
    let i = sk.body.el_start as int;
    let j = sk.body.el_end as int;
    lemma_split_exists(t, sk);
    lemma_cat_parts(t, i, j, el);
}

/// The cat of a prolog, an element and `Misc*`, from its three parts.
#[verifier::spinoff_prover]
proof fn lemma_cat_parts(t: Seq<u32>, i: int, j: int, el: Lang)
    requires
        split_at(t, Seq::<u32>::empty(), i, j),
        el(t.subrange(i, j)),
    ensures
        cat(pruvo_xml_spec::entities::prolog_with(Seq::<u32>::empty()), cat(el, star(pruvo_xml_spec::prolog::p_misc())))(t),
{
    hide(pruvo_xml_spec::entities::prolog_with);
    hide(star);
    hide(pruvo_xml_spec::document::p_document);
    hide(p_element);
    let m = star(pruvo_xml_spec::prolog::p_misc());
    let r = t.subrange(i, t.len() as int);
    assert(r.subrange(0, j - i) =~= t.subrange(i, j));
    assert(r.subrange(j - i, r.len() as int) =~= t.subrange(j, t.len() as int));
    assert(m(t.subrange(j, t.len() as int)));
    assert(cat(el, m)(r)) by {
        assert(0 <= j - i <= r.len() && el(r.subrange(0, j - i)) && m(r.subrange(j - i, r.len() as int)));
    }
    assert(pruvo_xml_spec::entities::prolog_with(Seq::<u32>::empty())(t.subrange(0, i)));
    assert(0 <= i <= t.len() && pruvo_xml_spec::entities::prolog_with(Seq::<u32>::empty())(t.subrange(0, i)) && cat(el, m)(
        t.subrange(i, t.len() as int),
    ));
}

/// **Parsed Entity, No External Entity References and No `<` in Attribute Values without a
/// document type declaration**: nothing is bound, so every element passes them.
pub proof fn lemma_kinds_nodtd(t: Seq<u32>, sk: Skeleton)
    requires
        no_doctype(t, sk),
    ensures
        pruvo_xml_spec::entities::wfc_parsed_entity()(t),
        pruvo_xml_spec::entities::wfc_no_external_entity_references()(t),
        pruvo_xml_spec::entities::wfc_no_lt_in_attribute_values()(t),
{
    use pruvo_xml_spec::entities::*;
    let e = Seq::<u32>::empty();
    lemma_split_exists(t, sk);
    lemma_dtd_text_empty(t);
    let el = t.subrange(sk.body.el_start as int, sk.body.el_end as int);
    assert(p_element()(el));
    let o = dtd_text(t, e);
    assert forall|n: Seq<u32>| #[trigger] not_bound(o, unparsed_def())(n) by {
        lemma_empty_declares_none(n, unparsed_def());
    }
    assert forall|n: Seq<u32>| #[trigger] not_bound(o, external_def())(n) by {
        lemma_empty_declares_none(n, external_def());
    }
    assert forall|n: Seq<u32>| #[trigger] not_bound(o, entity_value_lt())(n) by {
        lemma_empty_declares_none(n, entity_value_lt());
    }
    lemma_all_in(not_bound(o, unparsed_def()));
    lemma_all_in(not_bound(o, external_def()));
    lemma_all_in(not_bound(o, entity_value_lt()));
    lemma_cat_at_skel(t, sk, element_in(not_bound(o, unparsed_def())));
    lemma_cat_at_skel(t, sk, element_att_in(not_bound(o, external_def())));
    lemma_cat_at_skel(t, sk, element_att_in(not_bound(o, entity_value_lt())));
}

/// Entity Declared over an empty subset (`declchecks::declared_all`) is that every reference names
/// a predefined entity (`nd_ok(5)`).
pub proof fn lemma_declared_all_empty(t: Seq<u32>, sk: Skeleton, ns: Seq<RefT>)
    ensures
        crate::declchecks::declared_all(Seq::<u32>::empty(), ns) == nd_ok(5, t, sk, ns),
{
    let e = Seq::<u32>::empty();
    assert forall|a: bool, n: Seq<u32>| #[trigger] crate::docroots::root_reach(e, ns, a, n) == exists|k: int|
        0 <= k < ns.len() && #[trigger] ns[k] == (a, n) by {
        lemma_root_reach_empty(ns, a, n);
    }
    assert forall|n: Seq<u32>| #[trigger] declared_names(e)(n) == predefined_entity(n) by {
        lemma_empty_declares_none(n, pruvo_xml_spec::entities::unparsed_def());
    }
    if nd_ok(5, t, sk, ns) {
        assert forall|a: bool, m: Seq<u32>| #[trigger] crate::docroots::root_reach(e, ns, a, m) implies declared_names(e)(m) by {
            let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (a, m);
            assert(predefined_entity(ns[k].1));
        }
    }
    if crate::declchecks::declared_all(e, ns) {
        assert forall|k: int| 0 <= k < ns.len() implies predefined_entity(#[trigger] ns[k].1) by {
            assert(crate::docroots::root_reach(e, ns, ns[k].0, ns[k].1));
        }
    }
}

/// Legal Character on the document element's character references, as `legal::elem_legal` states
/// it, is `nd_ok(1)`.
pub proof fn lemma_nd1(t: Seq<u32>, sk: Skeleton, ns: Seq<RefT>)
    ensures
        nd_ok(1, t, sk, ns) == forall|cs: Seq<RefT>, k: int|
            #[trigger] pruvo_xml_spec::expansion::element_char_refs()(t.subrange(sk.body.el_start as int, sk.body.el_end as int), cs) && 0 <= k
                < cs.len() ==> pruvo_xml_spec::references::wfc_legal_character(#[trigger] cs[k].1),
{
}

/// Without a document type declaration the internal subset is empty.
pub proof fn lemma_sub_x_empty(t: Seq<u32>, sk: Skeleton)
    requires
        no_doctype(t, sk),
    ensures
        sub_x(t, skel_subset(sk)) == Seq::<u32>::empty(),
{
    let x1 = sub_x(t, skel_subset(sk));
    lemma_subset_of(t, sk);
    lemma_split_nodtd(t, sk, x1, sk.body.el_start as int, sk.body.el_end as int);
}

} // verus!
