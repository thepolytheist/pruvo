//! Documents without a document type declaration (decision 0027): what the spec's outcome
//! (`outcome::spec_document_result`) reads of the DTD when the prolog holds no [28] `doctypedecl`.
//! The internal subset is empty, the DTD as read from it is empty, and so no general entity is
//! declared or bound: only the five predefined names are declared (`entities::declared_names`),
//! and no name is bound to an unparsed or external entity (`entities::not_bound`).

#![allow(unused_imports)]

#[cfg(verus_only)]
use crate::check::lemma_subset_of;
#[cfg(verus_only)]
use crate::skeleton::{Skeleton, skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use pruvo_spec::dtd::{p_int_subset, spec_int_subset_result, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use pruvo_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_spec::entities::{
    declared_names, ge_binds, ge_decl_def, ge_decl_named, ge_declared_in, int_subset_without_ge,
    not_bound, predefined_entity,
};
#[cfg(verus_only)]
use pruvo_spec::expansion::{Budget, budget_lim, doc_split_raw, dtd_fails, dtd_limit};
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::split::lemma_doc_split_unique;
#[cfg(verus_only)]
use pruvo_spec::model::Limit;
#[cfg(verus_only)]
use pruvo_spec::outcome::split_at;
#[cfg(verus_only)]
use pruvo_spec::outcome::subset_of;
#[cfg(verus_only)]
use pruvo_spec::params::{
    Read, ReadB, doc_standalone, dtd_read, dtd_read_at, dtd_read_b, dtd_text, read_text,
};
#[cfg(verus_only)]
use pruvo_spec::rules::Rule;
use pruvo_spec::rules::WfResult;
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

/// The DTD as read from an empty internal subset is empty (`params::dtd_text`).
pub proof fn lemma_dtd_text_empty(t: Seq<u32>)
    ensures
        dtd_text(t, Seq::<u32>::empty()) == Seq::<u32>::empty(),
{
    let e = Seq::<u32>::empty();
    let sa = pruvo_spec::params::doc_standalone(t);
    assert(wfc_pes_in_internal_subset()(e));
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

} // verus!
