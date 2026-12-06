//! The checker of `OUT-OF-SCOPE-UNREAD-ENTITY` (`tree::out_of_scope_unread`, decision 0012,
//! point 5). Part (A), here: a reference with no replacement text that the document element
//! reads, directly or through replacement texts, over the DTD as read. It searches the reference
//! graph of `interp::refgraph` from the document element's references.

#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::expansion::doc_split_raw;
#[cfg(verus_only)]
use crate::expansion::element_refs;
use crate::interp::entities::{dtd_text_of, internal_entities_of, is_doc_standalone};
#[cfg(verus_only)]
use crate::interp::normalize::ctx_ok;
use crate::interp::normalize::le_norm_of;
use crate::interp::normalize::{EntityX, entity_of, norm_ctx_of};
use crate::interp::refgraph::{build_graph, reach_idx, tables_of};
#[cfg(verus_only)]
use crate::interp::refgraph::{from_roots, lemma_reach};
use crate::interp::refscan::element_refs_known;
#[cfg(verus_only)]
use crate::interp::refscan::{RefT, refs_view};
use crate::interp::split::document_split;
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::params::{doc_standalone, dtd_text};
#[cfg(verus_only)]
use crate::tree::{reaches, unread_ref};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Part (A) of `tree::out_of_scope_unread`, at the split `x0`, `t[i..j]`: the document element
/// reads a reference `unread_ref` holds of, directly or through replacement texts, over the DTD as
/// read.
pub open spec fn unread_a(t: Seq<u32>, x0: Seq<u32>, i: int, j: int) -> bool {
    let x = dtd_text(t, x0);
    exists|ns: Seq<(bool, Seq<u32>)>, k: int, a: bool, n: Seq<u32>|
        #![trigger element_refs()(t.subrange(i, j), ns), ns[k], reaches(x, ns[k].0, ns[k].1, a, n)]
        element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len() && reaches(x, ns[k].0, ns[k].1, a, n) && unread_ref(x, n)
}

/// `unread_a` is a question about the references the roots reach.
proof fn lemma_unread_a(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, ns: Seq<RefT>)
    requires
        forall|ns2: Seq<RefT>| #[trigger] element_refs()(t.subrange(i, j), ns2) <==> ns2 == ns,
    ensures
        unread_a(t, x0, i, j) <==> exists|a: bool, n: Seq<u32>| #[trigger] from_roots(dtd_text(t, x0), ns, a, n) && unread_ref(dtd_text(t, x0), n),
{
    let x = dtd_text(t, x0);
    if unread_a(t, x0, i, j) {
        let (ns1, k, a, n) = choose|ns1: Seq<(bool, Seq<u32>)>, k: int, a: bool, n: Seq<u32>|
            #![trigger element_refs()(t.subrange(i, j), ns1), ns1[k], reaches(x, ns1[k].0, ns1[k].1, a, n)]
            element_refs()(t.subrange(i, j), ns1) && 0 <= k < ns1.len() && reaches(x, ns1[k].0, ns1[k].1, a, n) && unread_ref(x, n);
        assert(ns1 == ns);
        if ns[k] != (a, n) {
            let kk = choose|kk: nat| #[trigger] crate::expansion::ref_path(x, ns[k].0, ns[k].1, a, n, kk);
            assert(crate::expansion::ref_path(x, ns[k].0, ns[k].1, a, n, kk));
        }
        assert(from_roots(x, ns, a, n));
    }
    if exists|a: bool, n: Seq<u32>| #[trigger] from_roots(x, ns, a, n) && unread_ref(x, n) {
        let (a, n) = choose|a: bool, n: Seq<u32>| #[trigger] from_roots(x, ns, a, n) && unread_ref(x, n);
        let k = choose|k: int|
            0 <= k < ns.len() && (ns[k] == (a, n) || exists|kk: nat| #[trigger] crate::expansion::ref_path(x, ns[k].0, ns[k].1, a, n, kk));
        assert(reaches(x, ns[k].0, ns[k].1, a, n));
        assert(element_refs()(t.subrange(i, j), ns));
    }
}

/// Executable: part (A) of `OUT-OF-SCOPE-UNREAD-ENTITY` at the split `x0`, `t[i..j]`
/// (`unread_a`).
pub fn unread_a_x(t: &[u32], x0: &[u32], i: usize, j: usize, sa: bool) -> (r: bool)
    requires
        i <= j <= t@.len(),
        sa == doc_standalone(t@),
        p_element()(t@.subrange(i as int, j as int)),
    ensures
        r == unread_a(t@, x0@, i as int, j as int),
{
    let x = dtd_text_of(sa, x0, Ghost(t@));
    let (names, rtx) = internal_entities_of(&x);
    let tb = tables_of(Ghost(x@), names, rtx);
    let roots = element_refs_known(slice_subrange(t, i, j));
    let gr = build_graph(Ghost(x@), &tb, roots.as_slice());
    let mk = reach_idx(gr.g.as_slice(), gr.starts.as_slice());
    let c = norm_ctx_of(x.as_slice());
    let ghost nv = refs_view(gr.nodes@);
    let ghost ns = refs_view(roots@);
    proof {
        lemma_reach(x@, nv, gr.g@, ns, gr.starts@, mk@);
        lemma_unread_a(t@, x0@, i as int, j as int, ns);
    }
    let mut v: usize = 0;
    while v < gr.nodes.len()
        invariant
            ctx_ok(x@, c),
            nv == refs_view(gr.nodes@),
            mk@.len() == gr.g@.len(),
            gr.g@.len() == nv.len(),
            nv.len() == gr.nodes@.len(),
            v <= nv.len(),
            forall|w: int| 0 <= w < v ==> !(mk@[w] && unread_ref(x@, nv[w].1)),
            forall|a: bool, n: Seq<u32>| #[trigger] from_roots(x@, ns, a, n) <==> exists|w: int| 0 <= w < nv.len() && mk@[w] && nv[w] == (a, n),
            unread_a(t@, x0@, i as int, j as int) <==> exists|a: bool, n: Seq<u32>| #[trigger] from_roots(x@, ns, a, n) && unread_ref(x@, n),
            x@ == dtd_text(t@, x0@),
        decreases nv.len() - v,
    {
        if mk[v] {
            let ex = entity_of(&c, Ghost(x@), gr.nodes[v].1.as_slice());
            proof {
                assert(nv[v as int].1 == gr.nodes@[v as int].1@);
            }
            if let EntityX::Unread = ex {
                proof {
                    assert(from_roots(x@, ns, nv[v as int].0, nv[v as int].1));
                }
                return true;
            }
        }
        v += 1;
    }
    proof {
        assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(x@, ns, a, n) implies !unread_ref(x@, n) by {
            let w = choose|w: int| 0 <= w < nv.len() && mk@[w] && nv[w] == (a, n);
        }
    }
    false
}

/// Executable: part (A) of `OUT-OF-SCOPE-UNREAD-ENTITY` for the document `s`, at the split of
/// `le_norm(s)` (there is at most one, `split::lemma_doc_split_unique`); `None` exactly when it has
/// none.
pub fn unread_a_of(s: &[u32]) -> (r: Option<bool>)
    ensures
        r.is_none() <==> forall|x0: Seq<u32>, i: int, j: int|
            #[trigger] doc_split_raw(le_norm(s@), x0, i, j) ==> !p_element()(le_norm(s@).subrange(i, j)),
        r.is_some() ==> exists|x0: Seq<u32>, i: int, j: int|
            #[trigger] doc_split_raw(le_norm(s@), x0, i, j) && p_element()(le_norm(s@).subrange(i, j)) && r.unwrap() == unread_a(
                le_norm(s@),
                x0,
                i,
                j,
            ),
{
    let t = le_norm_of(s);
    let (x0, i, j) = match document_split(t.as_slice()) {
        Some(p) => p,
        None => {
            return None;
        },
    };
    let sa = is_doc_standalone(t.as_slice());
    let r = unread_a_x(t.as_slice(), x0.as_slice(), i, j, sa);
    proof {
        assert(doc_split_raw(t@, x0@, i as int, j as int));
    }
    Some(r)
}

} // verus!
