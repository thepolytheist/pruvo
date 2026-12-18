//! The checker of `OUT-OF-SCOPE-UNREAD-ENTITY` (`tree::out_of_scope_unread`, decision 0012,
//! point 5). Part (A): a reference with no replacement text that the document element reads,
//! directly or through replacement texts, over the DTD as read. Part (B): the same in a default
//! value one of its elements receives, over the declarations read before that default's
//! `AttlistDecl`. Both search the reference graph of `interp::refgraph` from the references at
//! hand. Part (B) reads the elements from their start tags (`tagread::element_tags_full`), so it
//! builds no tree. `out_of_scope_unread_x` decides the whole rule.

#[cfg(verus_only)]
use crate::defaults::{
    att_default_of, ref_tags, tag_element_t, tag_element_t_at, tag_names_t, tags_at,
};
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::expansion::doc_split_raw;
#[cfg(verus_only)]
use crate::expansion::element_refs;
#[cfg(verus_only)]
use crate::expansion::{att_value_t, name_leaf, nothing, ref_path};
use crate::interp::attrs::{defaults_for_roots, dtd_roots_full};
#[cfg(verus_only)]
use crate::interp::attrs::{lemma_default_at_bound, lemma_default_of_unique, lemma_has_default_at};
#[cfg(verus_only)]
use crate::interp::attrs::{roots_full, roots_match};
use crate::interp::entities::in_names;
use crate::interp::entities::{dtd_text_of, internal_entities_of, is_doc_standalone};
#[cfg(verus_only)]
use crate::interp::normalize::ctx_ok;
use crate::interp::normalize::le_norm_of;
use crate::interp::normalize::{EntityX, entity_of, norm_ctx_of};
use crate::interp::params::RootX;

use crate::interp::refgraph::{build_graph, reach_idx, tables_of};
#[cfg(verus_only)]
use crate::interp::refgraph::{from_roots, lemma_reach};
use crate::interp::refscan::att_value_refs_of;
use crate::interp::refscan::element_refs_known;
#[cfg(verus_only)]
use crate::interp::refscan::{RefT, refs_view};
use crate::interp::split::document_split;
use crate::interp::tagread::element_tags_full;
use crate::interp::tags::tag_parts_of;
#[cfg(verus_only)]
use crate::interp::tags::vv;
#[cfg(verus_only)]
use crate::interp::treemeasure::{lemma_tag_parts_of_names, names_of};
#[cfg(verus_only)]
use crate::interp::treetags::{lemma_tag_names_unique, lemma_tag_nm, lemma_tl_tag_at};
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::params::dtd_roots;
#[cfg(verus_only)]
use crate::params::{doc_standalone, dtd_text};
#[cfg(verus_only)]
use crate::tree::TreeCtx;
#[cfg(verus_only)]
use crate::tree::default_at;
#[cfg(verus_only)]
use crate::tree::out_of_scope_unread;
#[cfg(verus_only)]
use crate::tree::{reaches, unread_ref};
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};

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

/// Executable: a reference the references `roots` reach over `y`, directly or through replacement
/// texts, is one `unread_ref` holds of.
fn reach_unread_x(y: &[u32], roots: &[(bool, Vec<u32>)]) -> (r: bool)
    ensures
        r == exists|a: bool, n: Seq<u32>| #[trigger] from_roots(y@, refs_view(roots@), a, n) && unread_ref(y@, n),
{
    let ghost ns = refs_view(roots@);
    let (names, rtx) = internal_entities_of(y);
    let tb = tables_of(Ghost(y@), names, rtx);
    let gr = build_graph(Ghost(y@), &tb, roots);
    let mk = reach_idx(gr.g.as_slice(), gr.starts.as_slice());
    let c = norm_ctx_of(y);
    let ghost nv = refs_view(gr.nodes@);
    proof {
        lemma_reach(y@, nv, gr.g@, ns, gr.starts@, mk@);
    }
    let mut v: usize = 0;
    while v < gr.nodes.len()
        invariant
            ctx_ok(y@, c),
            nv == refs_view(gr.nodes@),
            ns == refs_view(roots@),
            mk@.len() == gr.g@.len(),
            gr.g@.len() == nv.len(),
            nv.len() == gr.nodes@.len(),
            v <= nv.len(),
            forall|w: int| 0 <= w < v ==> !(mk@[w] && unread_ref(y@, nv[w].1)),
            forall|a: bool, n: Seq<u32>| #[trigger] from_roots(y@, ns, a, n) <==> exists|w: int| 0 <= w < nv.len() && mk@[w] && nv[w] == (a, n),
        decreases nv.len() - v,
    {
        if mk[v] {
            let ex = entity_of(&c, Ghost(y@), gr.nodes[v].1.as_slice());
            proof {
                assert(nv[v as int].1 == gr.nodes@[v as int].1@);
            }
            if let EntityX::Unread = ex {
                proof {
                    assert(from_roots(y@, ns, nv[v as int].0, nv[v as int].1));
                }
                return true;
            }
        }
        v += 1;
    }
    proof {
        assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(y@, ns, a, n) implies !unread_ref(y@, n) by {
            let w = choose|w: int| 0 <= w < nv.len() && mk@[w] && nv[w] == (a, n);
        }
    }
    false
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
    let roots = element_refs_known(slice_subrange(t, i, j));
    proof {
        lemma_unread_a(t@, x0@, i as int, j as int, refs_view(roots@));
    }
    reach_unread_x(x.as_slice(), roots.as_slice())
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

// --- Part (B): default values -------------------------------------------------------------------

/// The default value `v`, its references bound over `y`, reads a reference `unread_ref` holds of,
/// directly or through replacement texts.
pub open spec fn bad_default(y: Seq<u32>, v: Seq<u32>) -> bool {
    exists|vs: Seq<(bool, Seq<u32>)>, kv: int, a: bool, n: Seq<u32>|
        #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v, vs), vs[kv], reaches(y, vs[kv].0, vs[kv].1, a, n)]
        att_value_t(nothing(), nothing(), name_leaf(true))(v, vs) && 0 <= kv < vs.len() && reaches(y, vs[kv].0, vs[kv].1, a, n)
            && unread_ref(y, n)
}

/// `bad_default` is a question about the references the value's references reach.
pub proof fn lemma_bad_default(y: Seq<u32>, v: Seq<u32>, ns: Seq<RefT>)
    requires
        forall|ns2: Seq<RefT>| #[trigger] att_value_t(nothing(), nothing(), name_leaf(true))(v, ns2) <==> ns2 == ns,
    ensures
        bad_default(y, v) <==> exists|a: bool, n: Seq<u32>| #[trigger] from_roots(y, ns, a, n) && unread_ref(y, n),
{
    if bad_default(y, v) {
        let (vs, kv, a, n) = choose|vs: Seq<(bool, Seq<u32>)>, kv: int, a: bool, n: Seq<u32>|
            #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v, vs), vs[kv], reaches(y, vs[kv].0, vs[kv].1, a, n)]
            att_value_t(nothing(), nothing(), name_leaf(true))(v, vs) && 0 <= kv < vs.len() && reaches(y, vs[kv].0, vs[kv].1, a, n)
                && unread_ref(y, n);
        assert(vs == ns);
        if ns[kv] != (a, n) {
            let kk = choose|kk: nat| #[trigger] ref_path(y, ns[kv].0, ns[kv].1, a, n, kk);
            assert(ref_path(y, ns[kv].0, ns[kv].1, a, n, kk));
        }
        assert(from_roots(y, ns, a, n));
    }
    if exists|a: bool, n: Seq<u32>| #[trigger] from_roots(y, ns, a, n) && unread_ref(y, n) {
        let (a, n) = choose|a: bool, n: Seq<u32>| #[trigger] from_roots(y, ns, a, n) && unread_ref(y, n);
        let k = choose|k: int| 0 <= k < ns.len() && (ns[k] == (a, n) || exists|kk: nat| #[trigger] ref_path(y, ns[k].0, ns[k].1, a, n, kk));
        assert(reaches(y, ns[k].0, ns[k].1, a, n));
        assert(att_value_t(nothing(), nothing(), name_leaf(true))(v, ns));
    }
}

/// Executable: `bad_default(y, v)`.
fn bad_default_x(y: &[u32], v: &[u32]) -> (r: bool)
    ensures
        r == bad_default(y@, v@),
{
    match att_value_refs_of(v) {
        None => {
            proof {
                if bad_default(y@, v@) {
                    let vs = choose|vs: Seq<(bool, Seq<u32>)>, kv: int, a: bool, n: Seq<u32>|
                        #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v@, vs), vs[kv], reaches(y@, vs[kv].0, vs[kv].1, a, n)]
                        att_value_t(nothing(), nothing(), name_leaf(true))(v@, vs) && 0 <= kv < vs.len() && reaches(y@, vs[kv].0, vs[kv].1, a, n)
                            && unread_ref(y@, n);
                    assert(att_value_t(nothing(), nothing(), name_leaf(true))(v@, vs.0));
                }
            }
            false
        },
        Some(refs) => {
            proof {
                lemma_bad_default(y@, v@, refs_view(refs@));
            }
            // With no references there is nothing to reach: no tables, no graph.
            if refs.is_empty() {
                proof {
                    assert forall|a: bool, n: Seq<u32>| !#[trigger] from_roots(y@, refs_view(refs@), a, n) by {}
                }
                return false;
            }
            reach_unread_x(y, refs.as_slice())
        },
    }
}

/// The element whose start tag has the names `names` receives a default, for an attribute the tag
/// does not specify, whose value `bad_default` holds of over the declarations read before its
/// `AttlistDecl`.
pub open spec fn tag_bad(sa: bool, x0: Seq<u32>, names: Seq<Seq<u32>>) -> bool {
    exists|att: Seq<u32>, kd: int, v: Seq<u32>|
        #![trigger att_default_of(sa, x0, names[0], att, kd, v)]
        names.len() >= 1 && !names.subrange(1, names.len() as int).contains(att) && att_default_of(sa, x0, names[0], att, kd, v)
            && bad_default(dtd_roots(sa, x0)[kd].0, v)
}

/// Executable: `tag_bad(sa, x0, names)`.
fn tag_bad_x(sa: bool, x0: &[u32], o: &[u32], roots: &[RootX], names: &[Vec<u32>]) -> (r: bool)
    requires
        names@.len() >= 1,
        roots_full(sa, x0@, o@, roots@),
    ensures
        r == tag_bad(sa, x0@, vv(names@)),
{
    hide(dtd_roots);
    hide(att_default_of);
    hide(default_at);
    hide(crate::params::dtd_read);
    let ghost ctx = TreeCtx { sa, x0: x0@, x: Seq::empty() };
    let ghost ns = vv(names@);
    let n = names[0].as_slice();
    proof {
        assert(n@ == ns[0]);
    }
    proof {
        assert(roots_match(sa, x0@, roots@));
    }
    let defs = defaults_for_roots(sa, x0, n, roots, Ghost(ctx));
    let ghost rs = dtd_roots(sa, x0@);
    proof {
        assert(roots@.len() == rs.len());
        assert forall|i: int| 0 <= i < rs.len() implies #[trigger] roots@[i].0 <= o@.len() && rs[i].0 == o@.subrange(0, roots@[i].0 as int) by {}
        assert forall|q: int| 0 <= q < defs@.len() implies #[trigger] defs@[q].1 < rs.len() by {
            lemma_default_at_bound(ctx, n@, defs@[q].0@, defs@[q].1 as int, defs@[q].2 as int);
        }
        assert forall|q: int| 0 <= q < defs@.len() implies att_default_of(sa, x0@, n@, (#[trigger] defs@[q]).0@, defs@[q].1 as int, defs@[q].3@) by {
            assert(default_at(ctx, n@, defs@[q].0@, defs@[q].1 as int, defs@[q].2 as int));
        }
    }
    let rest = slice_subrange(names, 1, names.len());
    proof {
        assert forall|a: Seq<u32>| ns.subrange(1, ns.len() as int).contains(a) <==> exists|i: int| 0 <= i < rest@.len() && rest@[i]@ == a by {
            if ns.subrange(1, ns.len() as int).contains(a) {
                let i = choose|i: int| 0 <= i < ns.len() - 1 && ns.subrange(1, ns.len() as int)[i] == a;
                assert(rest@[i]@ == a);
            }
            if exists|i: int| 0 <= i < rest@.len() && rest@[i]@ == a {
                let i = choose|i: int| 0 <= i < rest@.len() && rest@[i]@ == a;
                assert(ns.subrange(1, ns.len() as int)[i] == a);
            }
        }
    }
    let mut q: usize = 0;
    while q < defs.len()
        invariant
            q <= defs@.len(),
            ns == vv(names@),
            ns.len() >= 1,
            n@ == ns[0],
            rs == dtd_roots(sa, x0@),
            roots@.len() == rs.len(),
            forall|i: int| 0 <= i < rs.len() ==> #[trigger] roots@[i].0 <= o@.len() && rs[i].0 == o@.subrange(0, roots@[i].0 as int),
            forall|i: int| 0 <= i < defs@.len() ==> #[trigger] defs@[i].1 < rs.len(),
            forall|i: int| 0 <= i < defs@.len() ==> att_default_of(sa, x0@, n@, (#[trigger] defs@[i]).0@, defs@[i].1 as int, defs@[i].3@),
            forall|a: Seq<u32>| ns.subrange(1, ns.len() as int).contains(a) <==> exists|i: int| 0 <= i < rest@.len() && rest@[i]@ == a,
            forall|i: int|
                0 <= i < q ==> !(!ns.subrange(1, ns.len() as int).contains((#[trigger] defs@[i]).0@) && bad_default(rs[defs@[i].1 as int].0, defs@[i].3@)),
        decreases defs@.len() - q,
    {
        if !in_names(rest, defs[q].0.as_slice()) {
            let k = defs[q].1;
            let y = slice_subrange(o, 0, roots[k].0);
            if bad_default_x(y, defs[q].3.as_slice()) {
                proof {
                    let i = q as int;
                    assert(att_default_of(sa, x0@, ns[0], defs@[i].0@, defs@[i].1 as int, defs@[i].3@));
                    assert(tag_bad(sa, x0@, ns));
                }
                return true;
            }
        }
        q += 1;
    }
    proof {
        if tag_bad(sa, x0@, ns) {
            let (att, kd, v) = choose|att: Seq<u32>, kd: int, v: Seq<u32>|
                #![trigger att_default_of(sa, x0@, ns[0], att, kd, v)]
                ns.len() >= 1 && !ns.subrange(1, ns.len() as int).contains(att) && att_default_of(sa, x0@, ns[0], att, kd, v)
                    && bad_default(rs[kd].0, v);
            let p = lemma_has_default_at(ctx, n@, att, kd, v);
            let i = choose|i: int| 0 <= i < defs@.len() && defs@[i].0@ == att && defs@[i].1 == kd && defs@[i].2 == p;
            assert(att_default_of(sa, x0@, n@, defs@[i].0@, defs@[i].1 as int, defs@[i].3@));
            lemma_default_of_unique(sa, x0@, n@, att, kd, v, kd, defs@[i].3@);
        }
    }
    false
}

/// Part (B) of `tree::out_of_scope_unread`, at the split `x0`, `t[i..j]`: an element of the
/// document element, read from its start tags, receives a default that `bad_default` holds of.
pub open spec fn unread_b(t: Seq<u32>, x0: Seq<u32>, i: int, j: int) -> bool {
    let x = dtd_text(t, x0);
    let sa = doc_standalone(t);
    exists|f: nat, ts: Seq<Seq<u32>>, q: int, names: Seq<Seq<u32>>, att: Seq<u32>, kd: int, v: Seq<u32>, vs: Seq<(bool, Seq<u32>)>, kv: int, a: bool, n: Seq<u32>|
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
}

/// A witness of `unread_b`: the fuel and reading of the start tags, the tag, its names, the
/// default it receives, and the reference that default reaches that is unread.
pub(crate) proof fn lemma_unread_b_witness(t: Seq<u32>, x0: Seq<u32>, i: int, j: int) -> (r: (
    nat,
    Seq<Seq<u32>>,
    int,
    Seq<Seq<u32>>,
    Seq<u32>,
    int,
    Seq<u32>,
    Seq<(bool, Seq<u32>)>,
    int,
    bool,
    Seq<u32>,
))
    requires
        unread_b(t, x0, i, j),
    ensures
        ({
            let (f, ts, q, names, att, kd, v, vs, kv, a, n) = r;
            let sa = doc_standalone(t);
            let y = dtd_roots(sa, x0)[kd].0;
            &&& tag_element_t(ref_tags(tags_at(dtd_text(t, x0), f)))(t.subrange(i, j), ts)
            &&& 0 <= q < ts.len()
            &&& crate::defaults::tag_names_t()(ts[q], names)
            &&& names.len() >= 1
            &&& !names.subrange(1, names.len() as int).contains(att)
            &&& att_default_of(sa, x0, names[0], att, kd, v)
            &&& att_value_t(nothing(), nothing(), name_leaf(true))(v, vs)
            &&& 0 <= kv < vs.len()
            &&& reaches(y, vs[kv].0, vs[kv].1, a, n)
            &&& unread_ref(y, n)
        }),
{
    hide(att_default_of);
    hide(dtd_roots);
    hide(reaches);
    hide(unread_ref);
    let x = dtd_text(t, x0);
    let sa = doc_standalone(t);
    let w = t.subrange(i, j);
    choose|f: nat, ts: Seq<Seq<u32>>, q: int, names: Seq<Seq<u32>>, att: Seq<u32>, kd: int, v: Seq<u32>, vs: Seq<(bool, Seq<u32>)>, kv: int, a: bool, n: Seq<u32>|
        #![trigger tag_element_t(ref_tags(tags_at(x, f)))(w, ts), crate::defaults::tag_names_t()(ts[q], names), att_default_of(sa, x0, names[0], att, kd, v), att_value_t(nothing(), nothing(), name_leaf(true))(v, vs), vs[kv], reaches(dtd_roots(sa, x0)[kd].0, vs[kv].0, vs[kv].1, a, n)]
        tag_element_t(ref_tags(tags_at(x, f)))(w, ts) && 0 <= q < ts.len() && crate::defaults::tag_names_t()(ts[q], names)
            && names.len() >= 1 && !names.subrange(1, names.len() as int).contains(att) && att_default_of(sa, x0, names[0], att, kd, v)
            && att_value_t(nothing(), nothing(), name_leaf(true))(v, vs) && 0 <= kv < vs.len() && reaches(
            dtd_roots(sa, x0)[kd].0,
            vs[kv].0,
            vs[kv].1,
            a,
            n,
        ) && unread_ref(dtd_roots(sa, x0)[kd].0, n)
}

/// With the one reading `ts` of the start tags, `unread_b` asks whether one of them has names
/// `tag_bad` holds of.
pub proof fn lemma_unread_b(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, ts: Seq<Seq<u32>>)
    requires
        forall|f: nat, ts2: Seq<Seq<u32>>|
            #[trigger] tag_element_t(ref_tags(tags_at(dtd_text(t, x0), f)))(t.subrange(i, j), ts2) ==> ts2 == ts,
        exists|f: nat| #[trigger] tag_element_t(ref_tags(tags_at(dtd_text(t, x0), f)))(t.subrange(i, j), ts),
    ensures
        unread_b(t, x0, i, j) <==> exists|q: int, names: Seq<Seq<u32>>|
            0 <= q < ts.len() && #[trigger] tag_names_t()(ts[q], names) && tag_bad(doc_standalone(t), x0, names),
{
    hide(att_default_of);
    hide(dtd_roots);
    let x = dtd_text(t, x0);
    let sa = doc_standalone(t);
    let w = t.subrange(i, j);
    if unread_b(t, x0, i, j) {
        let (f, ts1, q, names, att, kd, v, vs, kv, a, n) = lemma_unread_b_witness(t, x0, i, j);
        assert(ts1 == ts);
        assert(bad_default(dtd_roots(sa, x0)[kd].0, v));
        assert(tag_bad(sa, x0, names));
        assert(tag_names_t()(ts[q], names));
    }
    if exists|q: int, names: Seq<Seq<u32>>| 0 <= q < ts.len() && #[trigger] tag_names_t()(ts[q], names) && tag_bad(sa, x0, names) {
        let (q, names) = choose|q: int, names: Seq<Seq<u32>>| 0 <= q < ts.len() && #[trigger] tag_names_t()(ts[q], names) && tag_bad(sa, x0, names);
        let (att, kd, v) = choose|att: Seq<u32>, kd: int, v: Seq<u32>|
            #![trigger att_default_of(sa, x0, names[0], att, kd, v)]
            names.len() >= 1 && !names.subrange(1, names.len() as int).contains(att) && att_default_of(sa, x0, names[0], att, kd, v)
                && bad_default(dtd_roots(sa, x0)[kd].0, v);
        let y = dtd_roots(sa, x0)[kd].0;
        let (vs, kv, a, n) = choose|vs: Seq<(bool, Seq<u32>)>, kv: int, a: bool, n: Seq<u32>|
            #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v, vs), vs[kv], reaches(y, vs[kv].0, vs[kv].1, a, n)]
            att_value_t(nothing(), nothing(), name_leaf(true))(v, vs) && 0 <= kv < vs.len() && reaches(y, vs[kv].0, vs[kv].1, a, n)
                && unread_ref(y, n);
        let f = choose|f: nat| #[trigger] tag_element_t(ref_tags(tags_at(x, f)))(w, ts);
        assert(tag_element_t(ref_tags(tags_at(x, f)))(w, ts));
        assert(unread_b(t, x0, i, j));
    }
}

/// Executable: the names of a start tag (`tag_names_t`), if it has them.
pub(crate) fn tag_names_one(tag: &[u32]) -> (r: Option<Vec<Vec<u32>>>)
    ensures
        r.is_some() ==> tag_names_t()(tag@, vv(r.unwrap()@)) && r.unwrap()@.len() >= 1,
        r.is_none() ==> forall|ns: Seq<Seq<u32>>| !#[trigger] tag_names_t()(tag@, ns),
{
    let parts = match tag_parts_of(tag) {
        Some(p) => p,
        None => {
            proof {
                assert forall|ns: Seq<Seq<u32>>| !#[trigger] tag_names_t()(tag@, ns) by {
                    if tag_names_t()(tag@, ns) {
                        let ps = lemma_tag_parts_of_names(tag@, ns);
                    }
                }
            }
            return None;
        },
    };
    let ghost ps = vv(parts@);
    proof {
        lemma_tag_nm(tag@, ps);
    }
    let mut nm: Vec<Vec<u32>> = Vec::new();
    nm.push(slice_to_vec(parts[0].as_slice()));
    let half = parts.len() / 2 + 1;
    let mut q: usize = 1;
    while q < half
        invariant
            ps == vv(parts@),
            ps.len() % 2 == 1,
            half == (parts@.len() + 1) / 2,
            1 <= q <= half,
            nm@.len() == q,
            forall|z: int| 0 <= z < q ==> #[trigger] nm@[z]@ == names_of(ps)[z],
        decreases half - q,
    {
        nm.push(slice_to_vec(parts[2 * q - 1].as_slice()));
        q += 1;
    }
    proof {
        assert(vv(nm@) =~= names_of(ps));
    }
    Some(nm)
}

/// A reading of the start tags of `w` is a reading of an [39] `element`.
pub(crate) proof fn lemma_tags_element(x: Seq<u32>, f: nat, w: Seq<u32>, ts: Seq<Seq<u32>>)
    requires
        tag_element_t(ref_tags(tags_at(x, f)))(w, ts),
    ensures
        p_element()(w),
{
    let ec = ref_tags(tags_at(x, f));
    let d = choose|d: nat| #[trigger] tag_element_t_at(ec, d)(w, ts);
    assert(crate::interp::content::tl(ec, crate::references::p_entity_ref()));
    lemma_tl_tag_at(ec, d);
}

/// Executable: part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY` at the split `x0`, `t[i..j]`
/// (`unread_b`).
#[verifier::spinoff_prover]
pub fn unread_b_x(t: &[u32], x0: &[u32], i: usize, j: usize, sa: bool) -> (r: bool)
    requires
        i <= j <= t@.len(),
        sa == doc_standalone(t@),
    ensures
        r == unread_b(t@, x0@, i as int, j as int),
{
    hide(unread_b);
    hide(tag_bad);
    hide(tag_names_t);
    hide(tag_element_t);
    let x = dtd_text_of(sa, x0, Ghost(t@));
    let c = norm_ctx_of(x.as_slice());
    let w = slice_subrange(t, i, j);
    let ts = match element_tags_full(&c, x.as_slice(), w) {
        Some(v) => v,
        None => {
            proof {
                reveal(unread_b);
                assert(!unread_b(t@, x0@, i as int, j as int));
            }
            return false;
        },
    };
    let ghost tsv = vv(ts@);
    proof {
        lemma_unread_b(t@, x0@, i as int, j as int, tsv);
    }
    let mut have = false;
    let mut o: Vec<u32> = Vec::new();
    let mut roots: Vec<crate::interp::params::RootX> = Vec::new();    let mut q: usize = 0;
    while q < ts.len()
        invariant
            q <= ts@.len(),
            tsv == vv(ts@),
            have ==> roots_full(sa, x0@, o@, roots@),
            unread_b(t@, x0@, i as int, j as int) <==> exists|q2: int, names: Seq<Seq<u32>>|
                0 <= q2 < tsv.len() && #[trigger] tag_names_t()(tsv[q2], names) && tag_bad(sa, x0@, names),
            forall|q2: int, names: Seq<Seq<u32>>| 0 <= q2 < q && #[trigger] tag_names_t()(tsv[q2], names) ==> !tag_bad(sa, x0@, names),
        decreases ts@.len() - q,
    {
        proof {
            assert(tsv[q as int] == ts@[q as int]@);
        }
        if let Some(names) = tag_names_one(ts[q].as_slice()) {
            if !have {
            let (o2, r2) = dtd_roots_full(sa, x0);
            o = o2;
            roots = r2;
            have = true;
        }
        if tag_bad_x(sa, x0, o.as_slice(), roots.as_slice(), names.as_slice()) {
                return true;
            }
            proof {
                assert forall|names2: Seq<Seq<u32>>| #[trigger] tag_names_t()(tsv[q as int], names2) implies !tag_bad(sa, x0@, names2) by {
                    lemma_tag_names_unique(tsv[q as int], names2, vv(names@));
                }
            }
        }
        q += 1;
    }
    false
}

// --- The whole rule ---------------------------------------------------------------------------------

/// The rule is part (A) or part (B) at some split.
pub(crate) proof fn lemma_oosu_def(s: Seq<u32>)
    ensures
        out_of_scope_unread(s) <==> exists|x0: Seq<u32>, i: int, j: int|
            #[trigger] doc_split_raw(le_norm(s), x0, i, j) && (unread_a(le_norm(s), x0, i, j) || unread_b(le_norm(s), x0, i, j)),
{
}

/// Part (A) holds only of an element.
pub(crate) proof fn lemma_a_element(t: Seq<u32>, x0: Seq<u32>, i: int, j: int)
    requires
        unread_a(t, x0, i, j),
    ensures
        p_element()(t.subrange(i, j)),
{
    let ns = choose|ns: Seq<(bool, Seq<u32>)>, k: int, a: bool, n: Seq<u32>|
        #![trigger element_refs()(t.subrange(i, j), ns), ns[k], reaches(dtd_text(t, x0), ns[k].0, ns[k].1, a, n)]
        element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len() && reaches(dtd_text(t, x0), ns[k].0, ns[k].1, a, n) && unread_ref(dtd_text(t, x0), n);
    crate::interp::refscan::lemma_element_refs_iff(t.subrange(i, j));
    assert(element_refs()(t.subrange(i, j), ns.0));
}

/// Part (B) holds only of an element.
pub(crate) proof fn lemma_b_element(t: Seq<u32>, x0: Seq<u32>, i: int, j: int)
    requires
        unread_b(t, x0, i, j),
    ensures
        p_element()(t.subrange(i, j)),
{
    hide(att_default_of);
    hide(dtd_roots);
    hide(reaches);
    hide(unread_ref);
    let x = dtd_text(t, x0);
    let sa = doc_standalone(t);
    let w = t.subrange(i, j);
    let (f, ts, _q, _names, _att, _kd, _v, _vs, _kv, _a, _n) = lemma_unread_b_witness(t, x0, i, j);
    lemma_tags_element(x, f, w, ts);
}

/// At a split whose middle is an element, the rule is part (A) or part (B) there; with no such
/// split, the rule does not hold.
proof fn lemma_out_of_scope_parts(s: Seq<u32>)
    ensures
        (forall|x0: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(le_norm(s), x0, i, j) ==> !p_element()(le_norm(s).subrange(i, j)))
            ==> !out_of_scope_unread(s),
        forall|x0: Seq<u32>, i: int, j: int|
            #[trigger] doc_split_raw(le_norm(s), x0, i, j) && p_element()(le_norm(s).subrange(i, j)) ==> (out_of_scope_unread(s) <==> unread_a(
                le_norm(s),
                x0,
                i,
                j,
            ) || unread_b(le_norm(s), x0, i, j)),
{
    hide(unread_a);
    hide(unread_b);
    hide(out_of_scope_unread);
    hide(p_element);
    let t = le_norm(s);
    lemma_oosu_def(s);
    if out_of_scope_unread(s) {
        let (x1, i1, j1) = choose|x1: Seq<u32>, i1: int, j1: int|
            #[trigger] doc_split_raw(t, x1, i1, j1) && (unread_a(t, x1, i1, j1) || unread_b(t, x1, i1, j1));
        if unread_a(t, x1, i1, j1) {
            lemma_a_element(t, x1, i1, j1);
        } else {
            lemma_b_element(t, x1, i1, j1);
        }
        assert forall|x0: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(t, x0, i, j) && p_element()(t.subrange(i, j)) implies (unread_a(t, x0, i, j)
            || unread_b(t, x0, i, j)) by {
            crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
        }
    }
}

/// Executable: rule `OUT-OF-SCOPE-UNREAD-ENTITY` (`tree::out_of_scope_unread`) for the document
/// `s`.
pub fn out_of_scope_unread_x(s: &[u32]) -> (r: bool)
    ensures
        r == out_of_scope_unread(s@),
{
    hide(unread_a);
    hide(unread_b);
    hide(out_of_scope_unread);
    proof {
        lemma_out_of_scope_parts(s@);
    }
    let t = le_norm_of(s);
    let (x0, i, j) = match document_split(t.as_slice()) {
        Some(p) => p,
        None => {
            return false;
        },
    };
    let sa = is_doc_standalone(t.as_slice());
    if unread_a_x(t.as_slice(), x0.as_slice(), i, j, sa) {
        return true;
    }
    unread_b_x(t.as_slice(), x0.as_slice(), i, j, sa)
}

} // verus!
