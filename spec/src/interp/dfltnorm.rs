//! Default values normalize when their references are read (decision 0012, point 8, the existence
//! half, step 2): in a document that passes the XML 1.0 rules, a default value of the DTD as read
//! whose references reach no unread reference has a normalized value
//! (`lemma_default_has_norm`). Its references are reachable from the declaration that holds it
//! (`interp::dfltlegal::lemma_default_refs_in`), so they have normalized texts
//! (`interp::normexists::lemma_reached_att_norm`), and its character references are legal
//! (`interp::dfltlegal::lemma_root_legal`).

#[cfg(verus_only)]
use crate::attlist::p_attlist_decl;
#[cfg(verus_only)]
use crate::common::p_att_value;
#[cfg(verus_only)]
use crate::defaults::att_default_of;
#[cfg(verus_only)]
use crate::defaults::attlist_default;
#[cfg(verus_only)]
use crate::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::expansion::{
    att_value_t, char_leaf, doc_split_raw, entity_ref_quiet, int_subset_legal_chars, name_leaf,
    nothing, reachable,
};
#[cfg(verus_only)]
use crate::interp::dfltlegal::{
    lemma_default_chars_legal, lemma_default_refs_in, lemma_root_legal,
};
#[cfg(verus_only)]
use crate::interp::normexists::{lemma_reached_att_norm, no_unread_from};
#[cfg(verus_only)]
use crate::interp::notree::good_a;
#[cfg(verus_only)]
use crate::interp::notree::has_norm;
#[cfg(verus_only)]
use crate::interp::refscan::RefT;
#[cfg(verus_only)]
use crate::interp::t4a::p_doc_ok;
#[cfg(verus_only)]
use crate::params::{DefaultRoot, doc_standalone, dtd_read, dtd_read_at, dtd_roots, dtd_text};
use vstd::prelude::*;

verus! {

// --- Default values normalize ---------------------------------------------------------------------

/// The trace is kept, and every reference in it is in an attribute value.
pub open spec fn att_flags() -> crate::interp::simtrace::Rel<RefT, RefT> {
    |s: Seq<u32>, o: Seq<RefT>, o2: Seq<RefT>| o2 == o && forall|k: int| 0 <= k < o.len() ==> (#[trigger] o[k]).0
}

/// **The references of an `AttValue` are in an attribute value.**
pub proof fn lemma_value_refs_att(v: Seq<u32>, vs: Seq<RefT>)
    requires
        att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs),
    ensures
        forall|k: int| 0 <= k < vs.len() ==> (#[trigger] vs[k]).0,
{
    let r = att_flags();
    let g = crate::interp::normexists::any_g::<RefT>();
    assert(crate::interp::simtrace::rel_ok(r, g)) by {
        reveal(crate::interp::simtrace::rel_ok);
        assert forall|s1: Seq<u32>, o1: Seq<RefT>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<RefT>, p2: Seq<RefT>|
            #![trigger r(s1 + s2, o1 + o2, p1 + p2)]
            r(s1, o1, p1) && r(s2, o2, p2) implies r(s1 + s2, o1 + o2, p1 + p2) by {
            assert forall|k: int| 0 <= k < (o1 + o2).len() implies (#[trigger] (o1 + o2)[k]).0 by {
                if k < o1.len() {
                    assert((o1 + o2)[k] == o1[k]);
                } else {
                    assert((o1 + o2)[k] == o2[k - o1.len()]);
                }
            }
        }
    }
    assert(crate::interp::simtrace::emit_ok(nothing::<RefT>(), nothing::<RefT>(), nothing::<RefT>(), nothing::<RefT>(), r));
    assert(crate::interp::simtrace::sim(name_leaf(true), name_leaf(true), r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] name_leaf(true)(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] name_leaf(true)(s, o2) && r(s, o, o2) by {
            assert forall|k: int| 0 <= k < o.len() implies (#[trigger] o[k]).0 by {
                assert(o[k] == o[0]);
            }
            assert(r(s, o, o));
        }
    }
    crate::interp::simtrace::lemma_sim_att_value(
        nothing::<RefT>(),
        nothing::<RefT>(),
        name_leaf(true),
        nothing::<RefT>(),
        nothing::<RefT>(),
        name_leaf(true),
        r,
        g,
    );
    let o2 = choose|o2: Seq<RefT>| #[trigger] att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, o2) && r(v, vs, o2);
}

/// An internal subset with an `AttlistDecl` as read is read.
proof fn lemma_roots_read(sa: bool, x0: Seq<u32>, k: int)
    requires
        0 <= k < dtd_roots(sa, x0).len(),
    ensures
        dtd_read(sa, x0) is Ok,
        wfc_pes_in_internal_subset()(x0),
{
    let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x0) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x0) is Fuel;
    if !wfc_pes_in_internal_subset()(x0) {
        assert(dtd_roots(sa, x0).len() == 0) by {
            if dtd_read(sa, x0) is Ok {
                assert(crate::params::roots_text(f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x0) == Seq::<DefaultRoot>::empty());
            }
        }
    }
}

/// The references of a default value that reach no unread reference have normalized texts.
#[verifier::spinoff_prover]
proof fn lemma_default_refs_good(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, n: Seq<u32>, a: Seq<u32>, k: int, v: Seq<u32>, vs: Seq<RefT>)
    requires
        p_doc_ok(t),
        doc_split_raw(t, x0, i, j),
        p_element()(t.subrange(i, j)),
        att_default_of(doc_standalone(t), x0, n, a, k, v),
        att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs),
        forall|kv: int| 0 <= kv < vs.len() ==> no_unread_from(dtd_roots(doc_standalone(t), x0)[k].0, (#[trigger] vs[kv]).0, vs[kv].1),
    ensures
        forall|kv: int| 0 <= kv < vs.len() ==> good_a(dtd_roots(doc_standalone(t), x0)[k].0, (#[trigger] vs[kv]).1),
{
    hide(p_doc_ok);
    hide(no_unread_from);
    hide(good_a);
    hide(att_value_t);
    let sa = doc_standalone(t);
    let rs = dtd_roots(sa, x0);
    let y = rs[k].0;
    let d = rs[k].3;
    assert(attlist_default(d, n, a, v));
    lemma_roots_read(sa, x0, k);
    crate::interp::params::lemma_dtd_roots_attlist(sa, x0);
    assert(p_attlist_decl()(d));
    lemma_value_refs_att(v, vs);
    assert forall|kv: int| 0 <= kv < vs.len() implies good_a(y, (#[trigger] vs[kv]).1) by {
        lemma_default_refs_in(d, n, a, v, vs, kv);
        let (ns, kk) = choose|ns: Seq<RefT>, kk: int|
            #![trigger crate::expansion::attlist_default_refs()(d, ns), ns[kk]]
            crate::expansion::attlist_default_refs()(d, ns) && 0 <= kk < ns.len() && ns[kk] == vs[kv];
        assert(crate::expansion::default_reachable(t, y, ns[kk].0, ns[kk].1));
        assert(reachable(t, y, true, vs[kv].1));
        lemma_reached_att_norm(t, y, vs[kv].1);
    }
}

/// The character references of a default value are legal.
#[verifier::spinoff_prover]
proof fn lemma_default_cs(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, n: Seq<u32>, a: Seq<u32>, k: int, v: Seq<u32>) -> (cs: Seq<RefT>)
    requires
        p_doc_ok(t),
        doc_split_raw(t, x0, i, j),
        p_element()(t.subrange(i, j)),
        att_default_of(doc_standalone(t), x0, n, a, k, v),
    ensures
        att_value_t(nothing::<RefT>(), char_leaf(), entity_ref_quiet())(v, cs),
        forall|kk: int| 0 <= kk < cs.len() ==> crate::references::wfc_legal_character((#[trigger] cs[kk]).1),
{
    let sa = doc_standalone(t);
    let rs = dtd_roots(sa, x0);
    let d = rs[k].3;
    assert(attlist_default(d, n, a, v));
    assert(p_att_value()(v));
    lemma_roots_read(sa, x0, k);
    assert(crate::expansion::entities_legal_characters()(t));
    assert(int_subset_legal_chars()(dtd_text(t, x0)));
    lemma_root_legal(sa, x0, k);
    crate::interp::refscan::lemma_tagree_tags(true);
    crate::interp::refscan::lemma_leaves();
    assert(crate::interp::refscan::cleaf(true) == char_leaf());
    assert(crate::interp::refscan::eleaf(true, true) == entity_ref_quiet());
    assert(crate::interp::refscan::np() == nothing::<RefT>());
    let cs = choose|cs: Seq<RefT>| #[trigger] att_value_t(nothing::<RefT>(), char_leaf(), entity_ref_quiet())(v, cs);
    lemma_default_chars_legal(d, n, a, v, cs);
    cs
}

/// **A default value whose references reach no unread reference normalizes** over the
/// declarations read before its `AttlistDecl`, in a document that passes the XML 1.0 rules.
pub proof fn lemma_default_has_norm(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, n: Seq<u32>, a: Seq<u32>, k: int, v: Seq<u32>)
    requires
        p_doc_ok(t),
        doc_split_raw(t, x0, i, j),
        p_element()(t.subrange(i, j)),
        att_default_of(doc_standalone(t), x0, n, a, k, v),
        forall|vs: Seq<RefT>, kv: int|
            #![trigger att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs), vs[kv]]
            att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs) && 0 <= kv < vs.len() ==> no_unread_from(
                dtd_roots(doc_standalone(t), x0)[k].0,
                vs[kv].0,
                vs[kv].1,
            ),
    ensures
        has_norm(dtd_roots(doc_standalone(t), x0)[k].0, v),
{
    hide(p_doc_ok);
    hide(dtd_roots);
    hide(att_default_of);
    let y = dtd_roots(doc_standalone(t), x0)[k].0;
    assert(p_att_value()(v)) by {
        reveal(att_default_of);
        reveal(dtd_roots);
    }
    crate::interp::refscan::lemma_att_value_refs_scan();
    assert(crate::interp::refscan::np() == nothing::<RefT>());
    let vs = crate::interp::refscan::scan(false, crate::interp::refscan::Sc::Tag, v).1;
    assert(att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, vs));
    lemma_default_refs_good(t, x0, i, j, n, a, k, v, vs);
    let cs = lemma_default_cs(t, x0, i, j, n, a, k, v);
    let o = crate::interp::normexists::lemma_value_norm(y, crate::grammar::str("CDATA"), v, vs, cs);
    let u = choose|u: Seq<u32>| #[trigger] crate::normalize::att_value_norm(y, v, u) && o == if crate::grammar::str("CDATA") == crate::grammar::str("CDATA") {
        u
    } else {
        crate::normalize::att_collapse(u)
    };
    assert(crate::normalize::att_value_norm(y, v, u));
}

} // verus!
