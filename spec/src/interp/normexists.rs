//! Attribute values normalize when their references are read (decision 0012, point 8, the
//! existence half; the first part of showing that a document that passes the rules has a tree).
//!
//! `normalize::att_norm` reads an [10] `AttValue` piece by piece: a character as itself, a
//! [66] `CharRef` as its character when it is legal, a [68] `EntityRef` as its replacement text,
//! normalized in turn (`norm_at`). So a value has a normalized text when every character reference
//! in it is legal and every entity reference has a normalized text. Both are known of a document
//! that passes the rules: WFC Legal Character holds of the references the document reaches, and a
//! reference that reaches no unread one (`no_unread_from`) has a normalized text
//! (`lemma_reached_att_norm`), by induction on the depth of its expansion (T4a's
//! `lemma_reachable_good`).
//!
//! The proofs read a string with a trace that holds both kinds of reference
//! (`att_text_rc`: character references as `(false, CharRef)`, entity references as `(true,
//! name)`), built from its trace of entity references and checked against its trace of character
//! references (simulations, `interp::simtrace`); then a third simulation turns it into a
//! normalized text (`lemma_text_norm`).

#[cfg(verus_only)]
use crate::common::{att_value_char_dquote, att_value_char_squote, p_att_value};
#[cfg(verus_only)]
use crate::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use crate::expansion::{
    att_text_char, att_text_t, att_value_t, char_leaf, char_of_ref, copy,
    entities_legal_characters, entity_ref_quiet, exp_at, exp_leaf, exp_with, legal_char_ref,
    name_leaf, nothing, predefined_char, reachable, ref_edge, ref_name, ref_path, reference_t,
    rt_char_refs, rt_of, rt_refs,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::notree::good_a;
#[cfg(verus_only)]
use crate::interp::refscan::{
    RefT, lemma_att_value_refs_scan, lemma_char_refs_scan, lemma_refs_scan, np,
};
#[cfg(verus_only)]
use crate::interp::simtrace::{
    Rel, emit_ok, lemma_sim_alt, lemma_sim_att_text, lemma_sim_att_value, lemma_sim_lang,
    lemma_sim_star, rel_ok, sim,
};
#[cfg(verus_only)]
use crate::interp::t4a::{
    all_expand_at, good, has_exp, lemma_reach_child, lemma_reachable_good, p_doc_ok,
};
#[cfg(verus_only)]
use crate::normalize::{
    att_char, att_item, att_norm, att_value_norm, norm_at, norm_leaf, norm_with,
};
#[cfg(verus_only)]
use crate::references::{p_char_ref, wfc_legal_character};
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::{reaches, unread_ref};
use vstd::prelude::*;

verus! {

// --- Texts with both kinds of reference ------------------------------------------------------------

/// The name `n` has a normalized text over `x` at fuel `f`.
pub open spec fn in_norm(x: Seq<u32>, f: nat, n: Seq<u32>) -> bool {
    exists|t: Seq<u32>| #[trigger] norm_at(x, f)(n, t)
}

/// Attribute text, traced with both kinds of reference: a [66] `CharRef` as `(false, CharRef)`,
/// a [68] `EntityRef` as `(true, name)`.
pub open spec fn att_text_rc() -> Traced<RefT> {
    att_text_t(nothing::<RefT>(), char_leaf(), name_leaf(true))
}

/// Every entity reference in `o` has a normalized text over `x` at fuel `f`, and every character
/// reference in it is legal.
pub open spec fn ok_items(x: Seq<u32>, f: nat) -> spec_fn(Seq<RefT>) -> bool {
    |o: Seq<RefT>|
        forall|k: int|
            0 <= k < o.len() ==> if (#[trigger] o[k]).0 {
                in_norm(x, f, o[k].1)
            } else {
                wfc_legal_character(o[k].1)
            }
}

/// Any pair of traces.
pub open spec fn any_r<A, B>() -> Rel<A, B> {
    |s: Seq<u32>, o: Seq<A>, o2: Seq<B>| true
}

/// Any trace.
pub open spec fn any_g<A>() -> spec_fn(Seq<A>) -> bool {
    |o: Seq<A>| true
}

proof fn lemma_ok_items_rel(x: Seq<u32>, f: nat)
    ensures
        rel_ok(any_r::<RefT, u32>(), ok_items(x, f)),
{
    reveal(rel_ok);
    assert forall|o: Seq<RefT>, i: int, j: int| ok_items(x, f)(o) && 0 <= i <= j <= o.len() implies #[trigger] ok_items(x, f)(
        o.subrange(i, j),
    ) by {
        assert forall|k: int| 0 <= k < o.subrange(i, j).len() implies if (#[trigger] o.subrange(i, j)[k]).0 {
            in_norm(x, f, o.subrange(i, j)[k].1)
        } else {
            wfc_legal_character(o.subrange(i, j)[k].1)
        } by {
            assert(o.subrange(i, j)[k] == o[i + k]);
        }
    }
}

/// **A text whose references are all read normalizes**: a trace with both kinds of reference in
/// which every entity reference has a normalized text and every character reference is legal
/// gives a normalized text.
proof fn lemma_sim_rc_norm(x: Seq<u32>, f: nat)
    ensures
        sim(att_text_rc(), t_star(att_item(norm_at(x, f))), any_r::<RefT, u32>(), ok_items(x, f)),
{
    let r = any_r::<RefT, u32>();
    let g = ok_items(x, f);
    let inner = norm_at(x, f);
    lemma_ok_items_rel(x, f);
    let ch1 = t_lang(class(att_text_char()), nothing::<RefT>());
    let ch2 = t_lang(class(att_text_char()), att_char());
    lemma_sim_lang(class(att_text_char()), nothing::<RefT>(), att_char(), r, g);
    let nl = name_leaf(true);
    assert(sim(nl, norm_leaf(inner), r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] nl(s, o) && g(o) implies exists|o2: Seq<u32>| #[trigger] norm_leaf(inner)(s, o2) && r(s, o, o2) by {
            assert(o[0] == (true, ref_name(s)));
            assert(in_norm(x, f, ref_name(s)));
            let t = choose|t: Seq<u32>| #[trigger] norm_at(x, f)(ref_name(s), t);
            assert(norm_leaf(inner)(s, t));
        }
    }
    let c1 = t_lang(p_char_ref(), char_leaf());
    let c2 = t_lang(legal_char_ref(), char_of_ref());
    assert(sim(c1, c2, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] c1(s, o) && g(o) implies exists|o2: Seq<u32>| #[trigger] c2(s, o2) && r(s, o, o2) by {
            assert(o[0] == (false, s));
            assert(wfc_legal_character(s));
            assert(c2(s, char_of_ref()(s)));
        }
    }
    lemma_sim_alt(nl, c1, norm_leaf(inner), c2, r, g);
    assert(reference_t(char_leaf(), nl) == t_alt(nl, c1));
    lemma_sim_alt(ch1, reference_t(char_leaf(), nl), ch2, t_alt(norm_leaf(inner), c2), r, g);
    assert(att_item(inner) == t_alt(ch2, t_alt(norm_leaf(inner), c2)));
    lemma_sim_star(t_alt(ch1, reference_t(char_leaf(), nl)), att_item(inner), r, g);
}

/// The entity references of `o` are among `ns`.
pub open spec fn refs_in() -> Rel<RefT, RefT> {
    |s: Seq<u32>, ns: Seq<RefT>, o: Seq<RefT>| forall|k: int| 0 <= k < o.len() && (#[trigger] o[k]).0 ==> ns.contains(o[k])
}

/// The character references of `o` are among `cs`.
pub open spec fn chars_in() -> Rel<RefT, RefT> {
    |s: Seq<u32>, o: Seq<RefT>, cs: Seq<RefT>| forall|k: int| 0 <= k < o.len() && !(#[trigger] o[k]).0 ==> cs.contains(o[k])
}

proof fn lemma_refs_in_ok()
    ensures
        rel_ok(refs_in(), any_g::<RefT>()),
{
    reveal(rel_ok);
    assert forall|s1: Seq<u32>, o1: Seq<RefT>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<RefT>, p2: Seq<RefT>|
        #![trigger refs_in()(s1 + s2, o1 + o2, p1 + p2)]
        refs_in()(s1, o1, p1) && refs_in()(s2, o2, p2) implies refs_in()(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (p1 + p2).len() && (#[trigger] (p1 + p2)[k]).0 implies (o1 + o2).contains((p1 + p2)[k]) by {
            if k < p1.len() {
                assert((p1 + p2)[k] == p1[k]);
                let i = choose|i: int| 0 <= i < o1.len() && o1[i] == p1[k];
                assert((o1 + o2)[i] == o1[i]);
            } else {
                assert((p1 + p2)[k] == p2[k - p1.len()]);
                let i = choose|i: int| 0 <= i < o2.len() && o2[i] == p2[k - p1.len()];
                assert((o1 + o2)[o1.len() + i] == o2[i]);
            }
        }
    }
}

proof fn lemma_chars_in_ok()
    ensures
        rel_ok(chars_in(), any_g::<RefT>()),
{
    reveal(rel_ok);
    assert forall|s1: Seq<u32>, o1: Seq<RefT>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<RefT>, p2: Seq<RefT>|
        #![trigger chars_in()(s1 + s2, o1 + o2, p1 + p2)]
        chars_in()(s1, o1, p1) && chars_in()(s2, o2, p2) implies chars_in()(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (o1 + o2).len() && !(#[trigger] (o1 + o2)[k]).0 implies (p1 + p2).contains((o1 + o2)[k]) by {
            if k < o1.len() {
                assert((o1 + o2)[k] == o1[k]);
                let i = choose|i: int| 0 <= i < p1.len() && p1[i] == o1[k];
                assert((p1 + p2)[i] == p1[i]);
            } else {
                assert((o1 + o2)[k] == o2[k - o1.len()]);
                let i = choose|i: int| 0 <= i < p2.len() && p2[i] == o2[k - o1.len()];
                assert((p1 + p2)[p1.len() + i] == p2[i]);
            }
        }
    }
}

/// The emitters and the entity-reference leaf of the references' trace and of `att_text_rc`.
proof fn lemma_rc_leaves()
    ensures
        emit_ok(nothing::<RefT>(), nothing::<RefT>(), nothing::<RefT>(), char_leaf(), refs_in()),
        sim(name_leaf(true), name_leaf(true), refs_in(), any_g::<RefT>()),
        emit_ok(nothing::<RefT>(), char_leaf(), nothing::<RefT>(), char_leaf(), chars_in()),
        sim(name_leaf(true), entity_ref_quiet(), chars_in(), any_g::<RefT>()),
{
    assert forall|s: Seq<u32>| #[trigger] refs_in()(s, nothing::<RefT>()(s), char_leaf()(s)) by {
        assert(char_leaf()(s)[0] == (false, s));
    }
    assert forall|s: Seq<u32>| #[trigger] chars_in()(s, char_leaf()(s), char_leaf()(s)) by {
        assert forall|k: int| 0 <= k < char_leaf()(s).len() && !(#[trigger] char_leaf()(s)[k]).0 implies char_leaf()(s).contains(
            char_leaf()(s)[k],
        ) by {
            assert(char_leaf()(s)[k] == char_leaf()(s)[k]);
        }
    }
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] name_leaf(true)(s, o) && any_g::<RefT>()(o) implies exists|o2: Seq<RefT>|
        #[trigger] name_leaf(true)(s, o2) && refs_in()(s, o, o2) by {
        assert forall|k: int| 0 <= k < o.len() && (#[trigger] o[k]).0 implies o.contains(o[k]) by {
            assert(o[k] == o[k]);
        }
        assert(refs_in()(s, o, o));
    }
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] name_leaf(true)(s, o) && any_g::<RefT>()(o) implies exists|o2: Seq<RefT>|
        #[trigger] entity_ref_quiet()(s, o2) && chars_in()(s, o, o2) by {
        assert(o[0].0);
        assert(entity_ref_quiet()(s, Seq::<RefT>::empty()));
        assert(chars_in()(s, o, Seq::<RefT>::empty()));
    }
}

/// **A text with references has a trace with both kinds**: its entity references among them,
/// and its character references among those of any trace of them.
pub proof fn lemma_rc_exists(r: Seq<u32>, ns: Seq<RefT>, cs: Seq<RefT>) -> (o: Seq<RefT>)
    requires
        rt_refs(true, r, ns),
        rt_char_refs(true, r, cs),
    ensures
        att_text_rc()(r, o),
        refs_in()(r, ns, o),
        chars_in()(r, o, cs),
{
    lemma_refs_in_ok();
    lemma_chars_in_ok();
    lemma_rc_leaves();
    lemma_sim_att_text(
        nothing::<RefT>(),
        nothing::<RefT>(),
        name_leaf(true),
        nothing::<RefT>(),
        char_leaf(),
        name_leaf(true),
        refs_in(),
        any_g::<RefT>(),
    );
    let o = choose|o: Seq<RefT>| #[trigger] att_text_rc()(r, o) && refs_in()(r, ns, o);
    lemma_sim_att_text(
        nothing::<RefT>(),
        char_leaf(),
        name_leaf(true),
        nothing::<RefT>(),
        char_leaf(),
        entity_ref_quiet(),
        chars_in(),
        any_g::<RefT>(),
    );
    let cs2 = choose|cs2: Seq<RefT>| #[trigger] att_text_t(nothing::<RefT>(), char_leaf(), entity_ref_quiet())(r, cs2) && chars_in()(r, o, cs2);
    assert(rt_char_refs(true, r, cs2));
    lemma_char_refs_scan();
    assert(cs2 == cs);
    o
}

/// **Attribute text normalizes when its references are read**: a text read in an attribute
/// value, whose entity references all have normalized texts at fuel `f` and whose character
/// references are all legal, has a normalized text.
pub proof fn lemma_text_norm(x: Seq<u32>, f: nat, r: Seq<u32>, ns: Seq<RefT>, cs: Seq<RefT>) -> (t: Seq<u32>)
    requires
        rt_refs(true, r, ns),
        forall|k: int| 0 <= k < ns.len() ==> in_norm(x, f, (#[trigger] ns[k]).1),
        rt_char_refs(true, r, cs),
        forall|k: int| 0 <= k < cs.len() ==> wfc_legal_character((#[trigger] cs[k]).1),
    ensures
        t_star(att_item(norm_at(x, f)))(r, t),
{
    let o = lemma_rc_exists(r, ns, cs);
    assert(ok_items(x, f)(o)) by {
        assert forall|k: int| 0 <= k < o.len() implies if (#[trigger] o[k]).0 {
            in_norm(x, f, o[k].1)
        } else {
            wfc_legal_character(o[k].1)
        } by {
            if o[k].0 {
                assert(ns.contains(o[k]));
                let i = choose|i: int| 0 <= i < ns.len() && ns[i] == o[k];
                assert(in_norm(x, f, ns[i].1));
            } else {
                assert(cs.contains(o[k]));
                let i = choose|i: int| 0 <= i < cs.len() && cs[i] == o[k];
                assert(wfc_legal_character(cs[i].1));
            }
        }
    }
    lemma_sim_rc_norm(x, f);
    choose|t: Seq<u32>| #[trigger] t_star(att_item(norm_at(x, f)))(r, t) && any_r::<RefT, u32>()(r, o, t)
}

// --- References read in attribute values ---------------------------------------------------------

/// The references of an expanded text all expand by `inner`, and are in an attribute value.
pub open spec fn exp_refs(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool) -> Rel<u32, RefT> {
    |s: Seq<u32>, o: Seq<u32>, ns: Seq<RefT>| all_expand_at(inner, ns) && forall|k: int| 0 <= k < ns.len() ==> (#[trigger] ns[k]).0
}

proof fn lemma_exp_refs_ok(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool)
    ensures
        rel_ok(exp_refs(inner), any_g::<u32>()),
        emit_ok(copy(), char_of_ref(), nothing::<RefT>(), nothing::<RefT>(), exp_refs(inner)),
        sim(exp_leaf(inner, true), name_leaf(true), exp_refs(inner), any_g::<u32>()),
{
    reveal(rel_ok);
    assert forall|s1: Seq<u32>, o1: Seq<u32>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<u32>, p2: Seq<RefT>|
        #![trigger exp_refs(inner)(s1 + s2, o1 + o2, p1 + p2)]
        exp_refs(inner)(s1, o1, p1) && exp_refs(inner)(s2, o2, p2) implies exp_refs(inner)(s1 + s2, o1 + o2, p1 + p2) by {
        assert forall|k: int| 0 <= k < (p1 + p2).len() implies #[trigger] has_exp(inner, (p1 + p2)[k]) && (p1 + p2)[k].0 by {
            if k < p1.len() {
                assert((p1 + p2)[k] == p1[k]);
                assert(has_exp(inner, p1[k]));
            } else {
                assert((p1 + p2)[k] == p2[k - p1.len()]);
                assert(has_exp(inner, p2[k - p1.len()]));
            }
        }
    }
    assert(exp_refs(inner)(Seq::empty(), Seq::empty(), Seq::<RefT>::empty())) by {
        assert(all_expand_at(inner, Seq::<RefT>::empty()));
    }
    assert forall|s: Seq<u32>| #[trigger] exp_refs(inner)(s, copy()(s), nothing::<RefT>()(s)) by {
        assert(all_expand_at(inner, nothing::<RefT>()(s)));
    }
    assert forall|s: Seq<u32>| p_char_ref()(s) implies #[trigger] exp_refs(inner)(s, char_of_ref()(s), nothing::<RefT>()(s)) by {
        assert(all_expand_at(inner, nothing::<RefT>()(s)));
    }
    assert forall|s: Seq<u32>, o: Seq<u32>| #[trigger] exp_leaf(inner, true)(s, o) && any_g::<u32>()(o) implies exists|o2: Seq<RefT>|
        #[trigger] name_leaf(true)(s, o2) && exp_refs(inner)(s, o, o2) by {
        let o2 = seq![(true, ref_name(s))];
        assert(name_leaf(true)(s, o2));
        assert(inner(o2[0].0, o2[0].1, o));
        assert(has_exp(inner, o2[0]));
        assert(all_expand_at(inner, o2));
    }
}

/// The references of a replacement text expanded in an attribute value all expand, one level
/// down.
proof fn lemma_exp_refs(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, r: Seq<u32>, t: Seq<u32>) -> (ns: Seq<RefT>)
    requires
        att_text_t(copy(), char_of_ref(), exp_leaf(inner, true))(r, t),
    ensures
        rt_refs(true, r, ns),
        exp_refs(inner)(r, t, ns),
{
    lemma_exp_refs_ok(inner);
    lemma_sim_att_text(copy(), char_of_ref(), exp_leaf(inner, true), nothing::<RefT>(), nothing::<RefT>(), name_leaf(true), exp_refs(inner), any_g::<u32>());
    choose|ns: Seq<RefT>| #[trigger] att_text_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(r, ns) && exp_refs(inner)(r, t, ns)
}

/// No reference that `(a, n)` reaches over `x` is unread (`tree::unread_ref`).
pub open spec fn no_unread_from(x: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    forall|b: bool, m: Seq<u32>| #[trigger] reaches(x, a, n, b, m) ==> !unread_ref(x, m)
}

/// What a reference one edge away reaches, its parent reaches.
pub proof fn lemma_no_unread_child(x: Seq<u32>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>)
    requires
        no_unread_from(x, a, n),
        ref_edge(x, a, n, b, m),
    ensures
        no_unread_from(x, b, m),
{
    assert forall|c: bool, o: Seq<u32>| #[trigger] reaches(x, b, m, c, o) implies !unread_ref(x, o) by {
        if (b, m) == (c, o) {
            assert(ref_path(x, a, n, c, o, 1));
        } else {
            let k = choose|k: nat| #[trigger] ref_path(x, b, m, c, o, k);
            assert(k >= 1);
            assert(ref_path(x, a, n, c, o, k + 1));
        }
        assert(reaches(x, a, n, c, o));
    }
}

/// A reference that expands at fuel `f` in an attribute value, and reaches no unread reference,
/// has a normalized text at fuel `f`.
proof fn lemma_norm_at_exp(s: Seq<u32>, x: Seq<u32>, n: Seq<u32>, f: nat, t: Seq<u32>)
    requires
        p_doc_ok(s),
        reachable(s, x, true, n),
        exp_at(x, f)(true, n, t),
        no_unread_from(x, true, n),
    ensures
        in_norm(x, f, n),
    decreases f,
{
    assert(f > 0);
    let g = (f - 1) as nat;
    let inner = exp_at(x, g);
    assert(exp_at(x, f) == exp_with(x, inner));
    if exists|r: Seq<u32>| rt_of(x, n, r) {
        let r = choose|r: Seq<u32>| rt_of(x, n, r) && att_text_t(copy(), char_of_ref(), exp_leaf(inner, true))(r, t);
        let ns = lemma_exp_refs(inner, r, t);
        assert forall|k: int| 0 <= k < ns.len() implies in_norm(x, g, (#[trigger] ns[k]).1) by {
            lemma_reach_child(s, x, true, n, r, ns, k);
            lemma_no_unread_child(x, true, n, ns[k].0, ns[k].1);
            assert(has_exp(inner, ns[k]));
            let tk = choose|tk: Seq<u32>| #[trigger] inner(ns[k].0, ns[k].1, tk);
            assert(ns[k].0);
            lemma_norm_at_exp(s, x, ns[k].1, g, tk);
        }
        lemma_refs_scan();
        lemma_char_refs_scan();
        let cs = crate::interp::refscan::scan(true, crate::interp::refscan::Sc::Atx, r).1;
        assert(rt_char_refs(true, r, cs));
        assert forall|k: int| 0 <= k < cs.len() implies wfc_legal_character((#[trigger] cs[k]).1) by {
            assert(entities_legal_characters()(s));
            assert(reachable(s, x, true, n) && rt_of(x, n, r) && rt_char_refs(true, r, cs));
        }
        let t2 = lemma_text_norm(x, g, r, ns, cs);
        assert(norm_at(x, f) == norm_with(x, norm_at(x, g)));
        assert(norm_at(x, f)(n, t2));
    } else {
        assert(reaches(x, true, n, true, n));
        assert(!unread_ref(x, n));
        assert(norm_at(x, f) == norm_with(x, norm_at(x, g)));
        assert(norm_at(x, f)(n, seq![predefined_char(n)]));
    }
}

/// **A reachable reference in an attribute value that reaches no unread reference has a
/// normalized text.**
pub proof fn lemma_reached_att_norm(s: Seq<u32>, x: Seq<u32>, n: Seq<u32>)
    requires
        p_doc_ok(s),
        reachable(s, x, true, n),
        no_unread_from(x, true, n),
    ensures
        good_a(x, n),
{
    lemma_reachable_good(s, x, true, n);
    let (f, t) = choose|f: nat, t: Seq<u32>| #[trigger] exp_at(x, f)(true, n, t);
    lemma_norm_at_exp(s, x, n, f, t);
    let t2 = choose|t2: Seq<u32>| #[trigger] norm_at(x, f)(n, t2);
    assert(norm_at(x, f)(n, t2));
}

// --- Attribute values ------------------------------------------------------------------------------

/// Names with normalized texts, each at some fuel, have them at one fuel.
pub proof fn lemma_common_norm(x: Seq<u32>, ns: Seq<RefT>) -> (f: nat)
    requires
        forall|k: int| 0 <= k < ns.len() ==> good_a(x, (#[trigger] ns[k]).1),
    ensures
        forall|k: int| 0 <= k < ns.len() ==> in_norm(x, f, (#[trigger] ns[k]).1),
    decreases ns.len(),
{
    if ns.len() == 0 {
        0
    } else {
        let rest = ns.subrange(1, ns.len() as int);
        assert forall|k: int| 0 <= k < rest.len() implies good_a(x, (#[trigger] rest[k]).1) by {
            assert(rest[k] == ns[k + 1]);
        }
        let f1 = lemma_common_norm(x, rest);
        assert(good_a(x, ns[0].1));
        let (f0, t0) = choose|f0: nat, t0: Seq<u32>| #[trigger] norm_at(x, f0)(ns[0].1, t0);
        let f = if f0 >= f1 {
            f0
        } else {
            f1
        };
        crate::interp::treefuel::lemma_norm_mono(x, f0, f);
        crate::interp::treefuel::lemma_norm_mono(x, f1, f);
        assert forall|k: int| 0 <= k < ns.len() implies in_norm(x, f, (#[trigger] ns[k]).1) by {
            if k == 0 {
                assert(norm_at(x, f)(ns[0].1, t0));
            } else {
                assert(ns[k] == rest[k - 1]);
                assert(in_norm(x, f1, rest[k - 1].1));
                let t = choose|t: Seq<u32>| #[trigger] norm_at(x, f1)(rest[k - 1].1, t);
                assert(norm_at(x, f)(ns[k].1, t));
            }
        }
        f
    }
}

/// The trace of a quoted value with any leaves.
pub open spec fn quoted_t(q: Seq<u32>, qc: spec_fn(u32) -> bool, c: spec_fn(Seq<u32>) -> Seq<RefT>, ea: Traced<RefT>) -> Traced<RefT> {
    t_cat(
        t_lang(lit(q), nothing::<RefT>()),
        t_cat(t_star(t_alt(t_lang(class(qc), nothing::<RefT>()), reference_t(c, ea))), t_lang(lit(q), nothing::<RefT>())),
    )
}

/// The same trace.
pub open spec fn same_r() -> Rel<RefT, RefT> {
    |s: Seq<u32>, o: Seq<RefT>, o2: Seq<RefT>| o2 == o
}

/// **One quoting of a value, with any leaves**: the trace of the value is a trace of its inside
/// as attribute text.
pub proof fn lemma_quoted(q: Seq<u32>, qc: spec_fn(u32) -> bool, c: spec_fn(Seq<u32>) -> Seq<RefT>, ea: Traced<RefT>, v: Seq<u32>, o: Seq<RefT>)
    requires
        q.len() == 1,
        forall|ch: u32| #[trigger] qc(ch) ==> att_text_char()(ch),
        quoted_t(q, qc, c, ea)(v, o),
    ensures
        v.len() >= 2,
        att_text_t(nothing::<RefT>(), c, ea)(v.subrange(1, v.len() - 1), o),
{
    let qs = t_lang(lit(q), nothing::<RefT>());
    let a = t_lang(class(qc), nothing::<RefT>());
    let b = t_lang(class(att_text_char()), nothing::<RefT>());
    let rf = reference_t(c, ea);
    let body = t_star(t_alt(a, rf));
    assert(v.subrange(0, v.len() as int) =~= v);
    let (m1, q1) = crate::interp::tags::lemma_t_mid(qs, t_cat(body, qs), v, 0, v.len() as int, o);
    let rest = o.subrange(q1, o.len() as int);
    let (m2, q2) = crate::interp::tags::lemma_t_mid(body, qs, v, m1, v.len() as int, rest);
    assert(lit(q)(v.subrange(0, m1)));
    assert(lit(q)(v.subrange(m2, v.len() as int)));
    assert(m1 == 1);
    assert(m2 == v.len() - 1);
    assert(o.subrange(0, q1) =~= Seq::<RefT>::empty());
    assert(rest.subrange(q2, rest.len() as int) =~= Seq::<RefT>::empty());
    let mid = rest.subrange(0, q2);
    assert(o =~= o.subrange(0, q1) + rest);
    assert(rest =~= mid + rest.subrange(q2, rest.len() as int));
    assert(o =~= mid);
    let r = same_r();
    let g = any_g::<RefT>();
    assert(rel_ok(r, g)) by {
        reveal(rel_ok);
    }
    assert(sim(a, b, r, g)) by {
        assert forall|s: Seq<u32>, o1: Seq<RefT>| #[trigger] a(s, o1) && g(o1) implies exists|o2: Seq<RefT>| #[trigger] b(s, o2) && r(s, o1, o2) by {
            assert(qc(s[0]));
            assert(b(s, o1));
        }
    }
    assert(sim(rf, rf, r, g)) by {
        assert forall|s: Seq<u32>, o1: Seq<RefT>| #[trigger] rf(s, o1) && g(o1) implies exists|o2: Seq<RefT>| #[trigger] rf(s, o2) && r(s, o1, o2) by {
            assert(rf(s, o1) && r(s, o1, o1));
        }
    }
    lemma_sim_alt(a, rf, b, rf, r, g);
    lemma_sim_star(t_alt(a, rf), t_alt(b, rf), r, g);
    let o2 = choose|o2: Seq<RefT>| #[trigger] att_text_t(nothing::<RefT>(), c, ea)(v.subrange(1, v.len() - 1), o2) && r(v.subrange(1, v.len() - 1), mid, o2);
}

/// A value's trace is a trace of its inside as attribute text.
pub proof fn lemma_value_inside(c: spec_fn(Seq<u32>) -> Seq<RefT>, ea: Traced<RefT>, v: Seq<u32>, o: Seq<RefT>)
    requires
        att_value_t(nothing::<RefT>(), c, ea)(v, o),
    ensures
        v.len() >= 2,
        att_text_t(nothing::<RefT>(), c, ea)(v.subrange(1, v.len() - 1), o),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    if quoted_t(str("\""), att_value_char_dquote(), c, ea)(v, o) {
        lemma_quoted(str("\""), att_value_char_dquote(), c, ea, v, o);
    } else {
        lemma_quoted(str("'"), att_value_char_squote(), c, ea, v, o);
    }
}

/// **An attribute value has a normalized text when its references are read**: an [10]
/// `AttValue` whose entity references all have normalized texts over `x` and whose character
/// references are all legal has a text by §3.3.3, steps 1 to 4 (`att_value_norm`).
pub proof fn lemma_value_text(x: Seq<u32>, v: Seq<u32>, ns: Seq<RefT>, cs: Seq<RefT>) -> (u: Seq<u32>)
    requires
        att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, ns),
        forall|k: int| 0 <= k < ns.len() ==> good_a(x, (#[trigger] ns[k]).1),
        att_value_t(nothing::<RefT>(), char_leaf(), entity_ref_quiet())(v, cs),
        forall|k: int| 0 <= k < cs.len() ==> wfc_legal_character((#[trigger] cs[k]).1),
    ensures
        att_value_norm(x, v, u),
{
    lemma_value_inside(nothing::<RefT>(), name_leaf(true), v, ns);
    lemma_value_inside(char_leaf(), entity_ref_quiet(), v, cs);
    let inner = v.subrange(1, v.len() - 1);
    assert(rt_refs(true, inner, ns));
    assert(rt_char_refs(true, inner, cs));
    let f = lemma_common_norm(x, ns);
    let u = lemma_text_norm(x, f, inner, ns, cs);
    lemma_att_value_refs_scan();
    assert(np() == nothing::<RefT>());
    assert(p_att_value()(v));
    assert(att_value_norm(x, v, u));
    u
}

/// **An attribute value normalizes when its references are read**: an [10] `AttValue` whose
/// entity references all have normalized texts over `x` and whose character references are all
/// legal has a normalized value, for any declared type.
pub proof fn lemma_value_norm(x: Seq<u32>, ty: Seq<u32>, v: Seq<u32>, ns: Seq<RefT>, cs: Seq<RefT>) -> (o: Seq<u32>)
    requires
        att_value_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(v, ns),
        forall|k: int| 0 <= k < ns.len() ==> good_a(x, (#[trigger] ns[k]).1),
        att_value_t(nothing::<RefT>(), char_leaf(), entity_ref_quiet())(v, cs),
        forall|k: int| 0 <= k < cs.len() ==> wfc_legal_character((#[trigger] cs[k]).1),
    ensures
        att_norm(x, ty, v, o),
{
    let u = lemma_value_text(x, v, ns, cs);
    let o = if ty == str("CDATA") {
        u
    } else {
        crate::normalize::att_collapse(u)
    };
    assert(att_norm(x, ty, v, o));
    o
}

} // verus!
