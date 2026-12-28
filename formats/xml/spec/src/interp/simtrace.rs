//! Simulation between traced grammars (decision 0006, T4a): when two instances of the same
//! traced grammar differ only in their emitters, a trace of one gives a trace of the other,
//! related by `r`. Used to turn a trace of references into an expansion and back.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{att_value_char_dquote, att_value_char_squote, p_s};
#[cfg(verus_only)]
use crate::element::p_etag;
#[cfg(verus_only)]
use crate::expansion::*;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::p_char_ref;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

/// A relation between a string, a trace of it in one grammar and a trace in the other.
pub type Rel<A, B> = spec_fn(Seq<u32>, Seq<A>, Seq<B>) -> bool;

/// Every trace `o` of `a` that satisfies `g` has a trace `o2` of `b`, with `r(s, o, o2)`.
pub open spec fn sim<A, B>(a: Traced<A>, b: Traced<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool) -> bool {
    forall|s: Seq<u32>, o: Seq<A>| #[trigger] a(s, o) && g(o) ==> exists|o2: Seq<B>| #[trigger] b(s, o2) && r(s, o, o2)
}

/// `r` holds of empty strings and traces and is closed under concatenation, and `g` holds of
/// every part of a trace it holds of. Opaque: its quantifiers would loop; use
/// `lemma_rel_empty`, `lemma_rel_cat` and `lemma_g_sub`.
#[verifier::opaque]
pub open spec fn rel_ok<A, B>(r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool) -> bool {
    &&& r(Seq::empty(), Seq::empty(), Seq::empty())
    &&& forall|s1: Seq<u32>, o1: Seq<A>, p1: Seq<B>, s2: Seq<u32>, o2: Seq<A>, p2: Seq<B>|
        #![trigger r(s1 + s2, o1 + o2, p1 + p2)]
        r(s1, o1, p1) && r(s2, o2, p2) ==> r(s1 + s2, o1 + o2, p1 + p2)
    &&& forall|o: Seq<A>, i: int, j: int| g(o) && 0 <= i <= j <= o.len() ==> #[trigger] g(o.subrange(i, j))
}

/// The plain emitters `p1`, `p2` and the character-reference emitters `c1`, `c2` agree by `r`.
pub open spec fn emit_ok<A, B>(
    p1: spec_fn(Seq<u32>) -> Seq<A>,
    c1: spec_fn(Seq<u32>) -> Seq<A>,
    p2: spec_fn(Seq<u32>) -> Seq<B>,
    c2: spec_fn(Seq<u32>) -> Seq<B>,
    r: Rel<A, B>,
) -> bool {
    &&& forall|s: Seq<u32>| #[trigger] r(s, p1(s), p2(s))
    &&& forall|s: Seq<u32>| p_char_ref()(s) ==> #[trigger] r(s, c1(s), c2(s))
}

pub proof fn lemma_rel_empty<A, B>(r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        rel_ok(r, g),
    ensures
        r(Seq::empty(), Seq::empty(), Seq::empty()),
{
    reveal(rel_ok);
}

pub proof fn lemma_rel_cat<A, B>(r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool, s1: Seq<u32>, o1: Seq<A>, p1: Seq<B>, s2: Seq<u32>, o2: Seq<A>, p2: Seq<B>)
    requires
        rel_ok(r, g),
        r(s1, o1, p1),
        r(s2, o2, p2),
    ensures
        r(s1 + s2, o1 + o2, p1 + p2),
{
    reveal(rel_ok);
}

pub proof fn lemma_g_sub<A, B>(r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool, o: Seq<A>, i: int, j: int)
    requires
        rel_ok(r, g),
        g(o),
        0 <= i <= j <= o.len(),
    ensures
        g(o.subrange(i, j)),
{
    reveal(rel_ok);
}

pub proof fn lemma_sim_lang<A, B>(l: Lang, out1: spec_fn(Seq<u32>) -> Seq<A>, out2: spec_fn(Seq<u32>) -> Seq<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        forall|s: Seq<u32>| l(s) ==> #[trigger] r(s, out1(s), out2(s)),
    ensures
        sim(t_lang(l, out1), t_lang(l, out2), r, g),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_lang(l, out1)(s, o) && g(o) implies exists|o2: Seq<B>| #[trigger] t_lang(l, out2)(s, o2) && r(s, o, o2) by {
        assert(t_lang(l, out2)(s, out2(s)) && r(s, o, out2(s)));
    }
}

pub proof fn lemma_sim_alt<A, B>(a1: Traced<A>, b1: Traced<A>, a2: Traced<B>, b2: Traced<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        sim(a1, a2, r, g),
        sim(b1, b2, r, g),
    ensures
        sim(t_alt(a1, b1), t_alt(a2, b2), r, g),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_alt(a1, b1)(s, o) && g(o) implies exists|o2: Seq<B>| #[trigger] t_alt(a2, b2)(s, o2) && r(s, o, o2) by {
        if a1(s, o) {
            let o2 = choose|o2: Seq<B>| #[trigger] a2(s, o2) && r(s, o, o2);
            assert(t_alt(a2, b2)(s, o2));
        } else {
            let o2 = choose|o2: Seq<B>| #[trigger] b2(s, o2) && r(s, o, o2);
            assert(t_alt(a2, b2)(s, o2));
        }
    }
}

pub proof fn lemma_sim_opt<A, B>(a1: Traced<A>, a2: Traced<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        rel_ok(r, g),
        sim(a1, a2, r, g),
    ensures
        sim(t_opt(a1), t_opt(a2), r, g),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_opt(a1)(s, o) && g(o) implies exists|o2: Seq<B>| #[trigger] t_opt(a2)(s, o2) && r(s, o, o2) by {
        if a1(s, o) {
            let o2 = choose|o2: Seq<B>| #[trigger] a2(s, o2) && r(s, o, o2);
            assert(t_opt(a2)(s, o2));
        } else {
            assert(s =~= Seq::<u32>::empty());
            assert(o =~= Seq::<A>::empty());
            lemma_rel_empty(r, g);
            assert(t_opt(a2)(s, Seq::<B>::empty()));
        }
    }
}

pub proof fn lemma_sim_cat<A, B>(a1: Traced<A>, b1: Traced<A>, a2: Traced<B>, b2: Traced<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        rel_ok(r, g),
        sim(a1, a2, r, g),
        sim(b1, b2, r, g),
    ensures
        sim(t_cat(a1, b1), t_cat(a2, b2), r, g),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_cat(a1, b1)(s, o) && g(o) implies exists|o2: Seq<B>| #[trigger] t_cat(a2, b2)(s, o2) && r(s, o, o2) by {
        let (i, j) = choose|i: int, j: int|
            0 <= i <= s.len() && 0 <= j <= o.len() && a1(s.subrange(0, i), o.subrange(0, j)) && b1(
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        let sa = s.subrange(0, i);
        let sb = s.subrange(i, s.len() as int);
        let oa = o.subrange(0, j);
        let ob = o.subrange(j, o.len() as int);
        lemma_g_sub(r, g, o, 0, j);
        lemma_g_sub(r, g, o, j, o.len() as int);
        assert(a1(sa, oa));
        assert(b1(sb, ob));
        let pa = choose|o2: Seq<B>| #[trigger] a2(sa, o2) && r(sa, oa, o2);
        let pb = choose|o2: Seq<B>| #[trigger] b2(sb, o2) && r(sb, ob, o2);
        let p = pa + pb;
        lemma_rel_cat(r, g, sa, oa, pa, sb, ob, pb);
        assert(sa + sb =~= s);
        assert(oa + ob =~= o);
        assert(p.subrange(0, pa.len() as int) =~= pa);
        assert(p.subrange(pa.len() as int, p.len() as int) =~= pb);
        assert(t_cat(a2, b2)(s, p));
    }
}

proof fn lemma_sim_in_star<A, B>(a1: Traced<A>, a2: Traced<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool, s: Seq<u32>, o: Seq<A>)
    requires
        rel_ok(r, g),
        sim(a1, a2, r, g),
        in_t_star(a1, s, o),
        g(o),
    ensures
        exists|o2: Seq<B>| #[trigger] in_t_star(a2, s, o2) && r(s, o, o2),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= Seq::<u32>::empty());
        assert(o =~= Seq::<A>::empty());
        lemma_rel_empty(r, g);
        assert(in_t_star(a2, s, Seq::<B>::empty()));
    } else {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] a1(s.subrange(0, i), o.subrange(0, j))
                && in_t_star(a1, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        let sa = s.subrange(0, i);
        let sb = s.subrange(i, s.len() as int);
        let oa = o.subrange(0, j);
        let ob = o.subrange(j, o.len() as int);
        lemma_g_sub(r, g, o, 0, j);
        lemma_g_sub(r, g, o, j, o.len() as int);
        lemma_sim_in_star(a1, a2, r, g, sb, ob);
        let pa = choose|o2: Seq<B>| #[trigger] a2(sa, o2) && r(sa, oa, o2);
        let pb = choose|o2: Seq<B>| #[trigger] in_t_star(a2, sb, o2) && r(sb, ob, o2);
        let p = pa + pb;
        lemma_rel_cat(r, g, sa, oa, pa, sb, ob, pb);
        assert(sa + sb =~= s);
        assert(oa + ob =~= o);
        assert(p.subrange(0, pa.len() as int) =~= pa);
        assert(p.subrange(pa.len() as int, p.len() as int) =~= pb);
        assert(in_t_star(a2, s, p));
    }
}

pub proof fn lemma_sim_star<A, B>(a1: Traced<A>, a2: Traced<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        rel_ok(r, g),
        sim(a1, a2, r, g),
    ensures
        sim(t_star(a1), t_star(a2), r, g),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] t_star(a1)(s, o) && g(o) implies exists|o2: Seq<B>| #[trigger] t_star(a2)(s, o2) && r(s, o, o2) by {
        lemma_sim_in_star(a1, a2, r, g, s, o);
        let o2 = choose|o2: Seq<B>| #[trigger] in_t_star(a2, s, o2) && r(s, o, o2);
        assert(t_star(a2)(s, o2));
    }
}

// --- The traced productions of `expansion.rs` ------------------------------------------------

/// What every production lemma below requires: `r` and `g` well behaved, the emitters
/// agreeing, and the reference leaves simulating each other.
pub open spec fn leaves_ok<A, B>(
    p1: spec_fn(Seq<u32>) -> Seq<A>,
    c1: spec_fn(Seq<u32>) -> Seq<A>,
    ec1: Traced<A>,
    ea1: Traced<A>,
    p2: spec_fn(Seq<u32>) -> Seq<B>,
    c2: spec_fn(Seq<u32>) -> Seq<B>,
    ec2: Traced<B>,
    ea2: Traced<B>,
    r: Rel<A, B>,
    g: spec_fn(Seq<A>) -> bool,
) -> bool {
    &&& rel_ok(r, g)
    &&& emit_ok(p1, c1, p2, c2, r)
    &&& sim(ec1, ec2, r, g)
    &&& sim(ea1, ea2, r, g)
}

proof fn lemma_sim_plain<A, B>(l: Lang, p1: spec_fn(Seq<u32>) -> Seq<A>, c1: spec_fn(Seq<u32>) -> Seq<A>, p2: spec_fn(Seq<u32>) -> Seq<B>, c2: spec_fn(Seq<u32>) -> Seq<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        emit_ok(p1, c1, p2, c2, r),
    ensures
        sim(t_lang(l, p1), t_lang(l, p2), r, g),
{
    lemma_sim_lang(l, p1, p2, r, g);
}

pub proof fn lemma_sim_reference<A, B>(c1: spec_fn(Seq<u32>) -> Seq<A>, e1: Traced<A>, p1: spec_fn(Seq<u32>) -> Seq<A>, c2: spec_fn(Seq<u32>) -> Seq<B>, e2: Traced<B>, p2: spec_fn(Seq<u32>) -> Seq<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        emit_ok(p1, c1, p2, c2, r),
        sim(e1, e2, r, g),
    ensures
        sim(reference_t(c1, e1), reference_t(c2, e2), r, g),
{
    lemma_sim_lang(p_char_ref(), c1, c2, r, g);
    lemma_sim_alt(e1, t_lang(p_char_ref(), c1), e2, t_lang(p_char_ref(), c2), r, g);
}

/// [10] `AttValue`, traced.
pub proof fn lemma_sim_att_value<A, B>(p1: spec_fn(Seq<u32>) -> Seq<A>, c1: spec_fn(Seq<u32>) -> Seq<A>, ea1: Traced<A>, p2: spec_fn(Seq<u32>) -> Seq<B>, c2: spec_fn(Seq<u32>) -> Seq<B>, ea2: Traced<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        rel_ok(r, g),
        emit_ok(p1, c1, p2, c2, r),
        sim(ea1, ea2, r, g),
    ensures
        sim(att_value_t(p1, c1, ea1), att_value_t(p2, c2, ea2), r, g),
{
    lemma_sim_reference(c1, ea1, p1, c2, ea2, p2, r, g);
    let dq = lit(str("\""));
    let sq = lit(str("'"));
    let cd = class(att_value_char_dquote());
    let cs = class(att_value_char_squote());
    lemma_sim_plain(dq, p1, c1, p2, c2, r, g);
    lemma_sim_plain(sq, p1, c1, p2, c2, r, g);
    lemma_sim_plain(cd, p1, c1, p2, c2, r, g);
    lemma_sim_plain(cs, p1, c1, p2, c2, r, g);
    lemma_sim_alt(t_lang(cd, p1), reference_t(c1, ea1), t_lang(cd, p2), reference_t(c2, ea2), r, g);
    lemma_sim_alt(t_lang(cs, p1), reference_t(c1, ea1), t_lang(cs, p2), reference_t(c2, ea2), r, g);
    let d1 = t_star(t_alt(t_lang(cd, p1), reference_t(c1, ea1)));
    let d2 = t_star(t_alt(t_lang(cd, p2), reference_t(c2, ea2)));
    let s1 = t_star(t_alt(t_lang(cs, p1), reference_t(c1, ea1)));
    let s2 = t_star(t_alt(t_lang(cs, p2), reference_t(c2, ea2)));
    lemma_sim_star(t_alt(t_lang(cd, p1), reference_t(c1, ea1)), t_alt(t_lang(cd, p2), reference_t(c2, ea2)), r, g);
    lemma_sim_star(t_alt(t_lang(cs, p1), reference_t(c1, ea1)), t_alt(t_lang(cs, p2), reference_t(c2, ea2)), r, g);
    lemma_sim_cat(d1, t_lang(dq, p1), d2, t_lang(dq, p2), r, g);
    lemma_sim_cat(s1, t_lang(sq, p1), s2, t_lang(sq, p2), r, g);
    lemma_sim_cat(t_lang(dq, p1), t_cat(d1, t_lang(dq, p1)), t_lang(dq, p2), t_cat(d2, t_lang(dq, p2)), r, g);
    lemma_sim_cat(t_lang(sq, p1), t_cat(s1, t_lang(sq, p1)), t_lang(sq, p2), t_cat(s2, t_lang(sq, p2)), r, g);
    lemma_sim_alt(
        t_cat(t_lang(dq, p1), t_cat(d1, t_lang(dq, p1))),
        t_cat(t_lang(sq, p1), t_cat(s1, t_lang(sq, p1))),
        t_cat(t_lang(dq, p2), t_cat(d2, t_lang(dq, p2))),
        t_cat(t_lang(sq, p2), t_cat(s2, t_lang(sq, p2))),
        r,
        g,
    );
}

/// [40] `STag` and [44] `EmptyElemTag`, traced.
pub proof fn lemma_sim_tags<A, B>(p1: spec_fn(Seq<u32>) -> Seq<A>, c1: spec_fn(Seq<u32>) -> Seq<A>, ea1: Traced<A>, p2: spec_fn(Seq<u32>) -> Seq<B>, c2: spec_fn(Seq<u32>) -> Seq<B>, ea2: Traced<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        rel_ok(r, g),
        emit_ok(p1, c1, p2, c2, r),
        sim(ea1, ea2, r, g),
    ensures
        sim(stag_t(p1, c1, ea1), stag_t(p2, c2, ea2), r, g),
        sim(empty_elem_tag_t(p1, c1, ea1), empty_elem_tag_t(p2, c2, ea2), r, g),
{
    lemma_sim_att_value(p1, c1, ea1, p2, c2, ea2, r, g);
    lemma_sim_plain(p_name_grammar(), p1, c1, p2, c2, r, g);
    lemma_sim_plain(p_eq(), p1, c1, p2, c2, r, g);
    lemma_sim_plain(p_s(), p1, c1, p2, c2, r, g);
    lemma_sim_plain(lit(str("<")), p1, c1, p2, c2, r, g);
    lemma_sim_plain(lit(str(">")), p1, c1, p2, c2, r, g);
    lemma_sim_plain(lit(str("/>")), p1, c1, p2, c2, r, g);
    let av1 = att_value_t(p1, c1, ea1);
    let av2 = att_value_t(p2, c2, ea2);
    lemma_sim_cat(t_lang(p_eq(), p1), av1, t_lang(p_eq(), p2), av2, r, g);
    lemma_sim_cat(t_lang(p_name_grammar(), p1), t_cat(t_lang(p_eq(), p1), av1), t_lang(p_name_grammar(), p2), t_cat(t_lang(p_eq(), p2), av2), r, g);
    assert(attribute_t(p1, c1, ea1) == t_cat(t_lang(p_name_grammar(), p1), t_cat(t_lang(p_eq(), p1), av1)));
    assert(attribute_t(p2, c2, ea2) == t_cat(t_lang(p_name_grammar(), p2), t_cat(t_lang(p_eq(), p2), av2)));
    let at1 = attribute_t(p1, c1, ea1);
    let at2 = attribute_t(p2, c2, ea2);
    lemma_sim_cat(t_lang(p_s(), p1), at1, t_lang(p_s(), p2), at2, r, g);
    lemma_sim_star(t_cat(t_lang(p_s(), p1), at1), t_cat(t_lang(p_s(), p2), at2), r, g);
    lemma_sim_opt(t_lang(p_s(), p1), t_lang(p_s(), p2), r, g);
    let atts1 = t_star(t_cat(t_lang(p_s(), p1), at1));
    let atts2 = t_star(t_cat(t_lang(p_s(), p2), at2));
    let os1 = t_opt(t_lang(p_s(), p1));
    let os2 = t_opt(t_lang(p_s(), p2));
    let gt = lit(str(">"));
    let sgt = lit(str("/>"));
    let lt = lit(str("<"));
    lemma_sim_cat(os1, t_lang(gt, p1), os2, t_lang(gt, p2), r, g);
    lemma_sim_cat(os1, t_lang(sgt, p1), os2, t_lang(sgt, p2), r, g);
    lemma_sim_cat(atts1, t_cat(os1, t_lang(gt, p1)), atts2, t_cat(os2, t_lang(gt, p2)), r, g);
    lemma_sim_cat(atts1, t_cat(os1, t_lang(sgt, p1)), atts2, t_cat(os2, t_lang(sgt, p2)), r, g);
    lemma_sim_cat(
        t_lang(p_name_grammar(), p1),
        t_cat(atts1, t_cat(os1, t_lang(gt, p1))),
        t_lang(p_name_grammar(), p2),
        t_cat(atts2, t_cat(os2, t_lang(gt, p2))),
        r,
        g,
    );
    lemma_sim_cat(
        t_lang(p_name_grammar(), p1),
        t_cat(atts1, t_cat(os1, t_lang(sgt, p1))),
        t_lang(p_name_grammar(), p2),
        t_cat(atts2, t_cat(os2, t_lang(sgt, p2))),
        r,
        g,
    );
    lemma_sim_cat(
        t_lang(lt, p1),
        t_cat(t_lang(p_name_grammar(), p1), t_cat(atts1, t_cat(os1, t_lang(gt, p1)))),
        t_lang(lt, p2),
        t_cat(t_lang(p_name_grammar(), p2), t_cat(atts2, t_cat(os2, t_lang(gt, p2)))),
        r,
        g,
    );
    lemma_sim_cat(
        t_lang(lt, p1),
        t_cat(t_lang(p_name_grammar(), p1), t_cat(atts1, t_cat(os1, t_lang(sgt, p1)))),
        t_lang(lt, p2),
        t_cat(t_lang(p_name_grammar(), p2), t_cat(atts2, t_cat(os2, t_lang(sgt, p2)))),
        r,
        g,
    );
}

/// [43] `content`, traced, with simulating inner elements.
pub proof fn lemma_sim_content_with<A, B>(
    p1: spec_fn(Seq<u32>) -> Seq<A>,
    c1: spec_fn(Seq<u32>) -> Seq<A>,
    ec1: Traced<A>,
    el1: Traced<A>,
    p2: spec_fn(Seq<u32>) -> Seq<B>,
    c2: spec_fn(Seq<u32>) -> Seq<B>,
    ec2: Traced<B>,
    el2: Traced<B>,
    r: Rel<A, B>,
    g: spec_fn(Seq<A>) -> bool,
)
    requires
        rel_ok(r, g),
        emit_ok(p1, c1, p2, c2, r),
        sim(ec1, ec2, r, g),
        sim(el1, el2, r, g),
    ensures
        sim(content_t_with(p1, c1, ec1, el1), content_t_with(p2, c2, ec2, el2), r, g),
{
    lemma_sim_reference(c1, ec1, p1, c2, ec2, p2, r, g);
    lemma_sim_plain(p_char_data(), p1, c1, p2, c2, r, g);
    lemma_sim_opt(t_lang(p_char_data(), p1), t_lang(p_char_data(), p2), r, g);
    lemma_sim_plain(p_cd_sect(), p1, c1, p2, c2, r, g);
    lemma_sim_plain(p_pi(), p1, c1, p2, c2, r, g);
    lemma_sim_plain(p_comment(), p1, c1, p2, c2, r, g);
    lemma_sim_alt(t_lang(p_pi(), p1), t_lang(p_comment(), p1), t_lang(p_pi(), p2), t_lang(p_comment(), p2), r, g);
    let rest1 = t_alt(t_lang(p_cd_sect(), p1), t_alt(t_lang(p_pi(), p1), t_lang(p_comment(), p1)));
    let rest2 = t_alt(t_lang(p_cd_sect(), p2), t_alt(t_lang(p_pi(), p2), t_lang(p_comment(), p2)));
    lemma_sim_alt(t_lang(p_cd_sect(), p1), t_alt(t_lang(p_pi(), p1), t_lang(p_comment(), p1)), t_lang(p_cd_sect(), p2), t_alt(t_lang(p_pi(), p2), t_lang(p_comment(), p2)), r, g);
    lemma_sim_alt(reference_t(c1, ec1), rest1, reference_t(c2, ec2), rest2, r, g);
    let item1 = t_alt(el1, t_alt(reference_t(c1, ec1), rest1));
    let item2 = t_alt(el2, t_alt(reference_t(c2, ec2), rest2));
    lemma_sim_alt(el1, t_alt(reference_t(c1, ec1), rest1), el2, t_alt(reference_t(c2, ec2), rest2), r, g);
    let cd1 = t_opt(t_lang(p_char_data(), p1));
    let cd2 = t_opt(t_lang(p_char_data(), p2));
    lemma_sim_cat(item1, cd1, item2, cd2, r, g);
    lemma_sim_star(t_cat(item1, cd1), t_cat(item2, cd2), r, g);
    lemma_sim_cat(cd1, t_star(t_cat(item1, cd1)), cd2, t_star(t_cat(item2, cd2)), r, g);
}

/// [39] `element`, traced at depth `d`.
pub proof fn lemma_sim_element_at<A, B>(
    p1: spec_fn(Seq<u32>) -> Seq<A>,
    c1: spec_fn(Seq<u32>) -> Seq<A>,
    ec1: Traced<A>,
    ea1: Traced<A>,
    p2: spec_fn(Seq<u32>) -> Seq<B>,
    c2: spec_fn(Seq<u32>) -> Seq<B>,
    ec2: Traced<B>,
    ea2: Traced<B>,
    r: Rel<A, B>,
    g: spec_fn(Seq<A>) -> bool,
    d: nat,
)
    requires
        leaves_ok(p1, c1, ec1, ea1, p2, c2, ec2, ea2, r, g),
    ensures
        sim(element_t_at(p1, c1, ec1, ea1, d), element_t_at(p2, c2, ec2, ea2, d), r, g),
    decreases d,
{
    if d == 0 {
        assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] element_t_at(p1, c1, ec1, ea1, 0)(s, o) && g(o) implies exists|o2: Seq<B>|
            #[trigger] element_t_at(p2, c2, ec2, ea2, 0)(s, o2) && r(s, o, o2) by {}
    } else {
        let dm = (d - 1) as nat;
        let in1 = element_t_at(p1, c1, ec1, ea1, dm);
        let in2 = element_t_at(p2, c2, ec2, ea2, dm);
        lemma_sim_element_at(p1, c1, ec1, ea1, p2, c2, ec2, ea2, r, g, dm);
        lemma_sim_content_with(p1, c1, ec1, in1, p2, c2, ec2, in2, r, g);
        lemma_sim_tags(p1, c1, ea1, p2, c2, ea2, r, g);
        lemma_sim_plain(p_etag(), p1, c1, p2, c2, r, g);
        let ct1 = content_t_with(p1, c1, ec1, in1);
        let ct2 = content_t_with(p2, c2, ec2, in2);
        lemma_sim_cat(ct1, t_lang(p_etag(), p1), ct2, t_lang(p_etag(), p2), r, g);
        lemma_sim_cat(stag_t(p1, c1, ea1), t_cat(ct1, t_lang(p_etag(), p1)), stag_t(p2, c2, ea2), t_cat(ct2, t_lang(p_etag(), p2)), r, g);
        lemma_sim_alt(
            empty_elem_tag_t(p1, c1, ea1),
            t_cat(stag_t(p1, c1, ea1), t_cat(ct1, t_lang(p_etag(), p1))),
            empty_elem_tag_t(p2, c2, ea2),
            t_cat(stag_t(p2, c2, ea2), t_cat(ct2, t_lang(p_etag(), p2))),
            r,
            g,
        );
        assert(element_t_at(p1, c1, ec1, ea1, d) == element_t_with(p1, c1, ec1, ea1, in1));
        assert(element_t_at(p2, c2, ec2, ea2, d) == element_t_with(p2, c2, ec2, ea2, in2));
    }
}

/// [39] `element`, traced.
pub proof fn lemma_sim_element<A, B>(
    p1: spec_fn(Seq<u32>) -> Seq<A>,
    c1: spec_fn(Seq<u32>) -> Seq<A>,
    ec1: Traced<A>,
    ea1: Traced<A>,
    p2: spec_fn(Seq<u32>) -> Seq<B>,
    c2: spec_fn(Seq<u32>) -> Seq<B>,
    ec2: Traced<B>,
    ea2: Traced<B>,
    r: Rel<A, B>,
    g: spec_fn(Seq<A>) -> bool,
)
    requires
        leaves_ok(p1, c1, ec1, ea1, p2, c2, ec2, ea2, r, g),
    ensures
        sim(element_t(p1, c1, ec1, ea1), element_t(p2, c2, ec2, ea2), r, g),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] element_t(p1, c1, ec1, ea1)(s, o) && g(o) implies exists|o2: Seq<B>|
        #[trigger] element_t(p2, c2, ec2, ea2)(s, o2) && r(s, o, o2) by {
        let d = choose|d: nat| #[trigger] element_t_at(p1, c1, ec1, ea1, d)(s, o);
        lemma_sim_element_at(p1, c1, ec1, ea1, p2, c2, ec2, ea2, r, g, d);
        let o2 = choose|o2: Seq<B>| #[trigger] element_t_at(p2, c2, ec2, ea2, d)(s, o2) && r(s, o, o2);
        assert(element_t(p2, c2, ec2, ea2)(s, o2));
    }
}

/// [43] `content`, traced.
pub proof fn lemma_sim_content<A, B>(
    p1: spec_fn(Seq<u32>) -> Seq<A>,
    c1: spec_fn(Seq<u32>) -> Seq<A>,
    ec1: Traced<A>,
    ea1: Traced<A>,
    p2: spec_fn(Seq<u32>) -> Seq<B>,
    c2: spec_fn(Seq<u32>) -> Seq<B>,
    ec2: Traced<B>,
    ea2: Traced<B>,
    r: Rel<A, B>,
    g: spec_fn(Seq<A>) -> bool,
)
    requires
        leaves_ok(p1, c1, ec1, ea1, p2, c2, ec2, ea2, r, g),
    ensures
        sim(content_t(p1, c1, ec1, ea1), content_t(p2, c2, ec2, ea2), r, g),
{
    assert forall|s: Seq<u32>, o: Seq<A>| #[trigger] content_t(p1, c1, ec1, ea1)(s, o) && g(o) implies exists|o2: Seq<B>|
        #[trigger] content_t(p2, c2, ec2, ea2)(s, o2) && r(s, o, o2) by {
        let d = choose|d: nat| #[trigger] content_t_with(p1, c1, ec1, element_t_at(p1, c1, ec1, ea1, d))(s, o);
        lemma_sim_element_at(p1, c1, ec1, ea1, p2, c2, ec2, ea2, r, g, d);
        lemma_sim_content_with(p1, c1, ec1, element_t_at(p1, c1, ec1, ea1, d), p2, c2, ec2, element_t_at(p2, c2, ec2, ea2, d), r, g);
        let o2 = choose|o2: Seq<B>| #[trigger] content_t_with(p2, c2, ec2, element_t_at(p2, c2, ec2, ea2, d))(s, o2) && r(s, o, o2);
        assert(content_t(p2, c2, ec2, ea2)(s, o2));
    }
}

/// The text of a replacement text read in an attribute value, traced.
pub proof fn lemma_sim_att_text<A, B>(p1: spec_fn(Seq<u32>) -> Seq<A>, c1: spec_fn(Seq<u32>) -> Seq<A>, ea1: Traced<A>, p2: spec_fn(Seq<u32>) -> Seq<B>, c2: spec_fn(Seq<u32>) -> Seq<B>, ea2: Traced<B>, r: Rel<A, B>, g: spec_fn(Seq<A>) -> bool)
    requires
        rel_ok(r, g),
        emit_ok(p1, c1, p2, c2, r),
        sim(ea1, ea2, r, g),
    ensures
        sim(att_text_t(p1, c1, ea1), att_text_t(p2, c2, ea2), r, g),
{
    lemma_sim_reference(c1, ea1, p1, c2, ea2, p2, r, g);
    lemma_sim_plain(class(att_text_char()), p1, c1, p2, c2, r, g);
    lemma_sim_alt(t_lang(class(att_text_char()), p1), reference_t(c1, ea1), t_lang(class(att_text_char()), p2), reference_t(c2, ea2), r, g);
    lemma_sim_star(t_alt(t_lang(class(att_text_char()), p1), reference_t(c1, ea1)), t_alt(t_lang(class(att_text_char()), p2), reference_t(c2, ea2)), r, g);
}

} // verus!
