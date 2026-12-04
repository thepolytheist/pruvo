//! Checkers for normalization (`spec/src/normalize.rs`, decision 0012, points 1 and 2).
//!
//! `le_norm_of` and `att_collapse_of` compute `le_norm` and `att_collapse`. `att_norm_of`
//! computes the normalized value of an attribute (`att_norm`) by a scanner over the value and,
//! recursively, over the replacement texts its references name, at a given depth.
//!
//! The value `att_norm` relates an attribute to is unique (`lemma_att_norm_unique`): each piece of
//! a value ends at one place, and an entity has one replacement text
//! (`entities::lemma_rt_of_unique`). The scanner finds it when every character reference read is
//! legal (WFC Legal Character, §4.1): for an illegal one, `char_of_ref` gives an unspecified
//! character, which no program can compute. It reads with `item_l`, the pieces of `att_text_t`
//! with only legal character references, a sub-grammar of it (`lemma_items_sub`).

#[cfg(verus_only)]
use crate::common::p_att_value;
#[cfg(verus_only)]
use crate::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use crate::expansion::{
    att_text_char, att_text_t, char_of_ref, legal_char_ref, predefined_char, ref_name, reference_t,
    rt_of,
};
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::common::is_att_value;
#[cfg(verus_only)]
use crate::interp::entities::lemma_rt_of_unique;
use crate::interp::entities::{
    declared_names_of, in_names, internal_entities_of, is_predefined, seq_eq,
};
#[cfg(verus_only)]
use crate::interp::expansion::lemma_char_ref_not_entity_ref_pub;
use crate::interp::references::{is_entity_ref, legal_char_of_ref};
#[cfg(verus_only)]
use crate::interp::references::{lemma_reference_shape, ref_shape};
#[cfg(verus_only)]
use crate::interp::refgraph::rt_table;
#[cfg(verus_only)]
use crate::interp::traced::*;
#[cfg(verus_only)]
use crate::normalize::*;
#[cfg(verus_only)]
use crate::references::{char_ref_value, p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Line ends -------------------------------------------------------------------------------

/// One step of `le_norm`.
proof fn lemma_le_norm_step(s: Seq<u32>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        s[i] == 0x0D && i + 1 < s.len() && s[i + 1] == 0x0A ==> le_norm(s.subrange(i, s.len() as int)) == seq![0x0Au32]
            + le_norm(s.subrange(i + 2, s.len() as int)),
        s[i] == 0x0D && !(i + 1 < s.len() && s[i + 1] == 0x0A) ==> le_norm(s.subrange(i, s.len() as int)) == seq![0x0Au32]
            + le_norm(s.subrange(i + 1, s.len() as int)),
        s[i] != 0x0D ==> le_norm(s.subrange(i, s.len() as int)) == seq![s[i]] + le_norm(s.subrange(i + 1, s.len() as int)),
{
    let w = s.subrange(i, s.len() as int);
    assert(w[0] == s[i]);
    if w.len() >= 2 {
        assert(w[1] == s[i + 1]);
    }
    assert(w.subrange(1, w.len() as int) =~= s.subrange(i + 1, s.len() as int));
    if i + 2 <= s.len() {
        assert(w.subrange(2, w.len() as int) =~= s.subrange(i + 2, s.len() as int));
    }
}

/// Executable: `le_norm`, XML 1.0 (Fifth Edition) §2.11.
pub fn le_norm_of(s: &[u32]) -> (r: Vec<u32>)
    ensures
        r@ == le_norm(s@),
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
        assert(out@ + le_norm(s@.subrange(0, s@.len() as int)) =~= le_norm(s@));
    }
    while i < s.len()
        invariant
            i <= s@.len(),
            out@ + le_norm(s@.subrange(i as int, s@.len() as int)) == le_norm(s@),
        decreases s@.len() - i,
    {
        let ghost o0 = out@;
        proof {
            lemma_le_norm_step(s@, i as int);
        }
        if s[i] == 0x0D {
            out.push(0x0A);
            if i + 1 < s.len() && s[i + 1] == 0x0A {
                i += 2;
            } else {
                i += 1;
            }
        } else {
            out.push(s[i]);
            i += 1;
        }
        proof {
            assert(out@ == o0 + seq![out@.last()]);
        }
        assert(out@ + le_norm(s@.subrange(i as int, s@.len() as int)) =~= le_norm(s@));
    }
    proof {
        assert(le_norm(s@.subrange(i as int, s@.len() as int)) == Seq::<u32>::empty());
        assert(out@ =~= out@ + Seq::<u32>::empty());
    }
    out
}

// --- Collapsing spaces ------------------------------------------------------------------------

/// One step of `collapse_from`.
proof fn lemma_collapse_step(o: Seq<u32>, i: int, started: bool, gap: bool)
    requires
        0 <= i < o.len(),
    ensures
        o[i] == 0x20 ==> collapse_from(o.subrange(i, o.len() as int), started, gap) == collapse_from(
            o.subrange(i + 1, o.len() as int),
            started,
            started,
        ),
        o[i] != 0x20 ==> collapse_from(o.subrange(i, o.len() as int), started, gap) == (if gap {
            seq![0x20u32]
        } else {
            Seq::<u32>::empty()
        }) + seq![o[i]] + collapse_from(o.subrange(i + 1, o.len() as int), true, false),
{
    let w = o.subrange(i, o.len() as int);
    assert(w[0] == o[i]);
    assert(w.subrange(1, w.len() as int) =~= o.subrange(i + 1, o.len() as int));
}

/// Executable: `att_collapse`, the last paragraph of §3.3.3.
pub fn att_collapse_of(o: &[u32]) -> (r: Vec<u32>)
    ensures
        r@ == att_collapse(o@),
{
    let mut out: Vec<u32> = Vec::new();
    let mut started = false;
    let mut gap = false;
    let mut i: usize = 0;
    proof {
        assert(o@.subrange(0, o@.len() as int) =~= o@);
        assert(out@ + collapse_from(o@, false, false) =~= att_collapse(o@));
    }
    while i < o.len()
        invariant
            i <= o@.len(),
            out@ + collapse_from(o@.subrange(i as int, o@.len() as int), started, gap) == att_collapse(o@),
        decreases o@.len() - i,
    {
        let ghost o0 = out@;
        proof {
            lemma_collapse_step(o@, i as int, started, gap);
        }
        if o[i] == 0x20 {
            gap = started;
        } else {
            if gap {
                out.push(0x20);
            }
            out.push(o[i]);
            started = true;
            gap = false;
        }
        i += 1;
        proof {
            if o@[i - 1] != 0x20 {
                if o0.len() + 2 == out@.len() {
                    assert(out@ =~= o0 + seq![0x20u32] + seq![o@[i - 1]]);
                } else {
                    assert(out@ =~= o0 + Seq::<u32>::empty() + seq![o@[i - 1]]);
                }
            }
        }
        assert(out@ + collapse_from(o@.subrange(i as int, o@.len() as int), started, gap) =~= att_collapse(o@));
    }
    proof {
        assert(out@ =~= out@ + collapse_from(o@.subrange(i as int, o@.len() as int), started, gap));
    }
    out
}

// --- The pieces of a value --------------------------------------------------------------------

/// The pieces of `att_text_t(att_char(), char_of_ref(), norm_leaf(inner))`.
pub open spec fn item_s(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool) -> Traced<u32> {
    t_alt(t_lang(class(att_text_char()), att_char()), reference_t(char_of_ref(), norm_leaf(inner)))
}

/// The pieces of `item_s` with only legal character references (`legal_char_ref`).
pub open spec fn item_l(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool) -> Traced<u32> {
    t_alt(t_lang(class(att_text_char()), att_char()), t_alt(norm_leaf(inner), t_lang(legal_char_ref(), char_of_ref())))
}

/// `att_text_t` with the emitters of `att_value_norm` is a star of `item_s`.
proof fn lemma_att_text_is(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, u: Seq<u32>, o: Seq<u32>)
    ensures
        att_text_t(att_char(), char_of_ref(), norm_leaf(inner))(u, o) == in_t_star(item_s(inner), u, o),
{
}

/// What a piece of `item_s` can be: a character other than `&`, appended as `att_char` appends
/// it, or a reference ending at its first `;`, which, if it is an `EntityRef`, appends a text of
/// `inner`, and otherwise is a `CharRef` appending its character.
proof fn lemma_piece_s(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, t: Seq<u32>, o: Seq<u32>)
    requires
        item_s(inner)(t, o),
    ensures
        t.len() > 0,
        t[0] != 0x26 ==> t.len() == 1 && att_text_char()(t[0]) && o == att_char()(t),
        t[0] == 0x26 ==> ref_shape(t, 0x26),
        t[0] == 0x26 && p_entity_ref()(t) ==> inner(ref_name(t), o),
        t[0] == 0x26 && !p_entity_ref()(t) ==> p_char_ref()(t) && o == char_of_ref()(t),
{
    if t_lang(class(att_text_char()), att_char())(t, o) {
    } else if norm_leaf(inner)(t, o) {
        assert(p_reference()(t));
        lemma_reference_shape(t);
    } else {
        assert(p_reference()(t));
        lemma_reference_shape(t);
        lemma_char_ref_not_entity_ref_pub(t);
    }
}

/// A piece of `item_l(il)` is a piece of `item_s(is)` when `il` is within `is`; it is a piece
/// of `item_s(il)` and, unless it is a `CharRef`, one of `item_l(il)` is legal.
proof fn lemma_piece_l(il: spec_fn(Seq<u32>, Seq<u32>) -> bool, is: spec_fn(Seq<u32>, Seq<u32>) -> bool, t: Seq<u32>, o: Seq<u32>)
    requires
        item_l(il)(t, o),
        forall|n: Seq<u32>, w: Seq<u32>| #[trigger] il(n, w) ==> is(n, w),
    ensures
        item_s(is)(t, o),
        item_s(il)(t, o),
        t.len() > 0 && t[0] == 0x26 && !p_entity_ref()(t) ==> legal_char_ref()(t),
{
    if norm_leaf(il)(t, o) {
        assert(norm_leaf(is)(t, o));
    }
}

/// Two relations between names and texts that give a name at most one text between them.
pub open spec fn agree(i1: spec_fn(Seq<u32>, Seq<u32>) -> bool, i2: spec_fn(Seq<u32>, Seq<u32>) -> bool) -> bool {
    forall|n: Seq<u32>, t1: Seq<u32>, t2: Seq<u32>| #[trigger] i1(n, t1) && #[trigger] i2(n, t2) ==> t1 == t2
}

/// Two pieces of `item_s` at the start of `u` end at the same place, and, when their leaves
/// agree, emit the same.
proof fn lemma_pieces_same(
    i1: spec_fn(Seq<u32>, Seq<u32>) -> bool,
    i2: spec_fn(Seq<u32>, Seq<u32>) -> bool,
    u: Seq<u32>,
    k1: int,
    o1: Seq<u32>,
    k2: int,
    o2: Seq<u32>,
)
    requires
        0 < k1 <= u.len(),
        0 < k2 <= u.len(),
        item_s(i1)(u.subrange(0, k1), o1),
        item_s(i2)(u.subrange(0, k2), o2),
    ensures
        k1 == k2,
        agree(i1, i2) ==> o1 == o2,
{
    let t1 = u.subrange(0, k1);
    let t2 = u.subrange(0, k2);
    lemma_piece_s(i1, t1, o1);
    lemma_piece_s(i2, t2, o2);
    assert(t1[0] == u[0] && t2[0] == u[0]);
    if u[0] == 0x26 {
        if k1 < k2 {
            assert(t1[t1.len() - 1] == u[k1 - 1]);
            assert(t2[k1 - 1] == u[k1 - 1]);
        }
        if k2 < k1 {
            assert(t2[t2.len() - 1] == u[k2 - 1]);
            assert(t1[k2 - 1] == u[k2 - 1]);
        }
    }
    assert(t1 == t2);
}

/// A text has at most one trace of `item_s(i1)` and `item_s(i2)` between them, when `i1` and
/// `i2` agree.
proof fn lemma_items_unique(
    i1: spec_fn(Seq<u32>, Seq<u32>) -> bool,
    i2: spec_fn(Seq<u32>, Seq<u32>) -> bool,
    u: Seq<u32>,
    o1: Seq<u32>,
    o2: Seq<u32>,
)
    requires
        agree(i1, i2),
        in_t_star(item_s(i1), u, o1),
        in_t_star(item_s(i2), u, o2),
    ensures
        o1 == o2,
    decreases u.len(),
{
    if u.len() > 0 {
        assert(u.subrange(0, u.len() as int) =~= u);
        let (k1, p1) = lemma_t_star_first(item_s(i1), u, 0, o1);
        let (k2, p2) = lemma_t_star_first(item_s(i2), u, 0, o2);
        lemma_pieces_same(i1, i2, u, k1, p1, k2, p2);
        let rest = u.subrange(k1, u.len() as int);
        lemma_items_unique(i1, i2, rest, o1.subrange(p1.len() as int, o1.len() as int), o2.subrange(p1.len() as int, o2.len() as int));
        assert(o1 =~= p1 + o1.subrange(p1.len() as int, o1.len() as int));
        assert(o2 =~= p1 + o2.subrange(p1.len() as int, o2.len() as int));
    }
}

/// A trace of `item_l(il)` is one of `item_s(is)` when `il` is within `is`.
proof fn lemma_items_sub(il: spec_fn(Seq<u32>, Seq<u32>) -> bool, is: spec_fn(Seq<u32>, Seq<u32>) -> bool, u: Seq<u32>, o: Seq<u32>)
    requires
        forall|n: Seq<u32>, w: Seq<u32>| #[trigger] il(n, w) ==> is(n, w),
        in_t_star(item_l(il), u, o),
    ensures
        in_t_star(item_s(is), u, o),
    decreases u.len(),
{
    if u.len() > 0 {
        assert(u.subrange(0, u.len() as int) =~= u);
        let (k, p) = lemma_t_star_first(item_l(il), u, 0, o);
        lemma_piece_l(il, is, u.subrange(0, k), p);
        let rest = u.subrange(k, u.len() as int);
        let orest = o.subrange(p.len() as int, o.len() as int);
        lemma_items_sub(il, is, rest, orest);
        assert(o.subrange(0, p.len() as int) == p);
        assert(item_s(is)(u.subrange(0, k), o.subrange(0, p.len() as int)));
    }
}

// --- One value --------------------------------------------------------------------------------

/// `norm_with` gives a name at most one text when `inner` does (with `inner2`).
proof fn lemma_norm_with_agree(x: Seq<u32>, i1: spec_fn(Seq<u32>, Seq<u32>) -> bool, i2: spec_fn(Seq<u32>, Seq<u32>) -> bool)
    requires
        agree(i1, i2),
    ensures
        agree(norm_with(x, i1), norm_with(x, i2)),
{
    assert forall|n: Seq<u32>, t1: Seq<u32>, t2: Seq<u32>| #[trigger] norm_with(x, i1)(n, t1) && #[trigger] norm_with(x, i2)(n, t2) implies t1 == t2 by {
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            let r1 = choose|r: Seq<u32>| rt_of(x, n, r) && att_text_t(att_char(), char_of_ref(), norm_leaf(i1))(r, t1);
            let r2 = choose|r: Seq<u32>| rt_of(x, n, r) && att_text_t(att_char(), char_of_ref(), norm_leaf(i2))(r, t2);
            lemma_rt_of_unique(x, n, r1, r2);
            lemma_att_text_is(i1, r1, t1);
            lemma_att_text_is(i2, r1, t2);
            lemma_items_unique(i1, i2, r1, t1, t2);
        }
    }
}

/// `norm_at` at any two depths gives a name at most one text.
pub proof fn lemma_norm_agree(x: Seq<u32>, f: nat, g: nat)
    ensures
        agree(norm_at(x, f), norm_at(x, g)),
    decreases f,
{
    if f == 0 || g == 0 {
        assert forall|n: Seq<u32>, t1: Seq<u32>, t2: Seq<u32>| #[trigger] norm_at(x, f)(n, t1) && #[trigger] norm_at(x, g)(n, t2) implies t1 == t2 by {
            if f == 0 {
                assert(!norm_at(x, f)(n, t1));
            } else {
                assert(!norm_at(x, g)(n, t2));
            }
        }
    } else {
        lemma_norm_agree(x, (f - 1) as nat, (g - 1) as nat);
        lemma_norm_with_agree(x, norm_at(x, (f - 1) as nat), norm_at(x, (g - 1) as nat));
        assert(norm_at(x, f) == norm_with(x, norm_at(x, (f - 1) as nat)));
        assert(norm_at(x, g) == norm_with(x, norm_at(x, (g - 1) as nat)));
    }
}

/// `att_value_norm` relates a value to at most one text.
pub proof fn lemma_att_value_norm_unique(x: Seq<u32>, v: Seq<u32>, o1: Seq<u32>, o2: Seq<u32>)
    requires
        att_value_norm(x, v, o1),
        att_value_norm(x, v, o2),
    ensures
        o1 == o2,
{
    let u = v.subrange(1, v.len() - 1);
    let f = choose|f: nat| #![trigger norm_at(x, f)] att_text_t(att_char(), char_of_ref(), norm_leaf(norm_at(x, f)))(u, o1);
    let g = choose|g: nat| #![trigger norm_at(x, g)] att_text_t(att_char(), char_of_ref(), norm_leaf(norm_at(x, g)))(u, o2);
    lemma_norm_agree(x, f, g);
    lemma_att_text_is(norm_at(x, f), u, o1);
    lemma_att_text_is(norm_at(x, g), u, o2);
    lemma_items_unique(norm_at(x, f), norm_at(x, g), u, o1, o2);
}

/// `att_norm` relates an attribute to at most one value.
pub proof fn lemma_att_norm_unique(x: Seq<u32>, ty: Seq<u32>, v: Seq<u32>, o1: Seq<u32>, o2: Seq<u32>)
    requires
        att_norm(x, ty, v, o1),
        att_norm(x, ty, v, o2),
    ensures
        o1 == o2,
{
    let u1 = choose|u: Seq<u32>| #[trigger] att_value_norm(x, v, u) && o1 == if ty == str("CDATA") {
        u
    } else {
        att_collapse(u)
    };
    let u2 = choose|u: Seq<u32>| #[trigger] att_value_norm(x, v, u) && o2 == if ty == str("CDATA") {
        u
    } else {
        att_collapse(u)
    };
    lemma_att_value_norm_unique(x, v, u1, u2);
}

// --- The texts the scanner reads --------------------------------------------------------------

/// `norm_with` read with `item_l`: only legal character references.
pub open spec fn nl_with(x: Seq<u32>, inner: spec_fn(Seq<u32>, Seq<u32>) -> bool) -> spec_fn(Seq<u32>, Seq<u32>) -> bool {
    |n: Seq<u32>, t: Seq<u32>|
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            exists|r: Seq<u32>| rt_of(x, n, r) && in_t_star(item_l(inner), r, t)
        } else {
            predefined_entity(n) && !ge_declared_in(x, n) && t == seq![predefined_char(n)]
        }
}

/// `norm_at` read with `item_l`.
pub open spec fn nl_at(x: Seq<u32>, f: nat) -> spec_fn(Seq<u32>, Seq<u32>) -> bool
    decreases f,
{
    if f == 0 {
        |n: Seq<u32>, t: Seq<u32>| false
    } else {
        nl_with(x, nl_at(x, (f - 1) as nat))
    }
}

/// `nl_at` is within `norm_at`.
pub proof fn lemma_nl_sub(x: Seq<u32>, f: nat)
    ensures
        forall|n: Seq<u32>, t: Seq<u32>| #[trigger] nl_at(x, f)(n, t) ==> norm_at(x, f)(n, t),
    decreases f,
{
    if f > 0 {
        let f1 = (f - 1) as nat;
        lemma_nl_sub(x, f1);
        assert(nl_at(x, f) == nl_with(x, nl_at(x, f1)));
        assert(norm_at(x, f) == norm_with(x, norm_at(x, f1)));
        assert forall|n: Seq<u32>, t: Seq<u32>| #[trigger] nl_at(x, f)(n, t) implies norm_at(x, f)(n, t) by {
            if exists|r: Seq<u32>| rt_of(x, n, r) {
                let r = choose|r: Seq<u32>| rt_of(x, n, r) && in_t_star(item_l(nl_at(x, f1)), r, t);
                lemma_items_sub(nl_at(x, f1), norm_at(x, f1), r, t);
                lemma_att_text_is(norm_at(x, f1), r, t);
            }
        }
    }
}

/// `nl_at` gives a name at most one text.
proof fn lemma_nl_agree(x: Seq<u32>, f: nat)
    ensures
        agree(nl_at(x, f), nl_at(x, f)),
{
    lemma_nl_sub(x, f);
    lemma_norm_agree(x, f, f);
}

/// `att_value_norm` read with `item_l`, at depth `f`.
pub open spec fn att_value_norm_l(x: Seq<u32>, f: nat, v: Seq<u32>, o: Seq<u32>) -> bool {
    &&& p_att_value()(v)
    &&& v.len() >= 2
    &&& in_t_star(item_l(nl_at(x, f)), v.subrange(1, v.len() - 1), o)
}

/// `att_norm` read with `item_l`, at depth `f`: what `att_norm_of` computes.
pub open spec fn att_norm_l(x: Seq<u32>, f: nat, ty: Seq<u32>, v: Seq<u32>, o: Seq<u32>) -> bool {
    exists|u: Seq<u32>|
        #[trigger] att_value_norm_l(x, f, v, u) && o == if ty == str("CDATA") {
            u
        } else {
            att_collapse(u)
        }
}

/// A value of `att_value_norm_l` is one of `att_value_norm`.
pub proof fn lemma_att_value_norm_l_sub(x: Seq<u32>, f: nat, v: Seq<u32>, u: Seq<u32>)
    requires
        att_value_norm_l(x, f, v, u),
    ensures
        att_value_norm(x, v, u),
{
    let inside = v.subrange(1, v.len() - 1);
    lemma_nl_sub(x, f);
    lemma_items_sub(nl_at(x, f), norm_at(x, f), inside, u);
    lemma_att_text_is(norm_at(x, f), inside, u);
}

/// A value of `att_norm_l` is one of `att_norm`.
pub proof fn lemma_att_norm_l_sub(x: Seq<u32>, f: nat, ty: Seq<u32>, v: Seq<u32>, o: Seq<u32>)
    requires
        att_norm_l(x, f, ty, v, o),
    ensures
        att_norm(x, ty, v, o),
{
    let u = choose|u: Seq<u32>| #[trigger] att_value_norm_l(x, f, v, u) && o == if ty == str("CDATA") {
        u
    } else {
        att_collapse(u)
    };
    lemma_att_value_norm_l_sub(x, f, v, u);
}

// --- The scanner ------------------------------------------------------------------------------

/// The declarations a value is read with, as tables: the internal entities with their replacement
/// texts, and the declared names.
/// The fields are private: only `norm_ctx_of` builds one, so the tables always agree.
pub struct NormCtx {
    names: Vec<Vec<u32>>,
    rts: Vec<Vec<u32>>,
    decl: Vec<Vec<u32>>,
}

/// `c` holds the tables of the declarations `x`.
pub closed spec fn ctx_ok(x: Seq<u32>, c: NormCtx) -> bool {
    &&& rt_table(x, c.names@, c.rts@)
    &&& forall|n: Seq<u32>| ge_declared_in(x, n) <==> exists|j: int| 0 <= j < c.decl@.len() && #[trigger] c.decl@[j]@ == n
}

/// Executable: the tables of the declarations `x`.
pub fn norm_ctx_of(x: &[u32]) -> (c: NormCtx)
    ensures
        ctx_ok(x@, c),
{
    let (names, rts) = internal_entities_of(x);
    let decl = declared_names_of(x);
    NormCtx { names, rts, decl }
}

/// Executable: where `n` is in `names`, if it is.
fn find_name(names: &[Vec<u32>], n: &[u32]) -> (r: Option<usize>)
    ensures
        r.is_some() ==> r.unwrap() < names@.len() && names@[r.unwrap() as int]@ == n@,
        r.is_none() ==> forall|k: int| 0 <= k < names@.len() ==> names@[k]@ != n@,
{
    let mut k: usize = 0;
    while k < names.len()
        invariant
            k <= names@.len(),
            forall|j: int| 0 <= j < k ==> names@[j]@ != n@,
        decreases names@.len() - k,
    {
        if seq_eq(&names[k], n) {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// Executable: `predefined_char`.
fn predefined_char_of(n: &[u32]) -> (r: u32)
    ensures
        r == predefined_char(n@),
{
    let amp: &[u32] = &[0x61, 0x6D, 0x70];
    let lt: &[u32] = &[0x6C, 0x74];
    let gt: &[u32] = &[0x67, 0x74];
    let apos: &[u32] = &[0x61, 0x70, 0x6F, 0x73];
    proof {
        reveal_strlit("amp");
        reveal_strlit("lt");
        reveal_strlit("gt");
        reveal_strlit("apos");
        assert(amp@ =~= str("amp"));
        assert(lt@ =~= str("lt"));
        assert(gt@ =~= str("gt"));
        assert(apos@ =~= str("apos"));
    }
    if seq_eq(n, amp) {
        0x26
    } else if seq_eq(n, lt) {
        0x3C
    } else if seq_eq(n, gt) {
        0x3E
    } else if seq_eq(n, apos) {
        0x27
    } else {
        0x22
    }
}

/// A piece of `item_l` that starts with a character other than `&` is that character.
proof fn lemma_first_char(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, u: Seq<u32>, i: int)
    requires
        0 <= i < u.len(),
        u[i] != 0x26,
    ensures
        forall|kk: int, oo: Seq<u32>| i < kk <= u.len() && #[trigger] item_l(inner)(u.subrange(i, kk), oo) ==> kk == i + 1
            && att_text_char()(u[i]) && oo == att_char()(u.subrange(i, i + 1)),
{
    assert forall|kk: int, oo: Seq<u32>| i < kk <= u.len() && #[trigger] item_l(inner)(u.subrange(i, kk), oo) implies kk == i + 1
        && att_text_char()(u[i]) && oo == att_char()(u.subrange(i, i + 1)) by {
        let t = u.subrange(i, kk);
        lemma_piece_l(inner, inner, t, oo);
        lemma_piece_s(inner, t, oo);
        assert(t[0] == u[i]);
        assert(t =~= u.subrange(i, i + 1));
    }
}

/// A piece of `item_l` that starts with `&` ends at the first `;` after it.
proof fn lemma_first_ref(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, u: Seq<u32>, i: int, j: int)
    requires
        0 <= i < j < u.len(),
        u[i] == 0x26,
        u[j] == 0x3B,
        forall|q: int| i < q < j ==> u[q] != 0x3B,
    ensures
        forall|kk: int, oo: Seq<u32>| i < kk <= u.len() && #[trigger] item_l(inner)(u.subrange(i, kk), oo) ==> kk == j + 1,
{
    assert forall|kk: int, oo: Seq<u32>| i < kk <= u.len() && #[trigger] item_l(inner)(u.subrange(i, kk), oo) implies kk == j + 1 by {
        let t = u.subrange(i, kk);
        lemma_piece_l(inner, inner, t, oo);
        lemma_piece_s(inner, t, oo);
        assert(t[0] == u[i]);
        assert(t[t.len() - 1] == u[kk - 1]);
        if kk - 1 > j {
            assert(t[j - i] == u[j]);
        }
    }
}

/// No piece of `item_l` starts with `&` when no `;` follows it.
proof fn lemma_no_semicolon(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, u: Seq<u32>, i: int)
    requires
        0 <= i < u.len(),
        u[i] == 0x26,
        forall|q: int| i < q < u.len() ==> u[q] != 0x3B,
    ensures
        forall|kk: int, oo: Seq<u32>| i < kk <= u.len() ==> !#[trigger] item_l(inner)(u.subrange(i, kk), oo),
{
    assert forall|kk: int, oo: Seq<u32>| i < kk <= u.len() implies !#[trigger] item_l(inner)(u.subrange(i, kk), oo) by {
        if item_l(inner)(u.subrange(i, kk), oo) {
            let t = u.subrange(i, kk);
            lemma_piece_l(inner, inner, t, oo);
            lemma_piece_s(inner, t, oo);
            assert(t[0] == u[i]);
            assert(t[t.len() - 1] == u[kk - 1]);
        }
    }
}

/// The piece `t`, a reference, gives `o`, and nothing else, as a piece of `item_l(inner)`.
proof fn lemma_ref_piece(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, t: Seq<u32>, o: Seq<u32>, oo: Seq<u32>)
    requires
        agree(inner, inner),
        item_l(inner)(t, o),
        item_l(inner)(t, oo),
        t.len() > 0,
        t[0] == 0x26,
    ensures
        oo == o,
{
    lemma_piece_l(inner, inner, t, o);
    lemma_piece_l(inner, inner, t, oo);
    lemma_piece_s(inner, t, o);
    lemma_piece_s(inner, t, oo);
}

/// Executable: what the reference `t` appends, as a piece of `item_l(nl_at(x, f))`, if anything.
fn ref_piece(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, t: &[u32], f: usize) -> (res: Option<Vec<u32>>)
    requires
        ctx_ok(x, *c),
        t@.len() > 0,
        t@[0] == 0x26,
    ensures
        res.is_some() ==> item_l(nl_at(x, f as nat))(t@, res.unwrap()@),
        res.is_none() ==> forall|oo: Seq<u32>| !#[trigger] item_l(nl_at(x, f as nat))(t@, oo),
    decreases f, 0nat,
{
    let ghost inner = nl_at(x, f as nat);
    let ghost a = item_l(inner);
    if is_entity_ref(t) {
        let name = slice_subrange(t, 1, t.len() - 1);
        proof {
            assert(name@ =~= ref_name(t@));
        }
        if f == 0 {
            proof {
                assert forall|oo: Seq<u32>| !#[trigger] a(t@, oo) by {
                    assert(!inner(ref_name(t@), oo));
                    if a(t@, oo) {
                        lemma_piece_l(inner, inner, t@, oo);
                        lemma_piece_s(inner, t@, oo);
                    }
                }
            }
            None
        } else {
            let ghost f1 = (f - 1) as nat;
            proof {
                assert(inner == nl_with(x, nl_at(x, f1)));
            }
            match find_name(&c.names, name) {
                Some(k) => {
                    let r = &c.rts[k];
                    proof {
                        assert(rt_of(x, name@, r@));
                    }
                    match norm_text(c, Ghost(x), r, f - 1) {
                        Some(o) => {
                            proof {
                                assert(inner(name@, o@));
                                assert(norm_leaf(inner)(t@, o@));
                                assert(a(t@, o@));
                            }
                            Some(o)
                        },
                        None => {
                            proof {
                                assert forall|oo: Seq<u32>| !#[trigger] a(t@, oo) by {
                                    if a(t@, oo) {
                                        lemma_piece_l(inner, inner, t@, oo);
                                        lemma_piece_s(inner, t@, oo);
                                        assert(inner(name@, oo));
                                        let r2 = choose|r2: Seq<u32>| rt_of(x, name@, r2) && in_t_star(item_l(nl_at(x, f1)), r2, oo);
                                        lemma_rt_of_unique(x, name@, r@, r2);
                                    }
                                }
                            }
                            None
                        },
                    }
                },
                None => {
                    proof {
                        assert forall|r2: Seq<u32>| !rt_of(x, name@, r2) by {
                            if rt_of(x, name@, r2) {
                                let k2 = choose|k2: int| 0 <= k2 < c.names@.len() && c.names@[k2]@ == name@ && c.rts@[k2]@ == r2;
                            }
                        }
                    }
                    let declared = in_names(&c.decl, name);
                    if is_predefined(name) && !declared {
                        let pc = predefined_char_of(name);
                        proof {
                            assert(inner(name@, seq![pc]));
                            assert(norm_leaf(inner)(t@, seq![pc]));
                        }
                        let w: Vec<u32> = vec![pc];
                        proof {
                            assert(w@ =~= seq![pc]);
                            assert(a(t@, w@));
                        }
                        Some(w)
                    } else {
                        proof {
                            assert forall|oo: Seq<u32>| !#[trigger] a(t@, oo) by {
                                if a(t@, oo) {
                                    lemma_piece_l(inner, inner, t@, oo);
                                    lemma_piece_s(inner, t@, oo);
                                    assert(inner(name@, oo));
                                }
                            }
                        }
                        None
                    }
                },
            }
        }
    } else {
        match legal_char_of_ref(t) {
            Some(ch) => {
                proof {
                    assert(char_ref_value(t@) == ch as int);
                    assert(char_of_ref()(t@) == seq![ch]);
                    assert(legal_char_ref()(t@));
                    assert(a(t@, seq![ch]));
                }
                let w: Vec<u32> = vec![ch];
                proof {
                    assert(w@ =~= seq![ch]);
                }
                Some(w)
            },
            None => {
                proof {
                    assert forall|oo: Seq<u32>| !#[trigger] a(t@, oo) by {
                        if a(t@, oo) {
                            lemma_piece_l(inner, inner, t@, oo);
                            lemma_piece_s(inner, t@, oo);
                            assert(t@[0] == 0x26);
                        }
                    }
                }
                None
            },
        }
}
}

/// Executable: the trace of `u` read with `item_l(nl_at(x, f))`, if it has one: the normalized
/// text of `u` at depth `f`, when every character reference read is legal.
pub fn norm_text(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, u: &[u32], f: usize) -> (res: Option<Vec<u32>>)
    requires
        ctx_ok(x, *c),
    ensures
        res.is_some() ==> in_t_star(item_l(nl_at(x, f as nat)), u@, res.unwrap()@),
        res.is_none() ==> forall|o: Seq<u32>| !#[trigger] in_t_star(item_l(nl_at(x, f as nat)), u@, o),
    decreases f, 1nat,
{
    let ghost inner = nl_at(x, f as nat);
    let ghost a = item_l(inner);
    proof {
        lemma_nl_agree(x, f as nat);
        lemma_t_scan_start(a, u@);
    }
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < u.len()
        invariant
            ctx_ok(x, *c),
            inner == nl_at(x, f as nat),
            a == item_l(inner),
            agree(inner, inner),
            i <= u@.len(),
            t_scanned(a, u@, i as int, out@),
        decreases u@.len() - i,
    {
        if u[i] != 0x26 {
            let ch = u[i];
            proof {
                lemma_first_char(inner, u@, i as int);
            }
            if !(crate::interp::chars::is_char(ch) && ch != 0x3C) {
                proof {
                    lemma_t_scan_stuck(a, u@, i as int, out@);
                }
                return None;
            }
            let e: u32 = if ch == 0x20 || ch == 0x0D || ch == 0x0A || ch == 0x09 {
                0x20
            } else {
                ch
            };
            proof {
                let t = u@.subrange(i as int, i + 1);
                assert(t[0] == ch);
                assert(class(att_text_char())(t));
                assert(att_char()(t) == seq![e]);
                assert(a(t, seq![e]));
                lemma_t_scan_step(a, u@, i as int, i + 1, out@, seq![e]);
            }
            let ghost o0 = out@;
            out.push(e);
            proof {
                assert(out@ =~= o0 + seq![e]);
            }
            i += 1;
        } else {
            let mut j: usize = i + 1;
            while j < u.len() && u[j] != 0x3B
                invariant
                    i < j <= u@.len(),
                    forall|q: int| i < q < j ==> u@[q] != 0x3B,
                decreases u@.len() - j,
            {
                j += 1;
            }
            if j >= u.len() {
                proof {
                    lemma_no_semicolon(inner, u@, i as int);
                    lemma_t_scan_stuck(a, u@, i as int, out@);
                }
                return None;
            }
            let t = slice_subrange(u, i, j + 1);
            proof {
                assert(t@ =~= u@.subrange(i as int, j + 1));
                lemma_first_ref(inner, u@, i as int, j as int);
            }
            let piece = ref_piece(c, Ghost(x), t, f);
            match piece {
                Some(o) => {
                    proof {
                        assert(t@[0] == u@[i as int]);
                        assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() && #[trigger] a(u@.subrange(i as int, kk), oo) implies kk
                            == j + 1 && oo == o@ by {
                            lemma_ref_piece(inner, t@, o@, oo);
                        }
                        lemma_t_scan_step(a, u@, i as int, j + 1, out@, o@);
                    }
                    let ghost o0 = out@;
                    let ghost ov = o@;
                    let mut o = o;
                    out.append(&mut o);
                    proof {
                        assert(out@ =~= o0 + ov);
                    }
                    i = j + 1;
                },
                None => {
                    proof {
                        assert forall|kk: int, oo: Seq<u32>| i < kk <= u@.len() implies !#[trigger] a(u@.subrange(i as int, kk), oo) by {
                            if a(u@.subrange(i as int, kk), oo) {
                                assert(kk == j + 1);
                            }
                        }
                        lemma_t_scan_stuck(a, u@, i as int, out@);
                    }
                    return None;
                },
            }
        }
    }
    proof {
        lemma_t_scan_done(a, u@, out@);
    }
    Some(out)
}

/// Executable: the normalized value of the [10] `AttValue` `v`, read with the declarations of
/// `c`, of an attribute of declared type `ty`, at depth `f` (`att_norm`). The value is `att_norm`'s
/// only one. `None` means there is none with every character reference legal and references
/// nested at most `f` deep.
pub fn att_norm_of(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, ty: &[u32], v: &[u32], f: usize) -> (res: Option<Vec<u32>>)
    requires
        ctx_ok(x, *c),
    ensures
        forall|o: Seq<u32>| #[trigger] att_norm_l(x, f as nat, ty@, v@, o) <==> (res.is_some() && o == res.unwrap()@),
        res.is_some() ==> att_norm(x, ty@, v@, res.unwrap()@),
        res.is_some() ==> forall|o: Seq<u32>| #[trigger] att_norm(x, ty@, v@, o) ==> o == res.unwrap()@,
{
    if !is_att_value(v) || v.len() < 2 {
        return None;
    }
    let inside = slice_subrange(v, 1, v.len() - 1);
    let u = match norm_text(c, Ghost(x), inside, f) {
        Some(u) => u,
        None => {
            proof {
                assert(inside@ =~= v@.subrange(1, v@.len() - 1));
            }
            return None;
        },
    };
    let cdata: &[u32] = &[0x43, 0x44, 0x41, 0x54, 0x41];
    proof {
        reveal_strlit("CDATA");
        assert(cdata@ =~= str("CDATA"));
        assert(inside@ =~= v@.subrange(1, v@.len() - 1));
        lemma_nl_sub(x, f as nat);
        lemma_items_sub(nl_at(x, f as nat), norm_at(x, f as nat), inside@, u@);
        lemma_att_text_is(norm_at(x, f as nat), inside@, u@);
        assert(att_value_norm(x, v@, u@));
        assert(att_value_norm_l(x, f as nat, v@, u@));
    }
    let o = if seq_eq(ty, cdata) {
        u
    } else {
        att_collapse_of(&u)
    };
    proof {
        assert(att_norm(x, ty@, v@, o@));
        assert forall|o2: Seq<u32>| #[trigger] att_norm(x, ty@, v@, o2) implies o2 == o@ by {
            lemma_att_norm_unique(x, ty@, v@, o2, o@);
        }
        assert(att_norm_l(x, f as nat, ty@, v@, o@));
        assert forall|o2: Seq<u32>| #[trigger] att_norm_l(x, f as nat, ty@, v@, o2) implies o2 == o@ by {
            lemma_att_norm_l_sub(x, f as nat, ty@, v@, o2);
            lemma_att_norm_unique(x, ty@, v@, o2, o@);
        }
    }
    Some(o)
}

/// Executable: `att_norm_of` with the tables of the declarations `x` built here.
///
/// It builds the tables on every call: for many values, build them once with `norm_ctx_of` and
/// call `att_norm_of`. Neither bounds the size of the expansion beyond the depth `f`. Call them
/// only on a document whose expansion is within budget (`spec_expansion_result`), as the tree
/// does (decision 0012, point 7).
pub fn att_norm_in(x: &[u32], ty: &[u32], v: &[u32], f: usize) -> (res: Option<Vec<u32>>)
    ensures
        forall|o: Seq<u32>| #[trigger] att_norm_l(x@, f as nat, ty@, v@, o) <==> (res.is_some() && o == res.unwrap()@),
        res.is_some() ==> att_norm(x@, ty@, v@, res.unwrap()@),
        res.is_some() ==> forall|o: Seq<u32>| #[trigger] att_norm(x@, ty@, v@, o) ==> o == res.unwrap()@,
{
    let c = norm_ctx_of(x);
    att_norm_of(&c, Ghost(x@), ty, v, f)
}

} // verus!
