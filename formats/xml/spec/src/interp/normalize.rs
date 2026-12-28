//! Checkers for normalization (`formats/xml/spec/src/normalize.rs`, decision 0012, points 1 and 2).
//!
//! `le_norm_of` and `att_collapse_of` compute `le_norm` and `att_collapse`. `att_norm_of`
//! computes the normalized value of an attribute (`att_norm`) by a scanner over the value and,
//! recursively, over the replacement texts its references name, at a given depth.
//!
//! The value `att_norm` relates an attribute to is unique (`lemma_att_norm_unique`): each piece of
//! a value ends at one place, and an entity has one replacement text
//! (`entities::lemma_rt_of_unique`). Values are read with `normalize::att_item`, whose `CharRef`
//! is a legal one only (ledger 0030), so the scanner computes them exactly. It reads with
//! `item_l`, which is `att_item`; `item_s` is the same with any `CharRef`, a grammar every trace of
//! `item_l` is also one of (`lemma_items_sub`), used for uniqueness.

#[cfg(verus_only)]
use crate::attlist::{p_att_def, p_att_type, p_default_decl};
#[cfg(verus_only)]
use crate::common::{p_att_value, p_s, space};
#[cfg(verus_only)]
use crate::entities::{ge_declared_in, predefined_entity};
#[cfg(verus_only)]
use crate::expansion::{
    att_text_char, att_text_t, char_of_ref, legal_char_ref, predefined_char, ref_name, reference_t,
    rt_of,
};
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attlist::{w_att_def, w_att_type, w_default_decl};
use crate::interp::common::{is_att_value, w_opt_s, w_s};
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
#[cfg(verus_only)]
use crate::interp::entities::lemma_rt_of_unique;
use crate::interp::entities::{
    copy_slice, declared_names_of, in_names, internal_entities_of, is_predefined, seq_eq,
};
#[cfg(verus_only)]
use crate::interp::entities::{lemma_cat_in, lemma_mid};
#[cfg(verus_only)]
use crate::interp::expansion::lemma_char_ref_not_entity_ref_pub;
#[cfg(verus_only)]
use crate::interp::grammar::lemma_plus_class;
use crate::interp::names::is_name;
#[cfg(verus_only)]
use crate::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use crate::interp::params::ReadX;
use crate::interp::params::{RootX, dtd_roots_x};
use crate::interp::references::{is_entity_ref, legal_char_of_ref};
#[cfg(verus_only)]
use crate::interp::references::{lemma_reference_shape, ref_shape};
#[cfg(verus_only)]
use crate::interp::refgraph::rt_table;
#[cfg(verus_only)]
use crate::interp::traced::*;
#[cfg(verus_only)]
use crate::interp::unique::{
    det, firsts, lemma_att_def_det, lemma_att_type_det, lemma_close_det, lemma_det2,
    lemma_firsts_basic, lemma_firsts_cat, lemma_firsts_star_cat, lemma_starts, sp_gt_c,
};
use crate::interp::wends::{Ends, len_below_max, w_cat, w_cat4, w_lit, w_minus, w_star};
#[cfg(verus_only)]
use crate::interp::wends::{wends_fn_at, win_at};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::normalize::*;
#[cfg(verus_only)]
use crate::params::dtd_roots;
#[cfg(verus_only)]
use crate::references::{char_ref_value, p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Line ends -------------------------------------------------------------------------------

/// One step of `le_norm`.
pub proof fn lemma_le_norm_step(s: Seq<u32>, i: int)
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
pub proof fn lemma_collapse_step(o: Seq<u32>, i: int, started: bool, gap: bool)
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

/// The pieces of `item_s` with only legal character references (`legal_char_ref`): the spec's
/// `normalize::att_item` (ledger 0030).
pub open spec fn item_l(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool) -> Traced<u32> {
    att_item(inner)
}

/// A star of `item_l(il)` is one of `item_l(is)` when `il` is within `is`.
pub proof fn lemma_items_mono(il: spec_fn(Seq<u32>, Seq<u32>) -> bool, is: spec_fn(Seq<u32>, Seq<u32>) -> bool)
    requires
        forall|n: Seq<u32>, w: Seq<u32>| #[trigger] il(n, w) ==> is(n, w),
    ensures
        forall|u: Seq<u32>, o: Seq<u32>| #[trigger] in_t_star(item_l(il), u, o) ==> in_t_star(item_l(is), u, o),
{
    let ch = t_lang(class(att_text_char()), att_char());
    let cr = t_lang(legal_char_ref(), char_of_ref());
    assert(t_sub(norm_leaf(il), norm_leaf(is)));
    assert(t_sub(ch, ch));
    assert(t_sub(cr, cr));
    lemma_t_sub_alt(norm_leaf(il), cr, norm_leaf(is), cr);
    lemma_t_sub_alt(ch, t_alt(norm_leaf(il), cr), ch, t_alt(norm_leaf(is), cr));
    lemma_t_sub_star(item_l(il), item_l(is));
    assert forall|u: Seq<u32>, o: Seq<u32>| #[trigger] in_t_star(item_l(il), u, o) implies in_t_star(item_l(is), u, o) by {
        assert(t_star(item_l(il))(u, o));
    }
}

/// What a piece of `item_s` can be: a character other than `&`, appended as `att_char` appends
/// it, or a reference ending at its first `;`, which, if it is an `EntityRef`, appends a text of
/// `inner`, and otherwise is a `CharRef` appending its character.
pub proof fn lemma_piece_s(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, t: Seq<u32>, o: Seq<u32>)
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
pub proof fn lemma_piece_l(il: spec_fn(Seq<u32>, Seq<u32>) -> bool, is: spec_fn(Seq<u32>, Seq<u32>) -> bool, t: Seq<u32>, o: Seq<u32>)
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
#[verifier::spinoff_prover]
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
            let r1 = choose|r: Seq<u32>| rt_of(x, n, r) && t_star(att_item(i1))(r, t1);
            let r2 = choose|r: Seq<u32>| rt_of(x, n, r) && t_star(att_item(i2))(r, t2);
            lemma_rt_of_unique(x, n, r1, r2);
            lemma_items_sub(i1, i1, r1, t1);
            lemma_items_sub(i2, i2, r1, t2);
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
    let f = choose|f: nat| #![trigger norm_at(x, f)] t_star(att_item(norm_at(x, f)))(u, o1);
    let g = choose|g: nat| #![trigger norm_at(x, g)] t_star(att_item(norm_at(x, g)))(u, o2);
    lemma_norm_agree(x, f, g);
    lemma_items_sub(norm_at(x, f), norm_at(x, f), u, o1);
    lemma_items_sub(norm_at(x, g), norm_at(x, g), u, o2);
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
                lemma_items_mono(nl_at(x, f1), norm_at(x, f1));
                assert(in_t_star(item_l(norm_at(x, f1)), r, t));
            }
        }
    }
}

/// `norm_at` is within `nl_at`: since ledger 0030 the two read the same pieces.
pub proof fn lemma_norm_nl(x: Seq<u32>, f: nat)
    ensures
        forall|n: Seq<u32>, t: Seq<u32>| #[trigger] norm_at(x, f)(n, t) ==> nl_at(x, f)(n, t),
    decreases f,
{
    if f > 0 {
        let f1 = (f - 1) as nat;
        lemma_norm_nl(x, f1);
        assert(nl_at(x, f) == nl_with(x, nl_at(x, f1)));
        assert(norm_at(x, f) == norm_with(x, norm_at(x, f1)));
        lemma_items_mono(norm_at(x, f1), nl_at(x, f1));
        assert forall|n: Seq<u32>, t: Seq<u32>| #[trigger] norm_at(x, f)(n, t) implies nl_at(x, f)(n, t) by {
            if exists|r: Seq<u32>| rt_of(x, n, r) {
                let r = choose|r: Seq<u32>| rt_of(x, n, r) && t_star(att_item(norm_at(x, f1)))(r, t);
                assert(in_t_star(item_l(norm_at(x, f1)), r, t));
                assert(in_t_star(item_l(nl_at(x, f1)), r, t));
            }
        }
    }
}

/// `nl_at` gives a name at most one text.
pub proof fn lemma_nl_agree(x: Seq<u32>, f: nat)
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
    lemma_items_mono(nl_at(x, f), norm_at(x, f));
    assert(in_t_star(item_l(norm_at(x, f)), inside, u));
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

/// What a reference to an entity reads, by its name (decision 0012, point 5): the replacement text
/// of an internal entity, the character of a predefined entity the declarations do not declare,
/// or nothing.
pub enum EntityX {
    Rt(Vec<u32>),
    Char(u32),
    Unread,
}

/// Executable: what a reference to `n` reads over the declarations `x`.
pub fn entity_of(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, n: &[u32]) -> (r: EntityX)
    requires
        ctx_ok(x, *c),
    ensures
        match r {
            EntityX::Rt(t) => rt_of(x, n@, t@),
            EntityX::Char(ch) => (forall|r2: Seq<u32>| !rt_of(x, n@, r2)) && predefined_entity(n@) && !ge_declared_in(x, n@)
                && ch == predefined_char(n@),
            EntityX::Unread => (forall|r2: Seq<u32>| !rt_of(x, n@, r2)) && !(predefined_entity(n@) && !ge_declared_in(x, n@)),
        },
{
    match find_name(&c.names, n) {
        Some(k) => {
            let r = copy_slice(&c.rts[k]);
            proof {
                assert(rt_of(x, n@, c.rts@[k as int]@));
            }
            EntityX::Rt(r)
        },
        None => {
            proof {
                assert forall|r2: Seq<u32>| !rt_of(x, n@, r2) by {
                    if rt_of(x, n@, r2) {
                        let k2 = choose|k2: int| 0 <= k2 < c.names@.len() && c.names@[k2]@ == n@ && c.rts@[k2]@ == r2;
                    }
                }
            }
            let declared = in_names(&c.decl, n);
            if is_predefined(n) && !declared {
                EntityX::Char(predefined_char_of(n))
            } else {
                EntityX::Unread
            }
        },
    }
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
pub proof fn lemma_first_char(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, u: Seq<u32>, i: int)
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
pub proof fn lemma_first_ref(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, u: Seq<u32>, i: int, j: int)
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
pub proof fn lemma_no_semicolon(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, u: Seq<u32>, i: int)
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
pub proof fn lemma_ref_piece(inner: spec_fn(Seq<u32>, Seq<u32>) -> bool, t: Seq<u32>, o: Seq<u32>, oo: Seq<u32>)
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
        lemma_items_mono(nl_at(x, f as nat), norm_at(x, f as nat));
        assert(in_t_star(item_l(norm_at(x, f as nat)), inside@, u@));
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

// --- One declared type per declaration ----------------------------------------------------------

/// A string that starts with white space or `>`: what follows a [53] `AttDef` in a [52]
/// `AttlistDecl`.
pub open spec fn sp_gt_start() -> Lang {
    |u: Seq<u32>| u.len() > 0 && sp_gt_c()(u[0])
}

/// Two `S` runs from `i`, each followed by a character that is not white space, end together.
pub proof fn lemma_s_max(x: Seq<u32>, i: int, j1: int, j2: int)
    requires
        0 <= i <= j1 <= x.len(),
        i <= j2 <= x.len(),
        p_s()(x.subrange(i, j1)),
        p_s()(x.subrange(i, j2)),
        j1 < x.len() && !space()(x[j1]),
        j2 < x.len() && !space()(x[j2]),
    ensures
        j1 == j2,
{
    lemma_plus_class(space(), x.subrange(i, j1));
    lemma_plus_class(space(), x.subrange(i, j2));
    if j1 < j2 {
        assert(x.subrange(i, j2)[j1 - i] == x[j1]);
    }
    if j2 < j1 {
        assert(x.subrange(i, j1)[j2 - i] == x[j2]);
    }
}

/// A name starts with a character that is not white space.
pub proof fn lemma_name_not_space(x: Seq<u32>, i: int, n: Seq<u32>)
    requires
        p_name_grammar()(n),
        0 <= i,
        i + n.len() <= x.len(),
        x.subrange(i, i + n.len()) == n,
    ensures
        i < x.len(),
        !space()(x[i]),
{
    lemma_firsts_basic();
    assert(n.len() > 0 && crate::names::name_start_char()(n[0]));
    assert(x.subrange(i, i + n.len())[0] == x[i]);
}

/// The parts of an `AttDef` named `a` with type `t` at `[p, e)` in `x`: `S a S t S DefaultDecl`.
pub proof fn lemma_typed_parts(x: Seq<u32>, a: Seq<u32>, t: Seq<u32>, p: int, e: int) -> (res: (int, int))
    requires
        0 <= p <= e <= x.len(),
        att_def_typed(a, t)(x.subrange(p, e)),
    ensures
        ({
            let (s1, s3) = res;
            &&& p <= s1
            &&& s1 + a.len() <= s3
            &&& s3 + t.len() <= e
            &&& p_s()(x.subrange(p, s1))
            &&& x.subrange(s1, s1 + a.len()) == a
            &&& p_s()(x.subrange(s1 + a.len(), s3))
            &&& x.subrange(s3, s3 + t.len()) == t
            &&& cat(p_s(), p_default_decl())(x.subrange(s3 + t.len(), e))
        }),
{
    let r4 = cat(p_s(), p_default_decl());
    let s1 = lemma_mid(p_s(), cat(lit(a), cat(p_s(), cat(lit(t), r4))), x, p, e);
    let s2 = lemma_mid(lit(a), cat(p_s(), cat(lit(t), r4)), x, s1, e);
    let s3 = lemma_mid(p_s(), cat(lit(t), r4), x, s2, e);
    let s4 = lemma_mid(lit(t), r4, x, s3, e);
    assert(x.subrange(s1, s2).len() == a.len());
    assert(x.subrange(s3, s4).len() == t.len());
    (s1, s3)
}

/// An `AttDef` named `a` with a type `t` is an `AttDef`, and one named `a`.
pub proof fn lemma_typed_is_def(x: Seq<u32>, a: Seq<u32>, t: Seq<u32>, p: int, e: int)
    requires
        0 <= p <= e <= x.len(),
        att_def_typed(a, t)(x.subrange(p, e)),
        p_name_grammar()(a),
        p_att_type()(t),
    ensures
        att_def_for(a)(x.subrange(p, e)),
        p_att_def()(x.subrange(p, e)),
{
    let (s1, s3) = lemma_typed_parts(x, a, t, p, e);
    let s2 = s1 + a.len();
    let s4 = s3 + t.len();
    let r4 = cat(p_s(), p_default_decl());
    lemma_cat_in(p_att_type(), r4, x, s3, s4, e);
    lemma_cat_in(p_s(), cat(p_att_type(), r4), x, s2, s3, e);
    lemma_cat_in(lit(a), cat(p_s(), cat(p_att_type(), r4)), x, s1, s2, e);
    lemma_cat_in(p_s(), cat(lit(a), cat(p_s(), cat(p_att_type(), r4))), x, p, s1, e);
    lemma_cat_in(p_name_grammar(), cat(p_s(), cat(p_att_type(), r4)), x, s1, s2, e);
    lemma_cat_in(p_s(), cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), r4))), x, p, s1, e);
}

/// The `AttDef` pieces before the binding definitions of two parses start at the same places, so
/// the binding definitions do too: a piece of one at the start of the other's binding definition
/// would end where it ends (`lemma_att_def_det`), and so be a definition of `a`.
pub proof fn lemma_att_walk(x: Seq<u32>, a: Seq<u32>, q: int, p1: int, e1: int, p2: int, e2: int)
    requires
        0 <= q <= p1 < e1 < x.len(),
        q <= p2 < e2 < x.len(),
        in_star(minus(p_att_def(), att_def_for(a)), x.subrange(q, p1)),
        in_star(minus(p_att_def(), att_def_for(a)), x.subrange(q, p2)),
        att_def_for(a)(x.subrange(p1, e1)),
        att_def_for(a)(x.subrange(p2, e2)),
        p_att_def()(x.subrange(p1, e1)),
        p_att_def()(x.subrange(p2, e2)),
        sp_gt_c()(x[e1]),
        sp_gt_c()(x[e2]),
    ensures
        p1 == p2,
    decreases p1 + p2 - 2 * q,
{
    hide(p_att_def);
    hide(att_def_for);
    let m = minus(p_att_def(), att_def_for(a));
    let f = sp_gt_start();
    lemma_att_def_det(f);
    assert(firsts(p_att_def(), space()));
    lemma_starts(f, x, e1, e1 + 1);
    lemma_starts(f, x, e2, e2 + 1);
    // The first piece of each run that does not end at `q`, and what follows it.
    let k1 = if q < p1 {
        let u = x.subrange(q, p1);
        let h = choose|h: int| 1 <= h <= u.len() && #[trigger] m(u.subrange(0, h)) && in_star(m, u.subrange(h, u.len() as int));
        assert(u.subrange(0, h) =~= x.subrange(q, q + h));
        assert(u.subrange(h, u.len() as int) =~= x.subrange(q + h, p1));
        if q + h < p1 {
            let w = x.subrange(q + h, p1);
            let h2 = choose|h2: int| 1 <= h2 <= w.len() && #[trigger] m(w.subrange(0, h2)) && in_star(m, w.subrange(h2, w.len() as int));
            assert(w.subrange(0, h2)[0] == x[q + h]);
        } else {
            assert(x.subrange(p1, e1)[0] == x[p1]);
        }
        lemma_starts(f, x, q + h, q + h + 1);
        q + h
    } else {
        q
    };
    let k2 = if q < p2 {
        let u = x.subrange(q, p2);
        let h = choose|h: int| 1 <= h <= u.len() && #[trigger] m(u.subrange(0, h)) && in_star(m, u.subrange(h, u.len() as int));
        assert(u.subrange(0, h) =~= x.subrange(q, q + h));
        assert(u.subrange(h, u.len() as int) =~= x.subrange(q + h, p2));
        if q + h < p2 {
            let w = x.subrange(q + h, p2);
            let h2 = choose|h2: int| 1 <= h2 <= w.len() && #[trigger] m(w.subrange(0, h2)) && in_star(m, w.subrange(h2, w.len() as int));
            assert(w.subrange(0, h2)[0] == x[q + h]);
        } else {
            assert(x.subrange(p2, e2)[0] == x[p2]);
        }
        lemma_starts(f, x, q + h, q + h + 1);
        q + h
    } else {
        q
    };
    if q < p1 && q < p2 {
        lemma_det2(p_att_def(), p_att_def(), f, x, q, k1, k2);
        lemma_att_walk(x, a, k1, p1, e1, p2, e2);
    } else if q == p1 && q < p2 {
        lemma_det2(p_att_def(), p_att_def(), f, x, q, e1, k2);
    } else if q < p1 && q == p2 {
        lemma_det2(p_att_def(), p_att_def(), f, x, q, k1, e2);
    }
}

/// The positions of a parse of `attlist_binds(d, n, a, t)`: the name ends at `c`, the binding
/// definition is `[p, e)`, and the rest from `e` starts with white space or `>`.
proof fn lemma_binds_parts(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, t: Seq<u32>) -> (res: (int, int, int))
    requires
        attlist_binds(d, n, a, t),
    ensures
        ({
            let (c, p, e) = res;
            &&& p_name_grammar()(n)
            &&& p_name_grammar()(a)
            &&& p_att_type()(t)
            &&& 9 + n.len() < c + 1
            &&& c <= p < e < d.len()
            &&& p_s()(d.subrange(9, c - n.len()))
            &&& d.subrange(c - n.len(), c) == n
            &&& in_star(minus(p_att_def(), att_def_for(a)), d.subrange(c, p))
            &&& att_def_typed(a, t)(d.subrange(p, e))
            &&& att_def_for(a)(d.subrange(p, e))
            &&& p_att_def()(d.subrange(p, e))
            &&& sp_gt_c()(d[e])
        }),
{
    hide(p_att_def);
    hide(p_att_type);
    hide(p_default_decl);
    hide(att_def_for);
    hide(att_def_typed);
    reveal_strlit("<!ATTLIST");
    let len = d.len() as int;
    let m = minus(p_att_def(), att_def_for(a));
    let tl = cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))));
    let r3 = cat(star(m), cat(att_def_typed(a, t), tl));
    let r2 = cat(lit(n), r3);
    let r1 = cat(p_s(), r2);
    assert(d.subrange(0, len) =~= d);
    let m1 = lemma_mid(lit(str("<!ATTLIST")), r1, d, 0, len);
    assert(d.subrange(0, m1).len() == 9);
    let m2 = lemma_mid(p_s(), r2, d, m1, len);
    let m3 = lemma_mid(lit(n), r3, d, m2, len);
    assert(d.subrange(m2, m3).len() == n.len());
    let m4 = lemma_mid(star(m), cat(att_def_typed(a, t), tl), d, m3, len);
    let m5 = lemma_mid(att_def_typed(a, t), tl, d, m4, len);
    lemma_typed_is_def(d, a, t, m4, m5);
    lemma_firsts_basic();
    assert(firsts(p_att_def(), space())) by {
        lemma_att_def_det(sp_gt_start());
    }
    lemma_close_det(crate::interp::unique::anything());
    lemma_firsts_star_cat(p_att_def(), cat(opt(p_s()), lit(str(">"))), space(), sp_gt_c(), sp_gt_c());
    assert(d.subrange(m5, len)[0] == d[m5]);
    let (s1, _s3) = lemma_typed_parts(d, a, t, m4, m5);
    lemma_plus_class(space(), d.subrange(m4, s1));
    (m3, m4, m5)
}

/// An `AttlistDecl` gives an attribute at most one type in `attlist_binds`.
pub proof fn lemma_attlist_binds_unique(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, t1: Seq<u32>, t2: Seq<u32>)
    requires
        attlist_binds(d, n, a, t1),
        attlist_binds(d, n, a, t2),
    ensures
        t1 == t2,
{
    hide(p_att_def);
    hide(p_att_type);
    hide(p_default_decl);
    hide(att_def_for);
    hide(att_def_typed);
    hide(attlist_binds);
    let (c1, p1, e1) = lemma_binds_parts(d, n, a, t1);
    let (c2, p2, e2) = lemma_binds_parts(d, n, a, t2);
    lemma_name_not_space(d, c1 - n.len(), n);
    lemma_name_not_space(d, c2 - n.len(), n);
    lemma_s_max(d, 9, c1 - n.len(), c2 - n.len());
    lemma_att_walk(d, a, c1, p1, e1, p2, e2);
    let f = sp_gt_start();
    lemma_att_def_det(f);
    lemma_starts(f, d, e1, e1 + 1);
    lemma_starts(f, d, e2, e2 + 1);
    lemma_det2(p_att_def(), p_att_def(), f, d, p1, e1, e2);
    let p = p1;
    let e = e1;
    let (s1, s3) = lemma_typed_parts(d, a, t1, p, e);
    let (u1, u3) = lemma_typed_parts(d, a, t2, p, e);
    lemma_name_not_space(d, s1, a);
    lemma_name_not_space(d, u1, a);
    lemma_s_max(d, p, s1, u1);
    let g = cat(p_s(), p_default_decl());
    lemma_firsts_cat(p_s(), p_default_decl(), space());
    lemma_att_type_det(g);
    assert(firsts(p_att_type(), crate::interp::unique::att_c()));
    assert(t1.len() > 0 && crate::interp::unique::att_c()(t1[0]));
    assert(t2.len() > 0 && crate::interp::unique::att_c()(t2[0]));
    assert(d.subrange(s3, s3 + t1.len())[0] == d[s3]);
    assert(d.subrange(u3, u3 + t2.len())[0] == d[u3]);
    lemma_s_max(d, s1 + a.len(), s3, u3);
    lemma_starts(g, d, s3 + t1.len(), e);
    lemma_starts(g, d, u3 + t2.len(), e);
    lemma_det2(p_att_type(), p_att_type(), g, d, s3, s3 + t1.len(), u3 + t2.len());
}

// --- The declared type of an attribute, executable --------------------------------------------

/// `<!ATTLIST S n` and the definitions before the binding one: the part of `attlist_binds`
/// before its `AttDef`.
pub open spec fn pre_l(n: Seq<u32>, a: Seq<u32>) -> Lang {
    cat(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), star(minus(p_att_def(), att_def_for(a))))))
}

/// The part of an `AttlistDecl` after an `AttDef`: `AttDef* S? '>'`.
pub open spec fn tail_l() -> Lang {
    cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))
}

/// `attlist_binds` by the positions of its binding definition.
pub proof fn lemma_binds_split(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, t: Seq<u32>, p: int, e: int)
    requires
        p_name_grammar()(n),
        p_name_grammar()(a),
        p_att_type()(t),
        0 <= p <= e <= d.len(),
        pre_l(n, a)(d.subrange(0, p)),
        att_def_typed(a, t)(d.subrange(p, e)),
        tail_l()(d.subrange(e, d.len() as int)),
    ensures
        attlist_binds(d, n, a, t),
{
    let len = d.len() as int;
    let m = minus(p_att_def(), att_def_for(a));
    let m1 = lemma_mid(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), star(m))), d, 0, p);
    let m2 = lemma_mid(p_s(), cat(lit(n), star(m)), d, m1, p);
    let m3 = lemma_mid(lit(n), star(m), d, m2, p);
    lemma_cat_in(att_def_typed(a, t), tail_l(), d, p, e, len);
    lemma_cat_in(star(m), cat(att_def_typed(a, t), tail_l()), d, m3, p, len);
    lemma_cat_in(lit(n), cat(star(m), cat(att_def_typed(a, t), tail_l())), d, m2, m3, len);
    lemma_cat_in(p_s(), cat(lit(n), cat(star(m), cat(att_def_typed(a, t), tail_l()))), d, m1, m2, len);
    lemma_cat_in(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), cat(star(m), cat(att_def_typed(a, t), tail_l())))), d, 0, m1, len);
    assert(d.subrange(0, len) =~= d);
}

/// The positions of the binding definition of `attlist_binds`, in the terms of `pre_l`.
pub proof fn lemma_binds_positions(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, t: Seq<u32>) -> (res: (int, int))
    requires
        attlist_binds(d, n, a, t),
    ensures
        0 <= res.0 <= res.1 <= d.len(),
        pre_l(n, a)(d.subrange(0, res.0)),
        att_def_typed(a, t)(d.subrange(res.0, res.1)),
        att_def_for(a)(d.subrange(res.0, res.1)),
        tail_l()(d.subrange(res.1, d.len() as int)),
{
    let len = d.len() as int;
    let m = minus(p_att_def(), att_def_for(a));
    let r3 = cat(star(m), cat(att_def_typed(a, t), tail_l()));
    assert(d.subrange(0, len) =~= d);
    let m1 = lemma_mid(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), r3)), d, 0, len);
    let m2 = lemma_mid(p_s(), cat(lit(n), r3), d, m1, len);
    let m3 = lemma_mid(lit(n), r3, d, m2, len);
    let m4 = lemma_mid(star(m), cat(att_def_typed(a, t), tail_l()), d, m3, len);
    let m5 = lemma_mid(att_def_typed(a, t), tail_l(), d, m4, len);
    lemma_cat_in(lit(n), star(m), d, m2, m3, m4);
    lemma_cat_in(p_s(), cat(lit(n), star(m)), d, m1, m2, m4);
    lemma_cat_in(lit(str("<!ATTLIST")), cat(p_s(), cat(lit(n), star(m))), d, 0, m1, m4);
    lemma_typed_is_def(d, a, t, m4, m5);
    (m4, m5)
}

/// Executable: where `cat(l1, l2)` splits `s[i..e]`, if it does. Only the window of `l1`'s
/// ends is visited.
pub fn find_cat_split<F1: Fn(&[u32], usize) -> Ends, F2: Fn(&[u32], usize) -> Ends>(
    s: &[u32],
    i: usize,
    e: usize,
    f1: &F1,
    f2: &F2,
    Ghost(l1): Ghost<Lang>,
    Ghost(l2): Ghost<Lang>,
) -> (res: Option<usize>)
    requires
        i <= e <= s@.len() < usize::MAX,
        wends_fn_at(f1, s, l1),
        wends_fn_at(f2, s, l2),
    ensures
        res.is_some() ==> i <= res.unwrap() <= e && l1(s@.subrange(i as int, res.unwrap() as int)) && l2(
            s@.subrange(res.unwrap() as int, e as int),
        ),
        res.is_none() ==> !cat(l1, l2)(s@.subrange(i as int, e as int)),
{
    let r1 = f1(s, i);
    let h1 = r1.hi();
    // The candidates: the window of `r1`, cut to `[i, e]`.
    let hi = if h1 <= e {
        h1
    } else {
        e + 1
    };
    let mut m: usize = if r1.lo > i {
        r1.lo
    } else {
        i
    };
    proof {
        assert forall|m2: int| i <= m2 < m implies !(l1(s@.subrange(i as int, m2)) && #[trigger] l2(s@.subrange(m2, e as int))) by {
            assert(!win_at(r1.lo, r1.bits@, m2));
            assert(!r1@[m2]);
        }
    }
    while m < hi
        invariant
            i <= m,
            hi <= e + 1,
            e <= s@.len() < usize::MAX,
            r1.wf(),
            r1.n == s@.len(),
            wends_fn_at(f2, s, l2),
            is_ends(s@, i as int, l1, r1@),
            forall|m2: int| i <= m2 < m ==> !(l1(s@.subrange(i as int, m2)) && #[trigger] l2(s@.subrange(m2, e as int))),
        decreases hi - m,
    {
        if r1.get(m) {
            let r2 = f2(s, m);
            if r2.get(e) {
                return Some(m);
            }
        }
        m += 1;
    }
    proof {
        assert forall|m2: int| i <= m2 <= e implies !(l1(s@.subrange(i as int, m2)) && #[trigger] l2(s@.subrange(m2, e as int))) by {
            if m2 >= m {
                assert(m2 >= h1);
                assert(!win_at(r1.lo, r1.bits@, m2));
                assert(!r1@[m2]);
            }
        }
        if cat(l1, l2)(s@.subrange(i as int, e as int)) {
            let mm = lemma_mid(l1, l2, s@, i as int, e as int);
        }
    }
    None
}


/// Executable: where the binding definition of the attribute `a` is in the [52] `AttlistDecl`
/// `d` for the element type `n`, in the terms of `pre_l` and `tail_l`, if it has one.
pub fn binding_def_of(d: &[u32], n: &[u32], a: &[u32]) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() ==> ({
            let (p, e) = res.unwrap();
            &&& p_name_grammar()(n@)
            &&& p_name_grammar()(a@)
            &&& p <= e <= d@.len()
            &&& pre_l(n@, a@)(d@.subrange(0, p as int))
            &&& att_def_for(a@)(d@.subrange(p as int, e as int))
            &&& tail_l()(d@.subrange(e as int, d@.len() as int))
        }),
        res.is_none() ==> !p_name_grammar()(n@) || !p_name_grammar()(a@) || !cat(pre_l(n@, a@), cat(att_def_for(a@), tail_l()))(d@),
{
    proof {
        lemma_name_grammar(n@);
        lemma_name_grammar(a@);
    }
    if !is_name(n) || !is_name(a) {
        return None;
    }
    len_below_max(d);
    let ghost gm = minus(p_att_def(), att_def_for(a@));
    let kw: &[u32] = &[0x3C, 0x21, 0x41, 0x54, 0x54, 0x4C, 0x49, 0x53, 0x54];
    proof {
        reveal_strlit("<!ATTLIST");
        assert(kw@ =~= str("<!ATTLIST"));
    }
    let f_kw = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(str("<!ATTLIST")), r@),
        { w_lit(s, k, kw) };
    let f_n = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(n@), r@),
        { w_lit(s, k, n) };
    let f_a = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(a@), r@),
        { w_lit(s, k, a) };
    let f_sdd = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), p_default_decl()), r@),
        { w_cat(s, k, &w_s, &w_default_decl, Ghost(p_s()), Ghost(p_default_decl())) };
    let f_r3 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_att_type(), cat(p_s(), p_default_decl())), r@),
        { w_cat(s, k, &w_att_type, &f_sdd, Ghost(p_att_type()), Ghost(cat(p_s(), p_default_decl()))) };
    let f_r2 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))), r@),
        { w_cat(s, k, &w_s, &f_r3, Ghost(p_s()), Ghost(cat(p_att_type(), cat(p_s(), p_default_decl())))) };
    let f_r1 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(a@), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))), r@),
        { w_cat(s, k, &f_a, &f_r2, Ghost(lit(a@)), Ghost(cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))))) };
    let f_for = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, att_def_for(a@), r@),
        {
            w_cat(
                s,
                k,
                &w_s,
                &f_r1,
                Ghost(p_s()),
                Ghost(cat(lit(a@), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))))),
            )
        };
    let f_m = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, minus(p_att_def(), att_def_for(a@)), r@),
        { w_minus(s, k, &w_att_def, &f_for, Ghost(p_att_def()), Ghost(att_def_for(a@))) };
    let f_sm = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(minus(p_att_def(), att_def_for(a@))), r@),
        { w_star(s, k, &f_m, Ghost(minus(p_att_def(), att_def_for(a@)))) };
    let f_pre = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, pre_l(n@, a@), r@),
        {
            w_cat4(
                s,
                k,
                &f_kw,
                &w_s,
                &f_n,
                &f_sm,
                Ghost(lit(str("<!ATTLIST"))),
                Ghost(p_s()),
                Ghost(lit(n@)),
                Ghost(star(minus(p_att_def(), att_def_for(a@)))),
            )
        };
    let gt: &[u32] = &[0x3E];
    proof {
        reveal_strlit(">");
        assert(gt@ =~= str(">"));
    }
    let f_close = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(opt(p_s()), lit(str(">"))), r@),
        {
            let f_gt = |s2: &[u32], k2: usize| -> (r2: Ends)
                requires
                    k2 <= s2@.len() < usize::MAX,
                ensures
                    r2.wf(),
                    is_ends(s2@, k2 as int, lit(str(">")), r2@),
                { w_lit(s2, k2, gt) };
            w_cat(s, k, &w_opt_s, &f_gt, Ghost(opt(p_s())), Ghost(lit(str(">"))))
        };
    let f_sd = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, star(p_att_def()), r@),
        { w_star(s, k, &w_att_def, Ghost(p_att_def())) };
    let f_tail = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, tail_l(), r@),
        { w_cat(s, k, &f_sd, &f_close, Ghost(star(p_att_def())), Ghost(cat(opt(p_s()), lit(str(">"))))) };
    let f_ft = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(att_def_for(a@), tail_l()), r@),
        { w_cat(s, k, &f_for, &f_tail, Ghost(att_def_for(a@)), Ghost(tail_l())) };
    let len = d.len();
    // Where the binding definition starts, then where it ends.
    let p = match find_cat_split(d, 0, len, &f_pre, &f_ft, Ghost(pre_l(n@, a@)), Ghost(cat(att_def_for(a@), tail_l()))) {
        Some(p) => p,
        None => {
            proof {
                assert(d@.subrange(0, len as int) =~= d@);
            }
            return None;
        },
    };
    let e = match find_cat_split(d, p, len, &f_for, &f_tail, Ghost(att_def_for(a@)), Ghost(tail_l())) {
        Some(e) => e,
        None => {
            return None;
        },
    };
    Some((p, e))
}

/// Executable: the type the [52] `AttlistDecl` `d` gives the attribute `a` of the element type
/// `n` (`attlist_binds`), if it gives one; it is the only one.
pub fn attlist_binds_of(d: &[u32], n: &[u32], a: &[u32]) -> (res: Option<Vec<u32>>)
    ensures
        forall|t: Seq<u32>| #[trigger] attlist_binds(d@, n@, a@, t) <==> (res.is_some() && t == res.unwrap()@),
{
    let (p, e) = match binding_def_of(d, n, a) {
        Some(pe) => pe,
        None => {
            proof {
                assert forall|t: Seq<u32>| !#[trigger] attlist_binds(d@, n@, a@, t) by {
                    if attlist_binds(d@, n@, a@, t) {
                        let (p0, e0) = lemma_binds_positions(d@, n@, a@, t);
                        let len = d@.len() as int;
                        lemma_cat_in(att_def_for(a@), tail_l(), d@, p0, e0, len);
                        lemma_cat_in(pre_l(n@, a@), cat(att_def_for(a@), tail_l()), d@, 0, p0, len);
                        assert(d@.subrange(0, len) =~= d@);
                    }
                }
            }
            return None;
        },
    };
    len_below_max(d);
    let f_a = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, lit(a@), r@),
        { w_lit(s, k, a) };
    let f_sdd = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), p_default_decl()), r@),
        { w_cat(s, k, &w_s, &w_default_decl, Ghost(p_s()), Ghost(p_default_decl())) };
    let f_r3 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_att_type(), cat(p_s(), p_default_decl())), r@),
        { w_cat(s, k, &w_att_type, &f_sdd, Ghost(p_att_type()), Ghost(cat(p_s(), p_default_decl()))) };
    let f_r2 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))), r@),
        { w_cat(s, k, &w_s, &f_r3, Ghost(p_s()), Ghost(cat(p_att_type(), cat(p_s(), p_default_decl())))) };
    let f_r1 = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, cat(lit(a@), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))), r@),
        { w_cat(s, k, &f_a, &f_r2, Ghost(lit(a@)), Ghost(cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))))) };
    // The type in the definition `d[p..e]`: `S a S AttType S DefaultDecl`.
    let ghost r1 = cat(lit(a@), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))));
    let q1 = match find_cat_split(d, p, e, &w_s, &f_r1, Ghost(p_s()), Ghost(r1)) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let q2 = match find_cat_split(
        d,
        q1,
        e,
        &f_a,
        &f_r2,
        Ghost(lit(a@)),
        Ghost(cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))),
    ) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let q3 = match find_cat_split(d, q2, e, &w_s, &f_r3, Ghost(p_s()), Ghost(cat(p_att_type(), cat(p_s(), p_default_decl())))) {
        Some(q) => q,
        None => {
            return None;
        },
    };
    let r = match find_cat_split(d, q3, e, &w_att_type, &f_sdd, Ghost(p_att_type()), Ghost(cat(p_s(), p_default_decl()))) {
        Some(r) => r,
        None => {
            return None;
        },
    };
    let t = copy_slice(slice_subrange(d, q3, r));
    proof {
        let sdd = cat(p_s(), p_default_decl());
        lemma_cat_in(lit(t@), sdd, d@, q3 as int, r as int, e as int);
        lemma_cat_in(p_s(), cat(lit(t@), sdd), d@, q2 as int, q3 as int, e as int);
        lemma_cat_in(lit(a@), cat(p_s(), cat(lit(t@), sdd)), d@, q1 as int, q2 as int, e as int);
        lemma_cat_in(p_s(), cat(lit(a@), cat(p_s(), cat(lit(t@), sdd))), d@, p as int, q1 as int, e as int);
        lemma_binds_split(d@, n@, a@, t@, p as int, e as int);
        assert forall|t2: Seq<u32>| #[trigger] attlist_binds(d@, n@, a@, t2) implies t2 == t@ by {
            lemma_attlist_binds_unique(d@, n@, a@, t2, t@);
        }
    }
    Some(t)
}

/// `att_type_of` when the `k`th declaration read is the first to declare the attribute.
proof fn lemma_type_first(sa: bool, x: Seq<u32>, n: Seq<u32>, a: Seq<u32>, k: int, t: Seq<u32>)
    requires
        0 <= k < dtd_roots(sa, x).len(),
        attlist_binds(dtd_roots(sa, x)[k].3, n, a, t),
        forall|k2: int| 0 <= k2 < k ==> !#[trigger] attlist_declares(dtd_roots(sa, x)[k2].3, n, a),
    ensures
        forall|t2: Seq<u32>| #[trigger] att_type_of(sa, x, n, a, t2) <==> t2 == t,
{
    hide(dtd_roots);
    hide(attlist_binds);
    let rs = dtd_roots(sa, x);
    assert(attlist_declares(rs[k].3, n, a));
    assert forall|t2: Seq<u32>| #[trigger] att_type_of(sa, x, n, a, t2) <==> t2 == t by {
        if att_type_of(sa, x, n, a, t2) {
            let k3 = choose|k3: int|
                0 <= k3 < rs.len() && #[trigger] attlist_binds(rs[k3].3, n, a, t2) && forall|k2: int|
                    0 <= k2 < k3 ==> !#[trigger] attlist_declares(rs[k2].3, n, a);
            if k3 < k {
                assert(attlist_declares(rs[k3].3, n, a));
            }
            if k3 > k {
                assert(!attlist_declares(rs[k].3, n, a));
            }
            lemma_attlist_binds_unique(rs[k].3, n, a, t2, t);
        }
    }
}

/// `att_type_of` when no declaration read declares the attribute.
proof fn lemma_type_none(sa: bool, x: Seq<u32>, n: Seq<u32>, a: Seq<u32>)
    requires
        forall|k2: int| 0 <= k2 < dtd_roots(sa, x).len() ==> !#[trigger] attlist_declares(dtd_roots(sa, x)[k2].3, n, a),
    ensures
        forall|t2: Seq<u32>| #[trigger] att_type_of(sa, x, n, a, t2) <==> t2 == str("CDATA"),
{
    hide(dtd_roots);
    hide(attlist_binds);
}

/// Executable: the declared type of the attribute `a` of the element type `n`, read with the
/// declarations of the internal subset `x` as read (`att_type_of`): the only one.
///
/// A lookup, not a check: when the DTD cannot be read, `dtd_roots` has no declarations and the
/// type is `CDATA`, as for an attribute that is not declared. Call it only on a document that
/// passes the checks before the tree, within budget (decision 0012, point 7).
pub fn att_type_in(sa: bool, x: &[u32], n: &[u32], a: &[u32]) -> (r: Vec<u32>)
    ensures
        forall|t: Seq<u32>| #[trigger] att_type_of(sa, x@, n@, a@, t) <==> t == r@,
{
    hide(dtd_roots);
    hide(crate::params::dtd_read);
    let (_rx, roots, _o) = dtd_roots_x(sa, x);
    let ghost rs = dtd_roots(sa, x@);
    assert(roots@.len() == rs.len() && forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i].3 == roots@[i].3@) by {
        match _rx {
            ReadX::Ok(o, _) => {
                assert forall|i: int| 0 <= i < rs.len() implies #[trigger] rs[i].3 == roots@[i].3@ by {
                    assert(roots@[i].0 <= o@.len());
                }
            },
            _ => {},
        }
    }
    att_type_of_roots(Ghost(sa), Ghost(x@), roots.as_slice(), n, a)
}

/// Executable: `att_type_in` with the roots of the DTD as read, `roots`, read once by the caller
/// for every lookup.
pub fn att_type_of_roots(Ghost(sa): Ghost<bool>, Ghost(x): Ghost<Seq<u32>>, roots: &[RootX], n: &[u32], a: &[u32]) -> (r: Vec<u32>)
    requires
        roots@.len() == dtd_roots(sa, x).len(),
        forall|i: int| 0 <= i < roots@.len() ==> #[trigger] dtd_roots(sa, x)[i].3 == roots@[i].3@,
    ensures
        forall|t: Seq<u32>| #[trigger] att_type_of(sa, x, n@, a@, t) <==> t == r@,
{
    hide(dtd_roots);
    hide(attlist_binds);
    hide(crate::params::dtd_read);
    hide(att_type_of);
    let ghost rs = dtd_roots(sa, x);
    let mut k: usize = 0;
    while k < roots.len()
        invariant
            k <= roots@.len(),
            rs == dtd_roots(sa, x),
            roots@.len() == rs.len(),
            forall|i: int| 0 <= i < rs.len() ==> #[trigger] rs[i].3 == roots@[i].3@,
            forall|k2: int| 0 <= k2 < k ==> !#[trigger] attlist_declares(rs[k2].3, n@, a@),
        decreases roots@.len() - k,
    {
        let res = attlist_binds_of(&roots[k].3, n, a);
        proof {
            assert(rs[k as int].3 == roots@[k as int].3@);
        }
        if let Some(t) = res {
            proof {
                lemma_type_first(sa, x, n@, a@, k as int, t@);
            }
            return t;
        }
        proof {
            assert(!attlist_declares(rs[k as int].3, n@, a@));
        }
        k += 1;
    }
    let cdata = vec![0x43u32, 0x44, 0x41, 0x54, 0x41];
    proof {
        reveal_strlit("CDATA");
        assert(cdata@ =~= str("CDATA"));
        lemma_type_none(sa, x, n@, a@);
    }
    cdata
}

/// A definition named `a` is an [53] `AttDef`.
pub proof fn lemma_for_is_def(x: Seq<u32>, a: Seq<u32>, p: int, e: int)
    requires
        0 <= p <= e <= x.len(),
        att_def_for(a)(x.subrange(p, e)),
        p_name_grammar()(a),
    ensures
        p_att_def()(x.subrange(p, e)),
{
    let r3 = cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())));
    let s1 = lemma_mid(p_s(), cat(lit(a), r3), x, p, e);
    let s2 = lemma_mid(lit(a), r3, x, s1, e);
    lemma_cat_in(p_name_grammar(), r3, x, s1, s2, e);
    lemma_cat_in(p_s(), cat(p_name_grammar(), r3), x, p, s1, e);
}

/// A binding definition of `a` in an `AttlistDecl` for `n`, in the terms of `pre_l` and
/// `tail_l`, is at one place.
#[verifier::spinoff_prover]
pub proof fn lemma_pos_unique(d: Seq<u32>, n: Seq<u32>, a: Seq<u32>, p1: int, e1: int, p2: int, e2: int)
    requires
        p_name_grammar()(n),
        p_name_grammar()(a),
        0 <= p1 <= e1 <= d.len(),
        0 <= p2 <= e2 <= d.len(),
        pre_l(n, a)(d.subrange(0, p1)),
        pre_l(n, a)(d.subrange(0, p2)),
        att_def_for(a)(d.subrange(p1, e1)),
        att_def_for(a)(d.subrange(p2, e2)),
        tail_l()(d.subrange(e1, d.len() as int)),
        tail_l()(d.subrange(e2, d.len() as int)),
    ensures
        p1 == p2,
        e1 == e2,
{
    hide(p_att_def);
    hide(att_def_for);
    lemma_for_is_def(d, a, p1, e1);
    lemma_for_is_def(d, a, p2, e2);
    reveal_strlit("<!ATTLIST");
    let len = d.len() as int;
    let m = minus(p_att_def(), att_def_for(a));
    let kw = lit(str("<!ATTLIST"));
    let a1 = lemma_mid(kw, cat(p_s(), cat(lit(n), star(m))), d, 0, p1);
    let b1 = lemma_mid(p_s(), cat(lit(n), star(m)), d, a1, p1);
    let c1 = lemma_mid(lit(n), star(m), d, b1, p1);
    let a2 = lemma_mid(kw, cat(p_s(), cat(lit(n), star(m))), d, 0, p2);
    let b2 = lemma_mid(p_s(), cat(lit(n), star(m)), d, a2, p2);
    let c2 = lemma_mid(lit(n), star(m), d, b2, p2);
    assert(d.subrange(0, a1).len() == 9 && d.subrange(0, a2).len() == 9);
    assert(d.subrange(b1, c1).len() == n.len() && d.subrange(b2, c2).len() == n.len());
    lemma_name_not_space(d, b1, n);
    lemma_name_not_space(d, b2, n);
    lemma_s_max(d, 9, b1, b2);
    let f = sp_gt_start();
    lemma_att_def_det(f);
    lemma_firsts_basic();
    lemma_close_det(crate::interp::unique::anything());
    lemma_firsts_star_cat(p_att_def(), cat(opt(p_s()), lit(str(">"))), space(), sp_gt_c(), sp_gt_c());
    assert(d.subrange(e1, len)[0] == d[e1]);
    assert(d.subrange(e2, len)[0] == d[e2]);
    assert(firsts(p_att_def(), space()));
    assert(d.subrange(p1, e1).len() > 0 && d.subrange(p2, e2).len() > 0);
    lemma_att_walk(d, a, c1, p1, e1, p2, e2);
    lemma_starts(f, d, e1, e1 + 1);
    lemma_starts(f, d, e2, e2 + 1);
    lemma_det2(p_att_def(), p_att_def(), f, d, p1, e1, e2);
}

} // verus!
