//! The references of a string, by a scanning machine (decision 0006, step 3).
//!
//! The spec gives the references of a string as the trace of a traced grammar
//! (`expansion::element_refs`, `rt_refs`). Here a left-to-right machine over characters,
//! `scan`, computes them, and each traced production is proven to agree with it: every trace
//! of a string is the machine's output from the production's start state to its end state.
//! So the trace is unique, and executable.
//!
//! The machine's states follow the markup: content, a tag, an attribute value, a reference
//! being read, and the comment, PI and CDATA sections, which it skips to their first end
//! delimiter. Only a reference emits, when its `;` is read. The machine has a flag, `cr`
//! (decision 0010). Without it, an `EntityRef` emits its context and name, and a `CharRef`
//! (whose name starts with `#`) nothing: this gives `element_refs` and `rt_refs`. With it, a
//! `CharRef` emits `(false, the CharRef)`, and an `EntityRef` nothing: this gives
//! `element_char_refs` and `rt_char_refs`. Each proof about the traced productions is stated for
//! both values of the flag, with the leaves `cleaf(cr)` and `eleaf(cr, in_att)`.
//!
//! The machine reads any string, but it is only meaningful on strings in the grammar: it does
//! not check names, so from content it emits a "name" for `&!;`. The executable entry points,
//! `element_refs_of`, `rt_refs_of`, `element_char_refs_of` and `rt_char_refs_of`, check the
//! grammar first.

#[cfg(verus_only)]
use crate::attlist::{
    enumeration_more, notation_type_more, p_att_def, p_att_type, p_attlist_decl, p_default_decl,
    p_enumerated_type, p_enumeration, p_notation_type, p_string_type, p_tokenized_type,
};
#[cfg(verus_only)]
use crate::cdata::{any_char, p_cd_sect, p_cdata};
#[cfg(verus_only)]
use crate::chardata::{not_lt_amp, p_char_data};
#[cfg(verus_only)]
use crate::comment::{char_not_dash, comment_piece, p_comment};
#[cfg(verus_only)]
use crate::common::{att_value_char_dquote, att_value_char_squote, p_s, space};
#[cfg(verus_only)]
use crate::common::{p_att_value, p_nmtoken};
#[cfg(verus_only)]
use crate::element::{
    content_with, element_at, element_with, p_attribute, p_content, p_element, p_empty_elem_tag,
    p_etag, p_stag,
};
#[cfg(verus_only)]
use crate::expansion::{
    att_def_t, att_text_char, att_text_t, att_value_t, attlist_decl_t, attlist_default_refs,
    attribute_t, char_leaf, content_t, content_t_with, default_decl_t, element_char_refs,
    element_refs, element_t, element_t_at, element_t_with, empty_elem_tag_t, entity_ref_quiet,
    name_leaf, nothing, ref_name, reference_t, rt_char_refs, rt_refs, stag_t,
};
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::attlist::is_attlist_decl;
use crate::interp::chars::is_char;
#[cfg(verus_only)]
use crate::interp::depth::*;
use crate::interp::element::{is_content, is_element};
#[cfg(verus_only)]
use crate::interp::ends::is_ends;
use crate::interp::references::w_reference;
#[cfg(verus_only)]
use crate::interp::references::{lemma_reference_shape, ref_shape};
use crate::interp::wends::{Ends, len_below_max, w_alt, w_class, w_star};
#[cfg(verus_only)]
use crate::names::{name_char, name_start_char, p_name_char, p_name_grammar, p_name_start_char};
#[cfg(verus_only)]
use crate::pi::{p_pi, p_pi_target, pi_content};
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref, p_reference};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Where a reference returns to when its `;` is read.
pub enum Ret {
    Content,
    Adq,
    Asq,
    Atx,
}

/// The states of the machine.
pub enum Sc {
    /// Content: character data and markup.
    Content,
    /// After `<` in content.
    Lt,
    /// After `<!`.
    Bang,
    /// After `<!-`.
    BangDash,
    /// Inside a comment, after `k` dashes (at most 2).
    Com(nat),
    /// After `<![` and `i` characters of `CDATA[`.
    Cdo(nat),
    /// Inside a CDATA section, after `k` `]`s (at most 2).
    Cd(nat),
    /// Inside a PI, after a `?` (`k == 1`) or not.
    Pi(nat),
    /// Inside an end tag.
    ETag,
    /// Inside a start or empty-element tag.
    Tag,
    /// Inside a double-quoted attribute value.
    Adq,
    /// Inside a single-quoted attribute value.
    Asq,
    /// Inside the replacement text of an entity referenced in an attribute value.
    Atx,
    /// Reading a reference, with what follows its `&` so far.
    Rf(Ret, Seq<u32>),
}

/// A reference in a trace: in an attribute value or not, and its name.
pub type RefT = (bool, Seq<u32>);

/// The state a reference returns to.
pub open spec fn ret_state(r: Ret) -> Sc {
    match r {
        Ret::Content => Sc::Content,
        Ret::Adq => Sc::Adq,
        Ret::Asq => Sc::Asq,
        Ret::Atx => Sc::Atx,
    }
}

/// A reference returning to `r` is in an attribute value.
pub open spec fn ret_att(r: Ret) -> bool {
    !(r is Content)
}

/// What a reference returning to `r` emits when its `;` is read, `b` being what follows its
/// `&`. Without `cr`, an `EntityRef` (whose name does not start with `#`) emits its context and
/// name, and a `CharRef` nothing. With `cr`, a `CharRef` emits `(false, the CharRef)`, and an
/// `EntityRef` nothing.
pub open spec fn rf_emits(cr: bool, r: Ret, b: Seq<u32>) -> Seq<RefT> {
    if b.len() == 0 {
        Seq::empty()
    } else if cr {
        if b[0] == 0x23 {
            seq![(false, seq![0x26u32] + b + seq![0x3Bu32])]
        } else {
            Seq::empty()
        }
    } else if b[0] != 0x23 {
        seq![(ret_att(r), b)]
    } else {
        Seq::empty()
    }
}

/// One step of the machine. With `cr`, it emits the `CharRef`s instead of the `EntityRef`s
/// (decision 0010).
pub open spec fn step(cr: bool, q: Sc, c: u32) -> (Sc, Seq<RefT>) {
    let none = Seq::<RefT>::empty();
    match q {
        Sc::Content => (
            if c == 0x3C {
                Sc::Lt
            } else if c == 0x26 {
                Sc::Rf(Ret::Content, Seq::empty())
            } else {
                Sc::Content
            },
            none,
        ),
        Sc::Lt => (
            if c == 0x21 {
                Sc::Bang
            } else if c == 0x3F {
                Sc::Pi(0)
            } else if c == 0x2F {
                Sc::ETag
            } else {
                Sc::Tag
            },
            none,
        ),
        Sc::Bang => (
            if c == 0x2D {
                Sc::BangDash
            } else if c == 0x5B {
                Sc::Cdo(0)
            } else {
                Sc::Content
            },
            none,
        ),
        Sc::BangDash => (Sc::Com(0), none),
        Sc::Com(k) => (
            if c == 0x2D {
                Sc::Com(if k >= 2 {
                    2
                } else {
                    k + 1
                })
            } else if c == 0x3E && k >= 2 {
                Sc::Content
            } else {
                Sc::Com(0)
            },
            none,
        ),
        Sc::Cdo(i) => (
            if i >= 5 {
                Sc::Cd(0)
            } else {
                Sc::Cdo(i + 1)
            },
            none,
        ),
        Sc::Cd(k) => (
            if c == 0x5D {
                Sc::Cd(if k >= 2 {
                    2
                } else {
                    k + 1
                })
            } else if c == 0x3E && k >= 2 {
                Sc::Content
            } else {
                Sc::Cd(0)
            },
            none,
        ),
        Sc::Pi(k) => (
            if c == 0x3F {
                Sc::Pi(1)
            } else if c == 0x3E && k >= 1 {
                Sc::Content
            } else {
                Sc::Pi(0)
            },
            none,
        ),
        Sc::ETag => (
            if c == 0x3E {
                Sc::Content
            } else {
                Sc::ETag
            },
            none,
        ),
        Sc::Tag => (
            if c == 0x22 {
                Sc::Adq
            } else if c == 0x27 {
                Sc::Asq
            } else if c == 0x3E {
                Sc::Content
            } else {
                Sc::Tag
            },
            none,
        ),
        Sc::Adq => (
            if c == 0x22 {
                Sc::Tag
            } else if c == 0x26 {
                Sc::Rf(Ret::Adq, Seq::empty())
            } else {
                Sc::Adq
            },
            none,
        ),
        Sc::Asq => (
            if c == 0x27 {
                Sc::Tag
            } else if c == 0x26 {
                Sc::Rf(Ret::Asq, Seq::empty())
            } else {
                Sc::Asq
            },
            none,
        ),
        Sc::Atx => (
            if c == 0x26 {
                Sc::Rf(Ret::Atx, Seq::empty())
            } else {
                Sc::Atx
            },
            none,
        ),
        Sc::Rf(r, b) => if c == 0x3B {
            (ret_state(r), rf_emits(cr, r, b))
        } else {
            (Sc::Rf(r, b.push(c)), none)
        },
    }
}

/// The machine run over `s` from `q`: its end state and what it emitted.
pub open spec fn scan(cr: bool, q: Sc, s: Seq<u32>) -> (Sc, Seq<RefT>)
    decreases s.len(),
{
    if s.len() == 0 {
        (q, Seq::empty())
    } else {
        let p = scan(cr, q, s.drop_last());
        let st = step(cr, p.0, s.last());
        (st.0, p.1 + st.1)
    }
}

/// Running over `a + b` is running over `a`, then over `b`.
pub proof fn lemma_scan_concat(cr: bool, q: Sc, a: Seq<u32>, b: Seq<u32>)
    ensures
        scan(cr, q, a + b) == (scan(cr, scan(cr, q, a).0, b).0, scan(cr, q, a).1 + scan(cr, scan(cr, q, a).0, b).1),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(scan(cr, q, a).1 + Seq::<RefT>::empty() =~= scan(cr, q, a).1);
    } else {
        lemma_scan_concat(cr, q, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let pa = scan(cr, q, a);
        let pb = scan(cr, pa.0, b.drop_last());
        let st = step(cr, pb.0, b.last());
        assert(pa.1 + pb.1 + st.1 =~= pa.1 + (pb.1 + st.1));
    }
}

/// Running over one character is one step.
pub proof fn lemma_scan_one(cr: bool, q: Sc, c: u32)
    ensures
        scan(cr, q, seq![c]) == step(cr, q, c),
{
    let s = seq![c];
    assert(s.drop_last() =~= Seq::<u32>::empty());
    assert(s.last() == c);
    assert(scan(cr, q, s.drop_last()) == (q, Seq::<RefT>::empty()));
    assert(Seq::<RefT>::empty() + step(cr, q, c).1 =~= step(cr, q, c).1);
    assert(scan(cr, q, s).0 == step(cr, q, c).0);
    assert(scan(cr, q, s).1 == step(cr, q, c).1);
}

/// Running over `c` then `s`.
pub proof fn lemma_scan_cons(cr: bool, q: Sc, c: u32, s: Seq<u32>)
    ensures
        scan(cr, q, seq![c] + s) == (scan(cr, step(cr, q, c).0, s).0, step(cr, q, c).1 + scan(cr, step(cr, q, c).0, s).1),
{
    lemma_scan_concat(cr, q, seq![c], s);
    lemma_scan_one(cr, q, c);
}

// --- Agreement with the grammar ---------------------------------------------------------------

/// Every trace of a string in `tr` is the machine's output from `q1`, which ends in `q2`.
pub open spec fn tcons(cr: bool, tr: Traced<RefT>, q1: Sc, q2: Sc) -> bool {
    forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] tr(s, o) ==> scan(cr, q1, s) == (q2, o) && items_ok(cr, o)
}

/// With `cr`, every item of the trace `o` is a [66] `CharRef`.
pub open spec fn items_ok(cr: bool, o: Seq<RefT>) -> bool {
    cr ==> forall|k: int| 0 <= k < o.len() ==> p_char_ref()(#[trigger] o[k].1)
}

/// `items_ok` of a concatenation.
proof fn lemma_items_ok_add(cr: bool, a: Seq<RefT>, b: Seq<RefT>)
    requires
        items_ok(cr, a),
        items_ok(cr, b),
    ensures
        items_ok(cr, a + b),
{
    if cr {
        assert forall|k: int| 0 <= k < (a + b).len() implies p_char_ref()(#[trigger] (a + b)[k].1) by {
            if k < a.len() {
                assert((a + b)[k] == a[k]);
            } else {
                assert((a + b)[k] == b[k - a.len()]);
            }
        }
    }
}

/// Every string in `l` takes the machine from `q1` to `q2`, emitting nothing.
pub open spec fn lcons(cr: bool, l: Lang, q1: Sc, q2: Sc) -> bool {
    forall|s: Seq<u32>| #[trigger] l(s) ==> scan(cr, q1, s) == (q2, Seq::<RefT>::empty())
}

/// A leaf that emits nothing agrees when its language does.
pub proof fn lemma_tcons_lang(cr: bool, l: Lang, q1: Sc, q2: Sc)
    requires
        lcons(cr, l, q1, q2),
    ensures
        tcons(cr, t_lang(l, nothing::<RefT>()), q1, q2),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] t_lang(l, nothing::<RefT>())(s, o) implies scan(cr, q1, s) == (q2, o) && items_ok(cr, o) by {
        assert(o == Seq::<RefT>::empty());
    }
}

pub proof fn lemma_tcons_cat(cr: bool, a: Traced<RefT>, b: Traced<RefT>, q1: Sc, qm: Sc, q2: Sc)
    requires
        tcons(cr, a, q1, qm),
        tcons(cr, b, qm, q2),
    ensures
        tcons(cr, t_cat(a, b), q1, q2),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] t_cat(a, b)(s, o) implies scan(cr, q1, s) == (q2, o) && items_ok(cr, o) by {
        let (i, j) = choose|i: int, j: int|
            0 <= i <= s.len() && 0 <= j <= o.len() && a(s.subrange(0, i), o.subrange(0, j)) && b(
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        lemma_scan_concat(cr, q1, s.subrange(0, i), s.subrange(i, s.len() as int));
        assert(s.subrange(0, i) + s.subrange(i, s.len() as int) =~= s);
        assert(o.subrange(0, j) + o.subrange(j, o.len() as int) =~= o);
        lemma_items_ok_add(cr, o.subrange(0, j), o.subrange(j, o.len() as int));
    }
}

pub proof fn lemma_tcons_alt(cr: bool, a: Traced<RefT>, b: Traced<RefT>, q1: Sc, q2: Sc)
    requires
        tcons(cr, a, q1, q2),
        tcons(cr, b, q1, q2),
    ensures
        tcons(cr, t_alt(a, b), q1, q2),
{
}

pub proof fn lemma_tcons_opt(cr: bool, a: Traced<RefT>, q: Sc)
    requires
        tcons(cr, a, q, q),
    ensures
        tcons(cr, t_opt(a), q, q),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] t_opt(a)(s, o) implies scan(cr, q, s) == (q, o) && items_ok(cr, o) by {
        if s.len() == 0 && o.len() == 0 {
            assert(o =~= Seq::<RefT>::empty());
        } else {
            assert(a(s, o));
        }
    }
}

proof fn lemma_in_t_star_scan(cr: bool, a: Traced<RefT>, q: Sc, s: Seq<u32>, o: Seq<RefT>)
    requires
        tcons(cr, a, q, q),
        in_t_star(a, s, o),
    ensures
        scan(cr, q, s) == (q, o),
        items_ok(cr, o),
    decreases s.len(),
{
    if s.len() > 0 {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] a(s.subrange(0, i), o.subrange(0, j))
                && in_t_star(a, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        lemma_in_t_star_scan(cr, a, q, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
        lemma_scan_concat(cr, q, s.subrange(0, i), s.subrange(i, s.len() as int));
        assert(s.subrange(0, i) + s.subrange(i, s.len() as int) =~= s);
        assert(o.subrange(0, j) + o.subrange(j, o.len() as int) =~= o);
        lemma_items_ok_add(cr, o.subrange(0, j), o.subrange(j, o.len() as int));
    }
}

pub proof fn lemma_tcons_star(cr: bool, a: Traced<RefT>, q: Sc)
    requires
        tcons(cr, a, q, q),
    ensures
        tcons(cr, t_star(a), q, q),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] t_star(a)(s, o) implies scan(cr, q, s) == (q, o) && items_ok(cr, o) by {
        lemma_in_t_star_scan(cr, a, q, s, o);
    }
}

pub proof fn lemma_lcons_cat(cr: bool, a: Lang, b: Lang, q1: Sc, qm: Sc, q2: Sc)
    requires
        lcons(cr, a, q1, qm),
        lcons(cr, b, qm, q2),
    ensures
        lcons(cr, cat(a, b), q1, q2),
{
    assert forall|s: Seq<u32>| #[trigger] cat(a, b)(s) implies scan(cr, q1, s) == (q2, Seq::<RefT>::empty()) by {
        let i = choose|i: int| 0 <= i <= s.len() && a(s.subrange(0, i)) && b(s.subrange(i, s.len() as int));
        lemma_scan_concat(cr, q1, s.subrange(0, i), s.subrange(i, s.len() as int));
        assert(s.subrange(0, i) + s.subrange(i, s.len() as int) =~= s);
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

pub proof fn lemma_lcons_alt(cr: bool, a: Lang, b: Lang, q1: Sc, q2: Sc)
    requires
        lcons(cr, a, q1, q2),
        lcons(cr, b, q1, q2),
    ensures
        lcons(cr, alt(a, b), q1, q2),
{
}

pub proof fn lemma_lcons_opt(cr: bool, a: Lang, q: Sc)
    requires
        lcons(cr, a, q, q),
    ensures
        lcons(cr, opt(a), q, q),
{
}

pub proof fn lemma_lcons_minus(cr: bool, a: Lang, b: Lang, q1: Sc, q2: Sc)
    requires
        lcons(cr, a, q1, q2),
    ensures
        lcons(cr, minus(a, b), q1, q2),
{
}

proof fn lemma_in_star_scan(cr: bool, a: Lang, q: Sc, s: Seq<u32>)
    requires
        lcons(cr, a, q, q),
        in_star(a, s),
    ensures
        scan(cr, q, s) == (q, Seq::<RefT>::empty()),
    decreases s.len(),
{
    if s.len() > 0 {
        let i = choose|i: int| 1 <= i <= s.len() && #[trigger] a(s.subrange(0, i)) && in_star(a, s.subrange(i, s.len() as int));
        lemma_in_star_scan(cr, a, q, s.subrange(i, s.len() as int));
        lemma_scan_concat(cr, q, s.subrange(0, i), s.subrange(i, s.len() as int));
        assert(s.subrange(0, i) + s.subrange(i, s.len() as int) =~= s);
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

pub proof fn lemma_lcons_star(cr: bool, a: Lang, q: Sc)
    requires
        lcons(cr, a, q, q),
    ensures
        lcons(cr, star(a), q, q),
{
    assert forall|s: Seq<u32>| #[trigger] star(a)(s) implies scan(cr, q, s) == (q, Seq::<RefT>::empty()) by {
        lemma_in_star_scan(cr, a, q, s);
    }
}

pub proof fn lemma_lcons_plus(cr: bool, a: Lang, q: Sc)
    requires
        lcons(cr, a, q, q),
    ensures
        lcons(cr, plus(a), q, q),
{
    lemma_lcons_star(cr, a, q);
    lemma_lcons_cat(cr, a, star(a), q, q, q);
}

/// A class agrees when each of its characters steps from `q1` to `q2`, emitting nothing.
pub proof fn lemma_lcons_class(cr: bool, p: spec_fn(u32) -> bool, q1: Sc, q2: Sc)
    requires
        forall|c: u32| #[trigger] p(c) ==> step(cr, q1, c) == (q2, Seq::<RefT>::empty()),
    ensures
        lcons(cr, class(p), q1, q2),
{
    assert forall|s: Seq<u32>| #[trigger] class(p)(s) implies scan(cr, q1, s) == (q2, Seq::<RefT>::empty()) by {
        assert(s =~= seq![s[0]]);
        lemma_scan_one(cr, q1, s[0]);
    }
}


// --- Leaves ------------------------------------------------------------------------------------

/// A step that emits nothing.
pub open spec fn quiet(cr: bool, q: Sc, c: u32, q2: Sc) -> bool {
    step(cr, q, c) == (q2, Seq::<RefT>::empty())
}

proof fn lemma_scan_quiet(cr: bool, q: Sc, c: u32, q2: Sc, s: Seq<u32>)
    requires
        quiet(cr, q, c, q2),
    ensures
        scan(cr, q, seq![c] + s) == scan(cr, q2, s),
{
    lemma_scan_cons(cr, q, c, s);
    assert(Seq::<RefT>::empty() + scan(cr, q2, s).1 =~= scan(cr, q2, s).1);
}

proof fn lemma_scan_empty(cr: bool, q: Sc)
    ensures
        scan(cr, q, Seq::<u32>::empty()) == (q, Seq::<RefT>::empty()),
{
}

/// A literal of one character.
proof fn lemma_lcons_lit1(cr: bool, c: u32, q1: Sc, q2: Sc)
    requires
        quiet(cr, q1, c, q2),
    ensures
        lcons(cr, lit(seq![c]), q1, q2),
{
    lemma_scan_one(cr, q1, c);
}

/// A literal of two characters.
proof fn lemma_lcons_lit2(cr: bool, c1: u32, c2: u32, q1: Sc, qm: Sc, q2: Sc)
    requires
        quiet(cr, q1, c1, qm),
        quiet(cr, qm, c2, q2),
    ensures
        lcons(cr, lit(seq![c1, c2]), q1, q2),
{
    lemma_scan_quiet(cr, q1, c1, qm, seq![c2]);
    lemma_scan_one(cr, qm, c2);
    assert(seq![c1] + seq![c2] =~= seq![c1, c2]);
}

/// A state the characters of a `Name` leave alone.
pub open spec fn name_inert(cr: bool, q: Sc) -> bool {
    forall|c: u32| p_name_char(c) ==> #[trigger] step(cr, q, c) == (q, Seq::<RefT>::empty())
}

proof fn lemma_lcons_name_chars(cr: bool, q: Sc)
    requires
        name_inert(cr, q),
    ensures
        lcons(cr, star(class(name_char())), q, q),
{
    lemma_lcons_class(cr, name_char(), q, q);
    lemma_lcons_star(cr, class(name_char()), q);
}

/// A `Name` after `<` starts a tag, and leaves a tag, an end tag and a PI as they are.
pub proof fn lemma_lcons_names(cr: bool)
    ensures
        lcons(cr, p_name_grammar(), Sc::Lt, Sc::Tag),
        lcons(cr, p_name_grammar(), Sc::Tag, Sc::Tag),
        lcons(cr, p_name_grammar(), Sc::ETag, Sc::ETag),
        lcons(cr, p_name_grammar(), Sc::Pi(0), Sc::Pi(0)),
{
    assert(name_inert(cr, Sc::Tag));
    assert(name_inert(cr, Sc::ETag));
    assert(name_inert(cr, Sc::Pi(0)));
    lemma_lcons_name_chars(cr, Sc::Tag);
    lemma_lcons_name_chars(cr, Sc::ETag);
    lemma_lcons_name_chars(cr, Sc::Pi(0));
    assert forall|c: u32| #[trigger] name_start_char()(c) implies step(cr, Sc::Lt, c) == (Sc::Tag, Seq::<RefT>::empty()) by {}
    lemma_lcons_class(cr, name_start_char(), Sc::Lt, Sc::Tag);
    lemma_lcons_class(cr, name_start_char(), Sc::Tag, Sc::Tag);
    lemma_lcons_class(cr, name_start_char(), Sc::ETag, Sc::ETag);
    lemma_lcons_class(cr, name_start_char(), Sc::Pi(0), Sc::Pi(0));
    lemma_lcons_cat(cr, class(name_start_char()), star(class(name_char())), Sc::Lt, Sc::Tag, Sc::Tag);
    lemma_lcons_cat(cr, class(name_start_char()), star(class(name_char())), Sc::Tag, Sc::Tag, Sc::Tag);
    lemma_lcons_cat(cr, class(name_start_char()), star(class(name_char())), Sc::ETag, Sc::ETag, Sc::ETag);
    lemma_lcons_cat(cr, class(name_start_char()), star(class(name_char())), Sc::Pi(0), Sc::Pi(0), Sc::Pi(0));
}

/// White space leaves a tag, an end tag and a PI as they are.
pub proof fn lemma_lcons_s(cr: bool)
    ensures
        lcons(cr, p_s(), Sc::Tag, Sc::Tag),
        lcons(cr, p_s(), Sc::ETag, Sc::ETag),
        lcons(cr, p_s(), Sc::Pi(0), Sc::Pi(0)),
        lcons(cr, opt(p_s()), Sc::Tag, Sc::Tag),
        lcons(cr, opt(p_s()), Sc::ETag, Sc::ETag),
{
    lemma_lcons_class(cr, space(), Sc::Tag, Sc::Tag);
    lemma_lcons_class(cr, space(), Sc::ETag, Sc::ETag);
    lemma_lcons_class(cr, space(), Sc::Pi(0), Sc::Pi(0));
    lemma_lcons_plus(cr, class(space()), Sc::Tag);
    lemma_lcons_plus(cr, class(space()), Sc::ETag);
    lemma_lcons_plus(cr, class(space()), Sc::Pi(0));
    lemma_lcons_opt(cr, p_s(), Sc::Tag);
    lemma_lcons_opt(cr, p_s(), Sc::ETag);
}

/// [25] `Eq` leaves a tag as it is.
pub proof fn lemma_lcons_eq(cr: bool)
    ensures
        lcons(cr, p_eq(), Sc::Tag, Sc::Tag),
{
    lemma_lcons_s(cr);
    reveal_strlit("=");
    assert(str("=") =~= seq![0x3Du32]);
    lemma_lcons_lit1(cr, 0x3D, Sc::Tag, Sc::Tag);
    lemma_lcons_cat(cr, lit(str("=")), opt(p_s()), Sc::Tag, Sc::Tag, Sc::Tag);
    lemma_lcons_cat(cr, opt(p_s()), cat(lit(str("=")), opt(p_s())), Sc::Tag, Sc::Tag, Sc::Tag);
}

/// The one-character and two-character literals of tags and attribute values.
pub proof fn lemma_lcons_tag_lits(cr: bool)
    ensures
        lcons(cr, lit(str("<")), Sc::Content, Sc::Lt),
        lcons(cr, lit(str(">")), Sc::Tag, Sc::Content),
        lcons(cr, lit(str("/>")), Sc::Tag, Sc::Content),
        lcons(cr, lit(str("\"")), Sc::Tag, Sc::Adq),
        lcons(cr, lit(str("\"")), Sc::Adq, Sc::Tag),
        lcons(cr, lit(str("'")), Sc::Tag, Sc::Asq),
        lcons(cr, lit(str("'")), Sc::Asq, Sc::Tag),
        lcons(cr, lit(str("</")), Sc::Content, Sc::ETag),
        lcons(cr, lit(str(">")), Sc::ETag, Sc::Content),
{
    reveal_strlit("<");
    reveal_strlit(">");
    reveal_strlit("/>");
    reveal_strlit("\"");
    reveal_strlit("'");
    reveal_strlit("</");
    assert(str("<") =~= seq![0x3Cu32]);
    assert(str(">") =~= seq![0x3Eu32]);
    assert(str("/>") =~= seq![0x2Fu32, 0x3E]);
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    lemma_lcons_lit1(cr, 0x3C, Sc::Content, Sc::Lt);
    lemma_lcons_lit1(cr, 0x3E, Sc::Tag, Sc::Content);
    lemma_lcons_lit2(cr, 0x2F, 0x3E, Sc::Tag, Sc::Tag, Sc::Content);
    lemma_lcons_lit1(cr, 0x22, Sc::Tag, Sc::Adq);
    lemma_lcons_lit1(cr, 0x22, Sc::Adq, Sc::Tag);
    lemma_lcons_lit1(cr, 0x27, Sc::Tag, Sc::Asq);
    lemma_lcons_lit1(cr, 0x27, Sc::Asq, Sc::Tag);
    lemma_lcons_lit2(cr, 0x3C, 0x2F, Sc::Content, Sc::Lt, Sc::ETag);
    lemma_lcons_lit1(cr, 0x3E, Sc::ETag, Sc::Content);
}

/// Attribute-value characters, character data, and end tags.
pub proof fn lemma_lcons_text(cr: bool)
    ensures
        lcons(cr, class(att_value_char_dquote()), Sc::Adq, Sc::Adq),
        lcons(cr, class(att_value_char_squote()), Sc::Asq, Sc::Asq),
        lcons(cr, class(att_text_char()), Sc::Atx, Sc::Atx),
        lcons(cr, p_char_data(), Sc::Content, Sc::Content),
        lcons(cr, opt(p_char_data()), Sc::Content, Sc::Content),
        lcons(cr, p_etag(), Sc::Content, Sc::Content),
{
    lemma_lcons_class(cr, att_value_char_dquote(), Sc::Adq, Sc::Adq);
    lemma_lcons_class(cr, att_value_char_squote(), Sc::Asq, Sc::Asq);
    lemma_lcons_class(cr, att_text_char(), Sc::Atx, Sc::Atx);
    lemma_lcons_class(cr, not_lt_amp(), Sc::Content, Sc::Content);
    lemma_lcons_star(cr, class(not_lt_amp()), Sc::Content);
    lemma_lcons_minus(cr,
        star(class(not_lt_amp())),
        cat(star(class(not_lt_amp())), cat(lit(str("]]>")), star(class(not_lt_amp())))),
        Sc::Content,
        Sc::Content,
    );
    lemma_lcons_opt(cr, p_char_data(), Sc::Content);
    lemma_lcons_tag_lits(cr);
    lemma_lcons_names(cr);
    lemma_lcons_s(cr);
    lemma_lcons_cat(cr, opt(p_s()), lit(str(">")), Sc::ETag, Sc::ETag, Sc::Content);
    lemma_lcons_cat(cr, p_name_grammar(), cat(opt(p_s()), lit(str(">"))), Sc::ETag, Sc::ETag, Sc::Content);
    lemma_lcons_cat(cr, lit(str("</")), cat(p_name_grammar(), cat(opt(p_s()), lit(str(">")))), Sc::Content, Sc::ETag, Sc::Content);
}

/// Reading characters other than `;` inside a reference adds them to it.
proof fn lemma_scan_rf(cr: bool, r: Ret, b: Seq<u32>, t: Seq<u32>)
    requires
        forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] != 0x3B,
    ensures
        scan(cr, Sc::Rf(r, b), t) == (Sc::Rf(r, b + t), Seq::<RefT>::empty()),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(b + t =~= b);
    } else {
        lemma_scan_rf(cr, r, b, t.drop_last());
        assert(t.last() == t[t.len() - 1]);
        assert((b + t.drop_last()).push(t.last()) =~= b + t);
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

/// What a reference emits: without `cr`, its context and name if it is an `EntityRef`, nothing
/// if it is a `CharRef`; with `cr`, `(false, x)` if it is a `CharRef`, nothing if it is an
/// `EntityRef`.
pub open spec fn ref_emits(cr: bool, r: Ret, x: Seq<u32>) -> Seq<RefT> {
    if cr {
        if p_entity_ref()(x) {
            Seq::empty()
        } else {
            seq![(false, x)]
        }
    } else if p_entity_ref()(x) {
        seq![(ret_att(r), ref_name(x))]
    } else {
        Seq::empty()
    }
}

/// What follows the `&` of a reference, up to its `;`: the name of an `EntityRef`, which does
/// not start with `#`, or the `#` and digits of a `CharRef`.
pub proof fn lemma_ref_mid(x: Seq<u32>)
    requires
        p_reference()(x),
    ensures
        x.len() >= 3,
        p_entity_ref()(x) ==> ref_name(x) == x.subrange(1, x.len() - 1) && x[1] != 0x23,
        !p_entity_ref()(x) ==> x[1] == 0x23,
{
    lemma_reference_shape(x);
    reveal_strlit("&");
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit(";");
    if p_entity_ref()(x) {
        crate::interp::grammar::lemma_delimited(str("&"), p_name_grammar(), str(";"), x);
        let mid = x.subrange(1, x.len() - 1);
        crate::interp::names::lemma_name_grammar(mid);
        assert(mid[0] == x[1]);
    } else {
        crate::interp::grammar::lemma_delimited(str("&#"), plus(class(crate::prolog::digit())), str(";"), x);
        crate::interp::grammar::lemma_delimited(str("&#x"), plus(class(crate::references::hex_digit())), str(";"), x);
        assert(str("&#") =~= seq![0x26u32, 0x23]);
        assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
        if x.len() >= 3 && x.subrange(0, 3) == str("&#x") {
            assert(x.subrange(0, 3)[1] == x[1]);
        } else {
            assert(x.subrange(0, 2)[1] == x[1]);
        }
    }
}

/// A [67] `Reference`, read from the state it returns to.
pub proof fn lemma_scan_reference(cr: bool, r: Ret, x: Seq<u32>)
    requires
        p_reference()(x),
        r is Content || r is Adq || r is Asq || r is Atx,
    ensures
        scan(cr, ret_state(r), x) == (ret_state(r), ref_emits(cr, r, x)),
{
    lemma_reference_shape(x);
    lemma_ref_mid(x);
    let mid = x.subrange(1, x.len() - 1);
    assert(x =~= seq![x[0]] + (mid + seq![0x3Bu32]));
    assert(quiet(cr, ret_state(r), 0x26, Sc::Rf(r, Seq::empty())));
    lemma_scan_quiet(cr, ret_state(r), 0x26, Sc::Rf(r, Seq::empty()), mid + seq![0x3Bu32]);
    assert forall|i: int| 0 <= i < mid.len() implies #[trigger] mid[i] != 0x3B by {
        assert(mid[i] == x[i + 1]);
    }
    lemma_scan_concat(cr, Sc::Rf(r, Seq::empty()), mid, seq![0x3Bu32]);
    lemma_scan_rf(cr, r, Seq::empty(), mid);
    assert(Seq::<u32>::empty() + mid =~= mid);
    lemma_scan_one(cr, Sc::Rf(r, mid), 0x3B);
    assert(Seq::<RefT>::empty() + step(cr, Sc::Rf(r, mid), 0x3B).1 =~= step(cr, Sc::Rf(r, mid), 0x3B).1);
    assert(mid[0] == x[1]);
    assert(seq![0x26u32] + mid + seq![0x3Bu32] =~= x);
}

/// A reference's text, `&`, then no `;`, then `;`, read from the state it returns to, whether or
/// not it is a [67] `Reference`: it returns there, emitting what `rf_emits` says of its middle.
pub proof fn lemma_scan_ref_text(cr: bool, r: Ret, x: Seq<u32>)
    requires
        x.len() >= 2,
        x[0] == 0x26,
        x[x.len() - 1] == 0x3B,
        forall|i: int| 0 < i < x.len() - 1 ==> #[trigger] x[i] != 0x3B,
        r is Content || r is Adq || r is Asq || r is Atx,
    ensures
        scan(cr, ret_state(r), x) == (ret_state(r), rf_emits(cr, r, x.subrange(1, x.len() - 1))),
{
    let mid = x.subrange(1, x.len() - 1);
    assert(x =~= seq![x[0]] + (mid + seq![0x3Bu32]));
    assert(quiet(cr, ret_state(r), 0x26, Sc::Rf(r, Seq::empty())));
    lemma_scan_quiet(cr, ret_state(r), 0x26, Sc::Rf(r, Seq::empty()), mid + seq![0x3Bu32]);
    assert forall|i: int| 0 <= i < mid.len() implies #[trigger] mid[i] != 0x3B by {
        assert(mid[i] == x[i + 1]);
    }
    lemma_scan_concat(cr, Sc::Rf(r, Seq::empty()), mid, seq![0x3Bu32]);
    lemma_scan_rf(cr, r, Seq::empty(), mid);
    assert(Seq::<u32>::empty() + mid =~= mid);
    lemma_scan_one(cr, Sc::Rf(r, mid), 0x3B);
    assert(Seq::<RefT>::empty() + step(cr, Sc::Rf(r, mid), 0x3B).1 =~= step(cr, Sc::Rf(r, mid), 0x3B).1);
}

/// [67] `Reference`, traced with the names of entity references, read from the state it
/// returns to.
pub proof fn lemma_tcons_reference(cr: bool, r: Ret)
    requires
        r is Content || r is Adq || r is Asq || r is Atx,
    ensures
        tcons(cr, reference_t(cleaf(cr), eleaf(cr, ret_att(r))), ret_state(r), ret_state(r)),
{
    assert forall|s: Seq<u32>, o: Seq<RefT>| #[trigger] reference_t(cleaf(cr), eleaf(cr, ret_att(r)))(s, o) implies scan(
        cr,
        ret_state(r),
        s,
    ) == (ret_state(r), o) && items_ok(cr, o) by {
        if eleaf(cr, ret_att(r))(s, o) {
            if cr {
                assert(eleaf(cr, ret_att(r)) == entity_ref_quiet());
                assert(o == Seq::<RefT>::empty());
            } else {
                assert(eleaf(cr, ret_att(r)) == name_leaf(ret_att(r)));
            }
            assert(p_reference()(s));
            lemma_scan_reference(cr, r, s);
        } else {
            if cr {
                assert(cleaf(cr) == char_leaf());
                assert(o == seq![(false, s)]);
                assert(o[0].1 == s);
            } else {
                assert(cleaf(cr) == np());
                assert(o == Seq::<RefT>::empty());
            }
            assert(p_char_ref()(s));
            assert(p_reference()(s));
            lemma_scan_reference(cr, r, s);
            if p_entity_ref()(s) {
                crate::interp::expansion::lemma_char_ref_not_entity_ref_pub(s);
            }
        }
    }
}


// --- Comments, PIs and CDATA sections -----------------------------------------------------------

/// The machine reads `t` through the states `qs`, emitting nothing.
pub open spec fn quiet_path(cr: bool, t: Seq<u32>, qs: Seq<Sc>) -> bool {
    &&& qs.len() == t.len() + 1
    &&& forall|i: int| 0 <= i < t.len() ==> #[trigger] quiet(cr, qs[i], t[i], qs[i + 1])
}

proof fn lemma_scan_path(cr: bool, t: Seq<u32>, qs: Seq<Sc>)
    requires
        quiet_path(cr, t, qs),
    ensures
        scan(cr, qs[0], t) == (qs[t.len() as int], Seq::<RefT>::empty()),
    decreases t.len(),
{
    if t.len() > 0 {
        let t2 = t.drop_last();
        let qs2 = qs.drop_last();
        assert forall|i: int| 0 <= i < t2.len() implies #[trigger] quiet(cr, qs2[i], t2[i], qs2[i + 1]) by {
            assert(quiet(cr, qs[i], t[i], qs[i + 1]));
        }
        lemma_scan_path(cr, t2, qs2);
        assert(quiet(cr, qs[t.len() - 1], t[t.len() - 1], qs[t.len() as int]));
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

/// `t` contains `w` at `i`, and all its characters are in `p`: it is in `p* w p*`.
proof fn lemma_contains_lit(p: spec_fn(u32) -> bool, w: Seq<u32>, t: Seq<u32>, i: int)
    requires
        in_star(class(p), t),
        0 <= i,
        i + w.len() <= t.len(),
        t.subrange(i, i + w.len()) == w,
    ensures
        cat(star(class(p)), cat(lit(w), star(class(p))))(t),
{
    crate::interp::grammar::lemma_star_class(p, t);
    let a = t.subrange(0, i);
    let c = t.subrange(i + w.len(), t.len() as int);
    crate::interp::grammar::lemma_star_class(p, a);
    crate::interp::grammar::lemma_star_class(p, c);
    assert forall|j: int| 0 <= j < a.len() implies p(#[trigger] a[j]) by {
        assert(a[j] == t[j]);
    }
    assert forall|j: int| 0 <= j < c.len() implies p(#[trigger] c[j]) by {
        assert(c[j] == t[i + w.len() + j]);
    }
    let rest = t.subrange(i, t.len() as int);
    assert(rest.subrange(0, w.len() as int) =~= w);
    assert(rest.subrange(w.len() as int, rest.len() as int) =~= c);
    assert(cat(lit(w), star(class(p)))(rest));
}

/// [15] `Comment` takes the machine from content back to content.
pub proof fn lemma_lcons_comment(cr: bool)
    ensures
        lcons(cr, p_comment(), Sc::Content, Sc::Content),
{
    reveal_strlit("<!--");
    reveal_strlit("-->");
    reveal_strlit("-");
    let open = seq![0x3Cu32, 0x21, 0x2D, 0x2D];
    let close = seq![0x2Du32, 0x2D, 0x3E];
    assert(str("<!--") =~= open);
    assert(str("-->") =~= close);
    assert(str("-") =~= seq![0x2Du32]);
    assert forall|t: Seq<u32>| #[trigger] lit(str("<!--"))(t) implies scan(cr, Sc::Content, t) == (Sc::Com(0), Seq::<RefT>::empty()) by {
        let qs = seq![Sc::Content, Sc::Lt, Sc::Bang, Sc::BangDash, Sc::Com(0)];
        assert(quiet_path(cr, t, qs));
        lemma_scan_path(cr, t, qs);
    }
    assert forall|t: Seq<u32>| #[trigger] lit(str("-->"))(t) implies scan(cr, Sc::Com(0), t) == (Sc::Content, Seq::<RefT>::empty()) by {
        let qs = seq![Sc::Com(0), Sc::Com(1), Sc::Com(2), Sc::Content];
        assert(quiet_path(cr, t, qs));
        lemma_scan_path(cr, t, qs);
    }
    lemma_lcons_class(cr, char_not_dash(), Sc::Com(0), Sc::Com(0));
    lemma_lcons_class(cr, char_not_dash(), Sc::Com(1), Sc::Com(0));
    lemma_lcons_lit1(cr, 0x2D, Sc::Com(0), Sc::Com(1));
    lemma_lcons_cat(cr, lit(str("-")), class(char_not_dash()), Sc::Com(0), Sc::Com(1), Sc::Com(0));
    lemma_lcons_alt(cr, class(char_not_dash()), cat(lit(str("-")), class(char_not_dash())), Sc::Com(0), Sc::Com(0));
    lemma_lcons_star(cr, comment_piece(), Sc::Com(0));
    lemma_lcons_cat(cr, star(comment_piece()), lit(str("-->")), Sc::Com(0), Sc::Com(0), Sc::Content);
    lemma_lcons_cat(cr, lit(str("<!--")), cat(star(comment_piece()), lit(str("-->"))), Sc::Content, Sc::Com(0), Sc::Content);
}

/// The PI state after reading `p` inside a PI's content: whether `p` ends with `?`.
pub open spec fn pi_after(p: Seq<u32>) -> Sc {
    if p.len() > 0 && p.last() == 0x3F {
        Sc::Pi(1)
    } else {
        Sc::Pi(0)
    }
}

/// The content of a PI keeps the machine inside the PI: no `?>` in it.
proof fn lemma_scan_pi_content(cr: bool, t: Seq<u32>, n: int)
    requires
        pi_content()(t),
        0 <= n <= t.len(),
    ensures
        scan(cr, Sc::Pi(0), t.subrange(0, n)) == (pi_after(t.subrange(0, n)), Seq::<RefT>::empty()),
    decreases n,
{
    reveal_strlit("?>");
    if n > 0 {
        lemma_scan_pi_content(cr, t, n - 1);
        let p = t.subrange(0, n);
        assert(p.drop_last() =~= t.subrange(0, n - 1));
        assert(p.last() == t[n - 1]);
        let k = pi_after(t.subrange(0, n - 1));
        if t[n - 1] == 0x3E && k == Sc::Pi(1) {
            assert(t[n - 2] == 0x3F) by {
                assert(t.subrange(0, n - 1).last() == t[n - 2]);
            }
            assert(t.subrange(n - 2, n) =~= str("?>"));
            lemma_contains_lit(any_char(), str("?>"), t, n - 2);
            assert(false);
        }
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

/// The target and content of a PI leave the machine inside the PI, after a `?` or not.
proof fn lemma_scan_pi_body(cr: bool, v: Seq<u32>)
    requires
        cat(p_pi_target(), opt(cat(p_s(), pi_content())))(v),
    ensures
        scan(cr, Sc::Pi(0), v).1 == Seq::<RefT>::empty(),
        scan(cr, Sc::Pi(0), v).0 == Sc::Pi(0) || scan(cr, Sc::Pi(0), v).0 == Sc::Pi(1),
{
    lemma_lcons_names(cr);
    lemma_lcons_s(cr);
    lemma_lcons_minus(cr, p_name_grammar(), crate::pi::xml_any_case(), Sc::Pi(0), Sc::Pi(0));
    let i = choose|i: int| 0 <= i <= v.len() && p_pi_target()(v.subrange(0, i)) && opt(cat(p_s(), pi_content()))(v.subrange(i, v.len() as int));
    let tgt = v.subrange(0, i);
    let rest = v.subrange(i, v.len() as int);
    lemma_scan_concat(cr, Sc::Pi(0), tgt, rest);
    assert(tgt + rest =~= v);
    assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    lemma_scan_pi_rest(cr, rest);
}

/// The optional white space and content after a PI's target leave the machine inside the PI.
proof fn lemma_scan_pi_rest(cr: bool, rest: Seq<u32>)
    requires
        opt(cat(p_s(), pi_content()))(rest),
    ensures
        scan(cr, Sc::Pi(0), rest).1 == Seq::<RefT>::empty(),
        scan(cr, Sc::Pi(0), rest).0 == Sc::Pi(0) || scan(cr, Sc::Pi(0), rest).0 == Sc::Pi(1),
{
    if rest.len() == 0 {
        assert(rest =~= Seq::<u32>::empty());
    } else {
        lemma_lcons_s(cr);
        let j = choose|j: int| 0 <= j <= rest.len() && p_s()(rest.subrange(0, j)) && pi_content()(rest.subrange(j, rest.len() as int));
        let c = rest.subrange(j, rest.len() as int);
        lemma_scan_pi_content(cr, c, c.len() as int);
        assert(c.subrange(0, c.len() as int) =~= c);
        lemma_scan_concat(cr, Sc::Pi(0), rest.subrange(0, j), c);
        assert(rest.subrange(0, j) + c =~= rest);
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

/// `?>` ends a PI from either PI state.
proof fn lemma_scan_pi_end(cr: bool, q: Sc, e: Seq<u32>)
    requires
        q == Sc::Pi(0) || q == Sc::Pi(1),
        e == seq![0x3Fu32, 0x3E],
    ensures
        scan(cr, q, e) == (Sc::Content, Seq::<RefT>::empty()),
{
    assert(quiet_path(cr, e, seq![q, Sc::Pi(1), Sc::Content]));
    lemma_scan_path(cr, e, seq![q, Sc::Pi(1), Sc::Content]);
}

/// [16] `PI` takes the machine from content back to content.
pub proof fn lemma_lcons_pi(cr: bool)
    ensures
        lcons(cr, p_pi(), Sc::Content, Sc::Content),
{
    reveal_strlit("<?");
    reveal_strlit("?>");
    assert(str("<?") =~= seq![0x3Cu32, 0x3F]);
    assert(str("?>") =~= seq![0x3Fu32, 0x3E]);
    assert forall|s: Seq<u32>| #[trigger] p_pi()(s) implies scan(cr, Sc::Content, s) == (Sc::Content, Seq::<RefT>::empty()) by {
        let body = cat(cat(p_pi_target(), opt(cat(p_s(), pi_content()))), lit(str("?>")));
        crate::interp::grammar::lemma_cat_lit_left(str("<?"), body, s);
        let u = s.subrange(2, s.len() as int);
        crate::interp::grammar::lemma_cat_lit_right(cat(p_pi_target(), opt(cat(p_s(), pi_content()))), str("?>"), u);
        let v = u.subrange(0, u.len() - 2);
        let e = u.subrange(u.len() - 2, u.len() as int);
        lemma_scan_pi_body(cr, v);
        lemma_scan_pi_end(cr, scan(cr, Sc::Pi(0), v).0, e);
        lemma_scan_concat(cr, Sc::Pi(0), v, e);
        assert(v + e =~= u);
        assert(quiet_path(cr, s.subrange(0, 2), seq![Sc::Content, Sc::Lt, Sc::Pi(0)]));
        lemma_scan_path(cr, s.subrange(0, 2), seq![Sc::Content, Sc::Lt, Sc::Pi(0)]);
        lemma_scan_concat(cr, Sc::Content, s.subrange(0, 2), u);
        assert(s.subrange(0, 2) + u =~= s);
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

/// The CDATA state after reading `p` inside a CDATA section: how many `]` it ends with (at
/// most 2).
pub open spec fn cd_after(p: Seq<u32>) -> Sc {
    if p.len() > 0 && p.last() == 0x5D {
        if p.len() > 1 && p[p.len() - 2] == 0x5D {
            Sc::Cd(2)
        } else {
            Sc::Cd(1)
        }
    } else {
        Sc::Cd(0)
    }
}

/// The content of a CDATA section keeps the machine inside it: no `]]>` in it.
proof fn lemma_scan_cdata(cr: bool, t: Seq<u32>, n: int)
    requires
        p_cdata()(t),
        0 <= n <= t.len(),
    ensures
        scan(cr, Sc::Cd(0), t.subrange(0, n)) == (cd_after(t.subrange(0, n)), Seq::<RefT>::empty()),
    decreases n,
{
    reveal_strlit("]]>");
    if n > 0 {
        lemma_scan_cdata(cr, t, n - 1);
        let p = t.subrange(0, n);
        let p0 = t.subrange(0, n - 1);
        assert(p.drop_last() =~= p0);
        assert(p.last() == t[n - 1]);
        if n >= 2 {
            assert(p0.last() == t[n - 2]);
        }
        if n >= 3 {
            assert(p0[p0.len() - 2] == t[n - 3]);
        }
        if p.len() > 1 {
            assert(p[p.len() - 2] == t[n - 2]);
        }
        if t[n - 1] == 0x3E && cd_after(p0) == Sc::Cd(2) {
            assert(t.subrange(n - 3, n) =~= str("]]>"));
            lemma_contains_lit(any_char(), str("]]>"), t, n - 3);
            assert(false);
        }
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

/// [18] `CDSect` takes the machine from content back to content.
pub proof fn lemma_lcons_cd_sect(cr: bool)
    ensures
        lcons(cr, p_cd_sect(), Sc::Content, Sc::Content),
{
    reveal_strlit("<![CDATA[");
    reveal_strlit("]]>");
    let open = seq![0x3Cu32, 0x21, 0x5B, 0x43, 0x44, 0x41, 0x54, 0x41, 0x5B];
    assert(str("<![CDATA[") =~= open);
    assert(str("]]>") =~= seq![0x5Du32, 0x5D, 0x3E]);
    assert forall|s: Seq<u32>| #[trigger] p_cd_sect()(s) implies scan(cr, Sc::Content, s) == (Sc::Content, Seq::<RefT>::empty()) by {
        crate::interp::grammar::lemma_cat_lit_left(str("<![CDATA["), cat(p_cdata(), lit(str("]]>"))), s);
        let u = s.subrange(9, s.len() as int);
        crate::interp::grammar::lemma_cat_lit_right(p_cdata(), str("]]>"), u);
        let c = u.subrange(0, u.len() - 3);
        let e = u.subrange(u.len() - 3, u.len() as int);
        let qs1 = seq![
            Sc::Content,
            Sc::Lt,
            Sc::Bang,
            Sc::Cdo(0),
            Sc::Cdo(1),
            Sc::Cdo(2),
            Sc::Cdo(3),
            Sc::Cdo(4),
            Sc::Cdo(5),
            Sc::Cd(0)
        ];
        assert(quiet_path(cr, s.subrange(0, 9), qs1));
        lemma_scan_path(cr, s.subrange(0, 9), qs1);
        lemma_scan_cdata(cr, c, c.len() as int);
        assert(c.subrange(0, c.len() as int) =~= c);
        let k = cd_after(c);
        let qs2 = seq![k, Sc::Cd(if k == Sc::Cd(0) { 1 } else { 2 }), Sc::Cd(2), Sc::Content];
        assert(quiet_path(cr, e, qs2));
        lemma_scan_path(cr, e, qs2);
        lemma_scan_concat(cr, Sc::Cd(0), c, e);
        assert(c + e =~= u);
        lemma_scan_concat(cr, Sc::Content, s.subrange(0, 9), u);
        assert(s.subrange(0, 9) + u =~= s);
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}


// --- The traced productions ---------------------------------------------------------------------
//
// The productions of `expansion.rs`, traced. Plain text emits nothing (`np()`). Without `cr`, a
// character reference emits nothing and an entity reference its context and name (`name_leaf`);
// with `cr`, a character reference emits itself (`char_leaf`) and an entity reference nothing
// (`entity_ref_quiet`).

pub open spec fn np() -> spec_fn(Seq<u32>) -> Seq<RefT> {
    nothing::<RefT>()
}

/// The emitter of a [66] `CharRef`: nothing without `cr`, the `CharRef` with it.
pub open spec fn cleaf(cr: bool) -> spec_fn(Seq<u32>) -> Seq<RefT> {
    if cr {
        char_leaf()
    } else {
        np()
    }
}

/// The leaf of a [68] `EntityRef` in context `in_att`: its context and name without `cr`,
/// nothing with it.
pub open spec fn eleaf(cr: bool, in_att: bool) -> Traced<RefT> {
    if cr {
        entity_ref_quiet()
    } else {
        name_leaf(in_att)
    }
}

/// [10] `AttValue` takes the machine from a tag back to it, emitting its references.
pub proof fn lemma_tcons_att_value(cr: bool)
    ensures
        tcons(cr, att_value_t(np(), cleaf(cr), eleaf(cr, true)), Sc::Tag, Sc::Tag),
{
    lemma_lcons_tag_lits(cr);
    lemma_lcons_text(cr);
    lemma_tcons_reference(cr, Ret::Adq);
    lemma_tcons_reference(cr, Ret::Asq);
    assert(ret_att(Ret::Adq) && ret_att(Ret::Asq));
    let ea = eleaf(cr, true);
    let dq = lit(str("\""));
    let sq = lit(str("'"));
    lemma_tcons_lang(cr, dq, Sc::Tag, Sc::Adq);
    lemma_tcons_lang(cr, dq, Sc::Adq, Sc::Tag);
    lemma_tcons_lang(cr, sq, Sc::Tag, Sc::Asq);
    lemma_tcons_lang(cr, sq, Sc::Asq, Sc::Tag);
    lemma_tcons_lang(cr, class(att_value_char_dquote()), Sc::Adq, Sc::Adq);
    lemma_tcons_lang(cr, class(att_value_char_squote()), Sc::Asq, Sc::Asq);
    lemma_tcons_alt(cr, t_lang(class(att_value_char_dquote()), np()), reference_t(cleaf(cr), ea), Sc::Adq, Sc::Adq);
    lemma_tcons_alt(cr, t_lang(class(att_value_char_squote()), np()), reference_t(cleaf(cr), ea), Sc::Asq, Sc::Asq);
    let dstar = t_star(t_alt(t_lang(class(att_value_char_dquote()), np()), reference_t(cleaf(cr), ea)));
    let sstar = t_star(t_alt(t_lang(class(att_value_char_squote()), np()), reference_t(cleaf(cr), ea)));
    lemma_tcons_star(cr, t_alt(t_lang(class(att_value_char_dquote()), np()), reference_t(cleaf(cr), ea)), Sc::Adq);
    lemma_tcons_star(cr, t_alt(t_lang(class(att_value_char_squote()), np()), reference_t(cleaf(cr), ea)), Sc::Asq);
    lemma_tcons_cat(cr, dstar, t_lang(dq, np()), Sc::Adq, Sc::Adq, Sc::Tag);
    lemma_tcons_cat(cr, sstar, t_lang(sq, np()), Sc::Asq, Sc::Asq, Sc::Tag);
    lemma_tcons_cat(cr, t_lang(dq, np()), t_cat(dstar, t_lang(dq, np())), Sc::Tag, Sc::Adq, Sc::Tag);
    lemma_tcons_cat(cr, t_lang(sq, np()), t_cat(sstar, t_lang(sq, np())), Sc::Tag, Sc::Asq, Sc::Tag);
    lemma_tcons_alt(cr,
        t_cat(t_lang(dq, np()), t_cat(dstar, t_lang(dq, np()))),
        t_cat(t_lang(sq, np()), t_cat(sstar, t_lang(sq, np()))),
        Sc::Tag,
        Sc::Tag,
    );
}

/// The attribute list of a tag, `(S Attribute)* S?`, leaves the tag as it is.
pub proof fn lemma_tcons_attributes(cr: bool)
    ensures
        tcons(cr, t_star(t_cat(t_lang(p_s(), np()), attribute_t(np(), cleaf(cr), eleaf(cr, true)))), Sc::Tag, Sc::Tag),
        tcons(cr, t_opt(t_lang(p_s(), np())), Sc::Tag, Sc::Tag),
{
    lemma_lcons_names(cr);
    lemma_lcons_s(cr);
    lemma_lcons_eq(cr);
    lemma_tcons_att_value(cr);
    lemma_tcons_lang(cr, p_name_grammar(), Sc::Tag, Sc::Tag);
    lemma_tcons_lang(cr, p_eq(), Sc::Tag, Sc::Tag);
    lemma_tcons_lang(cr, p_s(), Sc::Tag, Sc::Tag);
    lemma_tcons_cat(cr, t_lang(p_eq(), np()), att_value_t(np(), cleaf(cr), eleaf(cr, true)), Sc::Tag, Sc::Tag, Sc::Tag);
    lemma_tcons_cat(cr,
        t_lang(p_name_grammar(), np()),
        t_cat(t_lang(p_eq(), np()), att_value_t(np(), cleaf(cr), eleaf(cr, true))),
        Sc::Tag,
        Sc::Tag,
        Sc::Tag,
    );
    lemma_tcons_cat(cr, t_lang(p_s(), np()), attribute_t(np(), cleaf(cr), eleaf(cr, true)), Sc::Tag, Sc::Tag, Sc::Tag);
    lemma_tcons_star(cr, t_cat(t_lang(p_s(), np()), attribute_t(np(), cleaf(cr), eleaf(cr, true))), Sc::Tag);
    lemma_tcons_opt(cr, t_lang(p_s(), np()), Sc::Tag);
}

/// [40] `STag` and [44] `EmptyElemTag` take the machine from content back to content.
pub proof fn lemma_tcons_tags(cr: bool)
    ensures
        tcons(cr, stag_t(np(), cleaf(cr), eleaf(cr, true)), Sc::Content, Sc::Content),
        tcons(cr, empty_elem_tag_t(np(), cleaf(cr), eleaf(cr, true)), Sc::Content, Sc::Content),
{
    lemma_lcons_tag_lits(cr);
    lemma_lcons_names(cr);
    lemma_tcons_attributes(cr);
    let atts = t_star(t_cat(t_lang(p_s(), np()), attribute_t(np(), cleaf(cr), eleaf(cr, true))));
    let os = t_opt(t_lang(p_s(), np()));
    lemma_tcons_lang(cr, lit(str("<")), Sc::Content, Sc::Lt);
    lemma_tcons_lang(cr, p_name_grammar(), Sc::Lt, Sc::Tag);
    lemma_tcons_lang(cr, lit(str(">")), Sc::Tag, Sc::Content);
    lemma_tcons_lang(cr, lit(str("/>")), Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, os, t_lang(lit(str(">")), np()), Sc::Tag, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, os, t_lang(lit(str("/>")), np()), Sc::Tag, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, atts, t_cat(os, t_lang(lit(str(">")), np())), Sc::Tag, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, atts, t_cat(os, t_lang(lit(str("/>")), np())), Sc::Tag, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, t_lang(p_name_grammar(), np()), t_cat(atts, t_cat(os, t_lang(lit(str(">")), np()))), Sc::Lt, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr, t_lang(p_name_grammar(), np()), t_cat(atts, t_cat(os, t_lang(lit(str("/>")), np()))), Sc::Lt, Sc::Tag, Sc::Content);
    lemma_tcons_cat(cr,
        t_lang(lit(str("<")), np()),
        t_cat(t_lang(p_name_grammar(), np()), t_cat(atts, t_cat(os, t_lang(lit(str(">")), np())))),
        Sc::Content,
        Sc::Lt,
        Sc::Content,
    );
    lemma_tcons_cat(cr,
        t_lang(lit(str("<")), np()),
        t_cat(t_lang(p_name_grammar(), np()), t_cat(atts, t_cat(os, t_lang(lit(str("/>")), np())))),
        Sc::Content,
        Sc::Lt,
        Sc::Content,
    );
}

/// [43] `content`, with an inner `element` that agrees, takes the machine from content back to
/// content.
pub proof fn lemma_tcons_content_with(cr: bool, element: Traced<RefT>)
    requires
        tcons(cr, element, Sc::Content, Sc::Content),
    ensures
        tcons(cr, content_t_with(np(), cleaf(cr), eleaf(cr, false), element), Sc::Content, Sc::Content),
{
    lemma_lcons_text(cr);
    lemma_lcons_comment(cr);
    lemma_lcons_pi(cr);
    lemma_lcons_cd_sect(cr);
    lemma_tcons_reference(cr, Ret::Content);
    assert(!ret_att(Ret::Content));
    let cd = t_opt(t_lang(crate::chardata::p_char_data(), np()));
    lemma_tcons_lang(cr, crate::chardata::p_char_data(), Sc::Content, Sc::Content);
    lemma_tcons_opt(cr, t_lang(crate::chardata::p_char_data(), np()), Sc::Content);
    lemma_tcons_lang(cr, p_cd_sect(), Sc::Content, Sc::Content);
    lemma_tcons_lang(cr, p_pi(), Sc::Content, Sc::Content);
    lemma_tcons_lang(cr, p_comment(), Sc::Content, Sc::Content);
    lemma_tcons_alt(cr, t_lang(p_pi(), np()), t_lang(p_comment(), np()), Sc::Content, Sc::Content);
    lemma_tcons_alt(cr, t_lang(p_cd_sect(), np()), t_alt(t_lang(p_pi(), np()), t_lang(p_comment(), np())), Sc::Content, Sc::Content);
    let rest = t_alt(t_lang(p_cd_sect(), np()), t_alt(t_lang(p_pi(), np()), t_lang(p_comment(), np())));
    lemma_tcons_alt(cr, reference_t(cleaf(cr), eleaf(cr, false)), rest, Sc::Content, Sc::Content);
    lemma_tcons_alt(cr, element, t_alt(reference_t(cleaf(cr), eleaf(cr, false)), rest), Sc::Content, Sc::Content);
    let item = t_alt(element, t_alt(reference_t(cleaf(cr), eleaf(cr, false)), rest));
    lemma_tcons_cat(cr, item, cd, Sc::Content, Sc::Content, Sc::Content);
    lemma_tcons_star(cr, t_cat(item, cd), Sc::Content);
    lemma_tcons_cat(cr, cd, t_star(t_cat(item, cd)), Sc::Content, Sc::Content, Sc::Content);
}

/// [39] `element` at each nesting depth takes the machine from content back to content.
pub proof fn lemma_tcons_element_at(cr: bool, d: nat)
    ensures
        tcons(cr, element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d), Sc::Content, Sc::Content),
    decreases d,
{
    if d > 0 {
        let inner = element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), (d - 1) as nat);
        lemma_tcons_element_at(cr, (d - 1) as nat);
        lemma_tcons_content_with(cr, inner);
        lemma_tcons_tags(cr);
        lemma_lcons_text(cr);
        lemma_tcons_lang(cr, p_etag(), Sc::Content, Sc::Content);
        lemma_tcons_cat(cr, content_t_with(np(), cleaf(cr), eleaf(cr, false), inner), t_lang(p_etag(), np()), Sc::Content, Sc::Content, Sc::Content);
        lemma_tcons_cat(cr,
            stag_t(np(), cleaf(cr), eleaf(cr, true)),
            t_cat(content_t_with(np(), cleaf(cr), eleaf(cr, false), inner), t_lang(p_etag(), np())),
            Sc::Content,
            Sc::Content,
            Sc::Content,
        );
        lemma_tcons_alt(cr,
            empty_elem_tag_t(np(), cleaf(cr), eleaf(cr, true)),
            t_cat(stag_t(np(), cleaf(cr), eleaf(cr, true)), t_cat(content_t_with(np(), cleaf(cr), eleaf(cr, false), inner), t_lang(p_etag(), np()))),
            Sc::Content,
            Sc::Content,
        );
        assert(element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d) == element_t_with(
            np(),
            cleaf(cr),
            eleaf(cr, false),
            eleaf(cr, true),
            inner,
        ));
    }
}

/// The traced element grammar with the leaves of `cr`: `element_refs` without it,
/// `element_char_refs` with it.
pub open spec fn elt_t(cr: bool) -> Traced<RefT> {
    element_t(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true))
}

/// The traced grammar of a replacement text, with the leaves of `cr`: `rt_refs` without it,
/// `rt_char_refs` with it.
pub open spec fn rt_t(cr: bool, in_att: bool, r: Seq<u32>, ns: Seq<RefT>) -> bool {
    if in_att {
        att_text_t(np(), cleaf(cr), eleaf(cr, true))(r, ns)
    } else {
        content_t(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true))(r, ns)
    }
}

/// The traced grammars with the leaves of `cr` are the spec's.
pub proof fn lemma_leaves()
    ensures
        elt_t(false) == element_refs(),
        elt_t(true) == element_char_refs(),
        forall|a: bool, r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(false, a, r, ns) == rt_refs(a, r, ns),
        forall|a: bool, r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(true, a, r, ns) == rt_char_refs(a, r, ns),
{
    assert(cleaf(false) == np());
    assert(cleaf(true) == char_leaf());
    assert(eleaf(true, false) == entity_ref_quiet());
    assert(eleaf(true, true) == entity_ref_quiet());
}

/// The references of an element, and of a replacement text in content and in an attribute
/// value, are what the machine emits.
pub proof fn lemma_scanned_g(cr: bool)
    ensures
        forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] elt_t(cr)(s, ns) ==> scan(cr, Sc::Content, s) == (Sc::Content, ns) && items_ok(cr, ns),
        forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(cr, false, r, ns) ==> scan(cr, Sc::Content, r) == (Sc::Content, ns) && items_ok(cr, ns),
        forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(cr, true, r, ns) ==> scan(cr, Sc::Atx, r) == (Sc::Atx, ns) && items_ok(cr, ns),
{
    assert forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] elt_t(cr)(s, ns) implies scan(cr, Sc::Content, s) == (Sc::Content, ns) && items_ok(cr, ns) by {
        let d = choose|d: nat| #[trigger] element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d)(s, ns);
        lemma_tcons_element_at(cr, d);
    }
    assert forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(cr, false, r, ns) implies scan(cr, Sc::Content, r) == (Sc::Content, ns) && items_ok(cr, ns) by {
        let d = choose|d: nat|
            #[trigger] content_t_with(np(), cleaf(cr), eleaf(cr, false), element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d))(r, ns);
        lemma_tcons_element_at(cr, d);
        lemma_tcons_content_with(cr, element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d));
    }
    assert forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(cr, true, r, ns) implies scan(cr, Sc::Atx, r) == (Sc::Atx, ns) && items_ok(cr, ns) by {
        lemma_lcons_text(cr);
        lemma_tcons_reference(cr, Ret::Atx);
        assert(ret_att(Ret::Atx));
        lemma_tcons_lang(cr, class(att_text_char()), Sc::Atx, Sc::Atx);
        lemma_tcons_alt(cr, t_lang(class(att_text_char()), np()), reference_t(cleaf(cr), eleaf(cr, true)), Sc::Atx, Sc::Atx);
        lemma_tcons_star(cr, t_alt(t_lang(class(att_text_char()), np()), reference_t(cleaf(cr), eleaf(cr, true))), Sc::Atx);
    }
}


// --- Forgetting the trace ------------------------------------------------------------------------

/// `tr` has a trace exactly for the strings of `l`.
pub open spec fn tagree(tr: Traced<RefT>, l: Lang) -> bool {
    forall|s: Seq<u32>| #![trigger l(s)] (exists|o: Seq<RefT>| #[trigger] tr(s, o)) <==> l(s)
}

pub proof fn lemma_tagree_lang(l: Lang, out: spec_fn(Seq<u32>) -> Seq<RefT>)
    ensures
        tagree(t_lang(l, out), l),
{
    assert forall|s: Seq<u32>| #![trigger l(s)] (exists|o: Seq<RefT>| #[trigger] t_lang(l, out)(s, o)) <==> l(s) by {
        if l(s) {
            assert(t_lang(l, out)(s, out(s)));
        }
    }
}

pub proof fn lemma_tagree_cat(a: Traced<RefT>, b: Traced<RefT>, la: Lang, lb: Lang)
    requires
        tagree(a, la),
        tagree(b, lb),
    ensures
        tagree(t_cat(a, b), cat(la, lb)),
{
    assert forall|s: Seq<u32>| #![trigger cat(la, lb)(s)] (exists|o: Seq<RefT>| #[trigger] t_cat(a, b)(s, o)) <==> cat(la, lb)(s) by {
        if exists|o: Seq<RefT>| #[trigger] t_cat(a, b)(s, o) {
            let o = choose|o: Seq<RefT>| #[trigger] t_cat(a, b)(s, o);
            let (i, j) = choose|i: int, j: int|
                0 <= i <= s.len() && 0 <= j <= o.len() && a(s.subrange(0, i), o.subrange(0, j)) && b(
                    s.subrange(i, s.len() as int),
                    o.subrange(j, o.len() as int),
                );
            assert(la(s.subrange(0, i)));
            assert(lb(s.subrange(i, s.len() as int)));
        }
        if cat(la, lb)(s) {
            let i = choose|i: int| 0 <= i <= s.len() && la(s.subrange(0, i)) && lb(s.subrange(i, s.len() as int));
            let oa = choose|o: Seq<RefT>| #[trigger] a(s.subrange(0, i), o);
            let ob = choose|o: Seq<RefT>| #[trigger] b(s.subrange(i, s.len() as int), o);
            let o = oa + ob;
            assert(o.subrange(0, oa.len() as int) =~= oa);
            assert(o.subrange(oa.len() as int, o.len() as int) =~= ob);
            assert(t_cat(a, b)(s, o));
        }
    }
}

pub proof fn lemma_tagree_alt(a: Traced<RefT>, b: Traced<RefT>, la: Lang, lb: Lang)
    requires
        tagree(a, la),
        tagree(b, lb),
    ensures
        tagree(t_alt(a, b), alt(la, lb)),
{
    assert forall|s: Seq<u32>| #![trigger alt(la, lb)(s)] (exists|o: Seq<RefT>| #[trigger] t_alt(a, b)(s, o)) <==> alt(la, lb)(s) by {
        if la(s) {
            let o = choose|o: Seq<RefT>| #[trigger] a(s, o);
            assert(t_alt(a, b)(s, o));
        }
        if lb(s) {
            let o = choose|o: Seq<RefT>| #[trigger] b(s, o);
            assert(t_alt(a, b)(s, o));
        }
        if exists|o: Seq<RefT>| #[trigger] t_alt(a, b)(s, o) {
            let o = choose|o: Seq<RefT>| #[trigger] t_alt(a, b)(s, o);
            if a(s, o) {
                assert(la(s));
            } else {
                assert(lb(s));
            }
        }
    }
}

pub proof fn lemma_tagree_opt(a: Traced<RefT>, la: Lang)
    requires
        tagree(a, la),
    ensures
        tagree(t_opt(a), opt(la)),
{
    assert forall|s: Seq<u32>| #![trigger opt(la)(s)] (exists|o: Seq<RefT>| #[trigger] t_opt(a)(s, o)) <==> opt(la)(s) by {
        if s.len() == 0 {
            assert(t_opt(a)(s, Seq::<RefT>::empty()));
        } else if la(s) {
            let o = choose|o: Seq<RefT>| #[trigger] a(s, o);
            assert(t_opt(a)(s, o));
        }
        if exists|o: Seq<RefT>| #[trigger] t_opt(a)(s, o) {
            let o = choose|o: Seq<RefT>| #[trigger] t_opt(a)(s, o);
            if s.len() > 0 {
                assert(a(s, o));
            }
        }
    }
}

proof fn lemma_tagree_in_star(a: Traced<RefT>, la: Lang, s: Seq<u32>)
    requires
        tagree(a, la),
    ensures
        (exists|o: Seq<RefT>| #[trigger] in_t_star(a, s, o)) <==> in_star(la, s),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(in_t_star(a, s, Seq::<RefT>::empty()));
    } else {
        if exists|o: Seq<RefT>| #[trigger] in_t_star(a, s, o) {
            let o = choose|o: Seq<RefT>| #[trigger] in_t_star(a, s, o);
            let (i, j) = choose|i: int, j: int|
                1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] a(s.subrange(0, i), o.subrange(0, j))
                    && in_t_star(a, s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
            lemma_tagree_in_star(a, la, s.subrange(i, s.len() as int));
            assert(la(s.subrange(0, i)));
        }
        if in_star(la, s) {
            let i = choose|i: int| 1 <= i <= s.len() && #[trigger] la(s.subrange(0, i)) && in_star(la, s.subrange(i, s.len() as int));
            lemma_tagree_in_star(a, la, s.subrange(i, s.len() as int));
            let oa = choose|o: Seq<RefT>| #[trigger] a(s.subrange(0, i), o);
            let ob = choose|o: Seq<RefT>| #[trigger] in_t_star(a, s.subrange(i, s.len() as int), o);
            let o = oa + ob;
            assert(o.subrange(0, oa.len() as int) =~= oa);
            assert(o.subrange(oa.len() as int, o.len() as int) =~= ob);
            assert(in_t_star(a, s, o));
        }
    }
}

pub proof fn lemma_tagree_star(a: Traced<RefT>, la: Lang)
    requires
        tagree(a, la),
    ensures
        tagree(t_star(a), star(la)),
{
    assert forall|s: Seq<u32>| #![trigger star(la)(s)] (exists|o: Seq<RefT>| #[trigger] t_star(a)(s, o)) <==> star(la)(s) by {
        lemma_tagree_in_star(a, la, s);
        if star(la)(s) {
            let o = choose|o: Seq<RefT>| #[trigger] in_t_star(a, s, o);
            assert(t_star(a)(s, o));
        }
        if exists|o: Seq<RefT>| #[trigger] t_star(a)(s, o) {
            let o = choose|o: Seq<RefT>| #[trigger] t_star(a)(s, o);
            assert(in_t_star(a, s, o));
        }
    }
}

/// [67] `Reference`, traced, has a trace exactly for references.
pub proof fn lemma_tagree_reference(cr: bool, in_att: bool)
    ensures
        tagree(reference_t(cleaf(cr), eleaf(cr, in_att)), crate::references::p_reference()),
{
    if cr {
        assert(eleaf(cr, in_att) == entity_ref_quiet());
        assert(cleaf(cr) == char_leaf());
        lemma_tagree_lang(p_entity_ref(), np());
        lemma_tagree_lang(p_char_ref(), char_leaf());
    } else {
        assert(eleaf(cr, in_att) == name_leaf(in_att));
        assert(cleaf(cr) == np());
        assert forall|s: Seq<u32>| #![trigger p_entity_ref()(s)] (exists|o: Seq<RefT>| #[trigger] name_leaf(in_att)(s, o)) <==> p_entity_ref()(s) by {
            if p_entity_ref()(s) {
                assert(name_leaf(in_att)(s, seq![(in_att, ref_name(s))]));
            }
        }
        lemma_tagree_lang(p_char_ref(), np());
    }
    lemma_tagree_alt(eleaf(cr, in_att), t_lang(p_char_ref(), cleaf(cr)), p_entity_ref(), p_char_ref());
}

/// The traced tags have a trace exactly for the tags of [40] and [44].
pub proof fn lemma_tagree_tags(cr: bool)
    ensures
        tagree(att_value_t(np(), cleaf(cr), eleaf(cr, true)), p_att_value()),
        tagree(stag_t(np(), cleaf(cr), eleaf(cr, true)), p_stag()),
        tagree(empty_elem_tag_t(np(), cleaf(cr), eleaf(cr, true)), p_empty_elem_tag()),
{
    let ea = eleaf(cr, true);
    lemma_tagree_reference(cr, true);
    lemma_tagree_lang(class(att_value_char_dquote()), np());
    lemma_tagree_lang(class(att_value_char_squote()), np());
    lemma_tagree_alt(t_lang(class(att_value_char_dquote()), np()), reference_t(cleaf(cr), ea), class(att_value_char_dquote()), p_reference());
    lemma_tagree_alt(t_lang(class(att_value_char_squote()), np()), reference_t(cleaf(cr), ea), class(att_value_char_squote()), p_reference());
    lemma_tagree_star(t_alt(t_lang(class(att_value_char_dquote()), np()), reference_t(cleaf(cr), ea)), alt(class(att_value_char_dquote()), p_reference()));
    lemma_tagree_star(t_alt(t_lang(class(att_value_char_squote()), np()), reference_t(cleaf(cr), ea)), alt(class(att_value_char_squote()), p_reference()));
    let dq = lit(str("\""));
    let sq = lit(str("'"));
    lemma_tagree_lang(dq, np());
    lemma_tagree_lang(sq, np());
    let dstar = t_star(t_alt(t_lang(class(att_value_char_dquote()), np()), reference_t(cleaf(cr), ea)));
    let sstar = t_star(t_alt(t_lang(class(att_value_char_squote()), np()), reference_t(cleaf(cr), ea)));
    lemma_tagree_cat(dstar, t_lang(dq, np()), star(alt(class(att_value_char_dquote()), p_reference())), dq);
    lemma_tagree_cat(sstar, t_lang(sq, np()), star(alt(class(att_value_char_squote()), p_reference())), sq);
    lemma_tagree_cat(t_lang(dq, np()), t_cat(dstar, t_lang(dq, np())), dq, cat(star(alt(class(att_value_char_dquote()), p_reference())), dq));
    lemma_tagree_cat(t_lang(sq, np()), t_cat(sstar, t_lang(sq, np())), sq, cat(star(alt(class(att_value_char_squote()), p_reference())), sq));
    lemma_tagree_alt(
        t_cat(t_lang(dq, np()), t_cat(dstar, t_lang(dq, np()))),
        t_cat(t_lang(sq, np()), t_cat(sstar, t_lang(sq, np()))),
        cat(dq, cat(star(alt(class(att_value_char_dquote()), p_reference())), dq)),
        cat(sq, cat(star(alt(class(att_value_char_squote()), p_reference())), sq)),
    );
    assert(tagree(att_value_t(np(), cleaf(cr), ea), p_att_value()));
    lemma_tagree_lang(p_name_grammar(), np());
    lemma_tagree_lang(p_eq(), np());
    lemma_tagree_cat(t_lang(p_eq(), np()), att_value_t(np(), cleaf(cr), ea), p_eq(), p_att_value());
    lemma_tagree_cat(t_lang(p_name_grammar(), np()), t_cat(t_lang(p_eq(), np()), att_value_t(np(), cleaf(cr), ea)), p_name_grammar(), cat(p_eq(), p_att_value()));
    assert(tagree(attribute_t(np(), cleaf(cr), ea), p_attribute()));
    lemma_tagree_lang(p_s(), np());
    lemma_tagree_cat(t_lang(p_s(), np()), attribute_t(np(), cleaf(cr), ea), p_s(), p_attribute());
    lemma_tagree_star(t_cat(t_lang(p_s(), np()), attribute_t(np(), cleaf(cr), ea)), cat(p_s(), p_attribute()));
    lemma_tagree_opt(t_lang(p_s(), np()), p_s());
    let atts = t_star(t_cat(t_lang(p_s(), np()), attribute_t(np(), cleaf(cr), ea)));
    let os = t_opt(t_lang(p_s(), np()));
    lemma_tagree_lang(lit(str(">")), np());
    lemma_tagree_lang(lit(str("/>")), np());
    lemma_tagree_lang(lit(str("<")), np());
    lemma_tagree_cat(os, t_lang(lit(str(">")), np()), opt(p_s()), lit(str(">")));
    lemma_tagree_cat(os, t_lang(lit(str("/>")), np()), opt(p_s()), lit(str("/>")));
    lemma_tagree_cat(atts, t_cat(os, t_lang(lit(str(">")), np())), star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))));
    lemma_tagree_cat(atts, t_cat(os, t_lang(lit(str("/>")), np())), star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))));
    lemma_tagree_cat(
        t_lang(p_name_grammar(), np()),
        t_cat(atts, t_cat(os, t_lang(lit(str(">")), np()))),
        p_name_grammar(),
        cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">")))),
    );
    lemma_tagree_cat(
        t_lang(p_name_grammar(), np()),
        t_cat(atts, t_cat(os, t_lang(lit(str("/>")), np()))),
        p_name_grammar(),
        cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>")))),
    );
    lemma_tagree_cat(
        t_lang(lit(str("<")), np()),
        t_cat(t_lang(p_name_grammar(), np()), t_cat(atts, t_cat(os, t_lang(lit(str(">")), np())))),
        lit(str("<")),
        cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str(">"))))),
    );
    lemma_tagree_cat(
        t_lang(lit(str("<")), np()),
        t_cat(t_lang(p_name_grammar(), np()), t_cat(atts, t_cat(os, t_lang(lit(str("/>")), np())))),
        lit(str("<")),
        cat(p_name_grammar(), cat(star(cat(p_s(), p_attribute())), cat(opt(p_s()), lit(str("/>"))))),
    );
}


/// [43] `content`, traced, has a trace exactly for `content` with the same inner elements.
pub proof fn lemma_tagree_content_with(cr: bool, et: Traced<RefT>, el: Lang)
    requires
        tagree(et, el),
    ensures
        tagree(content_t_with(np(), cleaf(cr), eleaf(cr, false), et), content_with(el)),
{
    lemma_tagree_reference(cr, false);
    lemma_tagree_lang(crate::chardata::p_char_data(), np());
    lemma_tagree_opt(t_lang(crate::chardata::p_char_data(), np()), crate::chardata::p_char_data());
    lemma_tagree_lang(p_cd_sect(), np());
    lemma_tagree_lang(p_pi(), np());
    lemma_tagree_lang(p_comment(), np());
    lemma_tagree_alt(t_lang(p_pi(), np()), t_lang(p_comment(), np()), p_pi(), p_comment());
    lemma_tagree_alt(t_lang(p_cd_sect(), np()), t_alt(t_lang(p_pi(), np()), t_lang(p_comment(), np())), p_cd_sect(), alt(p_pi(), p_comment()));
    let rest = t_alt(t_lang(p_cd_sect(), np()), t_alt(t_lang(p_pi(), np()), t_lang(p_comment(), np())));
    let lrest = alt(p_cd_sect(), alt(p_pi(), p_comment()));
    lemma_tagree_alt(reference_t(cleaf(cr), eleaf(cr, false)), rest, p_reference(), lrest);
    lemma_tagree_alt(et, t_alt(reference_t(cleaf(cr), eleaf(cr, false)), rest), el, alt(p_reference(), lrest));
    let cd = t_opt(t_lang(crate::chardata::p_char_data(), np()));
    let lcd = opt(crate::chardata::p_char_data());
    let item = t_alt(et, t_alt(reference_t(cleaf(cr), eleaf(cr, false)), rest));
    let litem = alt(el, alt(p_reference(), lrest));
    lemma_tagree_cat(item, cd, litem, lcd);
    lemma_tagree_star(t_cat(item, cd), cat(litem, lcd));
    lemma_tagree_cat(cd, t_star(t_cat(item, cd)), lcd, star(cat(litem, lcd)));
}

/// [39] `element`, traced at depth `d`, has a trace exactly for `element_at(d)`.
pub proof fn lemma_tagree_element_at(cr: bool, d: nat)
    ensures
        tagree(element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d), element_at(d)),
    decreases d,
{
    if d == 0 {
        assert forall|s: Seq<u32>| #![trigger element_at(0)(s)] (exists|o: Seq<RefT>| #[trigger] element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), 0)(s, o)) <==> element_at(0)(s) by {}
    } else {
        let dm = (d - 1) as nat;
        let inner = element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), dm);
        lemma_tagree_element_at(cr, dm);
        lemma_tagree_content_with(cr, inner, element_at(dm));
        lemma_tagree_tags(cr);
        lemma_tagree_lang(p_etag(), np());
        lemma_tagree_cat(content_t_with(np(), cleaf(cr), eleaf(cr, false), inner), t_lang(p_etag(), np()), content_with(element_at(dm)), p_etag());
        lemma_tagree_cat(
            stag_t(np(), cleaf(cr), eleaf(cr, true)),
            t_cat(content_t_with(np(), cleaf(cr), eleaf(cr, false), inner), t_lang(p_etag(), np())),
            p_stag(),
            cat(content_with(element_at(dm)), p_etag()),
        );
        lemma_tagree_alt(
            empty_elem_tag_t(np(), cleaf(cr), eleaf(cr, true)),
            t_cat(stag_t(np(), cleaf(cr), eleaf(cr, true)), t_cat(content_t_with(np(), cleaf(cr), eleaf(cr, false), inner), t_lang(p_etag(), np()))),
            p_empty_elem_tag(),
            cat(p_stag(), cat(content_with(element_at(dm)), p_etag())),
        );
        assert(element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d) == element_t_with(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), inner));
        assert(element_at(d) == element_with(element_at(dm)));
    }
}

/// `content_with` keeps `inside`.
proof fn lemma_inside_content_with(r: Seq<u32>, a: Lang, b: Lang)
    requires
        inside(r, a, b),
    ensures
        inside(r, content_with(a), content_with(b)),
{
    let lrest = alt(p_reference(), alt(p_cd_sect(), alt(p_pi(), p_comment())));
    let lcd = opt(crate::chardata::p_char_data());
    lemma_inside_refl(r, lrest);
    lemma_inside_refl(r, lcd);
    lemma_inside_alt(r, a, lrest, b, lrest);
    lemma_inside_cat(r, alt(a, lrest), lcd, alt(b, lrest), lcd);
    lemma_inside_star(r, cat(alt(a, lrest), lcd), cat(alt(b, lrest), lcd));
    lemma_inside_cat(r, lcd, star(cat(alt(a, lrest), lcd)), lcd, star(cat(alt(b, lrest), lcd)));
}

/// An element has references (a trace) exactly when it is an [39] `element`.
pub proof fn lemma_element_t_iff(cr: bool, s: Seq<u32>)
    ensures
        (exists|ns: Seq<RefT>| #[trigger] elt_t(cr)(s, ns)) <==> p_element()(s),
{
    if p_element()(s) {
        let d = choose|d: nat| #[trigger] element_at(d)(s);
        lemma_tagree_element_at(cr, d);
        let ns = choose|o: Seq<RefT>| #[trigger] element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d)(s, o);
        assert(elt_t(cr)(s, ns));
    }
    if exists|ns: Seq<RefT>| #[trigger] elt_t(cr)(s, ns) {
        let ns = choose|ns: Seq<RefT>| #[trigger] elt_t(cr)(s, ns);
        let d = choose|d: nat| #[trigger] element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d)(s, ns);
        lemma_tagree_element_at(cr, d);
        assert(element_at(d)(s));
    }
}

/// A replacement text read in content has references (a trace) exactly when it is [43]
/// `content`.
pub proof fn lemma_content_t_iff(cr: bool, r: Seq<u32>)
    ensures
        (exists|ns: Seq<RefT>| #[trigger] rt_t(cr, false, r, ns)) <==> p_content()(r),
{
    if p_content()(r) {
        let dd = count_of(0x3C, r) + 1;
        crate::interp::element::lemma_element_nests();
        crate::interp::element::lemma_element_fix();
        crate::interp::element::lemma_element_at_iter(dd);
        lemma_fix_in_input(0x3C, crate::interp::element::element_fn(), r, dd);
        assert(inside(r, p_element(), element_at(dd)));
        lemma_inside_content_with(r, p_element(), element_at(dd));
        assert(r.subrange(0, r.len() as int) =~= r);
        assert(content_with(element_at(dd))(r));
        lemma_tagree_element_at(cr, dd);
        lemma_tagree_content_with(cr, element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), dd), element_at(dd));
        let ns = choose|o: Seq<RefT>| #[trigger] content_t_with(np(), cleaf(cr), eleaf(cr, false), element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), dd))(r, o);
        assert(content_t(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true))(r, ns));
        assert(rt_t(cr, false, r, ns));
    }
    if exists|ns: Seq<RefT>| #[trigger] rt_t(cr, false, r, ns) {
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_t(cr, false, r, ns);
        let d = choose|d: nat|
            #[trigger] content_t_with(np(), cleaf(cr), eleaf(cr, false), element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d))(r, ns);
        lemma_tagree_element_at(cr, d);
        lemma_tagree_content_with(cr, element_t_at(np(), cleaf(cr), eleaf(cr, false), eleaf(cr, true), d), element_at(d));
        assert(content_with(element_at(d))(r));
        assert(inside(r, element_at(d), p_element()));
        lemma_inside_content_with(r, element_at(d), p_element());
        assert(r.subrange(0, r.len() as int) =~= r);
    }
}

/// The text a replacement text read in an attribute value must be (§3.3.3, §4.4.5): the
/// language of `att_text_t`.
pub open spec fn att_text() -> Lang {
    star(alt(class(att_text_char()), p_reference()))
}

/// A replacement text read in an attribute value has references (a trace) exactly when it is
/// `att_text`.
pub proof fn lemma_att_t_iff(cr: bool, r: Seq<u32>)
    ensures
        (exists|ns: Seq<RefT>| #[trigger] rt_t(cr, true, r, ns)) <==> att_text()(r),
{
    lemma_tagree_reference(cr, true);
    lemma_tagree_lang(class(att_text_char()), np());
    lemma_tagree_alt(t_lang(class(att_text_char()), np()), reference_t(cleaf(cr), eleaf(cr, true)), class(att_text_char()), p_reference());
    lemma_tagree_star(t_alt(t_lang(class(att_text_char()), np()), reference_t(cleaf(cr), eleaf(cr, true))), alt(class(att_text_char()), p_reference()));
    if att_text()(r) {
        let ns = choose|o: Seq<RefT>| #[trigger] att_text_t(np(), cleaf(cr), eleaf(cr, true))(r, o);
        assert(rt_t(cr, true, r, ns));
    }
    if exists|ns: Seq<RefT>| #[trigger] rt_t(cr, true, r, ns) {
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_t(cr, true, r, ns);
        assert(att_text_t(np(), cleaf(cr), eleaf(cr, true))(r, ns));
    }
}

/// The traced grammars with the leaves of `cr` have a trace exactly for the strings in the
/// grammar, and then exactly one, the machine's.
pub proof fn lemma_scan_g(cr: bool)
    ensures
        forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] elt_t(cr)(s, ns) <==> (p_element()(s) && ns == scan(cr, Sc::Content, s).1),
        forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(cr, false, r, ns) <==> (p_content()(r) && ns == scan(cr, Sc::Content, r).1),
        forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(cr, true, r, ns) <==> (att_text()(r) && ns == scan(cr, Sc::Atx, r).1),
{
    lemma_scanned_g(cr);
    assert forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] elt_t(cr)(s, ns) <==> (p_element()(s) && ns == scan(cr, Sc::Content, s).1) by {
        lemma_element_t_iff(cr, s);
        if p_element()(s) && ns == scan(cr, Sc::Content, s).1 {
            let o = choose|o: Seq<RefT>| #[trigger] elt_t(cr)(s, o);
            assert(scan(cr, Sc::Content, s) == (Sc::Content, o));
        }
    }
    assert forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(cr, false, r, ns) <==> (p_content()(r) && ns == scan(cr, Sc::Content, r).1) by {
        lemma_content_t_iff(cr, r);
        if p_content()(r) && ns == scan(cr, Sc::Content, r).1 {
            let o = choose|o: Seq<RefT>| #[trigger] rt_t(cr, false, r, o);
            assert(scan(cr, Sc::Content, r) == (Sc::Content, o));
        }
    }
    assert forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_t(cr, true, r, ns) <==> (att_text()(r) && ns == scan(cr, Sc::Atx, r).1) by {
        lemma_att_t_iff(cr, r);
        if att_text()(r) && ns == scan(cr, Sc::Atx, r).1 {
            let o = choose|o: Seq<RefT>| #[trigger] rt_t(cr, true, r, o);
            assert(scan(cr, Sc::Atx, r) == (Sc::Atx, o));
        }
    }
}


/// **The references of a string are the machine's output**: an element, or a replacement text
/// read in content or in an attribute value, has a trace exactly when it is in the grammar,
/// and then exactly one, the machine's.
pub proof fn lemma_refs_scan()
    ensures
        forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] element_refs()(s, ns) <==> (p_element()(s) && ns == scan(false, Sc::Content, s).1),
        forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_refs(false, r, ns) <==> (p_content()(r) && ns == scan(false, Sc::Content, r).1),
        forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_refs(true, r, ns) <==> (att_text()(r) && ns == scan(false, Sc::Atx, r).1),
{
    lemma_leaves();
    lemma_scan_g(false);
    assert forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_refs(false, r, ns) <==> (p_content()(r) && ns == scan(false, Sc::Content, r).1) by {
        assert(rt_t(false, false, r, ns) == rt_refs(false, r, ns));
    }
    assert forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_refs(true, r, ns) <==> (att_text()(r) && ns == scan(false, Sc::Atx, r).1) by {
        assert(rt_t(false, true, r, ns) == rt_refs(true, r, ns));
    }
}

/// **The character references of a string are the machine's output with `cr`** (decision
/// 0010): an element, or a replacement text read in content or in an attribute value, has a
/// trace of its `CharRef`s exactly when it is in the grammar, and then exactly one.
pub proof fn lemma_char_refs_scan()
    ensures
        forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] element_char_refs()(s, ns) <==> (p_element()(s) && ns == scan(true, Sc::Content, s).1),
        forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_char_refs(false, r, ns) <==> (p_content()(r) && ns == scan(true, Sc::Content, r).1),
        forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_char_refs(true, r, ns) <==> (att_text()(r) && ns == scan(true, Sc::Atx, r).1),
{
    lemma_leaves();
    lemma_scan_g(true);
    assert forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_char_refs(false, r, ns) <==> (p_content()(r) && ns == scan(true, Sc::Content, r).1) by {
        assert(rt_t(true, false, r, ns) == rt_char_refs(false, r, ns));
    }
    assert forall|r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_char_refs(true, r, ns) <==> (att_text()(r) && ns == scan(true, Sc::Atx, r).1) by {
        assert(rt_t(true, true, r, ns) == rt_char_refs(true, r, ns));
    }
}

/// Every item of a trace of character references is a [66] `CharRef` (decision 0010).
pub proof fn lemma_char_refs_are_char_refs()
    ensures
        forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] element_char_refs()(s, ns) ==> items_ok(true, ns),
        forall|a: bool, r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_char_refs(a, r, ns) ==> items_ok(true, ns),
{
    lemma_leaves();
    lemma_scanned_g(true);
    assert forall|a: bool, r: Seq<u32>, ns: Seq<RefT>| #[trigger] rt_char_refs(a, r, ns) implies items_ok(true, ns) by {
        assert(rt_t(true, a, r, ns) == rt_char_refs(a, r, ns));
        if a {
            assert(rt_t(true, true, r, ns));
        } else {
            assert(rt_t(true, false, r, ns));
        }
    }
}

/// An element has references (a trace) exactly when it is an [39] `element`.
pub proof fn lemma_element_refs_iff(s: Seq<u32>)
    ensures
        (exists|ns: Seq<RefT>| #[trigger] element_refs()(s, ns)) <==> p_element()(s),
{
    lemma_leaves();
    lemma_element_t_iff(false, s);
}

/// A replacement text read in content has references (a trace) exactly when it is [43]
/// `content`.
pub proof fn lemma_content_refs_iff(r: Seq<u32>)
    ensures
        (exists|ns: Seq<RefT>| #[trigger] rt_refs(false, r, ns)) <==> p_content()(r),
{
    lemma_leaves();
    lemma_content_t_iff(false, r);
    if p_content()(r) {
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_t(false, false, r, ns);
        assert(rt_refs(false, r, ns));
    }
    if exists|ns: Seq<RefT>| #[trigger] rt_refs(false, r, ns) {
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(false, r, ns);
        assert(rt_t(false, false, r, ns));
    }
}

/// A replacement text read in an attribute value has references (a trace) exactly when it is
/// `att_text`.
pub proof fn lemma_att_refs_iff(r: Seq<u32>)
    ensures
        (exists|ns: Seq<RefT>| #[trigger] rt_refs(true, r, ns)) <==> att_text()(r),
{
    lemma_leaves();
    lemma_att_t_iff(false, r);
    if att_text()(r) {
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_t(false, true, r, ns);
        assert(rt_refs(true, r, ns));
    }
    if exists|ns: Seq<RefT>| #[trigger] rt_refs(true, r, ns) {
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(true, r, ns);
        assert(rt_t(false, true, r, ns));
    }
}


// --- The executable machine ---------------------------------------------------------------------

/// Where a reference returns to (executable).
#[derive(Clone, Copy)]
pub enum RetX {
    Content,
    Adq,
    Asq,
    Atx,
}

// --- Attribute-list declarations (decision 0009) ----------------------------------------------
//
// In a tag the machine passes over every character but a quote or `>`. An [52] `AttlistDecl`
// has quotes only around the [10] `AttValue`s of its defaults, and `>` only at its end: scanned
// from a tag, it emits the references of its default values.

/// A character a tag leaves alone: not a quote or `>`.
pub open spec fn tag_plain(c: u32) -> bool {
    c != 0x22 && c != 0x27 && c != 0x3E
}

pub proof fn lemma_scan_tag_plain(cr: bool, s: Seq<u32>)
    requires
        forall|i: int| 0 <= i < s.len() ==> tag_plain(#[trigger] s[i]),
    ensures
        scan(cr, Sc::Tag, s) == (Sc::Tag, Seq::<RefT>::empty()),
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.subrange(1, s.len() as int);
        assert forall|i: int| 0 <= i < rest.len() implies tag_plain(#[trigger] rest[i]) by {
            assert(rest[i] == s[i + 1]);
        }
        lemma_scan_tag_plain(cr, rest);
        lemma_scan_cons(cr, Sc::Tag, s[0], rest);
        assert(seq![s[0]] + rest =~= s);
        assert(tag_plain(s[0]));
        assert(Seq::<RefT>::empty() + Seq::<RefT>::empty() =~= Seq::<RefT>::empty());
    }
}

/// A literal without a quote or `>` leaves a tag as it is.
pub(crate) proof fn lemma_lcons_tag_lit(cr: bool, t: Seq<u32>)
    requires
        forall|i: int| 0 <= i < t.len() ==> tag_plain(#[trigger] t[i]),
    ensures
        lcons(cr, lit(t), Sc::Tag, Sc::Tag),
{
    lemma_scan_tag_plain(cr, t);
}

/// The keywords and punctuation of [52]-[60] leave a tag as they are.
pub proof fn lemma_lcons_attlist_lits(cr: bool)
    ensures
        lcons(cr, lit(str("<!ATTLIST")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("#REQUIRED")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("#IMPLIED")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("#FIXED")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("CDATA")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("ID")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("IDREF")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("IDREFS")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("ENTITY")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("ENTITIES")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("NMTOKEN")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("NMTOKENS")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("NOTATION")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("(")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str(")")), Sc::Tag, Sc::Tag),
        lcons(cr, lit(str("|")), Sc::Tag, Sc::Tag),
{
    reveal_strlit("<!ATTLIST");
    reveal_strlit("#REQUIRED");
    reveal_strlit("#IMPLIED");
    reveal_strlit("#FIXED");
    reveal_strlit("CDATA");
    reveal_strlit("ID");
    reveal_strlit("IDREF");
    reveal_strlit("IDREFS");
    reveal_strlit("ENTITY");
    reveal_strlit("ENTITIES");
    reveal_strlit("NMTOKEN");
    reveal_strlit("NMTOKENS");
    reveal_strlit("NOTATION");
    reveal_strlit("(");
    reveal_strlit(")");
    reveal_strlit("|");
    lemma_lcons_tag_lit(cr, str("<!ATTLIST"));
    lemma_lcons_tag_lit(cr, str("#REQUIRED"));
    lemma_lcons_tag_lit(cr, str("#IMPLIED"));
    lemma_lcons_tag_lit(cr, str("#FIXED"));
    lemma_lcons_tag_lit(cr, str("CDATA"));
    lemma_lcons_tag_lit(cr, str("ID"));
    lemma_lcons_tag_lit(cr, str("IDREF"));
    lemma_lcons_tag_lit(cr, str("IDREFS"));
    lemma_lcons_tag_lit(cr, str("ENTITY"));
    lemma_lcons_tag_lit(cr, str("ENTITIES"));
    lemma_lcons_tag_lit(cr, str("NMTOKEN"));
    lemma_lcons_tag_lit(cr, str("NMTOKENS"));
    lemma_lcons_tag_lit(cr, str("NOTATION"));
    lemma_lcons_tag_lit(cr, str("("));
    lemma_lcons_tag_lit(cr, str(")"));
    lemma_lcons_tag_lit(cr, str("|"));
}

/// [54] `AttType` leaves a tag as it is.
pub proof fn lemma_lcons_att_type(cr: bool)
    ensures
        lcons(cr, p_att_type(), Sc::Tag, Sc::Tag),
{
    let t = Sc::Tag;
    lemma_lcons_attlist_lits(cr);
    lemma_lcons_names(cr);
    lemma_lcons_s(cr);
    assert(name_inert(cr, Sc::Tag));
    lemma_lcons_class(cr, name_char(), t, t);
    lemma_lcons_plus(cr, class(name_char()), t);
    let os = opt(p_s());
    let bar = lit(str("|"));
    // [56]
    lemma_lcons_alt(cr, lit(str("NMTOKEN")), lit(str("NMTOKENS")), t, t);
    lemma_lcons_alt(cr, lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))), t, t);
    lemma_lcons_alt(cr, lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))), t, t);
    lemma_lcons_alt(cr,
        lit(str("IDREFS")),
        alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS"))))),
        t,
        t,
    );
    lemma_lcons_alt(cr,
        lit(str("IDREF")),
        alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))))),
        t,
        t,
    );
    lemma_lcons_alt(cr,
        lit(str("ID")),
        alt(
            lit(str("IDREF")),
            alt(lit(str("IDREFS")), alt(lit(str("ENTITY")), alt(lit(str("ENTITIES")), alt(lit(str("NMTOKEN")), lit(str("NMTOKENS")))))),
        ),
        t,
        t,
    );
    assert(lcons(cr, p_tokenized_type(), t, t));
    // [58]
    lemma_lcons_cat(cr, os, p_name_grammar(), t, t, t);
    lemma_lcons_cat(cr, bar, cat(os, p_name_grammar()), t, t, t);
    lemma_lcons_cat(cr, os, cat(bar, cat(os, p_name_grammar())), t, t, t);
    lemma_lcons_star(cr, notation_type_more(), t);
    lemma_lcons_cat(cr, os, lit(str(")")), t, t, t);
    lemma_lcons_cat(cr, star(notation_type_more()), cat(os, lit(str(")"))), t, t, t);
    lemma_lcons_cat(cr, p_name_grammar(), cat(star(notation_type_more()), cat(os, lit(str(")")))), t, t, t);
    lemma_lcons_cat(cr, os, cat(p_name_grammar(), cat(star(notation_type_more()), cat(os, lit(str(")"))))), t, t, t);
    lemma_lcons_cat(cr, lit(str("(")), cat(os, cat(p_name_grammar(), cat(star(notation_type_more()), cat(os, lit(str(")")))))), t, t, t);
    lemma_lcons_cat(cr,
        p_s(),
        cat(lit(str("(")), cat(os, cat(p_name_grammar(), cat(star(notation_type_more()), cat(os, lit(str(")"))))))),
        t,
        t,
        t,
    );
    lemma_lcons_cat(cr,
        lit(str("NOTATION")),
        cat(p_s(), cat(lit(str("(")), cat(os, cat(p_name_grammar(), cat(star(notation_type_more()), cat(os, lit(str(")")))))))),
        t,
        t,
        t,
    );
    assert(lcons(cr, p_notation_type(), t, t));
    // [59]
    lemma_lcons_cat(cr, os, p_nmtoken(), t, t, t);
    lemma_lcons_cat(cr, bar, cat(os, p_nmtoken()), t, t, t);
    lemma_lcons_cat(cr, os, cat(bar, cat(os, p_nmtoken())), t, t, t);
    lemma_lcons_star(cr, enumeration_more(), t);
    lemma_lcons_cat(cr, star(enumeration_more()), cat(os, lit(str(")"))), t, t, t);
    lemma_lcons_cat(cr, p_nmtoken(), cat(star(enumeration_more()), cat(os, lit(str(")")))), t, t, t);
    lemma_lcons_cat(cr, os, cat(p_nmtoken(), cat(star(enumeration_more()), cat(os, lit(str(")"))))), t, t, t);
    lemma_lcons_cat(cr, lit(str("(")), cat(os, cat(p_nmtoken(), cat(star(enumeration_more()), cat(os, lit(str(")")))))), t, t, t);
    assert(lcons(cr, p_enumeration(), t, t));
    lemma_lcons_alt(cr, p_notation_type(), p_enumeration(), t, t);
    lemma_lcons_alt(cr, p_tokenized_type(), p_enumerated_type(), t, t);
    lemma_lcons_alt(cr, p_string_type(), alt(p_tokenized_type(), p_enumerated_type()), t, t);
}

/// [53] `AttDef` leaves a tag as it is, emitting the references of its default value.
pub proof fn lemma_tcons_att_def(cr: bool)
    ensures
        tcons(cr, att_def_t(np(), cleaf(cr), eleaf(cr, true)), Sc::Tag, Sc::Tag),
{
    let t = Sc::Tag;
    let ea = eleaf(cr, true);
    lemma_leaves();
    lemma_lcons_attlist_lits(cr);
    lemma_lcons_att_type(cr);
    lemma_lcons_names(cr);
    lemma_lcons_s(cr);
    lemma_lcons_tag_lits(cr);
    lemma_tcons_att_value(cr);
    lemma_tcons_lang(cr, lit(str("#REQUIRED")), t, t);
    lemma_tcons_lang(cr, lit(str("#IMPLIED")), t, t);
    lemma_tcons_lang(cr, lit(str("#FIXED")), t, t);
    lemma_tcons_lang(cr, p_s(), t, t);
    lemma_tcons_lang(cr, p_name_grammar(), t, t);
    lemma_tcons_lang(cr, p_att_type(), t, t);
    lemma_tcons_lang(cr, lit(str("<!ATTLIST")), t, t);
    lemma_tcons_lang(cr, lit(str(">")), t, Sc::Content);
    let fixed = t_cat(t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()));
    lemma_tcons_cat(cr, t_lang(lit(str("#FIXED")), np()), t_lang(p_s(), np()), t, t, t);
    lemma_tcons_opt(cr, fixed, t);
    lemma_tcons_cat(cr, t_opt(fixed), att_value_t(np(), cleaf(cr), ea), t, t, t);
    lemma_tcons_alt(cr, t_lang(lit(str("#IMPLIED")), np()), t_cat(t_opt(fixed), att_value_t(np(), cleaf(cr), ea)), t, t);
    lemma_tcons_alt(cr,
        t_lang(lit(str("#REQUIRED")), np()),
        t_alt(t_lang(lit(str("#IMPLIED")), np()), t_cat(t_opt(fixed), att_value_t(np(), cleaf(cr), ea))),
        t,
        t,
    );
    let dd = default_decl_t(np(), cleaf(cr), ea);
    assert(tcons(cr, dd, t, t));
    let s_ = t_lang(p_s(), np());
    lemma_tcons_cat(cr, s_, dd, t, t, t);
    lemma_tcons_cat(cr, t_lang(p_att_type(), np()), t_cat(s_, dd), t, t, t);
    lemma_tcons_cat(cr, s_, t_cat(t_lang(p_att_type(), np()), t_cat(s_, dd)), t, t, t);
    lemma_tcons_cat(cr, t_lang(p_name_grammar(), np()), t_cat(s_, t_cat(t_lang(p_att_type(), np()), t_cat(s_, dd))), t, t, t);
    lemma_tcons_cat(cr, s_, t_cat(t_lang(p_name_grammar(), np()), t_cat(s_, t_cat(t_lang(p_att_type(), np()), t_cat(s_, dd)))), t, t, t);
}

/// [52] `AttlistDecl` takes the machine from a tag to content, emitting the references of its
/// default values.
pub(crate) proof fn lemma_tcons_attlist(cr: bool)
    ensures
        tcons(cr, attlist_decl_t(np(), cleaf(cr), eleaf(cr, true)), Sc::Tag, Sc::Content),
{
    let t = Sc::Tag;
    let ea = eleaf(cr, true);
    lemma_leaves();
    lemma_lcons_attlist_lits(cr);
    lemma_lcons_names(cr);
    lemma_lcons_s(cr);
    lemma_lcons_tag_lits(cr);
    lemma_tcons_lang(cr, p_s(), t, t);
    lemma_tcons_lang(cr, p_name_grammar(), t, t);
    lemma_tcons_lang(cr, lit(str("<!ATTLIST")), t, t);
    lemma_tcons_lang(cr, lit(str(">")), t, Sc::Content);
    let s_ = t_lang(p_s(), np());
    lemma_tcons_att_def(cr);
    let ad = att_def_t(np(), cleaf(cr), ea);
    lemma_tcons_star(cr, ad, t);
    lemma_tcons_opt(cr, s_, t);
    let gt = t_lang(lit(str(">")), np());
    lemma_tcons_cat(cr, t_opt(s_), gt, t, t, Sc::Content);
    lemma_tcons_cat(cr, t_star(ad), t_cat(t_opt(s_), gt), t, t, Sc::Content);
    lemma_tcons_cat(cr, t_lang(p_name_grammar(), np()), t_cat(t_star(ad), t_cat(t_opt(s_), gt)), t, t, Sc::Content);
    lemma_tcons_cat(cr, s_, t_cat(t_lang(p_name_grammar(), np()), t_cat(t_star(ad), t_cat(t_opt(s_), gt))), t, t, Sc::Content);
    lemma_tcons_cat(cr,
        t_lang(lit(str("<!ATTLIST")), np()),
        t_cat(s_, t_cat(t_lang(p_name_grammar(), np()), t_cat(t_star(ad), t_cat(t_opt(s_), gt)))),
        t,
        t,
        Sc::Content,
    );
}

/// The traced [53] has a trace exactly for the strings of [53].
pub proof fn lemma_tagree_att_def(cr: bool)
    ensures
        tagree(att_def_t(np(), cleaf(cr), eleaf(cr, true)), p_att_def()),
{
    let ea = eleaf(cr, true);
    lemma_leaves();
    lemma_tagree_tags(cr);
    assert(tagree(att_value_t(np(), cleaf(cr), ea), p_att_value()));
    lemma_tagree_lang(lit(str("#REQUIRED")), np());
    lemma_tagree_lang(lit(str("#IMPLIED")), np());
    lemma_tagree_lang(lit(str("#FIXED")), np());
    lemma_tagree_lang(p_s(), np());
    lemma_tagree_lang(p_name_grammar(), np());
    lemma_tagree_lang(p_att_type(), np());
    lemma_tagree_lang(lit(str("<!ATTLIST")), np());
    lemma_tagree_lang(lit(str(">")), np());
    let s_ = t_lang(p_s(), np());
    let fixed = t_cat(t_lang(lit(str("#FIXED")), np()), s_);
    lemma_tagree_cat(t_lang(lit(str("#FIXED")), np()), s_, lit(str("#FIXED")), p_s());
    lemma_tagree_opt(fixed, cat(lit(str("#FIXED")), p_s()));
    lemma_tagree_cat(t_opt(fixed), att_value_t(np(), cleaf(cr), ea), opt(cat(lit(str("#FIXED")), p_s())), p_att_value());
    lemma_tagree_alt(
        t_lang(lit(str("#IMPLIED")), np()),
        t_cat(t_opt(fixed), att_value_t(np(), cleaf(cr), ea)),
        lit(str("#IMPLIED")),
        cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value()),
    );
    lemma_tagree_alt(
        t_lang(lit(str("#REQUIRED")), np()),
        t_alt(t_lang(lit(str("#IMPLIED")), np()), t_cat(t_opt(fixed), att_value_t(np(), cleaf(cr), ea))),
        lit(str("#REQUIRED")),
        alt(lit(str("#IMPLIED")), cat(opt(cat(lit(str("#FIXED")), p_s())), p_att_value())),
    );
    let dd = default_decl_t(np(), cleaf(cr), ea);
    assert(tagree(dd, p_default_decl()));
    lemma_tagree_cat(s_, dd, p_s(), p_default_decl());
    lemma_tagree_cat(t_lang(p_att_type(), np()), t_cat(s_, dd), p_att_type(), cat(p_s(), p_default_decl()));
    lemma_tagree_cat(s_, t_cat(t_lang(p_att_type(), np()), t_cat(s_, dd)), p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())));
    lemma_tagree_cat(
        t_lang(p_name_grammar(), np()),
        t_cat(s_, t_cat(t_lang(p_att_type(), np()), t_cat(s_, dd))),
        p_name_grammar(),
        cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl()))),
    );
    lemma_tagree_cat(
        s_,
        t_cat(t_lang(p_name_grammar(), np()), t_cat(s_, t_cat(t_lang(p_att_type(), np()), t_cat(s_, dd)))),
        p_s(),
        cat(p_name_grammar(), cat(p_s(), cat(p_att_type(), cat(p_s(), p_default_decl())))),
    );
}

/// The traced [52] has a trace exactly for the strings of [52].
pub(crate) proof fn lemma_tagree_attlist(cr: bool)
    ensures
        tagree(attlist_decl_t(np(), cleaf(cr), eleaf(cr, true)), p_attlist_decl()),
{
    let ea = eleaf(cr, true);
    lemma_leaves();
    lemma_tagree_lang(lit(str("<!ATTLIST")), np());
    lemma_tagree_lang(lit(str(">")), np());
    lemma_tagree_lang(p_s(), np());
    lemma_tagree_lang(p_name_grammar(), np());
    let s_ = t_lang(p_s(), np());
    lemma_tagree_att_def(cr);
    let ad = att_def_t(np(), cleaf(cr), ea);
    lemma_tagree_star(ad, p_att_def());
    lemma_tagree_opt(s_, p_s());
    let gt = t_lang(lit(str(">")), np());
    lemma_tagree_cat(t_opt(s_), gt, opt(p_s()), lit(str(">")));
    lemma_tagree_cat(t_star(ad), t_cat(t_opt(s_), gt), star(p_att_def()), cat(opt(p_s()), lit(str(">"))));
    lemma_tagree_cat(
        t_lang(p_name_grammar(), np()),
        t_cat(t_star(ad), t_cat(t_opt(s_), gt)),
        p_name_grammar(),
        cat(star(p_att_def()), cat(opt(p_s()), lit(str(">")))),
    );
    lemma_tagree_cat(
        s_,
        t_cat(t_lang(p_name_grammar(), np()), t_cat(t_star(ad), t_cat(t_opt(s_), gt))),
        p_s(),
        cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">"))))),
    );
    lemma_tagree_cat(
        t_lang(lit(str("<!ATTLIST")), np()),
        t_cat(s_, t_cat(t_lang(p_name_grammar(), np()), t_cat(t_star(ad), t_cat(t_opt(s_), gt)))),
        lit(str("<!ATTLIST")),
        cat(p_s(), cat(p_name_grammar(), cat(star(p_att_def()), cat(opt(p_s()), lit(str(">")))))),
    );
}

/// **The references of an attribute-list declaration's default values are the machine's
/// output from a tag**: an `AttlistDecl` has exactly one trace, the machine's.
pub proof fn lemma_attlist_default_refs_scan()
    ensures
        forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] attlist_default_refs()(s, ns) <==> (p_attlist_decl()(s) && ns == scan(false, Sc::Tag, s).1),
{
    lemma_tcons_attlist(false);
    lemma_tagree_attlist(false);
    assert(cleaf(false) == np());
    assert(eleaf(false, true) == name_leaf(true));
    assert(attlist_decl_t(np(), cleaf(false), eleaf(false, true)) == attlist_default_refs());
    assert forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] attlist_default_refs()(s, ns) <==> (p_attlist_decl()(s) && ns == scan(false, Sc::Tag, s).1) by {
        if p_attlist_decl()(s) && ns == scan(false, Sc::Tag, s).1 {
            let o = choose|o: Seq<RefT>| #[trigger] attlist_default_refs()(s, o);
            assert(scan(false, Sc::Tag, s) == (Sc::Content, o));
        }
    }
}

/// **The references of an [10] `AttValue` are the machine's output from a tag**: an `AttValue`
/// has exactly one trace, the machine's.
pub proof fn lemma_att_value_refs_scan()
    ensures
        forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] att_value_t(np(), np(), name_leaf(true))(s, ns) <==> (p_att_value()(s) && ns == scan(
            false,
            Sc::Tag,
            s,
        ).1),
{
    lemma_tcons_att_value(false);
    lemma_tagree_tags(false);
    assert(cleaf(false) == np());
    assert(eleaf(false, true) == name_leaf(true));
    assert forall|s: Seq<u32>, ns: Seq<RefT>| #[trigger] att_value_t(np(), np(), name_leaf(true))(s, ns) <==> (p_att_value()(s) && ns
        == scan(false, Sc::Tag, s).1) by {
        if p_att_value()(s) && ns == scan(false, Sc::Tag, s).1 {
            let o = choose|o: Seq<RefT>| #[trigger] att_value_t(np(), np(), name_leaf(true))(s, o);
            assert(scan(false, Sc::Tag, s) == (Sc::Tag, o));
        }
    }
}

/// The machine's state (executable): a reference being read is kept as the position after its
/// `&`.
#[derive(Clone, Copy)]
pub enum ScX {
    Content,
    Lt,
    Bang,
    BangDash,
    Com(u8),
    Cdo(u8),
    Cd(u8),
    Pi(u8),
    ETag,
    Tag,
    Adq,
    Asq,
    Atx,
    Rf(RetX, usize),
}

pub open spec fn ret_view(r: RetX) -> Ret {
    match r {
        RetX::Content => Ret::Content,
        RetX::Adq => Ret::Adq,
        RetX::Asq => Ret::Asq,
        RetX::Atx => Ret::Atx,
    }
}

/// The state `q` stands for after reading `s[..i]`.
pub open spec fn sc_view(q: ScX, s: Seq<u32>, i: int) -> Sc {
    match q {
        ScX::Content => Sc::Content,
        ScX::Lt => Sc::Lt,
        ScX::Bang => Sc::Bang,
        ScX::BangDash => Sc::BangDash,
        ScX::Com(k) => Sc::Com(k as nat),
        ScX::Cdo(k) => Sc::Cdo(k as nat),
        ScX::Cd(k) => Sc::Cd(k as nat),
        ScX::Pi(k) => Sc::Pi(k as nat),
        ScX::ETag => Sc::ETag,
        ScX::Tag => Sc::Tag,
        ScX::Adq => Sc::Adq,
        ScX::Asq => Sc::Asq,
        ScX::Atx => Sc::Atx,
        ScX::Rf(r, start) => Sc::Rf(ret_view(r), s.subrange(start as int, i)),
    }
}

/// The counts in the executable state stay small.
pub open spec fn sc_ok(q: ScX, i: int) -> bool {
    match q {
        ScX::Com(k) => k <= 2,
        ScX::Cdo(k) => k <= 5,
        ScX::Cd(k) => k <= 2,
        ScX::Pi(k) => k <= 1,
        ScX::Rf(r, start) => start <= i,
        _ => true,
    }
}

/// A trace (executable) as the spec sees it.
pub open spec fn refs_view(v: Seq<(bool, Vec<u32>)>) -> Seq<RefT> {
    v.map_values(|p: (bool, Vec<u32>)| (p.0, p.1@))
}

fn ret_state_x(r: RetX) -> (q: ScX)
    ensures
        forall|s: Seq<u32>, i: int| sc_view(q, s, i) == ret_state(ret_view(r)),
        !(q is Rf),
{
    match r {
        RetX::Content => ScX::Content,
        RetX::Adq => ScX::Adq,
        RetX::Asq => ScX::Asq,
        RetX::Atx => ScX::Atx,
    }
}

/// One step of the machine (executable), at position `i` of `s`; it may emit one reference.
fn step_x(q: ScX, s: &[u32], i: usize, cr: bool) -> (res: (ScX, Option<(bool, Vec<u32>)>))
    requires
        i < s@.len(),
        sc_ok(q, i as int),
    ensures
        sc_ok(res.0, i + 1),
        sc_view(res.0, s@, i + 1) == step(cr, sc_view(q, s@, i as int), s@[i as int]).0,
        step(cr, sc_view(q, s@, i as int), s@[i as int]).1 == match res.1 {
            Some(x) => seq![(x.0, x.1@)],
            None => Seq::<RefT>::empty(),
        },
{
    let c = s[i];
    let ghost b = sc_view(q, s@, i as int);
    match q {
        ScX::Content => (if c == 0x3C {
            ScX::Lt
        } else if c == 0x26 {
            proof {
                assert(s@.subrange(i + 1, i + 1) =~= Seq::<u32>::empty());
            }
            ScX::Rf(RetX::Content, i + 1)
        } else {
            ScX::Content
        }, None),
        ScX::Lt => (if c == 0x21 {
            ScX::Bang
        } else if c == 0x3F {
            ScX::Pi(0)
        } else if c == 0x2F {
            ScX::ETag
        } else {
            ScX::Tag
        }, None),
        ScX::Bang => (if c == 0x2D {
            ScX::BangDash
        } else if c == 0x5B {
            ScX::Cdo(0)
        } else {
            ScX::Content
        }, None),
        ScX::BangDash => (ScX::Com(0), None),
        ScX::Com(k) => (if c == 0x2D {
            ScX::Com(if k >= 2 {
                2
            } else {
                k + 1
            })
        } else if c == 0x3E && k >= 2 {
            ScX::Content
        } else {
            ScX::Com(0)
        }, None),
        ScX::Cdo(k) => (if k >= 5 {
            ScX::Cd(0)
        } else {
            ScX::Cdo(k + 1)
        }, None),
        ScX::Cd(k) => (if c == 0x5D {
            ScX::Cd(if k >= 2 {
                2
            } else {
                k + 1
            })
        } else if c == 0x3E && k >= 2 {
            ScX::Content
        } else {
            ScX::Cd(0)
        }, None),
        ScX::Pi(k) => (if c == 0x3F {
            ScX::Pi(1)
        } else if c == 0x3E && k >= 1 {
            ScX::Content
        } else {
            ScX::Pi(0)
        }, None),
        ScX::ETag => (if c == 0x3E {
            ScX::Content
        } else {
            ScX::ETag
        }, None),
        ScX::Tag => (if c == 0x22 {
            ScX::Adq
        } else if c == 0x27 {
            ScX::Asq
        } else if c == 0x3E {
            ScX::Content
        } else {
            ScX::Tag
        }, None),
        ScX::Adq => (if c == 0x22 {
            ScX::Tag
        } else if c == 0x26 {
            proof {
                assert(s@.subrange(i + 1, i + 1) =~= Seq::<u32>::empty());
            }
            ScX::Rf(RetX::Adq, i + 1)
        } else {
            ScX::Adq
        }, None),
        ScX::Asq => (if c == 0x27 {
            ScX::Tag
        } else if c == 0x26 {
            proof {
                assert(s@.subrange(i + 1, i + 1) =~= Seq::<u32>::empty());
            }
            ScX::Rf(RetX::Asq, i + 1)
        } else {
            ScX::Asq
        }, None),
        ScX::Atx => (if c == 0x26 {
            proof {
                assert(s@.subrange(i + 1, i + 1) =~= Seq::<u32>::empty());
            }
            ScX::Rf(RetX::Atx, i + 1)
        } else {
            ScX::Atx
        }, None),
        ScX::Rf(r, start) => {
            if c == 0x3B {
                let q2 = ret_state_x(r);
                let att = !matches!(r, RetX::Content);
                if i > start && (s[start] == 0x23) == cr {
                    let name = slice_subrange(s, start, i);
                    let mut v: Vec<u32> = Vec::new();
                    if cr {
                        v.push(0x26);
                    }
                    let ghost v0 = v@;
                    let mut j: usize = 0;
                    while j < name.len()
                        invariant
                            j <= name@.len(),
                            v@ == v0 + name@.subrange(0, j as int),
                        decreases name@.len() - j,
                    {
                        v.push(name[j]);
                        proof {
                            assert(v0 + name@.subrange(0, j + 1) =~= (v0 + name@.subrange(0, j as int)).push(name@[j as int]));
                        }
                        j += 1;
                    }
                    if cr {
                        v.push(0x3B);
                    }
                    proof {
                        assert(name@.subrange(0, name@.len() as int) =~= name@);
                        assert(s@.subrange(start as int, i as int)[0] == s@[start as int]);
                        if cr {
                            assert(v@ =~= seq![0x26u32] + name@ + seq![0x3Bu32]);
                        } else {
                            assert(v@ =~= name@);
                        }
                    }
                    (q2, Some((att && !cr, v)))
                } else {
                    proof {
                        if i > start {
                            assert(s@.subrange(start as int, i as int)[0] == s@[start as int]);
                        }
                    }
                    (q2, None)
                }
            } else {
                proof {
                    assert(s@.subrange(start as int, i as int).push(c) =~= s@.subrange(start as int, i + 1));
                }
                (ScX::Rf(r, start), None)
            }
        },
    }
}

/// Executable: the machine run over `s` from `q0` (content, or an attribute value's
/// replacement text): what it emits.
fn scan_x(s: &[u32], q0: ScX, cr: bool) -> (out: Vec<(bool, Vec<u32>)>)
    requires
        q0 is Content || q0 is Atx || q0 is Tag,
    ensures
        refs_view(out@) == scan(cr, sc_view(q0, s@, 0), s@).1,
{
    let mut q = q0;
    let mut out: Vec<(bool, Vec<u32>)> = Vec::new();
    let mut i: usize = 0;
    proof {
        assert(s@.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(refs_view(out@) =~= Seq::<RefT>::empty());
    }
    while i < s.len()
        invariant
            q0 is Content || q0 is Atx || q0 is Tag,
            i <= s@.len(),
            sc_ok(q, i as int),
            sc_view(q, s@, i as int) == scan(cr, sc_view(q0, s@, 0), s@.subrange(0, i as int)).0,
            refs_view(out@) == scan(cr, sc_view(q0, s@, 0), s@.subrange(0, i as int)).1,
        decreases s@.len() - i,
    {
        let ghost out0 = out@;
        let (q2, e) = step_x(q, s, i, cr);
        proof {
            let p = s@.subrange(0, i + 1);
            assert(p.drop_last() =~= s@.subrange(0, i as int));
            assert(p.last() == s@[i as int]);
        }
        if let Some(x) = e {
            out.push(x);
            proof {
                assert(refs_view(out@) =~= refs_view(out0) + seq![(x.0, x.1@)]);
            }
        } else {
            proof {
                assert(refs_view(out@) =~= refs_view(out0) + Seq::<RefT>::empty());
            }
        }
        q = q2;
        i += 1;
    }
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
    out
}

/// `att_text_char`, executable.
fn is_att_text_char(c: u32) -> (r: bool)
    ensures
        r == att_text_char()(c),
{
    c != 0x3C && c != 0x26 && is_char(c)
}

/// Executable check of `att_text`.
fn is_att_text(s: &[u32]) -> (r: bool)
    ensures
        r == att_text()(s@),
{
    len_below_max(s);
    let cl = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, class(att_text_char()), r@),
        { w_class(s, k, &is_att_text_char, Ghost(att_text_char())) };
    let item = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(class(att_text_char()), p_reference()), r@),
        { w_alt(s, k, &cl, &w_reference, Ghost(class(att_text_char())), Ghost(p_reference())) };
    let e = w_star(s, 0, &item, Ghost(alt(class(att_text_char()), p_reference())));
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
    e.get(s.len())
}

/// Executable: the references of the element `s`, if it is an [39] `element` (`element_refs`).
pub fn element_refs_of(s: &[u32]) -> (res: Option<Vec<(bool, Vec<u32>)>>)
    ensures
        forall|ns: Seq<RefT>| #[trigger] element_refs()(s@, ns) <==> (res.is_some() && refs_view(res.unwrap()@) == ns),
{
    proof {
        lemma_refs_scan();
    }
    if is_element(s) {
        Some(scan_x(s, ScX::Content, false))
    } else {
        None
    }
}

/// Executable: the references of the replacement text `r` read in an attribute value
/// (`in_att`) or in content, if it is in that context's grammar (`rt_refs`).
pub fn rt_refs_of(in_att: bool, r: &[u32]) -> (res: Option<Vec<(bool, Vec<u32>)>>)
    ensures
        forall|ns: Seq<RefT>| #[trigger] rt_refs(in_att, r@, ns) <==> (res.is_some() && refs_view(res.unwrap()@) == ns),
{
    proof {
        lemma_refs_scan();
    }
    if in_att {
        if is_att_text(r) {
            Some(scan_x(r, ScX::Atx, false))
        } else {
            None
        }
    } else if is_content(r) {
        Some(scan_x(r, ScX::Content, false))
    } else {
        None
    }
}

/// Executable: the references of the default values of `s`, if it is a [52] `AttlistDecl`
/// (`attlist_default_refs`, decision 0009).
pub fn attlist_default_refs_of(s: &[u32]) -> (res: Option<Vec<(bool, Vec<u32>)>>)
    ensures
        forall|ns: Seq<RefT>| #[trigger] attlist_default_refs()(s@, ns) <==> (res.is_some() && refs_view(res.unwrap()@) == ns),
{
    proof {
        lemma_attlist_default_refs_scan();
    }
    if is_attlist_decl(s) {
        Some(scan_x(s, ScX::Tag, false))
    } else {
        None
    }
}

/// Executable: the references of `s` as an [10] `AttValue` (`att_value_t` with the names of its
/// references as leaves), if it is one.
pub fn att_value_refs_of(s: &[u32]) -> (res: Option<Vec<(bool, Vec<u32>)>>)
    ensures
        forall|ns: Seq<RefT>| #[trigger] att_value_t(nothing(), nothing(), name_leaf(true))(s@, ns) <==> (res.is_some() && refs_view(res.unwrap()@)
            == ns),
{
    proof {
        lemma_att_value_refs_scan();
        assert(np() == nothing::<RefT>());
    }
    if crate::interp::common::is_att_value(s) {
        Some(scan_x(s, ScX::Tag, false))
    } else {
        None
    }
}

/// Executable: the references of the default values of the [52] `AttlistDecl` `s`.
pub fn attlist_default_refs_known(s: &[u32]) -> (res: Vec<(bool, Vec<u32>)>)
    requires
        p_attlist_decl()(s@),
    ensures
        forall|ns: Seq<RefT>| #[trigger] attlist_default_refs()(s@, ns) <==> refs_view(res@) == ns,
{
    proof {
        lemma_attlist_default_refs_scan();
    }
    scan_x(s, ScX::Tag, false)
}

/// Executable: the references of `s`, which is an [39] `element` (`element_refs`).
pub fn element_refs_known(s: &[u32]) -> (res: Vec<(bool, Vec<u32>)>)
    requires
        p_element()(s@),
    ensures
        forall|ns: Seq<RefT>| #[trigger] element_refs()(s@, ns) <==> refs_view(res@) == ns,
{
    proof {
        lemma_refs_scan();
    }
    scan_x(s, ScX::Content, false)
}

/// Executable: the character references of the element `s`, if it is an [39] `element`
/// (`element_char_refs`, decision 0010).
pub fn element_char_refs_of(s: &[u32]) -> (res: Option<Vec<(bool, Vec<u32>)>>)
    ensures
        forall|ns: Seq<RefT>| #[trigger] element_char_refs()(s@, ns) <==> (res.is_some() && refs_view(res.unwrap()@) == ns),
{
    proof {
        lemma_char_refs_scan();
    }
    if is_element(s) {
        Some(scan_x(s, ScX::Content, true))
    } else {
        None
    }
}

/// Executable: the character references of the replacement text `r` read in an attribute value
/// (`in_att`) or in content, if it is in that context's grammar (`rt_char_refs`, decision 0010).
pub fn rt_char_refs_of(in_att: bool, r: &[u32]) -> (res: Option<Vec<(bool, Vec<u32>)>>)
    ensures
        forall|ns: Seq<RefT>| #[trigger] rt_char_refs(in_att, r@, ns) <==> (res.is_some() && refs_view(res.unwrap()@) == ns),
{
    proof {
        lemma_char_refs_scan();
    }
    if in_att {
        if is_att_text(r) {
            Some(scan_x(r, ScX::Atx, true))
        } else {
            None
        }
    } else if is_content(r) {
        Some(scan_x(r, ScX::Content, true))
    } else {
        None
    }
}

/// Executable: the character references of `s`, which is an [39] `element`
/// (`element_char_refs`, decision 0010).
pub fn element_char_refs_known(s: &[u32]) -> (res: Vec<(bool, Vec<u32>)>)
    requires
        p_element()(s@),
    ensures
        forall|ns: Seq<RefT>| #[trigger] element_char_refs()(s@, ns) <==> refs_view(res@) == ns,
{
    proof {
        lemma_char_refs_scan();
    }
    scan_x(s, ScX::Content, true)
}

} // verus!
