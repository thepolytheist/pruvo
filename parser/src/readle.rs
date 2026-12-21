//! Reads within measures (T4b): what normalizing a text reads of replacement texts is at most the
//! size of every measure of its references (`expansion::measure_at`), at any depth, whether the
//! read succeeds or stops partway.
//!
//! A text's references are the scanner's (`interp::refscan::scan`) from `Sc::Atx`, the state of
//! a replacement text read in an attribute value (`arefs`); `lemma_refs_scan` says they are the
//! spec's `rt_refs(true, ..)` whenever the text has any. The bound, `le_meas`, adds up over
//! pieces of the text (`lemma_le_meas_cat`), and a read reference adds its replacement text to
//! what that text's references read (`lemma_ref_le`), as `expansion::measure_with` does.

#[cfg(verus_only)]
use crate::anorm::mfor;
#[cfg(verus_only)]
use pruvo_spec::expansion::{
    combine_measures, measure_at, measure_with, measures_of, rt_of, rt_refs,
};
#[cfg(verus_only)]
use pruvo_spec::interp::refscan::{
    RefT, Ret, Sc, lemma_scan_concat, lemma_scan_one, rf_emits, scan, step,
};
#[cfg(verus_only)]
use pruvo_spec::references::p_entity_ref;
use vstd::prelude::*;

verus! {

/// The references of the text `u`, read as a replacement text in an attribute value.
pub open spec fn arefs(u: Seq<u32>) -> Seq<RefT> {
    scan(false, Sc::Atx, u).1
}

/// `sz` is at most the size of every measure of the references `ns` over the declarations `x`,
/// at every depth.
pub open spec fn le_meas(x: Seq<u32>, ns: Seq<RefT>, sz: nat) -> bool {
    forall|f: nat, ms: Seq<(nat, nat, nat)>| #[trigger] mfor(x, f, ns, ms) ==> sz <= combine_measures(ms).2
}

/// Nothing read is within every measure.
pub proof fn lemma_le_meas_zero(x: Seq<u32>, ns: Seq<RefT>)
    ensures
        le_meas(x, ns, 0),
{
}

/// Reads of two runs of references add up within the measures of both.
pub proof fn lemma_le_meas_cat(x: Seq<u32>, a: Seq<RefT>, b: Seq<RefT>, s1: nat, s2: nat)
    requires
        le_meas(x, a, s1),
        le_meas(x, b, s2),
    ensures
        le_meas(x, a + b, s1 + s2),
{
    assert forall|f: nat, ms: Seq<(nat, nat, nat)>| #[trigger] mfor(x, f, a + b, ms) implies s1 + s2 <= combine_measures(ms).2 by {
        let m1 = ms.subrange(0, a.len() as int);
        let m2 = ms.subrange(a.len() as int, ms.len() as int);
        assert forall|k: int| 0 <= k < a.len() implies measure_at(x, f)(a[k].0, a[k].1, #[trigger] m1[k]) by {
            assert(m1[k] == ms[k]);
            assert((a + b)[k] == a[k]);
        }
        assert(mfor(x, f, a, m1));
        assert forall|k: int| 0 <= k < b.len() implies measure_at(x, f)(b[k].0, b[k].1, #[trigger] m2[k]) by {
            assert(m2[k] == ms[k + a.len()]);
            assert((a + b)[k + a.len()] == b[k]);
        }
        assert(mfor(x, f, b, m2));
        assert(ms =~= m1 + m2);
        pruvo_spec::interp::t4a::lemma_combine_size(m1, m2);
    }
}

/// A read within the measures of some references is within those of more after them.
pub proof fn lemma_le_meas_prefix(x: Seq<u32>, a: Seq<RefT>, b: Seq<RefT>, s: nat)
    requires
        le_meas(x, a, s),
    ensures
        le_meas(x, a + b, s),
{
    lemma_le_meas_zero(x, b);
    lemma_le_meas_cat(x, a, b, s, 0);
}

/// The start of a text is a piece boundary, with nothing read.
pub proof fn lemma_arefs_start(x: Seq<u32>, u: Seq<u32>)
    ensures
        scan(false, Sc::Atx, u.subrange(0, 0)).0 == Sc::Atx,
        le_meas(x, arefs(u.subrange(0, 0)), 0),
{
    assert(u.subrange(0, 0) =~= Seq::<u32>::empty());
}

/// A character other than `&` after a piece boundary of `u`: the scanner stays in `Sc::Atx`, and
/// emits nothing.
pub proof fn lemma_arefs_char(u: Seq<u32>, i: int)
    requires
        0 <= i < u.len(),
        scan(false, Sc::Atx, u.subrange(0, i)).0 == Sc::Atx,
        u[i] != 0x26,
    ensures
        scan(false, Sc::Atx, u.subrange(0, i + 1)) == (Sc::Atx, arefs(u.subrange(0, i))),
{
    let p = u.subrange(0, i);
    assert(u.subrange(0, i + 1) =~= p + seq![u[i]]);
    lemma_scan_concat(false, Sc::Atx, p, seq![u[i]]);
    lemma_scan_one(false, Sc::Atx, u[i]);
    assert(arefs(p) + Seq::<RefT>::empty() =~= arefs(p));
}

/// A reference's text `u[i..j + 1]` after a piece boundary of `u`: the scanner is back in
/// `Sc::Atx`, having emitted the reference's own references.
pub proof fn lemma_arefs_ref(u: Seq<u32>, i: int, j: int)
    requires
        0 <= i < j < u.len(),
        scan(false, Sc::Atx, u.subrange(0, i)).0 == Sc::Atx,
        u[i] == 0x26,
        u[j] == 0x3B,
        forall|q: int| i < q < j ==> u[q] != 0x3B,
    ensures
        scan(false, Sc::Atx, u.subrange(i, j + 1)).0 == Sc::Atx,
        scan(false, Sc::Atx, u.subrange(0, j + 1)) == (Sc::Atx, arefs(u.subrange(0, i)) + arefs(u.subrange(i, j + 1))),
{
    let p = u.subrange(0, i);
    let t = u.subrange(i, j + 1);
    assert forall|q: int| 0 < q < t.len() - 1 implies #[trigger] t[q] != 0x3B by {
        assert(t[q] == u[q + i]);
    }
    pruvo_spec::interp::refscan::lemma_scan_ref_text(false, Ret::Atx, t);
    assert(u.subrange(0, j + 1) =~= p + t);
    lemma_scan_concat(false, Sc::Atx, p, t);
}

/// What the rest of `u` after a piece boundary adds to the references of `u`.
pub proof fn lemma_arefs_rest(u: Seq<u32>, i: int)
    requires
        0 <= i <= u.len(),
        scan(false, Sc::Atx, u.subrange(0, i)).0 == Sc::Atx,
    ensures
        arefs(u) == arefs(u.subrange(0, i)) + arefs(u.subrange(i, u.len() as int)),
{
    let p = u.subrange(0, i);
    let q = u.subrange(i, u.len() as int);
    assert(u =~= p + q);
    lemma_scan_concat(false, Sc::Atx, p, q);
}

/// A read of `u` up to a piece boundary within the measures of the references there is within
/// those of all of `u`.
pub proof fn lemma_le_meas_upto(x: Seq<u32>, u: Seq<u32>, i: int, s: nat)
    requires
        0 <= i <= u.len(),
        scan(false, Sc::Atx, u.subrange(0, i)).0 == Sc::Atx,
        le_meas(x, arefs(u.subrange(0, i)), s),
    ensures
        le_meas(x, arefs(u), s),
{
    lemma_arefs_rest(u, i);
    lemma_le_meas_prefix(x, arefs(u.subrange(0, i)), arefs(u.subrange(i, u.len() as int)), s);
}

/// **A default value's references are its inside's** as a replacement text read in an attribute
/// value.
pub proof fn lemma_value_arefs(v: Seq<u32>)
    requires
        pruvo_spec::common::p_att_value()(v),
    ensures
        v.len() >= 2,
        scan(false, Sc::Tag, v).1 == arefs(v.subrange(1, v.len() - 1)),
{
    pruvo_spec::interp::refscan::lemma_att_value_refs_scan();
    let np = pruvo_spec::interp::refscan::np();
    assert(np == pruvo_spec::expansion::nothing::<RefT>());
    let ns = scan(false, Sc::Tag, v).1;
    assert(pruvo_spec::expansion::att_value_t(np, np, pruvo_spec::expansion::name_leaf(true))(v, ns));
    pruvo_spec::interp::normexists::lemma_value_inside(np, pruvo_spec::expansion::name_leaf(true), v, ns);
    pruvo_spec::interp::refscan::lemma_refs_scan();
    assert(rt_refs(true, v.subrange(1, v.len() - 1), ns));
}

/// One more definition `o[p..xe]` of a declaration `o[s..]`, scanned from a tag back to one, adds
/// its read to the declaration's.
pub proof fn lemma_def_step(y: Seq<u32>, o: Seq<u32>, s: int, p: int, xe: int, a: nat, sz: nat)
    requires
        0 <= s <= p <= xe <= o.len(),
        scan(false, Sc::Tag, o.subrange(s, p)).0 == Sc::Tag,
        scan(false, Sc::Tag, o.subrange(p, xe)).0 == Sc::Tag,
        le_meas(y, scan(false, Sc::Tag, o.subrange(s, p)).1, a),
        le_meas(y, scan(false, Sc::Tag, o.subrange(p, xe)).1, sz),
    ensures
        scan(false, Sc::Tag, o.subrange(s, xe)).0 == Sc::Tag,
        le_meas(y, scan(false, Sc::Tag, o.subrange(s, xe)).1, a + sz),
{
    assert(o.subrange(s, xe) =~= o.subrange(s, p) + o.subrange(p, xe));
    lemma_scan_concat(false, Sc::Tag, o.subrange(s, p), o.subrange(p, xe));
    lemma_le_meas_cat(y, scan(false, Sc::Tag, o.subrange(s, p)).1, scan(false, Sc::Tag, o.subrange(p, xe)).1, a, sz);
}

/// The rest of a declaration after its definitions keeps the read within its references'
/// measures.
pub proof fn lemma_decl_rest(y: Seq<u32>, o: Seq<u32>, s: int, p: int, e: int, a: nat)
    requires
        0 <= s <= p <= e <= o.len(),
        le_meas(y, scan(false, Sc::Tag, o.subrange(s, p)).1, a),
    ensures
        le_meas(y, scan(false, Sc::Tag, o.subrange(s, e)).1, a),
{
    assert(o.subrange(s, e) =~= o.subrange(s, p) + o.subrange(p, e));
    lemma_scan_concat(false, Sc::Tag, o.subrange(s, p), o.subrange(p, e));
    lemma_le_meas_prefix(y, scan(false, Sc::Tag, o.subrange(s, p)).1, scan(false, scan(false, Sc::Tag, o.subrange(s, p)).0, o.subrange(p, e)).1, a);
}

/// **A read reference**: the entity reference `t` to `name`, whose replacement text over `x` is
/// `rr`, read within the measures of `rr`'s references, reads `rr` and that, within every measure
/// of `t`'s reference (`measure_with`).
#[verifier::spinoff_prover]
pub proof fn lemma_ref_le(x: Seq<u32>, t: Seq<u32>, rr: Seq<u32>, sz: nat)
    requires
        p_entity_ref()(t),
        rt_of(x, pruvo_spec::expansion::ref_name(t), rr),
        le_meas(x, arefs(rr), sz),
    ensures
        le_meas(x, arefs(t), rr.len() + sz),
{
    let name = pruvo_spec::expansion::ref_name(t);
    assert(pruvo_spec::references::p_reference()(t));
    pruvo_spec::interp::refscan::lemma_scan_reference(false, Ret::Atx, t);
    assert(arefs(t) == seq![(true, name)]);
    pruvo_spec::interp::refscan::lemma_refs_scan();
    assert forall|f: nat, ms: Seq<(nat, nat, nat)>| #[trigger] mfor(x, f, arefs(t), ms) implies rr.len() + sz <= combine_measures(ms).2 by {
        assert(ms.len() == 1);
        assert(measure_at(x, f)(true, name, ms[0]));
        if f == 0 {
            assert(!measure_at(x, 0)(true, name, ms[0]));
        } else {
            let f1 = (f - 1) as nat;
            assert(measure_at(x, f) == measure_with(x, measure_at(x, f1)));
            let (r2, ns2, mm) = choose|r2: Seq<u32>, ns2: Seq<RefT>, mm: (nat, nat, nat)|
                rt_of(x, name, r2) && rt_refs(true, r2, ns2) && measures_of(measure_at(x, f1), ns2, mm) && ms[0] == (
                    mm.0 + 1,
                    mm.1 + 1,
                    mm.2 + r2.len(),
                );
            pruvo_spec::interp::entities::lemma_rt_of_unique(x, name, rr, r2);
            assert(ns2 == arefs(rr));
            let ms2 = choose|ms2: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms2)]
                ms2.len() == ns2.len() && (forall|i: int| 0 <= i < ns2.len() ==> measure_at(x, f1)(ns2[i].0, ns2[i].1, #[trigger] ms2[i]))
                    && mm == combine_measures(ms2);
            assert(mfor(x, f1, ns2, ms2));
            assert(sz <= mm.2);
            assert(combine_measures(ms) == ms[0]) by {
                reveal_with_fuel(combine_measures, 2);
                assert(ms.subrange(1, 1) =~= Seq::<(nat, nat, nat)>::empty());
            }
        }
    }
}

/// Every measure of the default values of the root `r` is at least `sz`.
pub open spec fn root_le(r: pruvo_spec::params::DefaultRoot, sz: nat) -> bool {
    forall|m: (nat, nat, nat)| #[trigger] pruvo_spec::expansion::root_measure(r, m) ==> sz <= m.2
}

/// **A declaration's reads within its references' measures are within its root's measures**
/// (`expansion::root_measure`).
pub proof fn lemma_root_le(r: pruvo_spec::params::DefaultRoot, sz: nat)
    requires
        pruvo_spec::attlist::p_attlist_decl()(r.3),
        le_meas(r.0, scan(false, Sc::Tag, r.3).1, sz),
    ensures
        root_le(r, sz),
{
    pruvo_spec::interp::refscan::lemma_attlist_default_refs_scan();
    assert forall|m: (nat, nat, nat)| #[trigger] pruvo_spec::expansion::root_measure(r, m) implies sz <= m.2 by {
        let (ns, f) = choose|ns: Seq<RefT>, f: nat|
            #[trigger] pruvo_spec::expansion::attlist_default_refs()(r.3, ns) && #[trigger] measures_of(measure_at(r.0, f), ns, m);
        assert(ns == scan(false, Sc::Tag, r.3).1);
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> measure_at(r.0, f)(ns[i].0, ns[i].1, #[trigger] ms[i])) && m
                == combine_measures(ms);
        assert(mfor(r.0, f, ns, ms));
    }
}

/// **The roots' reads add up within the measures of their default values** (`dflt_measures`).
pub proof fn lemma_roots_le(rs: Seq<pruvo_spec::params::DefaultRoot>, sums: Seq<nat>, ms: Seq<(nat, nat, nat)>, k: int)
    requires
        0 <= k <= rs.len(),
        k <= sums.len(),
        k <= ms.len(),
        forall|i: int| 0 <= i < k ==> root_le(rs[i], #[trigger] sums[i]),
        forall|i: int| 0 <= i < k ==> pruvo_spec::expansion::root_measure(rs[i], #[trigger] ms[i]),
    ensures
        crate::firstdef::frange(sums, k) <= combine_measures(ms.subrange(0, k)).2,
    decreases k,
{
    if k > 0 {
        lemma_roots_le(rs, sums, ms, k - 1);
        let a = ms.subrange(0, k - 1);
        let b = seq![ms[k - 1]];
        assert(ms.subrange(0, k) =~= a + b);
        pruvo_spec::interp::t4a::lemma_combine_size(a, b);
        assert(combine_measures(b) == ms[k - 1]) by {
            reveal_with_fuel(combine_measures, 2);
            assert(b.subrange(1, 1) =~= Seq::<(nat, nat, nat)>::empty());
        }
        assert(root_le(rs[k - 1], sums[k - 1]));
        assert(pruvo_spec::expansion::root_measure(rs[k - 1], ms[k - 1]));
    }
}

} // verus!
