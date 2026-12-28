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
use pruvo_xml_spec::expansion::{
    combine_measures, measure_at, measure_with, measures_of, rt_of, rt_refs,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{
    RefT, Ret, Sc, lemma_scan_concat, lemma_scan_one, rf_emits, scan, step,
};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_entity_ref;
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
        pruvo_xml_spec::interp::t4a::lemma_combine_size(m1, m2);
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
    pruvo_xml_spec::interp::refscan::lemma_scan_ref_text(false, Ret::Atx, t);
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
        pruvo_xml_spec::common::p_att_value()(v),
    ensures
        v.len() >= 2,
        scan(false, Sc::Tag, v).1 == arefs(v.subrange(1, v.len() - 1)),
{
    pruvo_xml_spec::interp::refscan::lemma_att_value_refs_scan();
    let np = pruvo_xml_spec::interp::refscan::np();
    assert(np == pruvo_xml_spec::expansion::nothing::<RefT>());
    let ns = scan(false, Sc::Tag, v).1;
    assert(pruvo_xml_spec::expansion::att_value_t(np, np, pruvo_xml_spec::expansion::name_leaf(true))(v, ns));
    pruvo_xml_spec::interp::normexists::lemma_value_inside(np, pruvo_xml_spec::expansion::name_leaf(true), v, ns);
    pruvo_xml_spec::interp::refscan::lemma_refs_scan();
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
        rt_of(x, pruvo_xml_spec::expansion::ref_name(t), rr),
        le_meas(x, arefs(rr), sz),
    ensures
        le_meas(x, arefs(t), rr.len() + sz),
{
    let name = pruvo_xml_spec::expansion::ref_name(t);
    assert(pruvo_xml_spec::references::p_reference()(t));
    pruvo_xml_spec::interp::refscan::lemma_scan_reference(false, Ret::Atx, t);
    assert(arefs(t) == seq![(true, name)]);
    pruvo_xml_spec::interp::refscan::lemma_refs_scan();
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
            pruvo_xml_spec::interp::entities::lemma_rt_of_unique(x, name, rr, r2);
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
pub open spec fn root_le(r: pruvo_xml_spec::params::DefaultRoot, sz: nat) -> bool {
    forall|m: (nat, nat, nat)| #[trigger] pruvo_xml_spec::expansion::root_measure(r, m) ==> sz <= m.2
}

/// **A declaration's reads within its references' measures are within its root's measures**
/// (`expansion::root_measure`).
pub proof fn lemma_root_le(r: pruvo_xml_spec::params::DefaultRoot, sz: nat)
    requires
        pruvo_xml_spec::attlist::p_attlist_decl()(r.3),
        le_meas(r.0, scan(false, Sc::Tag, r.3).1, sz),
    ensures
        root_le(r, sz),
{
    pruvo_xml_spec::interp::refscan::lemma_attlist_default_refs_scan();
    assert forall|m: (nat, nat, nat)| #[trigger] pruvo_xml_spec::expansion::root_measure(r, m) implies sz <= m.2 by {
        let (ns, f) = choose|ns: Seq<RefT>, f: nat|
            #[trigger] pruvo_xml_spec::expansion::attlist_default_refs()(r.3, ns) && #[trigger] measures_of(measure_at(r.0, f), ns, m);
        assert(ns == scan(false, Sc::Tag, r.3).1);
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> measure_at(r.0, f)(ns[i].0, ns[i].1, #[trigger] ms[i])) && m
                == combine_measures(ms);
        assert(mfor(r.0, f, ns, ms));
    }
}

/// **The roots' reads add up within the measures of their default values** (`dflt_measures`).
pub proof fn lemma_roots_le(rs: Seq<pruvo_xml_spec::params::DefaultRoot>, sums: Seq<nat>, ms: Seq<(nat, nat, nat)>, k: int)
    requires
        0 <= k <= rs.len(),
        k <= sums.len(),
        k <= ms.len(),
        forall|i: int| 0 <= i < k ==> root_le(rs[i], #[trigger] sums[i]),
        forall|i: int| 0 <= i < k ==> pruvo_xml_spec::expansion::root_measure(rs[i], #[trigger] ms[i]),
    ensures
        crate::firstdef::frange(sums, k) <= combine_measures(ms.subrange(0, k)).2,
    decreases k,
{
    if k > 0 {
        lemma_roots_le(rs, sums, ms, k - 1);
        let a = ms.subrange(0, k - 1);
        let b = seq![ms[k - 1]];
        assert(ms.subrange(0, k) =~= a + b);
        pruvo_xml_spec::interp::t4a::lemma_combine_size(a, b);
        assert(combine_measures(b) == ms[k - 1]) by {
            reveal_with_fuel(combine_measures, 2);
            assert(b.subrange(1, 1) =~= Seq::<(nat, nat, nat)>::empty());
        }
        assert(root_le(rs[k - 1], sums[k - 1]));
        assert(pruvo_xml_spec::expansion::root_measure(rs[k - 1], ms[k - 1]));
    }
}


/// **Measures are deterministic**: a reference has at most one measure, whatever the depth it is
/// measured at.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_measure_det(x: Seq<u32>, f1: nat, f2: nat, a: bool, n: Seq<u32>, m1: (nat, nat, nat), m2: (nat, nat, nat))
    requires
        measure_at(x, f1)(a, n, m1),
        measure_at(x, f2)(a, n, m2),
    ensures
        m1 == m2,
    decreases f1,
{
    if f1 == 0 {
        assert(!measure_at(x, 0)(a, n, m1));
    } else if f2 == 0 {
        assert(!measure_at(x, 0)(a, n, m2));
    } else {
        let g1 = (f1 - 1) as nat;
        let g2 = (f2 - 1) as nat;
        assert(measure_at(x, f1) == measure_with(x, measure_at(x, g1)));
        assert(measure_at(x, f2) == measure_with(x, measure_at(x, g2)));
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            let (r1, ns1, mm1) = choose|r: Seq<u32>, ns: Seq<RefT>, mm: (nat, nat, nat)|
                rt_of(x, n, r) && rt_refs(a, r, ns) && measures_of(measure_at(x, g1), ns, mm) && m1 == (mm.0 + 1, mm.1 + 1, mm.2 + r.len());
            let (r2, ns2, mm2) = choose|r: Seq<u32>, ns: Seq<RefT>, mm: (nat, nat, nat)|
                rt_of(x, n, r) && rt_refs(a, r, ns) && measures_of(measure_at(x, g2), ns, mm) && m2 == (mm.0 + 1, mm.1 + 1, mm.2 + r.len());
            pruvo_xml_spec::interp::entities::lemma_rt_of_unique(x, n, r1, r2);
            pruvo_xml_spec::interp::refscan::lemma_refs_scan();
            assert(ns1 == ns2);
            let ms1 = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms)]
                ms.len() == ns1.len() && (forall|i: int| 0 <= i < ns1.len() ==> measure_at(x, g1)(ns1[i].0, ns1[i].1, #[trigger] ms[i]))
                    && mm1 == combine_measures(ms);
            let ms2 = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms)]
                ms.len() == ns2.len() && (forall|i: int| 0 <= i < ns2.len() ==> measure_at(x, g2)(ns2[i].0, ns2[i].1, #[trigger] ms[i]))
                    && mm2 == combine_measures(ms);
            assert forall|i: int| 0 <= i < ms1.len() implies ms1[i] == ms2[i] by {
                assert(measure_at(x, g1)(ns1[i].0, ns1[i].1, ms1[i]));
                assert(measure_at(x, g2)(ns1[i].0, ns1[i].1, ms2[i]));
                lemma_measure_det(x, g1, g2, ns1[i].0, ns1[i].1, ms1[i], ms2[i]);
            }
            assert(ms1 =~= ms2);
        }
    }
}


/// The reference `(a, n)` has a measure over `x` at some depth.
pub open spec fn has_meas(x: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    exists|f: nat, m: (nat, nat, nat)| #[trigger] measure_at(x, f)(a, n, m)
}

/// **A reference's weight**: its measure's count and size (`expansion::measure_at`, the same at
/// every depth, `lemma_measure_det`), or nothing when it has none.
pub open spec fn mw(x: Seq<u32>, a: bool, n: Seq<u32>) -> nat {
    if has_meas(x, a, n) {
        let (f, m) = choose|f: nat, m: (nat, nat, nat)| #[trigger] measure_at(x, f)(a, n, m);
        m.1 + m.2
    } else {
        0
    }
}

/// The references `ns`' weights, summed.
pub open spec fn msum(x: Seq<u32>, ns: Seq<RefT>) -> nat
    decreases ns.len(),
{
    if ns.len() == 0 {
        0
    } else {
        msum(x, ns.drop_last()) + mw(x, ns.last().0, ns.last().1)
    }
}

/// A reference's weight is its measure's count and size.
pub proof fn lemma_mw(x: Seq<u32>, f: nat, a: bool, n: Seq<u32>, m: (nat, nat, nat))
    requires
        measure_at(x, f)(a, n, m),
    ensures
        mw(x, a, n) == m.1 + m.2,
{
    assert(has_meas(x, a, n));
    let (f2, m2) = choose|f: nat, m: (nat, nat, nat)| #[trigger] measure_at(x, f)(a, n, m);
    lemma_measure_det(x, f, f2, a, n, m, m2);
}

/// The weights of references side by side add up.
pub proof fn lemma_msum_cat(x: Seq<u32>, a: Seq<RefT>, b: Seq<RefT>)
    ensures
        msum(x, a + b) == msum(x, a) + msum(x, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_msum_cat(x, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// Combined measures count and weigh what their parts do.
pub proof fn lemma_combine_cs(ms: Seq<(nat, nat, nat)>)
    ensures
        combine_measures(ms).1 + combine_measures(ms).2 == csum(ms, ms.len() as int),
    decreases ms.len(),
{
    if ms.len() > 0 {
        lemma_combine_cs(ms.subrange(1, ms.len() as int));
        lemma_csum_first(ms, ms.len() as int);
    }
}

/// The measures `ms[..k]`' counts and sizes, summed.
pub open spec fn csum(ms: Seq<(nat, nat, nat)>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        csum(ms, k - 1) + ms[k - 1].1 + ms[k - 1].2
    }
}

/// `csum` from the front.
proof fn lemma_csum_first(ms: Seq<(nat, nat, nat)>, k: int)
    requires
        1 <= k <= ms.len(),
    ensures
        csum(ms, k) == ms[0].1 + ms[0].2 + csum(ms.subrange(1, ms.len() as int), k - 1),
    decreases k,
{
    let sub = ms.subrange(1, ms.len() as int);
    if k > 1 {
        lemma_csum_first(ms, k - 1);
        assert(sub[k - 2] == ms[k - 1]);
        assert(csum(sub, k - 1) == csum(sub, k - 2) + sub[k - 2].1 + sub[k - 2].2);
        assert(csum(ms, k) == csum(ms, k - 1) + ms[k - 1].1 + ms[k - 1].2);
    } else {
        assert(csum(ms, 0) == 0);
        assert(csum(sub, 0) == 0);
        assert(csum(ms, 1) == csum(ms, 0) + ms[0].1 + ms[0].2);
    }
}

/// Measures of each of the references `ns`, summed, are their weights.
pub proof fn lemma_msum_meas(x: Seq<u32>, f: nat, ns: Seq<RefT>, ms: Seq<(nat, nat, nat)>, k: int)
    requires
        mfor(x, f, ns, ms),
        0 <= k <= ns.len(),
    ensures
        msum(x, ns.subrange(0, k)) == csum(ms, k),
    decreases k,
{
    if k > 0 {
        lemma_msum_meas(x, f, ns, ms, k - 1);
        assert(ns.subrange(0, k).drop_last() =~= ns.subrange(0, k - 1));
        assert(measure_at(x, f)(ns[k - 1].0, ns[k - 1].1, ms[k - 1]));
        lemma_mw(x, f, ns[k - 1].0, ns[k - 1].1, ms[k - 1]);
    }
}

/// **A reference's weight unfolds**: one, its replacement text `r`, and the weights of the
/// references in `r`.
#[verifier::spinoff_prover]
pub proof fn lemma_mw_unfold(x: Seq<u32>, f: nat, a: bool, n: Seq<u32>, m: (nat, nat, nat), r: Seq<u32>) -> (ns: Seq<RefT>)
    requires
        measure_at(x, f)(a, n, m),
        rt_of(x, n, r),
    ensures
        rt_refs(a, r, ns),
        f >= 1,
        forall|i: int| 0 <= i < ns.len() ==> #[trigger] has_meas(x, ns[i].0, ns[i].1),
        mw(x, a, n) == 1 + r.len() + msum(x, ns),
{
    hide(mw);
    hide(msum);
    hide(csum);
    hide(has_meas);
    lemma_mw(x, f, a, n, m);
    if f == 0 {
        assert(!measure_at(x, 0)(a, n, m));
    }
    let f1 = (f - 1) as nat;
    assert(measure_at(x, f) == measure_with(x, measure_at(x, f1)));
    let (r2, ns, mm) = choose|r2: Seq<u32>, ns: Seq<RefT>, mm: (nat, nat, nat)|
        rt_of(x, n, r2) && rt_refs(a, r2, ns) && measures_of(measure_at(x, f1), ns, mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + r2.len());
    pruvo_xml_spec::interp::entities::lemma_rt_of_unique(x, n, r, r2);
    let ms = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> measure_at(x, f1)(ns[i].0, ns[i].1, #[trigger] ms[i])) && mm
            == combine_measures(ms);
    assert(mfor(x, f1, ns, ms));
    assert forall|i: int| 0 <= i < ns.len() implies #[trigger] has_meas(x, ns[i].0, ns[i].1) by {
        reveal(has_meas);
        assert(measure_at(x, f1)(ns[i].0, ns[i].1, ms[i]));
    }
    lemma_msum_meas(x, f1, ns, ms, ns.len() as int);
    assert(ns.subrange(0, ns.len() as int) =~= ns);
    lemma_combine_cs(ms);
    ns
}


/// **References that each have a measure have measures at one depth**, whose counts and sizes are
/// their weights.
#[verifier::spinoff_prover]
pub proof fn lemma_mfor_exists(x: Seq<u32>, ns: Seq<RefT>) -> (r: (nat, Seq<(nat, nat, nat)>))
    requires
        forall|i: int| 0 <= i < ns.len() ==> #[trigger] has_meas(x, ns[i].0, ns[i].1),
    ensures
        mfor(x, r.0, ns, r.1),
        csum(r.1, ns.len() as int) == msum(x, ns),
    decreases ns.len(),
{
    if ns.len() == 0 {
        (0, Seq::empty())
    } else {
        let p = ns.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] has_meas(x, p[i].0, p[i].1) by {
            assert(p[i] == ns[i]);
            assert(has_meas(x, ns[i].0, ns[i].1));
        }
        let (f0, ms0) = lemma_mfor_exists(x, p);
        let l = ns.last();
        assert(has_meas(x, ns[ns.len() - 1].0, ns[ns.len() - 1].1));
        let (f1, m1) = choose|f: nat, m: (nat, nat, nat)| #[trigger] measure_at(x, f)(l.0, l.1, m);
        let f = if f0 >= f1 { f0 } else { f1 };
        pruvo_xml_spec::interp::measure::lemma_measure_at_mono(x, f0, f);
        pruvo_xml_spec::interp::measure::lemma_measure_at_mono(x, f1, f);
        let ms = ms0.push(m1);
        assert forall|k: int| 0 <= k < ns.len() implies measure_at(x, f)(ns[k].0, ns[k].1, #[trigger] ms[k]) by {
            if k < p.len() {
                assert(ms[k] == ms0[k]);
                assert(p[k] == ns[k]);
                assert(measure_at(x, f0)(p[k].0, p[k].1, ms0[k]));
            } else {
                assert(ms[k] == m1);
                assert(ns[k] == l);
            }
        }
        lemma_mw(x, f1, l.0, l.1, m1);
        assert(csum(ms, ns.len() as int) == csum(ms, p.len() as int) + m1.1 + m1.2);
        lemma_csum_prefix(ms0, ms, p.len() as int);
        (f, ms)
    }
}

/// `csum` reads only the first `k` measures.
proof fn lemma_csum_prefix(a: Seq<(nat, nat, nat)>, b: Seq<(nat, nat, nat)>, k: int)
    requires
        0 <= k <= a.len(),
        k <= b.len(),
        forall|i: int| 0 <= i < k ==> a[i] == b[i],
    ensures
        csum(a, k) == csum(b, k),
    decreases k,
{
    if k > 0 {
        lemma_csum_prefix(a, b, k - 1);
    }
}

/// **A read within every measure of references that have measures is within their weight.**
pub proof fn lemma_le_msum(x: Seq<u32>, ns: Seq<RefT>, sz: nat)
    requires
        le_meas(x, ns, sz),
        forall|i: int| 0 <= i < ns.len() ==> #[trigger] has_meas(x, ns[i].0, ns[i].1),
    ensures
        sz <= msum(x, ns),
{
    let (f, ms) = lemma_mfor_exists(x, ns);
    lemma_combine_cs(ms);
}


/// **A measured reference in content to an entity with replacement text `rt` weighs one, the text
/// and its references'**, which have measures.
#[verifier::spinoff_prover]
pub proof fn lemma_mw_rt(x: Seq<u32>, n: Seq<u32>, rt: Seq<u32>)
    requires
        has_meas(x, false, n),
        rt_of(x, n, rt),
    ensures
        ({
            let ns = scan(false, Sc::Content, rt).1;
            &&& mw(x, false, n) == 1 + rt.len() + msum(x, ns)
            &&& forall|i: int| 0 <= i < ns.len() ==> #[trigger] has_meas(x, ns[i].0, ns[i].1)
        }),
{
    let (f, m) = choose|f: nat, m: (nat, nat, nat)| #[trigger] measure_at(x, f)(false, n, m);
    let ns = lemma_mw_unfold(x, f, false, n, m, rt);
    pruvo_xml_spec::interp::refscan::lemma_refs_scan();
    assert(ns == scan(false, Sc::Content, rt).1);
}

/// One reference weighs its weight.
pub proof fn lemma_msum_one(x: Seq<u32>, a: bool, n: Seq<u32>)
    ensures
        msum(x, seq![(a, n)]) == mw(x, a, n),
{
    reveal_with_fuel(msum, 2);
    assert(seq![(a, n)].drop_last() =~= Seq::<RefT>::empty());
    assert(seq![(a, n)].last() == (a, n));
}

} // verus!
