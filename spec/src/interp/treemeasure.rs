//! The defaults' charges to the tree's measures (decision 0012, point 3; PR 4c): capped
//! summaries, as `interp::measure` makes them, of `defaults::default_measure` for one default
//! value, of `tag_default_measure` for one start tag, and of `tags_measure` for given start tags.
//!
//! These work on start tags already found. The checker of `tree_measures` over every document
//! within budget must also find the start tags, through references read within a fuel bound;
//! that waits for 4b.4c (decision 0012, the plan).

#[cfg(verus_only)]
use crate::defaults::default_measure;
use crate::expansion::Budget;
#[cfg(verus_only)]
use crate::expansion::{att_value_t, measure_at, measures_of, name_leaf, nothing};
use crate::interp::entities::internal_entities_of;
use crate::interp::measure::{Sx, split_summary};
#[cfg(verus_only)]
use crate::interp::measure::{caps_of, cl, comp, cv, le_c, msr, summ_ok, sv};
use crate::interp::refgraph::tables_of;
use crate::interp::refscan::att_value_refs_of;
#[cfg(verus_only)]
use crate::interp::refscan::{RefT, refs_view};
#[cfg(verus_only)]
use crate::params::DefaultRoot;
use vstd::prelude::*;

verus! {

// --- One default value --------------------------------------------------------------------------

/// The measures of applying the default value `v`, its references bound over `y`
/// (`default_measure` with the declarations read before its `AttlistDecl`).
pub open spec fn dm_p(y: Seq<u32>, v: Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| exists|ns: Seq<(bool, Seq<u32>)>, f: nat, mm: (nat, nat, nat)|
        #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v, ns), measures_of(measure_at(y, f), ns, mm)]
        v.len() >= 2 && att_value_t(nothing(), nothing(), name_leaf(true))(v, ns) && measures_of(measure_at(y, f), ns, mm)
            && m == (mm.0, mm.1, (v.len() - 2) as nat + mm.2)
}

/// `dm_p` is `default_measure`.
pub proof fn lemma_dm_p(r: DefaultRoot, v: Seq<u32>, m: (nat, nat, nat))
    ensures
        default_measure(r, v, m) == dm_p(r.0, v)(m),
{
}

/// The measures `p` holds of, with `d` more characters.
pub open spec fn size_shifted(p: spec_fn((nat, nat, nat)) -> bool, d: nat) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| exists|mm: (nat, nat, nat)| #[trigger] p(mm) && m == (mm.0, mm.1, mm.2 + d)
}

/// A summary with `d` more characters, capped.
pub open spec fn size_shift(o: Option<(nat, nat, nat)>, d: nat, c: (nat, nat, nat)) -> Option<(nat, nat, nat)> {
    match o {
        None => None,
        Some(t) => Some((t.0, t.1, cl(t.2 + d, c.2))),
    }
}

/// Summaries shift with their measures' sizes.
pub proof fn lemma_size_shift(p: spec_fn((nat, nat, nat)) -> bool, o: Option<(nat, nat, nat)>, d: nat, c: (nat, nat, nat))
    requires
        summ_ok(p, o, c),
        le_c(o, c),
    ensures
        summ_ok(size_shifted(p, d), size_shift(o, d, c), c),
        le_c(size_shift(o, d, c), c),
{
    let q = size_shifted(p, d);
    let so = size_shift(o, d, c);
    if o is None {
        assert forall|m: (nat, nat, nat)| !#[trigger] q(m) by {
            if q(m) {
                let mm = choose|mm: (nat, nat, nat)| #[trigger] p(mm) && m == (mm.0, mm.1, mm.2 + d);
            }
        }
    } else {
        let t = o->Some_0;
        let mm0 = choose|m: (nat, nat, nat)| #[trigger] p(m);
        assert(q((mm0.0, mm0.1, mm0.2 + d)));
        assert forall|k: int| 0 <= k < 3 implies {
            &&& forall|m: (nat, nat, nat)| #[trigger] q(m) ==> cl(comp(m, k), comp(c, k)) <= comp(so->Some_0, k)
            &&& exists|m: (nat, nat, nat)| #[trigger] q(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(so->Some_0, k)
        } by {
            assert(exists|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k));
            let ma = choose|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp(o->Some_0, k);
            let mq = (ma.0, ma.1, ma.2 + d);
            assert(q(mq));
            assert(cl(comp(mq, k), comp(c, k)) == comp(so->Some_0, k));
            assert forall|m: (nat, nat, nat)| #[trigger] q(m) implies cl(comp(m, k), comp(c, k)) <= comp(so->Some_0, k) by {
                let mm = choose|mm: (nat, nat, nat)| #[trigger] p(mm) && m == (mm.0, mm.1, mm.2 + d);
                assert(cl(comp(mm, k), comp(c, k)) <= comp(o->Some_0, k));
            }
        }
    }
}

/// With its references `ns` (its one trace), a default value's measures are those of `ns`, with
/// the value's length between its quotes added to the size.
proof fn lemma_dm_p_refs(y: Seq<u32>, v: Seq<u32>, ns: Seq<RefT>)
    requires
        v.len() >= 2,
        forall|ns2: Seq<RefT>| #[trigger] att_value_t(nothing(), nothing(), name_leaf(true))(v, ns2) <==> ns2 == ns,
    ensures
        forall|m: (nat, nat, nat)| #[trigger] dm_p(y, v)(m) <==> size_shifted(msr(y, ns), (v.len() - 2) as nat)(m),
{
    let d = (v.len() - 2) as nat;
    assert forall|m: (nat, nat, nat)| #[trigger] dm_p(y, v)(m) <==> size_shifted(msr(y, ns), d)(m) by {
        if dm_p(y, v)(m) {
            let (ns2, f, mm) = choose|ns2: Seq<(bool, Seq<u32>)>, f: nat, mm: (nat, nat, nat)|
                #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v, ns2), measures_of(measure_at(y, f), ns2, mm)]
                v.len() >= 2 && att_value_t(nothing(), nothing(), name_leaf(true))(v, ns2) && measures_of(measure_at(y, f), ns2, mm)
                    && m == (mm.0, mm.1, d + mm.2);
            assert(ns2 == ns);
            assert(msr(y, ns)(mm));
        }
        if size_shifted(msr(y, ns), d)(m) {
            let mm = choose|mm: (nat, nat, nat)| #[trigger] msr(y, ns)(mm) && m == (mm.0, mm.1, mm.2 + d);
            let f = choose|f: nat| #[trigger] measures_of(measure_at(y, f), ns, mm);
            assert(att_value_t(nothing(), nothing(), name_leaf(true))(v, ns));
        }
    }
}

/// Executable: the summary of the measures of applying the default value `v`, its references
/// bound over `y` (`dm_p`, so `default_measure`), capped by `b`.
#[allow(clippy::manual_map)]
pub fn default_summary(y: &[u32], v: &[u32], b: Budget) -> (r: Sx)
    ensures
        summ_ok(dm_p(y@, v@), sv(r), caps_of(b)),
        le_c(sv(r), caps_of(b)),
{
    let ghost cc = caps_of(b);
    match att_value_refs_of(v) {
        None => {
            proof {
                assert forall|m: (nat, nat, nat)| !#[trigger] dm_p(y@, v@)(m) by {
                    if dm_p(y@, v@)(m) {
                        let (ns2, f, mm) = choose|ns2: Seq<(bool, Seq<u32>)>, f: nat, mm: (nat, nat, nat)|
                            #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v@, ns2), measures_of(measure_at(y@, f), ns2, mm)]
                            v@.len() >= 2 && att_value_t(nothing(), nothing(), name_leaf(true))(v@, ns2) && measures_of(
                                measure_at(y@, f),
                                ns2,
                                mm,
                            ) && m == (mm.0, mm.1, (v@.len() - 2) as nat + mm.2);
                    }
                }
            }
            None
        },
        Some(refs) => {
            if v.len() < 2 {
                proof {
                    assert forall|m: (nat, nat, nat)| !#[trigger] dm_p(y@, v@)(m) by {}
                }
                return None;
            }
            let (names, rtx) = internal_entities_of(y);
            let t = tables_of(Ghost(y@), names, rtx);
            let sk = split_summary(Ghost(y@), &t, refs.as_slice(), b);
            let d = v.len() - 2;
            let c2: u128 = b.max_size as u128 + 1;
            let r: Sx = match sk {
                None => None,
                Some(u) => Some((u.0, u.1, if u.2 + (d as u128) < c2 { u.2 + d as u128 } else { c2 })),
            };
            proof {
                let ns = refs_view(refs@);
                lemma_size_shift(msr(y@, ns), sv(sk), d as nat, cc);
                assert(sv(r) == size_shift(sv(sk), d as nat, cc));
                lemma_dm_p_refs(y@, v@, ns);
                crate::interp::measure::lemma_summ_ext(size_shifted(msr(y@, ns), d as nat), dm_p(y@, v@), sv(r), cc);
            }
            r
        },
    }
}

} // verus!
