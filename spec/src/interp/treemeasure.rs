//! The defaults' charges to the tree's measures (decision 0012, point 3; PR 4c): capped
//! summaries, as `interp::measure` makes them, of `defaults::default_measure` for one default
//! value, of `tag_default_measure` for one start tag, and of `tags_measure` for given start tags.
//!
//! These work on start tags already found. The checker of `tree_measures` over every document
//! within budget must also find the start tags, through references read within a fuel bound;
//! that waits for 4b.4c (decision 0012, the plan).

#[cfg(verus_only)]
use crate::common::{p_att_value, p_s};
#[cfg(verus_only)]
use crate::defaults::att_default_of;
#[cfg(verus_only)]
use crate::defaults::{
    att_default_measure, default_measure, has_default, tag_default_measure, tag_names_t,
    tags_measure, whole,
};
use crate::expansion::Budget;
#[cfg(verus_only)]
use crate::expansion::combine_measures;
#[cfg(verus_only)]
use crate::expansion::{att_value_t, measure_at, measures_of, name_leaf, nothing};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::attrs::specified_names;
use crate::interp::attrs::{defaults_for_roots, dtd_roots_full, is_specified};
#[cfg(verus_only)]
use crate::interp::attrs::{
    key_lt, lemma_default_at_bound, lemma_default_at_unique, lemma_default_of_unique,
    lemma_has_default_at,
};
#[cfg(verus_only)]
use crate::interp::attrs::{roots_full, roots_match};
#[cfg(verus_only)]
use crate::interp::defaults::{lemma_tdm_intro, lemma_tdm_witness, tdm_body};
use crate::interp::entities::internal_entities_of;
use crate::interp::measure::join_sx;
use crate::interp::measure::{Sx, split_summary};
#[cfg(verus_only)]
use crate::interp::measure::{caps_of, cl, comb, combine2, comp, cv, le_c, msr, summ_ok, sv};
#[cfg(verus_only)]
use crate::interp::measure::{caps_ok, join_o, lemma_comb_summ};
use crate::interp::params::RootX;
use crate::interp::refgraph::tables_of;
use crate::interp::refscan::att_value_refs_of;
#[cfg(verus_only)]
use crate::interp::refscan::{RefT, refs_view};
#[cfg(verus_only)]
use crate::interp::tags::lemma_tag_parts_unique;
use crate::interp::tags::tag_parts_of;
#[cfg(verus_only)]
use crate::interp::tags::vv;
#[cfg(verus_only)]
use crate::interp::tags::{att_piece, lemma_t_mid, one, tag_end};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::params::DefaultRoot;
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::traced::*;
use crate::tree::TreeCtx;
#[cfg(verus_only)]
use crate::tree::default_at;
#[cfg(verus_only)]
use crate::tree::tag_parts_t;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- One default value --------------------------------------------------------------------------

/// The measures of applying the default value `v`, its references bound over `y`
/// (`default_measure` with the declarations read before its `AttlistDecl`).
pub open spec fn dm_p(y: Seq<u32>, v: Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| exists|ns: Seq<(bool, Seq<u32>)>, f: nat, mm: (nat, nat, nat)|
        #![trigger att_value_t(nothing(), nothing(), name_leaf(true))(v, ns), measures_of(measure_at(y, f), ns, mm)]
        v.len() >= 2 && att_value_t(nothing(), nothing(), name_leaf(true))(v, ns) && measures_of(measure_at(y, f), ns, mm)
            && m == (mm.0, mm.1, (v.len() - 2) as nat + mm.2 + 1)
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
/// the value's length between its quotes, and one for its application, added to the size.
proof fn lemma_dm_p_refs(y: Seq<u32>, v: Seq<u32>, ns: Seq<RefT>)
    requires
        v.len() >= 2,
        forall|ns2: Seq<RefT>| #[trigger] att_value_t(nothing(), nothing(), name_leaf(true))(v, ns2) <==> ns2 == ns,
    ensures
        forall|m: (nat, nat, nat)| #[trigger] dm_p(y, v)(m) <==> size_shifted(msr(y, ns), (v.len() - 1) as nat)(m),
{
    let d = (v.len() - 1) as nat;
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
                            ) && m == (mm.0, mm.1, (v@.len() - 2) as nat + mm.2 + 1);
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
            // With no references the measure is (0, 0, 0) before the value's own characters,
            // so the reference tables and the graph are not needed.
            let sk: Sx = if refs.is_empty() {
                proof {
                    let ns = refs_view(refs@);
                    let e = Seq::<(nat, nat, nat)>::empty();
                    assert(combine_measures(e) == (0nat, 0nat, 0nat));
                    assert forall|m: (nat, nat, nat)| #[trigger] msr(y@, ns)(m) <==> m == (0nat, 0nat, 0nat) by {
                        if msr(y@, ns)(m) {
                            let f = choose|f: nat| #[trigger] measures_of(measure_at(y@, f), ns, m);
                            let ms = choose|ms: Seq<(nat, nat, nat)>|
                                #![trigger combine_measures(ms)]
                                ms.len() == ns.len() && (forall|i: int| 0 <= i < ns.len() ==> measure_at(y@, f)(ns[i].0, ns[i].1, #[trigger] ms[i]))
                                    && m == combine_measures(ms);
                            assert(ms =~= e);
                        }
                        if m == (0nat, 0nat, 0nat) {
                            assert(measures_of(measure_at(y@, 0), ns, m));
                        }
                    }
                    lemma_zero_summ(msr(y@, ns), cc);
                }
                Some((0, 0, 0))
            } else {
                let (names, rtx) = internal_entities_of(y);
                let t = tables_of(Ghost(y@), names, rtx);
                split_summary(Ghost(y@), &t, refs.as_slice(), b)
            };
            let d = v.len() - 1;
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

// --- What a tag specifies, from its parts ---------------------------------------------------------

/// The names of a tag's parts (`tree::tag_parts_t`): its element type, then the name of each
/// attribute it specifies, without their values.
pub open spec fn names_of(ps: Seq<Seq<u32>>) -> Seq<Seq<u32>> {
    Seq::new(((ps.len() + 1) / 2) as nat, |i: int| if i == 0 { ps[0] } else { ps[2 * i - 1] })
}

/// Every other item, from the first.
pub open spec fn evens(o: Seq<Seq<u32>>) -> Seq<Seq<u32>> {
    Seq::new(o.len() / 2, |i: int| o[2 * i])
}

/// `S Name Eq AttValue`, with the name as its item (`tag_names_t`).
pub open spec fn item_n() -> Traced<Seq<u32>> {
    t_cat(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing()))),
    )
}

/// Two traced strings side by side.
pub proof fn lemma_t_cat_in<A>(a: Traced<A>, b: Traced<A>, x: Seq<u32>, lo: int, mid: int, hi: int, o1: Seq<A>, o2: Seq<A>)
    requires
        0 <= lo <= mid <= hi <= x.len(),
        a(x.subrange(lo, mid), o1),
        b(x.subrange(mid, hi), o2),
    ensures
        t_cat(a, b)(x.subrange(lo, hi), o1 + o2),
{
    let y = x.subrange(lo, hi);
    let o = o1 + o2;
    assert(y.subrange(0, mid - lo) =~= x.subrange(lo, mid));
    assert(y.subrange(mid - lo, y.len() as int) =~= x.subrange(mid, hi));
    assert(o.subrange(0, o1.len() as int) =~= o1);
    assert(o.subrange(o1.len() as int, o.len() as int) =~= o2);
}

/// The parts of one attribute: its name and value, at `x[lo..hi]`.
proof fn lemma_item_p(x: Seq<u32>, lo: int, hi: int, o: Seq<Seq<u32>>)
    requires
        0 <= lo <= hi <= x.len(),
        att_piece()(x.subrange(lo, hi), o),
    ensures
        o.len() == 2,
        item_n()(x.subrange(lo, hi), seq![o[0]]),
{
    let (p1, j1) = lemma_t_mid(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(p_name_grammar(), one()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one()))),
        x,
        lo,
        hi,
        o,
    );
    let o1 = o.subrange(j1, o.len() as int);
    let (p2, j2) = lemma_t_mid(t_lang(p_name_grammar(), one()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one())), x, p1, hi, o1);
    let o2 = o1.subrange(j2, o1.len() as int);
    let (p3, j3) = lemma_t_mid(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one()), x, p2, hi, o2);
    assert(o == seq![x.subrange(p1, p2), x.subrange(p3, hi)]) by {
        assert(o.subrange(0, j1).len() == 0);
        assert(o2.subrange(0, j3).len() == 0);
        assert(o =~= o.subrange(0, j1) + o1);
        assert(o1 =~= o1.subrange(0, j2) + o2);
        assert(o2 =~= o2.subrange(0, j3) + o2.subrange(j3, o2.len() as int));
    }
    let e: Seq<Seq<u32>> = Seq::empty();
    lemma_t_cat_in(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing()), x, p2, p3, hi, e, e);
    lemma_t_cat_in(
        t_lang(p_name_grammar(), whole()),
        t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing())),
        x,
        p1,
        p2,
        hi,
        seq![x.subrange(p1, p2)],
        e + e,
    );
    lemma_t_cat_in(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing()))),
        x,
        lo,
        p1,
        hi,
        e,
        seq![x.subrange(p1, p2)] + (e + e),
    );
    assert(e + (seq![x.subrange(p1, p2)] + (e + e)) =~= seq![o[0]]);
}

/// The names of one attribute give its parts.
#[verifier::spinoff_prover]
proof fn lemma_item_n(x: Seq<u32>, lo: int, hi: int, o: Seq<Seq<u32>>) -> (op: Seq<Seq<u32>>)
    requires
        0 <= lo <= hi <= x.len(),
        item_n()(x.subrange(lo, hi), o),
    ensures
        o.len() == 1,
        op.len() == 2,
        op[0] == o[0],
        att_piece()(x.subrange(lo, hi), op),
{
    let (p1, j1) = lemma_t_mid(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing()))),
        x,
        lo,
        hi,
        o,
    );
    let o1 = o.subrange(j1, o.len() as int);
    let (p2, j2) = lemma_t_mid(t_lang(p_name_grammar(), whole()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing())), x, p1, hi, o1);
    let o2 = o1.subrange(j2, o1.len() as int);
    let (p3, j3) = lemma_t_mid(t_lang(p_eq(), nothing()), t_lang(p_att_value(), nothing()), x, p2, hi, o2);
    assert(o == seq![x.subrange(p1, p2)]) by {
        assert(o.subrange(0, j1).len() == 0);
        assert(o2.subrange(0, j3).len() == 0);
        assert(o2.subrange(j3, o2.len() as int).len() == 0);
        assert(o =~= o.subrange(0, j1) + o1);
        assert(o1 =~= o1.subrange(0, j2) + o2);
        assert(o2 =~= o2.subrange(0, j3) + o2.subrange(j3, o2.len() as int));
    }
    let e: Seq<Seq<u32>> = Seq::empty();
    let v = seq![x.subrange(p3, hi)];
    lemma_t_cat_in(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one()), x, p2, p3, hi, e, v);
    lemma_t_cat_in(
        t_lang(p_name_grammar(), one()),
        t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one())),
        x,
        p1,
        p2,
        hi,
        seq![x.subrange(p1, p2)],
        e + v,
    );
    lemma_t_cat_in(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(p_name_grammar(), one()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one()))),
        x,
        lo,
        p1,
        hi,
        e,
        seq![x.subrange(p1, p2)] + (e + v),
    );
    let op = e + (seq![x.subrange(p1, p2)] + (e + v));
    assert(op =~= seq![x.subrange(p1, p2), x.subrange(p3, hi)]);
    op
}

/// The attributes of a tag, as parts and as names.
proof fn lemma_items_pn(s: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        in_t_star(att_piece(), s, o),
    ensures
        o.len() % 2 == 0,
        in_t_star(item_n(), s, evens(o)),
    decreases s.len(),
{
    if s.len() > 0 {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] att_piece()(s.subrange(0, i), o.subrange(0, j)) && in_t_star(
                att_piece(),
                s.subrange(i, s.len() as int),
                o.subrange(j, o.len() as int),
            );
        lemma_item_p(s, 0, i, o.subrange(0, j));
        let rest = o.subrange(j, o.len() as int);
        lemma_items_pn(s.subrange(i, s.len() as int), rest);
        let en = evens(o);
        assert(en =~= seq![o[0]] + evens(rest));
        assert(en.subrange(0, 1) =~= seq![o.subrange(0, j)[0]]);
        assert(en.subrange(1, en.len() as int) =~= evens(rest));
    } else {
        assert(evens(o) =~= Seq::<Seq<u32>>::empty());
    }
}

/// The attributes of a tag, from names to parts.
proof fn lemma_items_np(s: Seq<u32>, on: Seq<Seq<u32>>) -> (o: Seq<Seq<u32>>)
    requires
        in_t_star(item_n(), s, on),
    ensures
        in_t_star(att_piece(), s, o),
        o.len() == 2 * on.len(),
        evens(o) == on,
    decreases s.len(),
{
    if s.len() > 0 {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= on.len() && #[trigger] item_n()(s.subrange(0, i), on.subrange(0, j)) && in_t_star(
                item_n(),
                s.subrange(i, s.len() as int),
                on.subrange(j, on.len() as int),
            );
        let op = lemma_item_n(s, 0, i, on.subrange(0, j));
        let rest = lemma_items_np(s.subrange(i, s.len() as int), on.subrange(j, on.len() as int));
        let o = op + rest;
        assert(o.subrange(0, 2) =~= op);
        assert(o.subrange(2, o.len() as int) =~= rest);
        assert(evens(o) =~= on) by {
            assert(on =~= on.subrange(0, j) + on.subrange(j, on.len() as int));
            assert forall|k: int| 0 <= k < evens(o).len() implies evens(o)[k] == on[k] by {
                if k > 0 {
                    assert(evens(rest)[k - 1] == rest[2 * (k - 1)]);
                }
            }
        }
        o
    } else {
        let o: Seq<Seq<u32>> = Seq::empty();
        assert(evens(o) =~= on);
        o
    }
}

/// A tag end has no items.
proof fn lemma_tag_end_empty(s: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        tag_end()(s, o),
    ensures
        o.len() == 0,
{
    let (i, j) = choose|i: int, j: int|
        0 <= i <= s.len() && 0 <= j <= o.len() && t_opt(t_lang(p_s(), nothing()))(s.subrange(0, i), o.subrange(0, j)) && t_alt(
            t_lang(lit(str(">")), nothing()),
            t_lang(lit(str("/>")), nothing()),
        )(s.subrange(i, s.len() as int), o.subrange(j, o.len() as int));
    assert(o =~= o.subrange(0, j) + o.subrange(j, o.len() as int));
}

/// A tag's parts give its names.
#[verifier::spinoff_prover]
pub proof fn lemma_tag_names(tag: Seq<u32>, ps: Seq<Seq<u32>>)
    requires
        tag_parts_t()(tag, ps),
    ensures
        ps.len() % 2 == 1,
        tag_names_t()(tag, names_of(ps)),
{
    hide(p_name_grammar);
    hide(p_att_value);
    hide(p_eq);
    hide(p_s);
    let len = tag.len() as int;
    assert(tag.subrange(0, len) =~= tag);
    let lt = t_lang(lit(str("<")), nothing::<Seq<u32>>());
    let (a, ja) = lemma_t_mid(lt, t_cat(t_lang(p_name_grammar(), one()), t_cat(t_star(att_piece()), tag_end())), tag, 0, len, ps);
    let o1 = ps.subrange(ja, ps.len() as int);
    let (b, jb) = lemma_t_mid(t_lang(p_name_grammar(), one()), t_cat(t_star(att_piece()), tag_end()), tag, a, len, o1);
    let o2 = o1.subrange(jb, o1.len() as int);
    let (c, jc) = lemma_t_mid(t_star(att_piece()), tag_end(), tag, b, len, o2);
    let os = o2.subrange(0, jc);
    lemma_tag_end_empty(tag.subrange(c, len), o2.subrange(jc, o2.len() as int));
    lemma_items_pn(tag.subrange(b, c), os);
    let name = tag.subrange(a, b);
    assert(ps =~= seq![name] + os) by {
        assert(ps =~= ps.subrange(0, ja) + o1);
        assert(o1 =~= o1.subrange(0, jb) + o2);
        assert(o2 =~= os + o2.subrange(jc, o2.len() as int));
    }
    let e: Seq<Seq<u32>> = Seq::empty();
    assert(o2.subrange(jc, o2.len() as int) =~= e);
    assert(tag_end()(tag.subrange(c, len), e));
    lemma_t_cat_in(t_star(item_n()), tag_end(), tag, b, c, len, evens(os), e);
    lemma_t_cat_in(t_lang(p_name_grammar(), whole()), t_cat(t_star(item_n()), tag_end()), tag, a, b, len, seq![name], evens(os) + e);
    lemma_t_cat_in(lt, t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_star(item_n()), tag_end())), tag, 0, a, len, e, seq![name] + (evens(os) + e));
    assert(e + (seq![name] + (evens(os) + e)) =~= names_of(ps)) by {
        assert forall|k: int| 0 <= k < names_of(ps).len() implies names_of(ps)[k] == (seq![name] + evens(os))[k] by {
            if k > 0 {
                assert(ps[2 * k - 1] == os[2 * k - 2]);
            }
        }
    }
}

/// A tag's names come from its parts.
#[verifier::spinoff_prover]
pub proof fn lemma_tag_parts_of_names(tag: Seq<u32>, ns: Seq<Seq<u32>>) -> (ps: Seq<Seq<u32>>)
    requires
        tag_names_t()(tag, ns),
    ensures
        tag_parts_t()(tag, ps),
        ns == names_of(ps),
{
    hide(p_name_grammar);
    hide(p_att_value);
    hide(p_eq);
    hide(p_s);
    let len = tag.len() as int;
    assert(tag.subrange(0, len) =~= tag);
    let lt = t_lang(lit(str("<")), nothing::<Seq<u32>>());
    let (a, ja) = lemma_t_mid(lt, t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_star(item_n()), tag_end())), tag, 0, len, ns);
    let o1 = ns.subrange(ja, ns.len() as int);
    let (b, jb) = lemma_t_mid(t_lang(p_name_grammar(), whole()), t_cat(t_star(item_n()), tag_end()), tag, a, len, o1);
    let o2 = o1.subrange(jb, o1.len() as int);
    let (c, jc) = lemma_t_mid(t_star(item_n()), tag_end(), tag, b, len, o2);
    let on = o2.subrange(0, jc);
    lemma_tag_end_empty(tag.subrange(c, len), o2.subrange(jc, o2.len() as int));
    let os = lemma_items_np(tag.subrange(b, c), on);
    let name = tag.subrange(a, b);
    assert(ns =~= seq![name] + on) by {
        assert(ns =~= ns.subrange(0, ja) + o1);
        assert(o1 =~= o1.subrange(0, jb) + o2);
        assert(o2 =~= on + o2.subrange(jc, o2.len() as int));
    }
    let e: Seq<Seq<u32>> = Seq::empty();
    assert(o2.subrange(jc, o2.len() as int) =~= e);
    assert(tag_end()(tag.subrange(c, len), e));
    lemma_t_cat_in(t_star(att_piece()), tag_end(), tag, b, c, len, os, e);
    lemma_t_cat_in(t_lang(p_name_grammar(), one()), t_cat(t_star(att_piece()), tag_end()), tag, a, b, len, seq![name], os + e);
    lemma_t_cat_in(lt, t_cat(t_lang(p_name_grammar(), one()), t_cat(t_star(att_piece()), tag_end())), tag, 0, a, len, e, seq![name] + (os + e));
    let ps = e + (seq![name] + (os + e));
    assert(ps =~= seq![name] + os);
    assert(ns =~= names_of(ps)) by {
        assert forall|k: int| 0 <= k < ns.len() implies ns[k] == names_of(ps)[k] by {
            if k > 0 {
                assert(evens(os)[k - 1] == os[2 * (k - 1)]);
            }
        }
    }
    ps
}

// --- Combining in any order ---------------------------------------------------------------------

/// One more measure, combined last.
pub proof fn lemma_combine_push(ms: Seq<(nat, nat, nat)>, x: (nat, nat, nat))
    ensures
        combine_measures(ms.push(x)) == combine2(combine_measures(ms), x),
    decreases ms.len(),
{
    let p = ms.push(x);
    if ms.len() == 0 {
        assert(p.subrange(1, p.len() as int) =~= Seq::<(nat, nat, nat)>::empty());
        reveal_with_fuel(combine_measures, 2);
    } else {
        let rest = ms.subrange(1, ms.len() as int);
        lemma_combine_push(rest, x);
        assert(p.subrange(1, p.len() as int) =~= rest.push(x));
    }
}

/// `s` without its item at `j`.
pub open spec fn rm<A>(s: Seq<A>, j: int) -> Seq<A> {
    s.subrange(0, j) + s.subrange(j + 1, s.len() as int)
}

/// The items of `rm(s, j)`.
pub proof fn lemma_rm<A>(s: Seq<A>, j: int)
    requires
        0 <= j < s.len(),
    ensures
        rm(s, j).len() == s.len() - 1,
        forall|i: int| 0 <= i < j ==> #[trigger] rm(s, j)[i] == s[i],
        forall|i: int| j <= i < s.len() - 1 ==> #[trigger] rm(s, j)[i] == s[i + 1],
{
}

/// Combining takes any one measure out.
pub proof fn lemma_combine_rm(ms: Seq<(nat, nat, nat)>, j: int)
    requires
        0 <= j < ms.len(),
    ensures
        combine_measures(ms) == combine2(ms[j], combine_measures(rm(ms, j))),
    decreases j,
{
    let rest = ms.subrange(1, ms.len() as int);
    if j == 0 {
        assert(rm(ms, 0) =~= rest);
    } else {
        lemma_combine_rm(rest, j - 1);
        assert(rest[j - 1] == ms[j]);
        let r2 = rm(ms, j);
        assert(r2.subrange(1, r2.len() as int) =~= rm(rest, j - 1));
        assert(r2[0] == ms[0]);
    }
}

/// The measures `ms[i]` of the items `a[i]`, each in `p(a[i])`.
pub open spec fn ms_for(p: spec_fn(Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool, a: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>) -> bool {
    &&& ms.len() == a.len()
    &&& forall|i: int| 0 <= i < a.len() ==> p(a[i])(#[trigger] ms[i])
}

/// The measures of the items of `a`, in any order of the same items, combine to the same.
pub proof fn lemma_reorder(
    p: spec_fn(Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool,
    a: Seq<Seq<u32>>,
    ms: Seq<(nat, nat, nat)>,
    l: Seq<Seq<u32>>,
) -> (ml: Seq<(nat, nat, nat)>)
    requires
        a.no_duplicates(),
        l.no_duplicates(),
        forall|x: Seq<u32>| #[trigger] a.contains(x) <==> l.contains(x),
        ms_for(p, a, ms),
    ensures
        ms_for(p, l, ml),
        combine_measures(ml) == combine_measures(ms),
    decreases l.len(),
{
    if l.len() == 0 {
        if a.len() > 0 {
            assert(a.contains(a[0]));
        }
        assert(ms.len() == 0);
        assert(ms =~= Seq::<(nat, nat, nat)>::empty());
        Seq::empty()
    } else {
        let x = l[0];
        assert(l.contains(x));
        assert(a.contains(x));
        let j = choose|j: int| 0 <= j < a.len() && a[j] == x;
        let a2 = rm(a, j);
        let ms2 = rm(ms, j);
        lemma_rm(a, j);
        lemma_rm(ms, j);
        let l2 = l.subrange(1, l.len() as int);
        assert forall|i: int| 0 <= i < a2.len() implies p(a2[i])(#[trigger] ms2[i]) by {
            if i < j {
                assert(a2[i] == a[i] && ms2[i] == ms[i]);
            } else {
                assert(a2[i] == a[i + 1] && ms2[i] == ms[i + 1]);
            }
        }
        assert(a2.no_duplicates()) by {
            assert forall|i1: int, i2: int| 0 <= i1 < a2.len() && 0 <= i2 < a2.len() && i1 != i2 implies a2[i1] != a2[i2] by {
                let k1 = if i1 < j { i1 } else { i1 + 1 };
                let k2 = if i2 < j { i2 } else { i2 + 1 };
                assert(a2[i1] == a[k1] && a2[i2] == a[k2]);
            }
        }
        assert(l2.no_duplicates()) by {
            assert forall|i1: int, i2: int| 0 <= i1 < l2.len() && 0 <= i2 < l2.len() && i1 != i2 implies l2[i1] != l2[i2] by {
                assert(l2[i1] == l[i1 + 1] && l2[i2] == l[i2 + 1]);
            }
        }
        assert forall|y: Seq<u32>| #[trigger] a2.contains(y) <==> l2.contains(y) by {
            if a2.contains(y) {
                let i = choose|i: int| 0 <= i < a2.len() && a2[i] == y;
                let k = if i < j { i } else { i + 1 };
                assert(a2[i] == a[k]);
                assert(a.contains(y));
                assert(y != x);
                let i2 = choose|i2: int| 0 <= i2 < l.len() && l[i2] == y;
                assert(i2 != 0);
                assert(l2[i2 - 1] == y);
            }
            if l2.contains(y) {
                let i = choose|i: int| 0 <= i < l2.len() && l2[i] == y;
                assert(l[i + 1] == y);
                assert(l.contains(y));
                assert(y != x);
                assert(a.contains(y));
                let k = choose|k: int| 0 <= k < a.len() && a[k] == y;
                assert(k != j);
                if k < j {
                    assert(a2[k] == y);
                } else {
                    assert(a2[k - 1] == y);
                }
            }
        }
        let ml2 = lemma_reorder(p, a2, ms2, l2);
        let ml = seq![ms[j]] + ml2;
        assert(ml.subrange(1, ml.len() as int) =~= ml2);
        lemma_combine_rm(ms, j);
        assert forall|i: int| 0 <= i < l.len() implies p(l[i])(#[trigger] ml[i]) by {
            if i > 0 {
                assert(ml[i] == ml2[i - 1] && l[i] == l2[i - 1]);
            }
        }
        ml
    }
}

/// The measures of the first `k` items of `l`, combined.
pub open spec fn fold_upto(p: spec_fn(Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool, l: Seq<Seq<u32>>, k: int) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)|
        exists|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, l.subrange(0, k), ms) && m == combine_measures(ms)
}

/// With no measure for the first `k` items, there is none for more.
pub proof fn lemma_fold_none(p: spec_fn(Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool, l: Seq<Seq<u32>>, k: int, j: int)
    requires
        0 <= k <= j <= l.len(),
        !exists|m: (nat, nat, nat)| #[trigger] fold_upto(p, l, k)(m),
    ensures
        !exists|m: (nat, nat, nat)| #[trigger] fold_upto(p, l, j)(m),
    decreases j - k,
{
    if k < j {
        lemma_fold_step(p, l, k);
        assert forall|m: (nat, nat, nat)| !#[trigger] fold_upto(p, l, k + 1)(m) by {
            if fold_upto(p, l, k + 1)(m) {
                assert(comb(fold_upto(p, l, k), p(l[k]))(m));
                let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)| #[trigger] fold_upto(p, l, k)(m1) && #[trigger] p(l[k])(m2) && m == combine2(m1, m2);
            }
        }
        lemma_fold_none(p, l, k + 1, j);
    }
}

/// No items: the empty combination.
pub proof fn lemma_fold_zero(p: spec_fn(Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool, l: Seq<Seq<u32>>)
    ensures
        forall|m: (nat, nat, nat)| #[trigger] fold_upto(p, l, 0)(m) <==> m == (0nat, 0nat, 0nat),
{
    let e = Seq::<(nat, nat, nat)>::empty();
    assert(combine_measures(e) == (0nat, 0nat, 0nat));
    assert forall|m: (nat, nat, nat)| #[trigger] fold_upto(p, l, 0)(m) <==> m == (0nat, 0nat, 0nat) by {
        if fold_upto(p, l, 0)(m) {
            let ms = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, l.subrange(0, 0), ms) && m == combine_measures(ms);
            assert(ms =~= e);
        }
        if m == (0nat, 0nat, 0nat) {
            assert(ms_for(p, l.subrange(0, 0), e));
        }
    }
}

/// One more item.
pub proof fn lemma_fold_step(p: spec_fn(Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool, l: Seq<Seq<u32>>, k: int)
    requires
        0 <= k < l.len(),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] fold_upto(p, l, k + 1)(m) <==> comb(fold_upto(p, l, k), p(l[k]))(m),
{
    assert forall|m: (nat, nat, nat)| #[trigger] fold_upto(p, l, k + 1)(m) <==> comb(fold_upto(p, l, k), p(l[k]))(m) by {
        if fold_upto(p, l, k + 1)(m) {
            let ms = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, l.subrange(0, k + 1), ms) && m == combine_measures(ms);
            let ms0 = ms.subrange(0, k);
            assert(ms =~= ms0.push(ms[k]));
            lemma_combine_push(ms0, ms[k]);
            assert forall|i: int| 0 <= i < k implies p(l.subrange(0, k)[i])(#[trigger] ms0[i]) by {
                assert(ms0[i] == ms[i] && l.subrange(0, k)[i] == l.subrange(0, k + 1)[i]);
            }
            assert(fold_upto(p, l, k)(combine_measures(ms0)));
            assert(l.subrange(0, k + 1)[k] == l[k]);
            assert(p(l[k])(ms[k]));
        }
        if comb(fold_upto(p, l, k), p(l[k]))(m) {
            let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)|
                #[trigger] fold_upto(p, l, k)(m1) && #[trigger] p(l[k])(m2) && m == combine2(m1, m2);
            let ms0 = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, l.subrange(0, k), ms) && m1 == combine_measures(ms);
            let ms = ms0.push(m2);
            lemma_combine_push(ms0, m2);
            assert forall|i: int| 0 <= i < k + 1 implies p(l.subrange(0, k + 1)[i])(#[trigger] ms[i]) by {
                if i < k {
                    assert(l.subrange(0, k + 1)[i] == l.subrange(0, k)[i]);
                }
            }
            assert(ms_for(p, l.subrange(0, k + 1), ms));
        }
    }
}

// --- One start tag ------------------------------------------------------------------------------

/// The measures of applying the default of the attribute `a` of the element type `n`.
pub open spec fn pa(sa: bool, x0: Seq<u32>, n: Seq<u32>) -> spec_fn(Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool {
    |a: Seq<u32>| |m: (nat, nat, nat)| att_default_measure(sa, x0, n, a, m)
}

/// The names of a tag after its element type are the attributes it specifies.
pub(crate) proof fn lemma_names_specified(ps: Seq<Seq<u32>>)
    requires
        ps.len() % 2 == 1,
    ensures
        names_of(ps).len() >= 1,
        names_of(ps)[0] == ps[0],
        names_of(ps).subrange(1, names_of(ps).len() as int) == specified_names(ps),
{
    let nm = names_of(ps);
    assert(nm.subrange(1, nm.len() as int) =~= specified_names(ps)) by {
        assert forall|i: int| 0 <= i < specified_names(ps).len() implies nm.subrange(1, nm.len() as int)[i] == specified_names(ps)[i] by {
            assert(nm[i + 1] == ps[2 * (i + 1) - 1]);
        }
    }
}

/// `l` lists, once each, the attributes with a default that the tag with parts `ps` does not
/// specify.
pub open spec fn l_ok(sa: bool, x0: Seq<u32>, ps: Seq<Seq<u32>>, l: Seq<Seq<u32>>) -> bool {
    &&& l.no_duplicates()
    &&& forall|a: Seq<u32>| #[trigger] l.contains(a) <==> (has_default(sa, x0, ps[0], a) && !specified_names(ps).contains(a))
}

/// From a tag's default measure to the fold over `l`.
#[verifier::spinoff_prover]
proof fn lemma_tag_dm_to(sa: bool, x0: Seq<u32>, tag: Seq<u32>, ps: Seq<Seq<u32>>, l: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        tag_parts_t()(tag, ps),
        l_ok(sa, x0, ps, l),
        tag_default_measure(sa, x0, tag, m),
    ensures
        fold_upto(pa(sa, x0, ps[0]), l, l.len() as int)(m),
{
    hide(att_default_measure);
    hide(has_default);
    let p = pa(sa, x0, ps[0]);
    let (names, as_, ms) = lemma_tdm_witness(sa, x0, tag, m);
    let ps2 = lemma_tag_parts_of_names(tag, names);
    lemma_tag_parts_unique(tag, ps, ps2);
    lemma_tag_names(tag, ps);
    lemma_names_specified(ps);
    assert forall|i: int| 0 <= i < as_.len() implies p(as_[i])(#[trigger] ms[i]) by {
        assert(att_default_measure(sa, x0, names[0], as_[i], ms[i]));
    }
    assert forall|a: Seq<u32>| #[trigger] as_.contains(a) <==> l.contains(a) by {}
    let ml = lemma_reorder(p, as_, ms, l);
    assert(l.subrange(0, l.len() as int) =~= l);
    assert(fold_upto(p, l, l.len() as int)(combine_measures(ml)));
}

/// From the fold over `l` to a tag's default measure.
#[verifier::spinoff_prover]
proof fn lemma_tag_dm_from(sa: bool, x0: Seq<u32>, tag: Seq<u32>, ps: Seq<Seq<u32>>, l: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        tag_parts_t()(tag, ps),
        l_ok(sa, x0, ps, l),
        fold_upto(pa(sa, x0, ps[0]), l, l.len() as int)(m),
    ensures
        tag_default_measure(sa, x0, tag, m),
{
    hide(att_default_measure);
    hide(has_default);
    let p = pa(sa, x0, ps[0]);
    lemma_tag_names(tag, ps);
    lemma_names_specified(ps);
    assert(l.subrange(0, l.len() as int) =~= l);
    let ms = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(p, l.subrange(0, l.len() as int), ms) && m
        == combine_measures(ms);
    let names = names_of(ps);
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] att_default_measure(sa, x0, names[0], l[i], ms[i]) by {
        assert(p(l[i])(ms[i]));
    }
    assert(tdm_body(sa, x0, tag, m, names, l, ms));
    lemma_tdm_intro(sa, x0, tag, m, names, l, ms);
}

/// The measures of the defaults applied to a tag are those of the defaults in `l`, combined in its
/// order.
pub proof fn lemma_tag_dm(sa: bool, x0: Seq<u32>, tag: Seq<u32>, ps: Seq<Seq<u32>>, l: Seq<Seq<u32>>)
    requires
        tag_parts_t()(tag, ps),
        l_ok(sa, x0, ps, l),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] tag_default_measure(sa, x0, tag, m) <==> fold_upto(pa(sa, x0, ps[0]), l, l.len() as int)(m),
{
    assert forall|m: (nat, nat, nat)| #[trigger] tag_default_measure(sa, x0, tag, m) <==> fold_upto(pa(sa, x0, ps[0]), l, l.len() as int)(m) by {
        if tag_default_measure(sa, x0, tag, m) {
            lemma_tag_dm_to(sa, x0, tag, ps, l, m);
        }
        if fold_upto(pa(sa, x0, ps[0]), l, l.len() as int)(m) {
            lemma_tag_dm_from(sa, x0, tag, ps, l, m);
        }
    }
}

/// The summary of the one measure `(0, 0, 0)`.
pub(crate) proof fn lemma_zero_summ(p: spec_fn((nat, nat, nat)) -> bool, c: (nat, nat, nat))
    requires
        forall|m: (nat, nat, nat)| #[trigger] p(m) <==> m == (0nat, 0nat, 0nat),
        c.0 > 0 && c.1 > 0 && c.2 > 0,
    ensures
        summ_ok(p, Some((0nat, 0nat, 0nat)), c),
{
    assert(p((0nat, 0nat, 0nat)));
    assert forall|k: int| 0 <= k < 3 implies {
        &&& forall|m: (nat, nat, nat)| #[trigger] p(m) ==> cl(comp(m, k), comp(c, k)) <= comp((0nat, 0nat, 0nat), k)
        &&& exists|m: (nat, nat, nat)| #[trigger] p(m) && cl(comp(m, k), comp(c, k)) == #[trigger] comp((0nat, 0nat, 0nat), k)
    } by {
        assert(p((0nat, 0nat, 0nat)) && cl(comp((0nat, 0nat, 0nat), k), comp(c, k)) == comp((0nat, 0nat, 0nat), k));
    }
}

/// The measures of applying the default value `v` of the attribute `a`, bound at the `k`th root,
/// are those of `dm_p` over that root's declarations, with `a`'s length added to the size (ledger
/// 0062).
proof fn lemma_pa_dm(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>, k: int, v: Seq<u32>)
    requires
        att_default_of(sa, x0, n, a, k, v),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] size_shifted(dm_p(crate::params::dtd_roots(sa, x0)[k].0, v), a.len())(m) <==> pa(sa, x0, n)(a)(m),
{
    let y = crate::params::dtd_roots(sa, x0)[k].0;
    assert forall|m: (nat, nat, nat)| #[trigger] size_shifted(dm_p(y, v), a.len())(m) <==> pa(sa, x0, n)(a)(m) by {
        if size_shifted(dm_p(y, v), a.len())(m) {
            let mm = choose|mm: (nat, nat, nat)| #[trigger] dm_p(y, v)(mm) && m == (mm.0, mm.1, mm.2 + a.len());
            lemma_dm_p(crate::params::dtd_roots(sa, x0)[k], v, mm);
            assert(default_measure(crate::params::dtd_roots(sa, x0)[k], v, mm));
        }
        if pa(sa, x0, n)(a)(m) {
            let (k2, v2, dm) = choose|k2: int, v2: Seq<u32>, dm: (nat, nat, nat)|
                #![trigger att_default_of(sa, x0, n, a, k2, v2), default_measure(crate::params::dtd_roots(sa, x0)[k2], v2, dm)]
                att_default_of(sa, x0, n, a, k2, v2) && default_measure(crate::params::dtd_roots(sa, x0)[k2], v2, dm) && m == (
                    dm.0,
                    dm.1,
                    dm.2 + a.len(),
                );
            lemma_default_of_unique(sa, x0, n, a, k, v, k2, v2);
            lemma_dm_p(crate::params::dtd_roots(sa, x0)[k], v, dm);
            assert(dm_p(y, v)(dm));
        }
    }
}

/// A summary with `d` more characters, capped (`size_shift`).
pub fn shift_sx(o: Sx, d: usize, c: (u128, u128, u128)) -> (r: Sx)
    requires
        caps_ok(c),
        le_c(sv(o), cv(c)),
    ensures
        sv(r) == size_shift(sv(o), d as nat, cv(c)),
{
    match o {
        None => None,
        Some(u) => {
            let z = u.2 + d as u128;
            Some((u.0, u.1, if z < c.2 {
                z
            } else {
                c.2
            }))
        },
    }
}

/// One more default, in the summary of the fold.
proof fn lemma_ts_push(
    pp: spec_fn(Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool,
    l0: Seq<Seq<u32>>,
    a: Seq<u32>,
    a0: Option<(nat, nat, nat)>,
    sk: Option<(nat, nat, nat)>,
    cc: (nat, nat, nat),
)
    requires
        summ_ok(fold_upto(pp, l0, l0.len() as int), a0, cc),
        summ_ok(pp(a), sk, cc),
    ensures
        summ_ok(fold_upto(pp, l0.push(a), l0.len() as int + 1), join_o(a0, sk, cc), cc),
{
    let l = l0.push(a);
    assert(l.subrange(0, l0.len() as int) =~= l0.subrange(0, l0.len() as int));
    assert forall|m: (nat, nat, nat)| #[trigger] fold_upto(pp, l0, l0.len() as int)(m) <==> fold_upto(pp, l, l0.len() as int)(m) by {}
    crate::interp::measure::lemma_summ_ext(fold_upto(pp, l0, l0.len() as int), fold_upto(pp, l, l0.len() as int), a0, cc);
    lemma_comb_summ(fold_upto(pp, l, l0.len() as int), pp(a), a0, sk, cc);
    lemma_fold_step(pp, l, l0.len() as int);
    assert(l[l0.len() as int] == a);
    crate::interp::measure::lemma_summ_ext(comb(fold_upto(pp, l, l0.len() as int), pp(a)), fold_upto(pp, l, l.len() as int), join_o(a0, sk, cc), cc);
}

/// A new item pushed onto a list without duplicates.
proof fn lemma_push_new(l0: Seq<Seq<u32>>, a: Seq<u32>)
    requires
        l0.no_duplicates(),
        !l0.contains(a),
    ensures
        l0.push(a).no_duplicates(),
        forall|x: Seq<u32>| #[trigger] l0.push(a).contains(x) <==> (l0.contains(x) || x == a),
{
    let l = l0.push(a);
    assert forall|i: int, j: int| 0 <= i < l.len() && 0 <= j < l.len() && i != j implies l[i] != l[j] by {
        if i < l0.len() && j < l0.len() {
            assert(l[i] == l0[i] && l[j] == l0[j]);
        } else if i < l0.len() {
            assert(l0.contains(l[i]));
        } else {
            assert(l0.contains(l[j]));
        }
    }
    assert forall|x: Seq<u32>| #[trigger] l.contains(x) <==> (l0.contains(x) || x == a) by {
        if l.contains(x) {
            let i = choose|i: int| 0 <= i < l.len() && l[i] == x;
            if i < l0.len() {
                assert(l0[i] == x);
            }
        }
        if l0.contains(x) {
            let i = choose|i: int| 0 <= i < l0.len() && l0[i] == x;
            assert(l[i] == x);
        }
        if x == a {
            assert(l[l0.len() as int] == x);
        }
    }
}

/// Executable: the summary of the defaults `defs` of the element type `ps[0]` that the tag with
/// parts `parts` does not specify, combined, with the list of their names.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn fold_defaults(
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
    parts: &[Vec<u32>],
    defs: &[crate::interp::attrs::DefX],
    o: &[u32],
    roots: &[crate::interp::params::RootX],
    b: Budget,
    Ghost(ctx): Ghost<TreeCtx>,
    Ghost(ps): Ghost<Seq<Seq<u32>>>,
) -> (r: (Sx, Ghost<Seq<Seq<u32>>>))
    requires
        ctx.sa == sa && ctx.x0 == x0,
        ps == vv(parts@),
        parts@.len() >= 1,
        roots@.len() == crate::params::dtd_roots(sa, x0).len(),
        forall|i: int|
            0 <= i < crate::params::dtd_roots(sa, x0).len() ==> #[trigger] roots@[i].0 <= o@.len() && crate::params::dtd_roots(sa, x0)[i].0
                == o@.subrange(0, roots@[i].0 as int),
        forall|i: int| 0 <= i < defs@.len() ==> #[trigger] defs@[i].1 < crate::params::dtd_roots(sa, x0).len(),
        forall|i: int|
            0 <= i < defs@.len() ==> att_default_of(sa, x0, ps[0], #[trigger] defs@[i].0@, defs@[i].1 as int, defs@[i].3@),
        forall|i: int, j: int| #![trigger defs@[i], defs@[j]] 0 <= i < j < defs@.len() ==> defs@[i].0@ != defs@[j].0@,
    ensures
        summ_ok(fold_upto(pa(sa, x0, ps[0]), r.1@, r.1@.len() as int), sv(r.0), caps_of(b)),
        le_c(sv(r.0), caps_of(b)),
        r.1@.no_duplicates(),
        forall|x: Seq<u32>| #[trigger] r.1@.contains(x) <==> exists|j: int| 0 <= j < defs@.len() && defs@[j].0@ == x && !specified_names(ps).contains(x),
{
    hide(crate::params::dtd_roots);
    hide(att_default_of);
    hide(att_default_measure);
    let ghost cc = caps_of(b);
    let ghost rs = crate::params::dtd_roots(sa, x0);
    let ghost pp = pa(sa, x0, ps[0]);
    let ghost sp = specified_names(ps);
    let ghost n = ps[0];
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let mut acc: Sx = Some((0, 0, 0));
    let ghost mut l: Seq<Seq<u32>> = Seq::empty();
    proof {
        assert(cv(c) == cc);
        lemma_fold_zero(pp, l);
        lemma_zero_summ(fold_upto(pp, l, 0), cc);
    }
    let mut q: usize = 0;
    while q < defs.len()
        invariant
            ps == vv(parts@),
            parts@.len() >= 1,
            n == ps[0],
            pp == pa(sa, x0, ps[0]),
            sp == specified_names(ps),
            rs == crate::params::dtd_roots(sa, x0),
            roots@.len() == rs.len(),
            forall|i: int| 0 <= i < rs.len() ==> #[trigger] roots@[i].0 <= o@.len() && rs[i].0 == o@.subrange(0, roots@[i].0 as int),
            forall|i: int| 0 <= i < defs@.len() ==> #[trigger] defs@[i].1 < rs.len(),
            forall|i: int|
                0 <= i < defs@.len() ==> att_default_of(sa, x0, n, #[trigger] defs@[i].0@, defs@[i].1 as int, defs@[i].3@),
            forall|i: int, j: int| #![trigger defs@[i], defs@[j]] 0 <= i < j < defs@.len() ==> defs@[i].0@ != defs@[j].0@,
            q <= defs@.len(),
            l.no_duplicates(),
            forall|x: Seq<u32>| #[trigger] l.contains(x) <==> exists|j: int| 0 <= j < q && defs@[j].0@ == x && !sp.contains(x),
            cv(c) == cc,
            cc == caps_of(b),
            caps_ok(c),
            summ_ok(fold_upto(pp, l, l.len() as int), sv(acc), cc),
            le_c(sv(acc), cc),
        decreases defs@.len() - q,
    {
        let a = defs[q].0.as_slice();
        let k = defs[q].1;
        if is_specified(parts, a) {
            proof {
                assert forall|x: Seq<u32>| #[trigger] l.contains(x) <==> exists|j: int| 0 <= j < q + 1 && defs@[j].0@ == x && !sp.contains(x) by {
                    if exists|j: int| 0 <= j < q + 1 && defs@[j].0@ == x && !sp.contains(x) {
                        let j = choose|j: int| 0 <= j < q + 1 && defs@[j].0@ == x && !sp.contains(x);
                        assert(j != q);
                    }
                }
            }
            q += 1;
            continue;
        }
        proof {
            assert(defs@[q as int].1 < rs.len());
        }
        let pre = slice_subrange(o, 0, roots[k].0);
        let v = defs[q].3.as_slice();
        let sk0 = default_summary(pre, v, b);
        let sk = shift_sx(sk0, a.len(), c);
        let ghost a0 = acc;
        let ghost l0 = l;
        acc = join_sx(acc, sk, c);
        proof {
            assert(pre@ == rs[k as int].0);
            assert(att_default_of(sa, x0, n, defs@[q as int].0@, defs@[q as int].1 as int, defs@[q as int].3@));
            lemma_pa_dm(sa, x0, n, a@, k as int, v@);
            lemma_size_shift(dm_p(pre@, v@), sv(sk0), a@.len(), cc);
            crate::interp::measure::lemma_summ_ext(size_shifted(dm_p(pre@, v@), a@.len()), pp(a@), sv(sk), cc);
            lemma_ts_push(pp, l0, a@, sv(a0), sv(sk), cc);
            assert(!l0.contains(a@)) by {
                if l0.contains(a@) {
                    let j = choose|j: int| 0 <= j < q && defs@[j].0@ == a@ && !sp.contains(a@);
                }
            }
            lemma_push_new(l0, a@);
            l = l0.push(a@);
            assert forall|x: Seq<u32>| #[trigger] l.contains(x) <==> exists|j: int| 0 <= j < q + 1 && defs@[j].0@ == x && !sp.contains(x) by {
                if exists|j: int| 0 <= j < q + 1 && defs@[j].0@ == x && !sp.contains(x) {
                    let j = choose|j: int| 0 <= j < q + 1 && defs@[j].0@ == x && !sp.contains(x);
                    if j < q {
                        assert(l0.contains(x));
                    }
                }
            }
        }
        q += 1;
    }
    (acc, Ghost(l))
}

/// Executable: the summary of the measures of the defaults applied to the element whose start tag
/// is `tag` (`tag_default_measure`), capped by `b`.
///
/// `b` caps the summary's values, not the work: the DTD is read without a budget, once, by the
/// caller (`attrs::dtd_roots_full`). Call it only on a document whose expansion is within budget
/// (`spec_expansion_result`), as `attrs::tag_attributes_in` requires.
#[verifier::spinoff_prover]
pub fn tag_summary(sa: bool, x0: &[u32], o: &[u32], roots: &[RootX], tag: &[u32], b: Budget) -> (r: Sx)
    requires
        roots_full(sa, x0@, o@, roots@),
    ensures
        summ_ok(|m: (nat, nat, nat)| tag_default_measure(sa, x0@, tag@, m), sv(r), caps_of(b)),
        le_c(sv(r), caps_of(b)),
{
    hide(has_default);
    hide(att_default_measure);
    hide(tag_default_measure);
    let ghost ctx = TreeCtx { sa, x0: x0@, x: Seq::empty() };
    let ghost cc = caps_of(b);
    let ghost tp = |m: (nat, nat, nat)| tag_default_measure(sa, x0@, tag@, m);
    let parts = match tag_parts_of(tag) {
        Some(p) => p,
        None => {
            proof {
                assert forall|m: (nat, nat, nat)| !#[trigger] tp(m) by {
                    if tp(m) {
                        let (names, as_, ms) = lemma_tdm_witness(sa, x0@, tag@, m);
                        let ps2 = lemma_tag_parts_of_names(tag@, names);
                    }
                }
            }
            return None;
        },
    };
    let ghost ps = vv(parts@);
    proof {
        lemma_tag_names(tag@, ps);
    }
    let (acc, Ghost(l)) = parts_summary(sa, x0, o, roots, parts.as_slice(), b);
    proof {
        let pp = pa(sa, x0@, ps[0]);
        lemma_tag_dm(sa, x0@, tag@, ps, l);
        assert forall|m: (nat, nat, nat)| #[trigger] fold_upto(pp, l, l.len() as int)(m) <==> tp(m) by {}
        crate::interp::measure::lemma_summ_ext(fold_upto(pp, l, l.len() as int), tp, sv(acc), cc);
    }
    acc
}

/// Executable: the summary of the measures of the defaults applied to an element of type
/// `parts[0]` that specifies the attributes `specified_names(parts)`, capped by `b`: the fold over
/// the list `l` of the attributes it receives a default for (`l_ok`).
#[verifier::spinoff_prover]
pub fn parts_summary(sa: bool, x0: &[u32], o: &[u32], roots: &[RootX], parts: &[Vec<u32>], b: Budget) -> (r: (Sx, Ghost<Seq<Seq<u32>>>))
    requires
        parts@.len() >= 1,
        roots_full(sa, x0@, o@, roots@),
    ensures
        summ_ok(fold_upto(pa(sa, x0@, vv(parts@)[0]), r.1@, r.1@.len() as int), sv(r.0), caps_of(b)),
        le_c(sv(r.0), caps_of(b)),
        l_ok(sa, x0@, vv(parts@), r.1@),
{
    hide(crate::params::dtd_read);
    hide(crate::params::dtd_roots);
    hide(att_default_of);
    hide(default_at);
    hide(has_default);
    hide(att_default_measure);
    let ghost ctx = TreeCtx { sa, x0: x0@, x: Seq::empty() };
    let ghost ps = vv(parts@);
    proof {
        assert(parts@.len() == ps.len());
        assert(parts@[0]@ == ps[0]);
    }
    let n = parts[0].as_slice();
    let ghost pp = pa(sa, x0@, ps[0]);
    let ghost sp = specified_names(ps);
    proof {
        assert(roots_match(sa, x0@, roots@));
    }
    let defs = defaults_for_roots(sa, x0, n, roots, Ghost(ctx));
    let ghost rs = crate::params::dtd_roots(sa, x0@);
    proof {
        assert(roots@.len() == rs.len());
        assert forall|i: int| 0 <= i < rs.len() implies #[trigger] roots@[i].0 <= o@.len() && rs[i].0 == o@.subrange(0, roots@[i].0 as int) by {}
        assert forall|q: int| 0 <= q < defs@.len() implies #[trigger] defs@[q].1 < rs.len() by {
            lemma_default_at_bound(ctx, n@, defs@[q].0@, defs@[q].1 as int, defs@[q].2 as int);
        }
        assert forall|i: int, j: int| #![trigger defs@[i], defs@[j]] 0 <= i < j < defs@.len() implies defs@[i].0@ != defs@[j].0@ by {
            if defs@[i].0@ == defs@[j].0@ {
                lemma_default_at_unique(ctx, n@, defs@[i].0@, defs@[i].1 as int, defs@[i].2 as int, defs@[j].1 as int, defs@[j].2 as int);
                assert(key_lt(defs@[i].1 as int, defs@[i].2 as int, defs@[j].1 as int, defs@[j].2 as int));
            }
        }
    }
    proof {
        assert forall|i: int| 0 <= i < defs@.len() implies att_default_of(sa, x0@, ps[0], #[trigger] defs@[i].0@, defs@[i].1 as int, defs@[i].3@) by {
            assert(default_at(ctx, n@, defs@[i].0@, defs@[i].1 as int, defs@[i].2 as int));
        }
    }
    let (acc, Ghost(l)) = fold_defaults(Ghost(sa), Ghost(x0@), parts, defs.as_slice(), o, roots, b, Ghost(ctx), Ghost(ps));
    proof {
        assert forall|x: Seq<u32>| #[trigger] l.contains(x) <==> (has_default(sa, x0@, ps[0], x) && !sp.contains(x)) by {
            if l.contains(x) {
                let j = choose|j: int| 0 <= j < defs@.len() && defs@[j].0@ == x && !sp.contains(x);
                assert(default_at(ctx, n@, defs@[j].0@, defs@[j].1 as int, defs@[j].2 as int));
                assert(att_default_of(sa, x0@, n@, defs@[j].0@, defs@[j].1 as int, defs@[j].3@));
                reveal(has_default);
            }
            if has_default(sa, x0@, ps[0], x) && !sp.contains(x) {
                reveal(has_default);
                let (k, v) = choose|k: int, v: Seq<u32>| #[trigger] att_default_of(sa, x0@, ps[0], x, k, v);
                let p = lemma_has_default_at(ctx, n@, x, k, v);
                let j = choose|j: int| 0 <= j < defs@.len() && defs@[j].0@ == x && defs@[j].1 == k && defs@[j].2 == p;
            }
        }
        assert(l_ok(sa, x0@, ps, l));
    }
    (acc, Ghost(l))
}

// --- Start tags -----------------------------------------------------------------------------------

/// The measures of the defaults applied to the element with start tag `t`.
pub open spec fn tp(sa: bool, x0: Seq<u32>) -> spec_fn(Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool {
    |t: Seq<u32>| |m: (nat, nat, nat)| tag_default_measure(sa, x0, t, m)
}

/// `tags_measure` is the fold of `tp` over the tags.
pub proof fn lemma_tags_fold(sa: bool, x0: Seq<u32>, tags: Seq<Seq<u32>>)
    ensures
        forall|m: (nat, nat, nat)| #[trigger] tags_measure(sa, x0, tags, m) <==> fold_upto(tp(sa, x0), tags, tags.len() as int)(m),
{
    hide(tag_default_measure);
    assert(tags.subrange(0, tags.len() as int) =~= tags);
    assert forall|m: (nat, nat, nat)| #[trigger] tags_measure(sa, x0, tags, m) <==> fold_upto(tp(sa, x0), tags, tags.len() as int)(m) by {
        if tags_measure(sa, x0, tags, m) {
            let ms = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms)]
                ms.len() == tags.len() && (forall|i: int| 0 <= i < tags.len() ==> tag_default_measure(sa, x0, tags[i], #[trigger] ms[i]))
                    && m == combine_measures(ms);
            assert(ms_for(tp(sa, x0), tags.subrange(0, tags.len() as int), ms));
        }
        if fold_upto(tp(sa, x0), tags, tags.len() as int)(m) {
            let ms = choose|ms: Seq<(nat, nat, nat)>| #![trigger combine_measures(ms)] ms_for(tp(sa, x0), tags.subrange(0, tags.len() as int), ms)
                && m == combine_measures(ms);
            assert forall|i: int| 0 <= i < tags.len() implies tag_default_measure(sa, x0, tags[i], #[trigger] ms[i]) by {
                assert(tp(sa, x0)(tags[i])(ms[i]));
            }
        }
    }
}

/// Executable: the summary of the measures of the defaults applied to the elements whose start
/// tags are `tags` (`tags_measure`), capped by `b`.
///
/// As for `tag_summary`, call it only on a document whose expansion is within budget. It stops at
/// the first tag with no summary, since then the whole has none.
pub fn tags_summary(sa: bool, x0: &[u32], tags: &[Vec<u32>], b: Budget) -> (r: Sx)
    ensures
        summ_ok(|m: (nat, nat, nat)| tags_measure(sa, x0@, vv(tags@), m), sv(r), caps_of(b)),
        le_c(sv(r), caps_of(b)),
{
    let ghost cc = caps_of(b);
    let ghost ts = vv(tags@);
    let ghost pp = tp(sa, x0@);
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let mut acc: Sx = Some((0, 0, 0));
    proof {
        assert(cv(c) == cc);
        lemma_fold_zero(pp, ts);
        lemma_zero_summ(fold_upto(pp, ts, 0), cc);
    }
    let mut have = false;
    let mut o: Vec<u32> = Vec::new();
    let mut roots: Vec<crate::interp::params::RootX> = Vec::new();    let mut i: usize = 0;
    while i < tags.len() && acc.is_some()
        invariant
            ts == vv(tags@),
            pp == tp(sa, x0@),
            have ==> roots_full(sa, x0@, o@, roots@),
            i <= tags@.len(),
            cv(c) == cc,
            cc == caps_of(b),
            caps_ok(c),
            summ_ok(fold_upto(pp, ts, i as int), sv(acc), cc),
            le_c(sv(acc), cc),
        decreases tags@.len() - i,
    {
        if !have {
            let (o2, r2) = dtd_roots_full(sa, x0);
            o = o2;
            roots = r2;
            have = true;
        }
        let sk = tag_summary(sa, x0, o.as_slice(), roots.as_slice(), tags[i].as_slice(), b);
        let ghost a0 = acc;
        acc = join_sx(acc, sk, c);
        proof {
            assert(ts[i as int] == tags@[i as int]@);
            crate::interp::measure::lemma_summ_ext(|m: (nat, nat, nat)| tag_default_measure(sa, x0@, tags@[i as int]@, m), pp(ts[i as int]), sv(sk), cc);
            lemma_comb_summ(fold_upto(pp, ts, i as int), pp(ts[i as int]), sv(a0), sv(sk), cc);
            lemma_fold_step(pp, ts, i as int);
            crate::interp::measure::lemma_summ_ext(comb(fold_upto(pp, ts, i as int), pp(ts[i as int])), fold_upto(pp, ts, i as int + 1), sv(acc), cc);
        }
        i += 1;
    }
    proof {
        assert(ts.len() == tags@.len());
        if acc is None {
            lemma_fold_none(pp, ts, i as int, ts.len() as int);
        }
        lemma_tags_fold(sa, x0@, ts);
        crate::interp::measure::lemma_summ_ext(fold_upto(pp, ts, ts.len() as int), |m: (nat, nat, nat)| tags_measure(sa, x0@, ts, m), sv(acc), cc);
    }
    acc
}

} // verus!
