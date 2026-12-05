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
use crate::defaults::{
    att_default_measure, default_measure, has_default, tag_default_measure, tag_names_t, whole,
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
#[cfg(verus_only)]
use crate::interp::defaults::{lemma_tdm_intro, lemma_tdm_witness, tdm_body};
use crate::interp::entities::internal_entities_of;
use crate::interp::measure::{Sx, split_summary};
#[cfg(verus_only)]
use crate::interp::measure::{caps_of, cl, comb, combine2, comp, cv, le_c, msr, summ_ok, sv};
use crate::interp::refgraph::tables_of;
use crate::interp::refscan::att_value_refs_of;
#[cfg(verus_only)]
use crate::interp::refscan::{RefT, refs_view};
#[cfg(verus_only)]
use crate::interp::tags::lemma_tag_parts_unique;
#[cfg(verus_only)]
use crate::interp::tags::{lemma_t_mid, one};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::params::DefaultRoot;
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::tag_parts_t;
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

/// `S Name Eq AttValue`, with the name and the value as items (`tag_parts_t`).
pub open spec fn item_p() -> Traced<Seq<u32>> {
    t_cat(
        t_lang(p_s(), nothing()),
        t_cat(t_lang(p_name_grammar(), one()), t_cat(t_lang(p_eq(), nothing()), t_lang(p_att_value(), one()))),
    )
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
        item_p()(x.subrange(lo, hi), o),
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
proof fn lemma_item_n(x: Seq<u32>, lo: int, hi: int, o: Seq<Seq<u32>>) -> (op: Seq<Seq<u32>>)
    requires
        0 <= lo <= hi <= x.len(),
        item_n()(x.subrange(lo, hi), o),
    ensures
        o.len() == 1,
        op.len() == 2,
        op[0] == o[0],
        item_p()(x.subrange(lo, hi), op),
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
        in_t_star(item_p(), s, o),
    ensures
        o.len() % 2 == 0,
        in_t_star(item_n(), s, evens(o)),
    decreases s.len(),
{
    if s.len() > 0 {
        let (i, j) = choose|i: int, j: int|
            1 <= i <= s.len() && 0 <= j <= o.len() && #[trigger] item_p()(s.subrange(0, i), o.subrange(0, j)) && in_t_star(
                item_p(),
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
        in_t_star(item_p(), s, o),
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

/// The end of a start tag: `S? ('>' | '/>')`.
pub open spec fn tag_end_t() -> Traced<Seq<u32>> {
    t_cat(t_opt(t_lang(p_s(), nothing())), t_alt(t_lang(lit(str(">")), nothing()), t_lang(lit(str("/>")), nothing())))
}

/// A tag end has no items.
proof fn lemma_tag_end_empty(s: Seq<u32>, o: Seq<Seq<u32>>)
    requires
        tag_end_t()(s, o),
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
    let (a, ja) = lemma_t_mid(lt, t_cat(t_lang(p_name_grammar(), one()), t_cat(t_star(item_p()), tag_end_t())), tag, 0, len, ps);
    let o1 = ps.subrange(ja, ps.len() as int);
    let (b, jb) = lemma_t_mid(t_lang(p_name_grammar(), one()), t_cat(t_star(item_p()), tag_end_t()), tag, a, len, o1);
    let o2 = o1.subrange(jb, o1.len() as int);
    let (c, jc) = lemma_t_mid(t_star(item_p()), tag_end_t(), tag, b, len, o2);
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
    assert(tag_end_t()(tag.subrange(c, len), e));
    lemma_t_cat_in(t_star(item_n()), tag_end_t(), tag, b, c, len, evens(os), e);
    lemma_t_cat_in(t_lang(p_name_grammar(), whole()), t_cat(t_star(item_n()), tag_end_t()), tag, a, b, len, seq![name], evens(os) + e);
    lemma_t_cat_in(lt, t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_star(item_n()), tag_end_t())), tag, 0, a, len, e, seq![name] + (evens(os) + e));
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
    let (a, ja) = lemma_t_mid(lt, t_cat(t_lang(p_name_grammar(), whole()), t_cat(t_star(item_n()), tag_end_t())), tag, 0, len, ns);
    let o1 = ns.subrange(ja, ns.len() as int);
    let (b, jb) = lemma_t_mid(t_lang(p_name_grammar(), whole()), t_cat(t_star(item_n()), tag_end_t()), tag, a, len, o1);
    let o2 = o1.subrange(jb, o1.len() as int);
    let (c, jc) = lemma_t_mid(t_star(item_n()), tag_end_t(), tag, b, len, o2);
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
    assert(tag_end_t()(tag.subrange(c, len), e));
    lemma_t_cat_in(t_star(item_p()), tag_end_t(), tag, b, c, len, os, e);
    lemma_t_cat_in(t_lang(p_name_grammar(), one()), t_cat(t_star(item_p()), tag_end_t()), tag, a, b, len, seq![name], os + e);
    lemma_t_cat_in(lt, t_cat(t_lang(p_name_grammar(), one()), t_cat(t_star(item_p()), tag_end_t())), tag, 0, a, len, e, seq![name] + (os + e));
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
proof fn lemma_names_specified(ps: Seq<Seq<u32>>)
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

} // verus!
