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
use crate::defaults::{default_measure, tag_names_t, whole};
use crate::expansion::Budget;
#[cfg(verus_only)]
use crate::expansion::{att_value_t, measure_at, measures_of, name_leaf, nothing};
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::entities::internal_entities_of;
use crate::interp::measure::{Sx, split_summary};
#[cfg(verus_only)]
use crate::interp::measure::{caps_of, cl, comp, cv, le_c, msr, summ_ok, sv};
use crate::interp::refgraph::tables_of;
use crate::interp::refscan::att_value_refs_of;
#[cfg(verus_only)]
use crate::interp::refscan::{RefT, refs_view};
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

} // verus!
