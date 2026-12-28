//! How much fuel the start tags of an element need (decision 0012, point 5): a reading of them at
//! some fuel exists at the fuel `all.len() + 1`, and at any fuel above, when `all` lists every name
//! with a replacement text (`lemma_tags_at_bound`, `lemma_tags_at_fuel`). The argument is `interp::treefuel`'s for the tree: the names whose
//! references read start tags grow with the fuel, each step depends only on the one before, so they
//! stop growing within as many steps as there are such names. A name with no replacement text
//! reads none at any fuel of 1 or more (`defaults::tags_with`), so the count starts at fuel 1.

#[cfg(verus_only)]
use crate::cdata::p_cd_sect;
#[cfg(verus_only)]
use crate::chardata::p_char_data;
#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::defaults::*;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_etag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{content_t_with, nothing, ref_name, reference_t, rt_of};
#[cfg(verus_only)]
use crate::interp::treefuel::{
    lemma_t_dsub_alt, lemma_t_dsub_cat, lemma_t_dsub_refl, lemma_t_dsub_star, t_dsub,
};
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::p_char_ref;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;

verus! {

/// One level of [39] and [43] as start tags, with references that keep their strings.
proof fn lemma_tag_with_ec_dsub(ec1: Traced<Seq<u32>>, ec2: Traced<Seq<u32>>, el1: Traced<Seq<u32>>, el2: Traced<Seq<u32>>)
    requires
        t_dsub(ec1, ec2),
        t_dsub(el1, el2),
    ensures
        t_dsub(content_t_with(nothing(), nothing(), ec1, el1), content_t_with(nothing(), nothing(), ec2, el2)),
        t_dsub(tag_element_t_with(ec1, el1), tag_element_t_with(ec2, el2)),
{
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let cr = t_lang(p_char_ref(), nothing::<Seq<u32>>());
    lemma_t_dsub_refl(cr);
    lemma_t_dsub_alt(ec1, cr, ec2, cr);
    assert(reference_t(nothing(), ec1) == t_alt(ec1, cr));
    assert(reference_t(nothing(), ec2) == t_alt(ec2, cr));
    let leaves = t_alt(
        t_lang(p_cd_sect(), nothing::<Seq<u32>>()),
        t_alt(t_lang(p_pi(), nothing::<Seq<u32>>()), t_lang(p_comment(), nothing::<Seq<u32>>())),
    );
    lemma_t_dsub_refl(leaves);
    lemma_t_dsub_alt(t_alt(ec1, cr), leaves, t_alt(ec2, cr), leaves);
    let r1 = t_alt(t_alt(ec1, cr), leaves);
    let r2 = t_alt(t_alt(ec2, cr), leaves);
    lemma_t_dsub_alt(el1, r1, el2, r2);
    lemma_t_dsub_refl(cd);
    lemma_t_dsub_cat(t_alt(el1, r1), cd, t_alt(el2, r2), cd);
    lemma_t_dsub_star(t_cat(t_alt(el1, r1), cd), t_cat(t_alt(el2, r2), cd));
    lemma_t_dsub_cat(cd, t_star(t_cat(t_alt(el1, r1), cd)), cd, t_star(t_cat(t_alt(el2, r2), cd)));
    let c1 = content_t_with(nothing(), nothing(), ec1, el1);
    let c2 = content_t_with(nothing(), nothing(), ec2, el2);
    assert(c1 == t_cat(cd, t_star(t_cat(t_alt(el1, r1), cd))));
    assert(c2 == t_cat(cd, t_star(t_cat(t_alt(el2, r2), cd))));
    let st = t_lang(p_stag(), whole());
    let et = t_lang(p_etag(), nothing::<Seq<u32>>());
    let em = t_lang(p_empty_elem_tag(), whole());
    lemma_t_dsub_refl(st);
    lemma_t_dsub_refl(et);
    lemma_t_dsub_refl(em);
    lemma_t_dsub_cat(c1, et, c2, et);
    lemma_t_dsub_cat(st, t_cat(c1, et), st, t_cat(c2, et));
    lemma_t_dsub_alt(em, t_cat(st, t_cat(c1, et)), em, t_cat(st, t_cat(c2, et)));
}

/// [39] and [43] as start tags, at each depth, with references that keep their strings.
pub proof fn lemma_tag_ec_dsub(ec1: Traced<Seq<u32>>, ec2: Traced<Seq<u32>>, d: nat)
    requires
        t_dsub(ec1, ec2),
    ensures
        t_dsub(tag_element_t_at(ec1, d), tag_element_t_at(ec2, d)),
        t_dsub(content_t_with(nothing(), nothing(), ec1, tag_element_t_at(ec1, d)), content_t_with(nothing(), nothing(), ec2, tag_element_t_at(ec2, d))),
    decreases d,
{
    if d > 0 {
        let d1 = (d - 1) as nat;
        lemma_tag_ec_dsub(ec1, ec2, d1);
        lemma_tag_with_ec_dsub(ec1, ec2, tag_element_t_at(ec1, d1), tag_element_t_at(ec2, d1));
        assert(tag_element_t_at(ec1, d) == tag_element_t_with(ec1, tag_element_t_at(ec1, d1)));
        assert(tag_element_t_at(ec2, d) == tag_element_t_with(ec2, tag_element_t_at(ec2, d1)));
    } else {
        assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ec1, d)(s, o) implies exists|o2: Seq<Seq<u32>>|
            #[trigger] tag_element_t_at(ec2, d)(s, o2) by {}
    }
    lemma_tag_with_ec_dsub(ec1, ec2, tag_element_t_at(ec1, d), tag_element_t_at(ec2, d));
}

// --- The names that read start tags -------------------------------------------------------------

/// The name `n` reads some start tags through references nested at most `f` deep.
pub open spec fn in_gdom(x: Seq<u32>, f: nat, n: Seq<u32>) -> bool {
    exists|ts: Seq<Seq<u32>>| #[trigger] tags_at(x, f)(n, ts)
}

/// Every name that reads start tags at `f1` reads some at `f2`.
pub open spec fn gsub(x: Seq<u32>, f1: nat, f2: nat) -> bool {
    forall|n: Seq<u32>| #[trigger] in_gdom(x, f1, n) ==> in_gdom(x, f2, n)
}

/// References whose names read start tags keep their strings.
proof fn lemma_gref_dsub(x: Seq<u32>, f1: nat, f2: nat)
    requires
        gsub(x, f1, f2),
    ensures
        t_dsub(ref_tags(tags_at(x, f1)), ref_tags(tags_at(x, f2))),
{
    assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] ref_tags(tags_at(x, f1))(s, o) implies exists|o2: Seq<Seq<u32>>|
        #[trigger] ref_tags(tags_at(x, f2))(s, o2) by {
        let n = ref_name(s);
        assert(tags_at(x, f1)(n, o));
        assert(in_gdom(x, f1, n));
        let o2 = choose|o2: Seq<Seq<u32>>| #[trigger] tags_at(x, f2)(n, o2);
        assert(ref_tags(tags_at(x, f2))(s, o2));
    }
}

/// One more level keeps the inclusion.
proof fn lemma_gdom_step(x: Seq<u32>, g1: nat, g2: nat)
    requires
        gsub(x, g1, g2),
    ensures
        gsub(x, g1 + 1, g2 + 1),
{
    lemma_gref_dsub(x, g1, g2);
    let ec1 = ref_tags(tags_at(x, g1));
    let ec2 = ref_tags(tags_at(x, g2));
    assert(tags_at(x, g1 + 1) == tags_with(x, tags_at(x, g1)));
    assert(tags_at(x, g2 + 1) == tags_with(x, tags_at(x, g2)));
    assert forall|n: Seq<u32>| #[trigger] in_gdom(x, g1 + 1, n) implies in_gdom(x, g2 + 1, n) by {
        let ts = choose|ts: Seq<Seq<u32>>| #[trigger] tags_at(x, g1 + 1)(n, ts);
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            let r = choose|r: Seq<u32>| rt_of(x, n, r) && tag_content_t(ec1)(r, ts);
            let d = choose|d: nat| #[trigger] content_t_with(nothing(), nothing(), ec1, tag_element_t_at(ec1, d))(r, ts);
            lemma_tag_ec_dsub(ec1, ec2, d);
            let ts2 = choose|ts2: Seq<Seq<u32>>| #[trigger] content_t_with(nothing(), nothing(), ec2, tag_element_t_at(ec2, d))(r, ts2);
            assert(tag_content_t(ec2)(r, ts2));
            assert(tags_at(x, g2 + 1)(n, ts2));
        } else {
            assert(tags_at(x, g2 + 1)(n, ts));
        }
    }
}

/// More fuel, more names.
pub proof fn lemma_gdom_mono(x: Seq<u32>, f1: nat, f2: nat)
    requires
        f1 <= f2,
    ensures
        gsub(x, f1, f2),
    decreases f2,
{
    if f1 == f2 {
    } else {
        let fm = (f2 - 1) as nat;
        lemma_gdom_mono(x, f1, fm);
        // gsub(fm, fm + 1), by induction from gsub(0, 1).
        lemma_gdom_next(x, fm);
        assert forall|n: Seq<u32>| #[trigger] in_gdom(x, f1, n) implies in_gdom(x, f2, n) by {
            assert(in_gdom(x, fm, n));
        }
    }
}

/// One more unit of fuel, more names.
proof fn lemma_gdom_next(x: Seq<u32>, f: nat)
    ensures
        gsub(x, f, f + 1),
    decreases f,
{
    if f == 0 {
        assert forall|n: Seq<u32>| #[trigger] in_gdom(x, 0, n) implies in_gdom(x, 1, n) by {}
    } else {
        lemma_gdom_next(x, (f - 1) as nat);
        lemma_gdom_step(x, (f - 1) as nat, f);
    }
}

/// From fuel 1, every name with no replacement text reads start tags (none).
proof fn lemma_gdom_unread(x: Seq<u32>, f: nat, n: Seq<u32>)
    requires
        f >= 1,
        !exists|r: Seq<u32>| rt_of(x, n, r),
    ensures
        in_gdom(x, f, n),
{
    assert(tags_at(x, f) == tags_with(x, tags_at(x, (f - 1) as nat)));
    assert(tags_at(x, f)(n, Seq::empty()));
}

/// Once a step adds no name, no later step does.
proof fn lemma_gdom_stable(x: Seq<u32>, g: nat, h: nat)
    requires
        gsub(x, g + 1, g),
        g <= h,
    ensures
        gsub(x, h, g),
    decreases h - g,
{
    if h > g {
        let hm = (h - 1) as nat;
        lemma_gdom_stable(x, g, hm);
        lemma_gdom_step(x, hm, g);
        assert forall|n: Seq<u32>| #[trigger] in_gdom(x, h, n) implies in_gdom(x, g, n) by {
            assert(in_gdom(x, hm + 1, n));
            assert(in_gdom(x, g + 1, n));
        }
    }
}

/// `all` lists every name with a replacement text over `x` (implied by `treefuel::covers_x`).
pub open spec fn rt_covered(x: Seq<u32>, all: Seq<Seq<u32>>) -> bool {
    forall|n: Seq<u32>, r: Seq<u32>| #[trigger] rt_of(x, n, r) ==> all.contains(n)
}

/// The names of `all` that read start tags at `f`.
pub open spec fn gset(x: Seq<u32>, all: Seq<Seq<u32>>, f: nat) -> Set<Seq<u32>> {
    all.to_set().filter(|n: Seq<u32>| in_gdom(x, f, n))
}

/// From fuel 1: either a step added no name, or the steps found names.
proof fn lemma_gdom_grows(x: Seq<u32>, all: Seq<Seq<u32>>, g: nat)
    requires
        rt_covered(x, all),
        g >= 1,
    ensures
        (exists|k: nat| 1 <= k < g && #[trigger] gsub(x, k + 1, k)) || gset(x, all, g).len() + 1 >= g,
    decreases g,
{
    broadcast use vstd::set::lemma_set_filter, vstd::set::lemma_set_remove_len, vstd::seq_lib::group_seq_lib_default;
    if g > 1 {
        let gm = (g - 1) as nat;
        lemma_gdom_grows(x, all, gm);
        if !(exists|k: nat| 1 <= k < g && #[trigger] gsub(x, k + 1, k)) {
            assert(!gsub(x, gm + 1, gm));
            lemma_gdom_next(x, gm);
            let e = choose|e: Seq<u32>| #[trigger] in_gdom(x, gm + 1, e) && !in_gdom(x, gm, e);
            if !exists|r: Seq<u32>| rt_of(x, e, r) {
                lemma_gdom_unread(x, gm, e);
            }
            let r = choose|r: Seq<u32>| rt_of(x, e, r);
            assert(all.contains(e));
            assert(gset(x, all, g).contains(e));
            assert(gset(x, all, gm).subset_of(gset(x, all, g).remove(e)));
            vstd::set_lib::lemma_len_subset(gset(x, all, gm), gset(x, all, g).remove(e));
        }
    }
}

/// **The fuel bound for start tags**: every name that reads start tags at some fuel reads some at
/// `all.len() + 1`, when `all` lists every name with a replacement text (`rt_covered`).
pub proof fn lemma_gdom_bound(x: Seq<u32>, all: Seq<Seq<u32>>, f: nat)
    requires
        rt_covered(x, all),
    ensures
        gsub(x, f, all.len() + 1),
{
    broadcast use vstd::set::lemma_set_filter, vstd::seq_lib::group_seq_lib_default;
    let l = all.len();
    lemma_gdom_grows(x, all, l + 2);
    all.lemma_cardinality_of_set();
    assert(gset(x, all, l + 2).subset_of(all.to_set()));
    vstd::set_lib::lemma_len_subset(gset(x, all, l + 2), all.to_set());
    let k = choose|k: nat| 1 <= k < l + 2 && #[trigger] gsub(x, k + 1, k);
    if f <= l + 1 {
        lemma_gdom_mono(x, f, l + 1);
    } else {
        lemma_gdom_stable(x, k, f);
        lemma_gdom_mono(x, k, l + 1);
        assert forall|n: Seq<u32>| #[trigger] in_gdom(x, f, n) implies in_gdom(x, l + 1, n) by {
            assert(in_gdom(x, k, n));
        }
    }
}

/// **The start tags of an element are read at the fuel bound** `all.len() + 1`: a reading of them at
/// any fuel is the reading there (`tagsuniq::lemma_tags_unique`).
pub proof fn lemma_tags_at_bound(x: Seq<u32>, all: Seq<Seq<u32>>, f: nat, w: Seq<u32>, ts: Seq<Seq<u32>>)
    requires
        rt_covered(x, all),
        tag_element_t(ref_tags(tags_at(x, f)))(w, ts),
    ensures
        tag_element_t(ref_tags(tags_at(x, all.len() + 1)))(w, ts),
{
    let l1 = all.len() + 1;
    let ec1 = ref_tags(tags_at(x, f));
    let ec2 = ref_tags(tags_at(x, l1));
    lemma_gdom_bound(x, all, f);
    lemma_gref_dsub(x, f, l1);
    let d = choose|d: nat| #[trigger] tag_element_t_at(ec1, d)(w, ts);
    lemma_tag_ec_dsub(ec1, ec2, d);
    let ts2 = choose|ts2: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ec2, d)(w, ts2);
    assert(tag_element_t(ec2)(w, ts2));
    crate::interp::tagsuniq::lemma_tags_unique(x, f, l1, w, ts, ts2);
}

/// The same at any fuel from the bound on.
pub proof fn lemma_tags_at_fuel(x: Seq<u32>, all: Seq<Seq<u32>>, f: nat, g: nat, w: Seq<u32>, ts: Seq<Seq<u32>>)
    requires
        rt_covered(x, all),
        all.len() + 1 <= g,
        tag_element_t(ref_tags(tags_at(x, f)))(w, ts),
    ensures
        tag_element_t(ref_tags(tags_at(x, g)))(w, ts),
{
    let l1 = all.len() + 1;
    lemma_tags_at_bound(x, all, f, w, ts);
    lemma_gdom_mono(x, l1, g);
    lemma_gref_dsub(x, l1, g);
    let ec1 = ref_tags(tags_at(x, l1));
    let ec2 = ref_tags(tags_at(x, g));
    let d = choose|d: nat| #[trigger] tag_element_t_at(ec1, d)(w, ts);
    lemma_tag_ec_dsub(ec1, ec2, d);
    let ts2 = choose|ts2: Seq<Seq<u32>>| #[trigger] tag_element_t_at(ec2, d)(w, ts2);
    assert(tag_element_t(ec2)(w, ts2));
    crate::interp::tagsuniq::lemma_tags_unique(x, l1, g, w, ts, ts2);
}

} // verus!
