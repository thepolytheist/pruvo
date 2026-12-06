//! A reader of the start tags of an element (decision 0012, point 3): a trace of it as start tags,
//! `defaults::tag_element_t(ref_tags(tags_at(x, f)))`, references in content read through
//! references nested at most `f` deep. Unlike the tree builder (`interp::build`), it builds no
//! attribute values, so the defaults an element receives can be charged to the budget before the
//! tree is built (`interp::treelimits::tree_guard`).
//!
//! Only soundness is proven: what it returns is a trace. The guard falls back to the tree when it
//! returns nothing.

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
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::build::table_ok;
use crate::interp::build::{first_end, text_run};
use crate::interp::cdata::ends_cd_sect;
use crate::interp::chardata::is_char_data;
use crate::interp::comment::ends_comment;
#[cfg(verus_only)]
use crate::interp::defaults::{lemma_tag_at_mono, lemma_tag_with_mono, sub_t, tag_item};
use crate::interp::element::{element_table, ends_empty_elem_tag, ends_etag, ends_stag};
use crate::interp::entities::copy_slice;
#[cfg(verus_only)]
use crate::interp::normalize::ctx_ok;
use crate::interp::normalize::{EntityX, NormCtx, entity_of};
use crate::interp::pi::ends_pi;
use crate::interp::references::{is_char_ref, is_entity_ref};
#[cfg(verus_only)]
use crate::interp::tags::vv;
#[cfg(verus_only)]
use crate::interp::traced::lemma_t_star_append;
#[cfg(verus_only)]
use crate::interp::treetags::tag_it;
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref};
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// References in content, read through references nested at most `f` deep over `x`.
pub open spec fn ecg(x: Seq<u32>, f: nat) -> Traced<Seq<u32>> {
    ref_tags(tags_at(x, f))
}

/// Elements nested at most `d` deep, with such references.
pub open spec fn elg(x: Seq<u32>, f: nat, d: nat) -> Traced<Seq<u32>> {
    tag_element_t_at(ecg(x, f), d)
}

/// [43] `content`, with such elements and references.
pub open spec fn cng(x: Seq<u32>, f: nat, d: nat) -> Traced<Seq<u32>> {
    content_t_with(nothing(), nothing(), ecg(x, f), elg(x, f, d))
}

/// An item of [43], with such elements and references.
pub open spec fn itg(x: Seq<u32>, f: nat, d: nat) -> Traced<Seq<u32>> {
    tag_it(ecg(x, f), elg(x, f, d))
}

/// Deeper nesting keeps every element, item and content.
proof fn lemma_lift_g(x: Seq<u32>, f: nat, d1: nat, d2: nat)
    requires
        d1 <= d2,
    ensures
        sub_t(elg(x, f, d1), elg(x, f, d2)),
        sub_t(itg(x, f, d1), itg(x, f, d2)),
        sub_t(cng(x, f, d1), cng(x, f, d2)),
{
    let ec = ecg(x, f);
    lemma_tag_at_mono(ec, d1, d2);
    lemma_tag_with_mono(ec, elg(x, f, d1), elg(x, f, d2));
    assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] itg(x, f, d1)(s, o) implies itg(x, f, d2)(s, o) by {
        if elg(x, f, d1)(s, o) {
            assert(elg(x, f, d2)(s, o));
        }
    }
}

/// Executable: the start tags a reference to `n` reads, through references nested at most `f`
/// deep (`defaults::tags_at`).
pub fn tags_ref(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, n: &[u32], f: usize) -> (r: Option<Vec<Vec<u32>>>)
    requires
        ctx_ok(x, *c),
    ensures
        r.is_some() ==> tags_at(x, f as nat)(n@, vv(r.unwrap()@)),
    decreases f, 0usize, 0usize,
{
    if f == 0 {
        return None;
    }
    let ghost inner = tags_at(x, (f - 1) as nat);
    proof {
        assert(tags_at(x, f as nat) == tags_with(x, inner));
    }
    match entity_of(c, Ghost(x), n) {
        EntityX::Rt(r) => {
            let tab = element_table(r.as_slice());
            match tags_content(c, Ghost(x), r.as_slice(), &tab, 0, r.len(), f - 1) {
                Some(v) => {
                    proof {
                        assert(r@.subrange(0, r@.len() as int) =~= r@);
                        assert(cng(x, (f - 1) as nat, r@.len())(r@, vv(v@)));
                        assert(tag_content_t(ref_tags(inner))(r@, vv(v@)));
                        assert(tags_with(x, inner)(n@, vv(v@)));
                    }
                    Some(v)
                },
                None => None,
            }
        },
        _ => {
            let v: Vec<Vec<u32>> = Vec::new();
            proof {
                assert(vv(v@) =~= Seq::<Seq<u32>>::empty());
                assert(tags_with(x, inner)(n@, vv(v@)));
            }
            Some(v)
        },
    }
}

/// The text before the first item, then the items: the content.
proof fn lemma_tags_content_done(x: Seq<u32>, f: nat, s: Seq<u32>, lo: int, j0: int, hi: int, o: Seq<Seq<u32>>)
    requires
        0 <= lo <= j0 <= hi <= s.len(),
        t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()))(s.subrange(lo, j0), Seq::empty()),
        in_t_star(tag_item(ecg(x, f), elg(x, f, (hi - lo) as nat)), s.subrange(j0, hi), o),
    ensures
        cng(x, f, (hi - lo) as nat)(s.subrange(lo, hi), o),
{
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let ict = tag_item(ecg(x, f), elg(x, f, (hi - lo) as nat));
    let w = s.subrange(lo, hi);
    assert(w.subrange(0, j0 - lo) =~= s.subrange(lo, j0));
    assert(w.subrange(j0 - lo, w.len() as int) =~= s.subrange(j0, hi));
    assert(o.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
    assert(o.subrange(0, o.len() as int) =~= o);
    assert(t_star(ict)(s.subrange(j0, hi), o));
    assert(cng(x, f, (hi - lo) as nat) == t_cat(cd, t_star(ict)));
}

/// One more item, and the text after it.
#[verifier::spinoff_prover]
proof fn lemma_tags_content_step(x: Seq<u32>, f: nat, s: Seq<u32>, dd: nat, j0: int, i: int, k: int, j: int, ostar: Seq<Seq<u32>>, oi: Seq<Seq<u32>>)
    requires
        0 <= j0 <= i < k <= j <= s.len(),
        k - i <= dd,
        in_t_star(tag_item(ecg(x, f), elg(x, f, dd)), s.subrange(j0, i), ostar),
        itg(x, f, (k - i) as nat)(s.subrange(i, k), oi),
        p_char_data()(s.subrange(k, j)) || k == j,
    ensures
        in_t_star(tag_item(ecg(x, f), elg(x, f, dd)), s.subrange(j0, j), ostar + oi),
{
    hide(tag_element_t_at);
    hide(tags_at);
    hide(p_char_data);
    let cd = t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()));
    let ict = tag_item(ecg(x, f), elg(x, f, dd));
    lemma_lift_g(x, f, (k - i) as nat, dd);
    assert(itg(x, f, dd)(s.subrange(i, k), oi));
    let e: Seq<Seq<u32>> = Seq::empty();
    assert(cd(s.subrange(k, j), e));
    let piece = s.subrange(i, j);
    assert(piece.subrange(0, k - i) =~= s.subrange(i, k));
    assert(piece.subrange(k - i, piece.len() as int) =~= s.subrange(k, j));
    assert(oi.subrange(0, oi.len() as int) =~= oi);
    assert(oi.subrange(oi.len() as int, oi.len() as int) =~= e);
    assert(ict == t_cat(itg(x, f, dd), cd));
    assert(ict(piece, oi));
    lemma_t_star_append(ict, s.subrange(j0, i), ostar, piece, oi);
    assert(s.subrange(j0, i) + piece =~= s.subrange(j0, j));
}

/// Executable: the start tags of the content `s[lo..hi]`, elements nested at most `hi - lo` deep,
/// references read through references nested at most `f` deep.
pub fn tags_content(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, s: &[u32], tab: &Vec<Vec<bool>>, lo: usize, hi: usize, f: usize) -> (r: Option<
    Vec<Vec<u32>>,
>)
    requires
        ctx_ok(x, *c),
        lo <= hi <= s@.len(),
        table_ok(s@, tab@),
    ensures
        r.is_some() ==> cng(x, f as nat, (hi - lo) as nat)(s@.subrange(lo as int, hi as int), vv(r.unwrap()@)),
    decreases f, hi - lo, 2usize,
{
    let ghost dd = (hi - lo) as nat;
    let ghost ict = tag_item(ecg(x, f as nat), elg(x, f as nat, dd));
    let j0 = text_run(s, lo, hi);
    if !is_char_data(slice_subrange(s, lo, j0)) {
        return None;
    }
    let mut out: Vec<Vec<u32>> = Vec::new();
    proof {
        assert(t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()))(s@.subrange(lo as int, j0 as int), Seq::empty()));
        assert(s@.subrange(j0 as int, j0 as int) =~= Seq::<u32>::empty());
        assert(vv(out@) =~= Seq::<Seq<u32>>::empty());
    }
    let mut i = j0;
    while i < hi
        invariant
            ctx_ok(x, *c),
            lo <= j0 <= i <= hi <= s@.len(),
            table_ok(s@, tab@),
            dd == hi - lo,
            ict == tag_item(ecg(x, f as nat), elg(x, f as nat, dd)),
            t_opt(t_lang(p_char_data(), nothing::<Seq<u32>>()))(s@.subrange(lo as int, j0 as int), Seq::empty()),
            in_t_star(ict, s@.subrange(j0 as int, i as int), vv(out@)),
        decreases hi - i,
    {
        let (k, mut vi) = match tags_item(c, Ghost(x), s, tab, i, hi, f) {
            Some(p) => p,
            None => {
                return None;
            },
        };
        let j = text_run(s, k, hi);
        if !is_char_data(slice_subrange(s, k, j)) {
            return None;
        }
        proof {
            lemma_tags_content_step(x, f as nat, s@, dd, j0 as int, i as int, k as int, j as int, vv(out@), vv(vi@));
        }
        let ghost o0 = vv(out@);
        let ghost oi = vv(vi@);
        out.append(&mut vi);
        proof {
            assert(vv(out@) =~= o0 + oi);
        }
        i = j;
    }
    proof {
        lemma_tags_content_done(x, f as nat, s@, lo as int, j0 as int, hi as int, vv(out@));
    }
    Some(out)
}

/// A leaf item of [43]: no start tags.
proof fn lemma_leaf_tags(x: Seq<u32>, f: nat, t: Seq<u32>)
    requires
        p_char_ref()(t) || p_cd_sect()(t) || p_pi()(t) || p_comment()(t),
    ensures
        itg(x, f, t.len())(t, Seq::empty()),
{
    let e: Seq<Seq<u32>> = Seq::empty();
    assert(nothing::<Seq<u32>>()(t) == e);
    assert(reference_t(nothing(), ecg(x, f)) == t_alt(ecg(x, f), t_lang(p_char_ref(), nothing::<Seq<u32>>())));
}

/// Executable: a leaf item of the language `e` marks the ends of, from `i`, before `hi`.
fn leaf_item(Ghost(x): Ghost<Seq<u32>>, Ghost(f): Ghost<nat>, Ghost(l): Ghost<Lang>, Ghost(s): Ghost<Seq<u32>>, e: &[bool], i: usize, hi: usize) -> (r: Option<(usize, Vec<Vec<u32>>)>)
    requires
        i < hi <= s.len(),
        crate::interp::ends::is_ends(s, i as int, l, e@),
        forall|t: Seq<u32>| #[trigger] l(t) ==> p_cd_sect()(t) || p_pi()(t) || p_comment()(t),
    ensures
        r.is_some() ==> i < r.unwrap().0 <= hi && itg(x, f, (r.unwrap().0 - i) as nat)(s.subrange(i as int, r.unwrap().0 as int), vv(r.unwrap().1@)),
{
    match first_end(e, i, hi) {
        Some(k) => {
            let v: Vec<Vec<u32>> = Vec::new();
            proof {
                assert(l(s.subrange(i as int, k as int)));
                lemma_leaf_tags(x, f, s.subrange(i as int, k as int));
                assert(vv(v@) =~= Seq::<Seq<u32>>::empty());
            }
            Some((k, v))
        },
        None => None,
    }
}

/// Executable: the end of the item of [43] that starts at `i`, before `hi`, and its start tags.
pub fn tags_item(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, s: &[u32], tab: &Vec<Vec<bool>>, i: usize, hi: usize, f: usize) -> (r: Option<
    (usize, Vec<Vec<u32>>),
>)
    requires
        ctx_ok(x, *c),
        i < hi <= s@.len(),
        table_ok(s@, tab@),
    ensures
        r.is_some() ==> i < r.unwrap().0 <= hi && itg(x, f as nat, (r.unwrap().0 - i) as nat)(
            s@.subrange(i as int, r.unwrap().0 as int),
            vv(r.unwrap().1@),
        ),
    decreases f, hi - i, 1usize,
{
    let c0 = s[i];
    if c0 == 0x26 {
        // A reference: up to the first `;`.
        let mut k = i + 1;
        while k < hi && s[k] != 0x3B
            invariant
                i < k <= hi,
                hi <= s@.len(),
            decreases hi - k,
        {
            k += 1;
        }
        if k == hi {
            return None;
        }
        let k = k + 1;
        let t = slice_subrange(s, i, k);
        if is_char_ref(t) {
            let v: Vec<Vec<u32>> = Vec::new();
            proof {
                lemma_leaf_tags(x, f as nat, t@);
                assert(vv(v@) =~= Seq::<Seq<u32>>::empty());
            }
            Some((k, v))
        } else if is_entity_ref(t) {
            let name = slice_subrange(s, i + 1, k - 1);
            proof {
                assert(name@ =~= ref_name(t@));
            }
            match tags_ref(c, Ghost(x), name, f) {
                Some(v) => {
                    proof {
                        let ec = ecg(x, f as nat);
                        assert(ec(t@, vv(v@)));
                        assert(reference_t(nothing(), ec) == t_alt(ec, t_lang(p_char_ref(), nothing::<Seq<u32>>())));
                        assert(itg(x, f as nat, (k - i) as nat)(t@, vv(v@)));
                    }
                    Some((k, v))
                },
                None => None,
            }
        } else {
            None
        }
    } else if c0 == 0x3C && i + 1 < hi {
        let c1 = s[i + 1];
        if c1 == 0x21 && i + 2 < hi && s[i + 2] == 0x2D {
            let e = ends_comment(s, i);
            leaf_item(Ghost(x), Ghost(f as nat), Ghost(p_comment()), Ghost(s@), &e, i, hi)
        } else if c1 == 0x21 {
            let e = ends_cd_sect(s, i);
            leaf_item(Ghost(x), Ghost(f as nat), Ghost(p_cd_sect()), Ghost(s@), &e, i, hi)
        } else if c1 == 0x3F {
            let e = ends_pi(s, i);
            leaf_item(Ghost(x), Ghost(f as nat), Ghost(p_pi()), Ghost(s@), &e, i, hi)
        } else {
            match first_end(&tab[i], i, hi) {
                Some(k) => match tags_element(c, Ghost(x), s, tab, i, k, f) {
                    Some(v) => {
                        proof {
                            assert(itg(x, f as nat, (k - i) as nat)(s@.subrange(i as int, k as int), vv(v@)));
                        }
                        Some((k, v))
                    },
                    None => None,
                },
                None => None,
            }
        }
    } else {
        None
    }
}

/// A start tag, content and an end tag: the start tag, then the content's start tags.
#[verifier::spinoff_prover]
proof fn lemma_full_tags(x: Seq<u32>, f: nat, s: Seq<u32>, lo: int, m: int, e: int, hi: int, o: Seq<Seq<u32>>)
    requires
        0 <= lo < m <= e < hi <= s.len(),
        p_stag()(s.subrange(lo, m)),
        p_etag()(s.subrange(e, hi)),
        cng(x, f, (e - m) as nat)(s.subrange(m, e), o),
    ensures
        elg(x, f, (hi - lo) as nat)(s.subrange(lo, hi), seq![s.subrange(lo, m)] + o),
{
    let ec = ecg(x, f);
    let d = (hi - lo) as nat;
    let dm = (d - 1) as nat;
    lemma_lift_g(x, f, (e - m) as nat, dm);
    let ct = cng(x, f, dm);
    assert(ct(s.subrange(m, e), o));
    let st = t_lang(p_stag(), whole());
    let et = t_lang(p_etag(), nothing::<Seq<u32>>());
    let e0: Seq<Seq<u32>> = Seq::empty();
    assert(et(s.subrange(e, hi), e0));
    let tag = s.subrange(lo, m);
    assert(st(tag, seq![tag]));
    let r2 = s.subrange(m, hi);
    assert(r2.subrange(0, e - m) =~= s.subrange(m, e));
    assert(r2.subrange(e - m, r2.len() as int) =~= s.subrange(e, hi));
    assert(o.subrange(0, o.len() as int) =~= o);
    assert(o.subrange(o.len() as int, o.len() as int) =~= e0);
    assert(t_cat(ct, et)(r2, o));
    let w = s.subrange(lo, hi);
    let ot = seq![tag] + o;
    assert(w.subrange(0, m - lo) =~= tag);
    assert(w.subrange(m - lo, w.len() as int) =~= r2);
    assert(ot.subrange(0, 1) =~= seq![tag]);
    assert(ot.subrange(1, ot.len() as int) =~= o);
    assert(t_cat(st, t_cat(ct, et))(w, ot));
    assert(elg(x, f, d) == tag_element_t_with(ec, elg(x, f, dm)));
}

/// Executable: the start tags of the element `s[lo..hi]`, elements nested at most `hi - lo` deep,
/// references read through references nested at most `f` deep.
#[verifier::spinoff_prover]
pub fn tags_element(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, s: &[u32], tab: &Vec<Vec<bool>>, lo: usize, hi: usize, f: usize) -> (r: Option<
    Vec<Vec<u32>>,
>)
    requires
        ctx_ok(x, *c),
        lo < hi <= s@.len(),
        table_ok(s@, tab@),
    ensures
        r.is_some() ==> elg(x, f as nat, (hi - lo) as nat)(s@.subrange(lo as int, hi as int), vv(r.unwrap()@)),
    decreases f, hi - lo, 0usize,
{
    let ee = ends_empty_elem_tag(s, lo);
    if ee[hi] {
        let tag = copy_slice(slice_subrange(s, lo, hi));
        let v = vec![tag];
        proof {
            let w = s@.subrange(lo as int, hi as int);
            let d = (hi - lo) as nat;
            assert(vv(v@) =~= seq![w]);
            assert(t_lang(p_empty_elem_tag(), whole())(w, seq![w]));
            assert(elg(x, f as nat, d) == tag_element_t_with(ecg(x, f as nat), elg(x, f as nat, (d - 1) as nat)));
        }
        return Some(v);
    }
    let st = ends_stag(s, lo);
    let m = match first_end(&st, lo, hi) {
        Some(m) => m,
        None => {
            return None;
        },
    };
    if m >= hi {
        return None;
    }
    // The end tag starts at the last `<`.
    let mut e = hi - 1;
    while e > m && s[e] != 0x3C
        invariant
            m <= e < hi,
            hi <= s@.len(),
        decreases e,
    {
        e -= 1;
    }
    if s[e] != 0x3C {
        return None;
    }
    let et = ends_etag(s, e);
    if !et[hi] {
        return None;
    }
    let mut vc = match tags_content(c, Ghost(x), s, tab, m, e, f) {
        Some(v) => v,
        None => {
            return None;
        },
    };
    let tag = copy_slice(slice_subrange(s, lo, m));
    let mut v = vec![tag];
    let ghost oc = vv(vc@);
    v.append(&mut vc);
    proof {
        lemma_full_tags(x, f as nat, s@, lo as int, m as int, e as int, hi as int, oc);
        assert(vv(v@) =~= seq![s@.subrange(lo as int, m as int)] + oc);
    }
    Some(v)
}

/// Executable: the start tags of the [39] `element` `s`, references read over `x` (`c`) through
/// references nested at most `f` deep.
pub fn element_tags(c: &NormCtx, Ghost(x): Ghost<Seq<u32>>, s: &[u32], f: usize) -> (r: Option<Vec<Vec<u32>>>)
    requires
        ctx_ok(x, *c),
    ensures
        r.is_some() ==> tag_element_t(ref_tags(tags_at(x, f as nat)))(s@, vv(r.unwrap()@)),
{
    let n = s.len();
    if n == 0 {
        return None;
    }
    let tab = element_table(s);
    match tags_element(c, Ghost(x), s, &tab, 0, s.len(), f) {
        Some(v) => {
            proof {
                assert(s@.subrange(0, s@.len() as int) =~= s@);
                assert(tag_element_t_at(ref_tags(tags_at(x, f as nat)), s@.len())(s@, vv(v@)));
            }
            Some(v)
        },
        None => None,
    }
}

} // verus!
