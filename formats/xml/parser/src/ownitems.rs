//! The own start tags and PIs of an element or of a replacement text, from its events (decision
//! 0018, step 6): whether every start tag's names are `QName`s (`tag_qn`) and every PI's target an
//! `NCName` (`treepis::pi_ok`), over the names trace the events give (`nametrace::ev_seg`), as
//! `interp::treeitems::own_all` reads them. One pass over the events, linear in what they span.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{att_name, atts_tile, bd, lemma_att_at, lemma_bd_mono};
use crate::element::{Event, Kind};
#[cfg(verus_only)]
use crate::element::{event_ok, tags_atts, tiles};
#[cfg(verus_only)]
use crate::nametrace::{ev_item, ev_seg};
use crate::nsdecl::pi_names;
use crate::nsname::qname_at;
#[cfg(verus_only)]
use crate::tagnames::{lemma_pi_ok_n, lemma_tag_nm_of, tag_names_of};
#[cfg(verus_only)]
use crate::tags::{cl_of, tag_parts};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::{
    is_nm, is_pi_item, lemma_pi_item, lemma_tag_item, own_all, own_item,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treepis::pi_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treetags::tag_nm;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::ns_p_qname;
use vstd::prelude::*;

verus! {

/// Every name of the start tag `u` is a [7] `QName`.
pub open spec fn tag_qn(u: Seq<u32>) -> bool {
    forall|z: int| 0 <= z < tag_nm(u).len() ==> ns_p_qname()(#[trigger] tag_nm(u)[z])
}

/// `tag_qn` as a property of items.
pub open spec fn tag_qn_f() -> spec_fn(Seq<u32>) -> bool {
    |u: Seq<u32>| tag_qn(u)
}

/// `treepis::pi_ok` as a property of items.
pub open spec fn pi_ok_f() -> spec_fn(Seq<u32>) -> bool {
    |u: Seq<u32>| pi_ok(u)
}

/// The names of the attributes `v[lo..x]` are `QName`s.
pub open spec fn atts_qn(t: Seq<u32>, v: Seq<Att>, lo: int, x: int) -> bool {
    forall|z: int| lo <= z < x ==> ns_p_qname()(#[trigger] att_name(t, v[z]))
}

/// The attribute `x`: its name is a `Name` in the text, and it ends where the next boundary is.
proof fn lemma_att_step(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int, m: int, x: int)
    requires
        atts_tile(t, v, lo, hi, m),
        lo <= x < hi,
    ensures
        bd(v, lo, m, x) < v[x].start < v[x].name_end <= v[x].end <= t.len(),
        pruvo_xml_spec::names::p_name_grammar()(t.subrange(v[x].start as int, v[x].name_end as int)),
        bd(v, lo, m, x + 1) == v[x].end,
        bd(v, lo, m, x + 1) <= bd(v, lo, m, hi),
{
    lemma_att_at(t, v, lo, hi, m, x);
    lemma_bd_mono(t, v, lo, hi, m, x + 1, hi);
}

/// **The names of the tag of the event `ev` are `QName`s**: its name, then its attributes' names.
/// At most `5 * (ev.end - ev.start)` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn tag_qn_x(t: &[u32], atts: &[Att], ev: Event) -> (r: (bool, Ghost<nat>))
    requires
        event_ok(t@, ev),
        ev.kind == Kind::STag || ev.kind == Kind::EmptyTag,
        tag_parts(t@, ev.start as int, ev.name_end as int, atts@, ev.att_lo as int, ev.att_hi as int, cl_of(ev.kind == Kind::EmptyTag), ev.end as int),
    ensures
        r.0 == tag_qn(t@.subrange(ev.start as int, ev.end as int)),
        r.1@ <= 5 * (ev.end - ev.start),
{
    hide(atts_tile);
    hide(event_ok);
    let ghost tt = t@;
    let ghost v = atts@;
    let ghost k = ev.start as int;
    let ghost m = ev.name_end as int;
    let ghost lo = ev.att_lo as int;
    let ghost hi = ev.att_hi as int;
    let ghost j = ev.end as int;
    proof {
        lemma_tag_nm_of(tt, k, m, v, lo, hi, ev.kind == Kind::EmptyTag, j);
        assert(lo <= hi && hi <= v.len()) by {
            reveal(atts_tile);
        }
        lemma_bd_mono(tt, v, lo, hi, m, lo, hi);
    }
    let ghost nms = tag_names_of(tt, k, m, v, lo, hi);
    let (q0, Ghost(c0)) = qname_at(t, ev.start + 1, ev.name_end);
    if !q0 {
        proof {
            assert(nms[0] == tt.subrange(k + 1, m));
            assert(tag_nm(tt.subrange(k, j))[0] == tt.subrange(k + 1, m));
        }
        return (false, Ghost(c0));
    }
    let mut x = ev.att_lo;
    let ghost mut cost: nat = c0;
    while x < ev.att_hi
        invariant
            tt == t@,
            v == atts@,
            lo == ev.att_lo,
            hi == ev.att_hi,
            m == ev.name_end,
            k == ev.start,
            j == ev.end,
            lo <= x <= hi,
            hi <= v.len(),
            nms == tag_names_of(tt, k, m, v, lo, hi),
            tag_nm(tt.subrange(k, j)) == nms,
            atts_tile(tt, v, lo, hi, m),
            bd(v, lo, m, hi) <= j,
            k + 1 < m,
            atts_qn(tt, v, lo, x as int),
            cost <= 4 * (m - k) + 4 * (bd(v, lo, m, x as int) - m),
        decreases hi - x,
    {
        let a = atts[x];
        proof {
            lemma_att_step(tt, v, lo, hi, m, x as int);
        }
        let (qa, Ghost(ca)) = qname_at(t, a.start, a.name_end);
        if !qa {
            proof {
                assert(nms[1 + x - lo] == att_name(tt, v[x as int]));
                assert(tag_nm(tt.subrange(k, j))[1 + x - lo] == att_name(tt, v[x as int]));
            }
            // The attribute's check and its iteration.
            return (false, Ghost(cost + ca + 1));
        }
        proof {
            cost = cost + ca + 1;
        }
        x += 1;
    }
    proof {
        assert forall|z: int| 0 <= z < nms.len() implies ns_p_qname()(#[trigger] nms[z]) by {
            if z > 0 {
                assert(nms[z] == att_name(tt, v[lo + z - 1]));
            }
        }
    }
    (true, Ghost(cost))
}

// --- Over the events -----------------------------------------------------------------------------------

/// `own_all` of a concatenation.
pub proof fn lemma_own_all_cat(k: bool, p: spec_fn(Seq<u32>) -> bool, a: Seq<Seq<u32>>, b: Seq<Seq<u32>>)
    ensures
        own_all(k, p, a + b) == (own_all(k, p, a) && own_all(k, p, b)),
{
    if own_all(k, p, a) && own_all(k, p, b) {
        assert forall|q: int| 0 <= q < (a + b).len() && !is_nm(#[trigger] (a + b)[q]) implies own_item(k, p, (a + b)[q]) by {
            if q < a.len() {
                assert((a + b)[q] == a[q]);
            } else {
                assert((a + b)[q] == b[q - a.len()]);
            }
        }
    }
    if own_all(k, p, a + b) {
        assert forall|q: int| 0 <= q < a.len() && !is_nm(#[trigger] a[q]) implies own_item(k, p, a[q]) by {
            assert((a + b)[q] == a[q]);
        }
        assert forall|q: int| 0 <= q < b.len() && !is_nm(#[trigger] b[q]) implies own_item(k, p, b[q]) by {
            assert((a + b)[a.len() + q] == b[q]);
        }
    }
}

/// What one event asks of the own items.
#[verifier::spinoff_prover]
pub proof fn lemma_own_event(t: Seq<u32>, ev: Event)
    requires
        event_ok(t, ev),
    ensures
        own_all(true, tag_qn_f(), ev_item(t, ev)) == ((ev.kind == Kind::STag || ev.kind == Kind::EmptyTag) ==> tag_qn(
            t.subrange(ev.start as int, ev.end as int),
        )),
        own_all(false, pi_ok_f(), ev_item(t, ev)) == (ev.kind == Kind::PI ==> pi_ok(t.subrange(ev.start as int, ev.end as int))),
{
    let u = t.subrange(ev.start as int, ev.end as int);
    match ev.kind {
        Kind::STag | Kind::EmptyTag => {
            lemma_tag_item(u);
            assert(ev_item(t, ev)[0] == u);
        },
        Kind::PI => {
            lemma_pi_item(u);
            assert(ev_item(t, ev)[0] == u);
        },
        Kind::Ref => {
            if t[ev.start + 1] != 0x23 {
                crate::nametrace::lemma_ref_kind(u);
                assert(u[1] == t[ev.start + 1]);
                pruvo_xml_spec::interp::treeitems::lemma_ref_item(u);
                let n = t.subrange(ev.start + 1, ev.end - 1);
                assert(pruvo_xml_spec::expansion::ref_name(u) =~= n);
                assert(ev_item(t, ev)[0] == n);
            }
        },
        _ => {},
    }
}

/// **The own start tags and PIs of `evs[q0..]`**: whether every start tag's names are `QName`s, and
/// whether every PI's target is an `NCName`. At most `6 * (j - i) + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn own_walk(t: &[u32], evs: &[Event], atts: &[Att], q0: usize, Ghost(i): Ghost<int>, Ghost(j): Ghost<int>) -> (r: (bool, bool, Ghost<nat>))
    requires
        tiles(t@, evs@, i, j),
        tags_atts(t@, evs@, atts@),
        q0 <= evs@.len(),
        0 <= i <= j <= t@.len(),
    ensures
        r.0 == own_all(true, tag_qn_f(), ev_seg(t@, evs@, q0 as int, evs@.len() as int)),
        r.1 == own_all(false, pi_ok_f(), ev_seg(t@, evs@, q0 as int, evs@.len() as int)),
        r.2@ <= 6 * (j - i) + 1,
{
    hide(tiles);
    hide(event_ok);
    let n = evs.len();
    let mut q = q0;
    let mut tq = true;
    let mut tp = true;
    let ghost mut cost: nat = 0;
    let ghost mut pos: int = if q0 == 0 { i } else {
        crate::typematch::lemma_ev_at(t@, evs@, i, j, q0 as int - 1);
        evs@[q0 as int - 1].end as int
    };
    proof {
        assert(ev_seg(t@, evs@, q0 as int, q0 as int) =~= Seq::<Seq<u32>>::empty());
        if q0 < n {
            crate::typematch::lemma_ev_at(t@, evs@, i, j, q0 as int);
        }
    }
    while q < n
        invariant
            tiles(t@, evs@, i, j),
            tags_atts(t@, evs@, atts@),
            n == evs@.len(),
            q0 <= q <= n,
            0 <= i <= j <= t@.len(),
            i <= pos <= j,
            q < n ==> evs@[q as int].start == pos,
            tq == own_all(true, tag_qn_f(), ev_seg(t@, evs@, q0 as int, q as int)),
            tp == own_all(false, pi_ok_f(), ev_seg(t@, evs@, q0 as int, q as int)),
            cost <= 6 * (pos - i),
        decreases n - q,
    {
        proof {
            crate::typematch::lemma_ev_at(t@, evs@, i, j, q as int);
            if q + 1 < n {
                crate::typematch::lemma_ev_at(t@, evs@, i, j, q as int + 1);
            }
        }
        let ev = evs[q];
        let ghost a = ev_seg(t@, evs@, q0 as int, q as int);
        let ghost c = ev_item(t@, ev);
        proof {
            assert(ev_seg(t@, evs@, q0 as int, q as int + 1) == a + c);
            lemma_own_all_cat(true, tag_qn_f(), a, c);
            lemma_own_all_cat(false, pi_ok_f(), a, c);
            reveal(event_ok);
            lemma_own_event(t@, ev);
        }
        let ghost c1: nat;
        match ev.kind {
            Kind::STag | Kind::EmptyTag => {
                proof {
                    crate::uniqueatt::lemma_ev_parts(t@, evs@, atts@, q as int);
                }
                let (ok, Ghost(ct)) = tag_qn_x(t, atts, ev);
                tq = tq && ok;
                proof {
                    c1 = ct;
                }
            },
            Kind::PI => {
                let (ok, Ghost(cp)) = pi_names(t, ev.start, ev.end);
                proof {
                    lemma_pi_ok_n(t@.subrange(ev.start as int, ev.end as int));
                    c1 = cp;
                }
                tp = tp && ok;
            },
            _ => {
                proof {
                    c1 = 0;
                }
            },
        }
        proof {
            cost = cost + c1 + 1;
            pos = ev.end as int;
        }
        q += 1;
    }
    (tq, tp, Ghost(cost + 1))
}

// --- With the defaults ------------------------------------------------------------------------------------

/// Every attribute with a default value has a `QName` (`attnames::lemma_defaults_qnames`).
pub open spec fn dflt_q(sa: bool, x0: Seq<u32>) -> bool {
    forall|n: Seq<u32>, a: Seq<u32>| #[trigger] pruvo_xml_spec::defaults::has_default(sa, x0, n, a) ==> ns_p_qname()(a)
}

/// `treenames::tag_qnames` of a start tag's names, as a property of items.
pub open spec fn tag_qs_f(sa: bool, x0: Seq<u32>) -> spec_fn(Seq<u32>) -> bool {
    |u: Seq<u32>| pruvo_xml_spec::interp::treenames::tag_qnames(sa, x0, tag_nm(u))
}

/// With the defaults' names `QName`s, a tag's `tag_qnames` is `tag_qn`.
pub proof fn lemma_tag_qs(sa: bool, x0: Seq<u32>, t: Seq<u32>, i: int, m: int, v: Seq<Att>, lo: int, hi: int, empty: bool, j: int)
    requires
        dflt_q(sa, x0),
        tag_parts(t, i, m, v, lo, hi, cl_of(empty), j),
    ensures
        tag_qs_f(sa, x0)(t.subrange(i, j)) == tag_qn(t.subrange(i, j)),
{
    lemma_tag_nm_of(t, i, m, v, lo, hi, empty, j);
    let nms = tag_nm(t.subrange(i, j));
    assert(nms.len() >= 1);
}

/// One event: its own start tag has `tag_qnames` exactly when it has `tag_qn`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_qs_event(sa: bool, x0: Seq<u32>, t: Seq<u32>, evs: Seq<Event>, atts: Seq<Att>, i: int, j: int, q: int)
    requires
        dflt_q(sa, x0),
        tiles(t, evs, i, j),
        tags_atts(t, evs, atts),
        0 <= q < evs.len(),
    ensures
        own_all(true, tag_qs_f(sa, x0), ev_item(t, evs[q])) == own_all(true, tag_qn_f(), ev_item(t, evs[q])),
{
    hide(pruvo_xml_spec::interp::treenames::tag_qnames);
    let ev = evs[q];
    crate::typematch::lemma_ev_at(t, evs, i, j, q);
    let c = ev_item(t, ev);
    let u = t.subrange(ev.start as int, ev.end as int);
    if ev.kind == Kind::STag || ev.kind == Kind::EmptyTag {
        crate::uniqueatt::lemma_ev_parts(t, evs, atts, q);
        lemma_tag_qs(sa, x0, t, ev.start as int, ev.name_end as int, atts, ev.att_lo as int, ev.att_hi as int, ev.kind == Kind::EmptyTag, ev.end as int);
        lemma_tag_item(u);
        assert(c == seq![u]);
        assert(c[0] == u);
    } else if ev.kind == Kind::PI {
        lemma_pi_item(u);
        assert(c == seq![u]);
        assert(c[0] == u);
    } else if ev.kind == Kind::Ref {
        lemma_own_event(t, ev);
        if t[ev.start + 1] != 0x23 {
            let n = t.subrange(ev.start + 1, ev.end - 1);
            crate::nametrace::lemma_ref_kind(u);
            assert(u[1] == t[ev.start + 1]);
            pruvo_xml_spec::interp::treeitems::lemma_ref_item(u);
            assert(pruvo_xml_spec::expansion::ref_name(u) =~= n);
            assert(c == seq![n]);
            assert(c[0] == n);
        } else {
            assert(c.len() == 0);
        }
    } else {
        assert(c.len() == 0);
    }
}

/// With the defaults' names `QName`s, the own start tags of events have `tag_qnames` exactly when
/// they have `tag_qn`.
pub proof fn lemma_qs_seg(sa: bool, x0: Seq<u32>, t: Seq<u32>, evs: Seq<Event>, atts: Seq<Att>, i: int, j: int, q0: int, q: int)
    requires
        dflt_q(sa, x0),
        tiles(t, evs, i, j),
        tags_atts(t, evs, atts),
        0 <= q0 <= q <= evs.len(),
    ensures
        own_all(true, tag_qs_f(sa, x0), ev_seg(t, evs, q0, q)) == own_all(true, tag_qn_f(), ev_seg(t, evs, q0, q)),
    decreases q - q0,
{
    if q > q0 {
        lemma_qs_seg(sa, x0, t, evs, atts, i, j, q0, q - 1);
        let c = ev_item(t, evs[q - 1]);
        lemma_own_all_cat(true, tag_qs_f(sa, x0), ev_seg(t, evs, q0, q - 1), c);
        lemma_own_all_cat(true, tag_qn_f(), ev_seg(t, evs, q0, q - 1), c);
        lemma_qs_event(sa, x0, t, evs, atts, i, j, q - 1);
    } else {
        assert(ev_seg(t, evs, q0, q) =~= Seq::<Seq<u32>>::empty());
    }
}

} // verus!
