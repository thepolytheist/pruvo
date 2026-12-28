//! **The lookups of a text's references, event by event**, made once for the tree walk
//! (`pref::step_ref`): the document element's taken from those `docroots::doc_roots` made where a
//! reference's span is the event's name (`dwalk::dr_ok`), and a replacement text's made once for
//! the entity rather than at each reference that reads it.
#![allow(unused_imports)]

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::dwalk::{dr_ok, lk_ok};
use crate::element::{Event, Kind};
use crate::entdecl::find_pos;
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use crate::sortnames::{sorted_perm, spans_ok};
use vstd::prelude::*;

verus! {

/// `lk` holds, for each of the first `|lk|` events of `evs` over `w`, the lookup in `nl` of the
/// name between its first and last character, where one was made. Past its end, none was.
pub open spec fn lks_of(nl: &Names, w: Seq<u32>, evs: Seq<Event>, lk: Seq<Option<Option<usize>>>) -> bool {
    &&& lk.len() <= evs.len()
    &&& forall|q: int|
        0 <= q < lk.len() && (#[trigger] lk[q]) is Some ==> evs[q].start + 2 <= evs[q].end <= w.len() && lk_ok(
            nl,
            w.subrange(evs[q].start + 1, evs[q].end - 1),
            lk[q]->Some_0,
        )
}

/// **The lookup of each entity reference among `evs` over `w`**, in `nl`, through the lookups
/// `dr` already made where it has them: at most `5 * (clog(kn) + 3) * |w| + 1` steps,
/// with `kn` names bound. A reference event whose span is the next reference of `dr` takes that
/// lookup; any other is looked up. A start or empty-element tag moves the cursor past the
/// references in its attribute values. Character references get none. With `dr`, the table ends
/// once its lookups are all taken: a reference after that is looked up when it is read. With no
/// names bound the table is empty.
#[verifier::rlimit(100)]
#[allow(clippy::type_complexity, clippy::len_zero, clippy::collapsible_if)]
pub fn ev_lks(w: &[u32], evs: &[Event], nl: &Names, dr: Option<(&[(bool, usize, usize)], &[Option<usize>], usize)>) -> (r: (
    Vec<Option<Option<usize>>>,
    Ghost<nat>,
))
    requires
        sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
        spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
        forall|q: int| 0 <= q < evs@.len() ==> (#[trigger] evs@[q]).start < evs@[q].end <= w@.len(),
        forall|q: int| 0 <= q < evs@.len() - 1 ==> #[trigger] evs@[q].end == evs@[q + 1].start,
        dr matches Some(d) ==> dr_ok(nl, w@, d.0@, d.1@, d.2),
    ensures
        lks_of(nl, w@, evs@, r.0@),
        r.1@ <= 5 * (clog(nl.v@.len() as nat) + 3) * w@.len() + 1,
{
    let ghost lg = clog(nl.v@.len() as nat);
    let mut lk: Vec<Option<Option<usize>>> = Vec::new();
    // With no names bound, a search is a step: nothing to make ahead.
    if nl.v.len() == 0 {
        return (lk, Ghost(1));
    }
    let mut kc: usize = 0;
    let mut q: usize = 0;
    let ghost mut cost: int = 0;
    proof {
        assert(lg >= 0);
    }
    while q < evs.len()
        invariant
            sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
            spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
            forall|q2: int| 0 <= q2 < evs@.len() ==> (#[trigger] evs@[q2]).start < evs@[q2].end <= w@.len(),
            forall|q2: int| 0 <= q2 < evs@.len() - 1 ==> #[trigger] evs@[q2].end == evs@[q2 + 1].start,
            dr matches Some(d) ==> dr_ok(nl, w@, d.0@, d.1@, d.2),
            lg == clog(nl.v@.len() as nat),
            lg >= 0,
            q <= evs@.len(),
            lk@.len() == q,
            lks_of(nl, w@, evs@.subrange(0, q as int), lk@),
            q == 0 ==> cost == 0,
            cost >= 0,
            q > 0 ==> cost <= (lg + 3) * ((evs@[q - 1].end - evs@[0].start) + 4 * q),
            q > 0 ==> evs@[q - 1].end - evs@[0].start >= q,
        decreases evs@.len() - q,
    {
        if let Some((sp, _, _)) = dr {
            if kc >= sp.len() {
                break;
            }
        }
        let ev = evs[q];
        let len = ev.end - ev.start;
        let ghost cq: int;
        match ev.kind {
            Kind::Ref => {
                if len >= 3 && w[ev.start + 1] != 0x23 {
                    let mut pre: Option<Option<usize>> = None;
                    if let Some((sp, rs, off)) = dr {
                        if kc < sp.len() {
                            let (_, s0, e0) = sp[kc];
                            proof {
                                assert(s0 <= e0 && off + e0 <= w@.len());
                            }
                            if off + s0 == ev.start + 1 && off + e0 == ev.end - 1 {
                                pre = Some(rs[kc]);
                                kc += 1;
                            }
                        }
                    }
                    match pre {
                        Some(v) => {
                            lk.push(Some(v));
                            proof {
                                cq = 4;
                            }
                        },
                        None => {
                            let (fp, Ghost(c1)) = find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), w, ev.start + 1, ev.end - 1);
                            lk.push(Some(fp));
                            proof {
                                cq = c1 as int + 4;
                                assert((lg + 1) * (len - 2 + 4) + 5 <= (lg + 3) * (len + 4)) by (nonlinear_arith)
                                    requires
                                        lg >= 0,
                                        len >= 3,
                                ;
                            }
                        },
                    }
                } else {
                    lk.push(None);
                    proof {
                        cq = 2;
                    }
                }
            },
            Kind::STag | Kind::EmptyTag => {
                // The cursor past the references in this tag's attribute values: at most as many
                // as the tag has characters, two steps each.
                let mut n: usize = 0;
                if let Some((sp, _rs, off)) = dr {
                    while n < len && kc < sp.len()
                        invariant
                            forall|q2: int| 0 <= q2 < sp@.len() ==> (#[trigger] sp@[q2]).1 <= sp@[q2].2 && off + sp@[q2].2 <= w@.len(),
                            n <= len,
                        decreases len - n,
                    {
                        let (att, _, e0) = sp[kc];
                        if !att || ev.end < off || e0 > ev.end - off {
                            break;
                        }
                        kc += 1;
                        n += 1;
                    }
                }
                lk.push(None);
                proof {
                    cq = 2 * n + 3;
                }
            },
            _ => {
                lk.push(None);
                proof {
                    cq = 2;
                }
            },
        }
        proof {
            assert((lg + 3) * (len + 4) >= 2 * len + 4) by (nonlinear_arith)
                requires
                    lg >= 0,
                    len >= 0,
            ;
            assert(cq <= (lg + 3) * (len + 4));
            assert(cq >= 0);
            let e1 = evs@.subrange(0, q as int);
            let e2 = evs@.subrange(0, q + 1);
            assert forall|q2: int| 0 <= q2 < e2.len() && (#[trigger] lk@[q2]) is Some implies e2[q2].start + 2 <= e2[q2].end <= w@.len()
                && lk_ok(nl, w@.subrange(e2[q2].start + 1, e2[q2].end - 1), lk@[q2]->Some_0) by {
                if q2 < q {
                    assert(e1[q2] == e2[q2]);
                }
            }
            if q > 0 {
                assert(evs@[q - 1].end == evs@[q as int].start);
                assert((lg + 3) * ((evs@[q - 1].end - evs@[0].start) + 4 * q) + (lg + 3) * (len + 4) == (lg + 3) * ((ev.end
                    - evs@[0].start) + 4 * (q + 1))) by (nonlinear_arith)
                    requires
                        evs@[q - 1].end == ev.start,
                        len == ev.end - ev.start,
                ;
            } else {
                assert((lg + 3) * (len + 4) == (lg + 3) * ((ev.end - evs@[0].start) + 4 * (q + 1))) by (nonlinear_arith)
                    requires
                        q == 0,
                        ev == evs@[0],
                        len == ev.end - ev.start,
                ;
            }
            cost = cost + cq;
        }
        q += 1;
    }
    proof {
        let e1 = evs@.subrange(0, q as int);
        assert forall|q2: int| 0 <= q2 < lk@.len() && (#[trigger] lk@[q2]) is Some implies evs@[q2].start + 2 <= evs@[q2].end <= w@.len()
            && lk_ok(nl, w@.subrange(evs@[q2].start + 1, evs@[q2].end - 1), lk@[q2]->Some_0) by {
            assert(e1[q2] == evs@[q2]);
        }
        if q > 0 {
            let d = evs@[q - 1].end - evs@[0].start;
            assert((lg + 3) * (d + 4 * q) <= 5 * (lg + 3) * w@.len()) by (nonlinear_arith)
                requires
                    lg >= 0,
                    q <= d,
                    d <= w@.len(),
            ;
        }
        assert(cost <= 5 * (lg + 3) * w@.len()) by (nonlinear_arith)
            requires
                lg >= 0,
                q == 0 ==> cost == 0,
                q > 0 ==> cost <= 5 * (lg + 3) * w@.len(),
        ;
    }
    (lk, Ghost((cost + 1) as nat))
}

/// **The lookups of the document element's events `evs0` over `t`, through those `dr` holds, then
/// of each wrapped replacement text's that parsed** (`pframe::RtW`), each made once: at most
/// `5 * (clog(kn) + 3) * (|t| + wsum) + 3 * |rw| + 2` steps, `wsum` the length of the texts that
/// parsed.
#[verifier::rlimit(100)]
#[allow(clippy::type_complexity)]
pub fn all_lks(
    t: &[u32],
    evs0: &[Event],
    rw: &[crate::pframe::RtW],
    nl: &Names,
    dr: (&[(bool, usize, usize)], &[Option<usize>], usize),
) -> (r: (Vec<Vec<Option<Option<usize>>>>, Ghost<nat>))
    requires
        sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
        spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
        forall|q: int| 0 <= q < evs0@.len() ==> (#[trigger] evs0@[q]).start < evs0@[q].end <= t@.len(),
        forall|q: int| 0 <= q < evs0@.len() - 1 ==> #[trigger] evs0@[q].end == evs0@[q + 1].start,
        dr_ok(nl, t@, dr.0@, dr.1@, dr.2),
        forall|j: int| 0 <= j < rw@.len() && (#[trigger] rw@[j]).ok ==> crate::element::tiles(rw@[j].w@, rw@[j].evs@, 0, rw@[j].w@.len() as int),
    ensures
        r.0@.len() == rw@.len() + 1,
        lks_of(nl, t@, evs0@, r.0@[0]@),
        forall|j: int| 0 <= j < rw@.len() && (#[trigger] rw@[j]).ok ==> lks_of(nl, rw@[j].w@, rw@[j].evs@, r.0@[j + 1]@),
        r.1@ <= 5 * (clog(nl.v@.len() as nat) + 3) * (t@.len() + wsum(rw@, rw@.len() as int)) + 3 * rw@.len() + 2,
{
    let ghost lg = clog(nl.v@.len() as nat);
    let (l0, Ghost(c0)) = ev_lks(t, evs0, nl, Some(dr));
    let mut out: Vec<Vec<Option<Option<usize>>>> = Vec::new();
    out.push(l0);
    let mut j: usize = 0;
    let ghost mut cost: int = c0 as int + 1;
    proof {
        assert(lg >= 0);
        assert(5 * (lg + 3) * t@.len() >= 0) by (nonlinear_arith)
            requires
                lg >= 0,
        ;
    }
    while j < rw.len()
        invariant
            sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
            spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
            forall|j2: int| 0 <= j2 < rw@.len() && (#[trigger] rw@[j2]).ok ==> crate::element::tiles(rw@[j2].w@, rw@[j2].evs@, 0, rw@[j2].w@.len() as int),
            lg == clog(nl.v@.len() as nat),
            lg >= 0,
            j <= rw@.len(),
            out@.len() == j + 1,
            lks_of(nl, t@, evs0@, out@[0]@),
            forall|j2: int| 0 <= j2 < j && (#[trigger] rw@[j2]).ok ==> lks_of(nl, rw@[j2].w@, rw@[j2].evs@, out@[j2 + 1]@),
            cost <= 5 * (lg + 3) * (t@.len() + wsum(rw@, j as int)) + 3 * j + 2,
            cost >= 0,
        decreases rw@.len() - j,
    {
        let r = &rw[j];
        let ghost o0 = out@;
        if r.ok {
            proof {
                assert(crate::element::tiles(r.w@, r.evs@, 0, r.w@.len() as int));
                reveal(crate::element::tiles);
            }
            let (l, Ghost(c1)) = ev_lks(r.w.as_slice(), r.evs.as_slice(), nl, None);
            out.push(l);
            proof {
                assert(wsum(rw@, j + 1) == wsum(rw@, j as int) + r.w@.len());
                assert(5 * (lg + 3) * (t@.len() + wsum(rw@, j as int)) + 5 * (lg + 3) * r.w@.len() == 5 * (lg + 3) * (t@.len() + wsum(
                    rw@,
                    j + 1,
                ))) by (nonlinear_arith)
                    requires
                        wsum(rw@, j + 1) == wsum(rw@, j as int) + r.w@.len(),
                ;
                // The callee's steps, the iteration and the row.
                cost = cost + c1 + 2;
            }
        } else {
            out.push(Vec::new());
            proof {
                assert(wsum(rw@, j + 1) == wsum(rw@, j as int));
                // The iteration and the row.
                cost = cost + 2;
            }
        }
        proof {
            assert(out@[0] == o0[0]);
            assert forall|j2: int| 0 <= j2 < j + 1 && (#[trigger] rw@[j2]).ok implies lks_of(nl, rw@[j2].w@, rw@[j2].evs@, out@[j2 + 1]@) by {
                if j2 < j {
                    assert(out@[j2 + 1] == o0[j2 + 1]);
                }
            }
        }
        j += 1;
    }
    proof {
        assert(j == rw@.len());
    }
    (out, Ghost(cost as nat))
}

/// The lengths of those of the first `n` wrapped texts that parsed.
pub open spec fn wsum(rw: Seq<crate::pframe::RtW>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        wsum(rw, n - 1) + if rw[n - 1].ok {
            rw[n - 1].w@.len()
        } else {
            0
        }
    }
}

/// The wrapped texts that parsed are as long as their replacement texts and the wrapping.
pub proof fn lemma_wsum_le(rw: Seq<crate::pframe::RtW>, ro: Seq<Option<Vec<u32>>>, n: int)
    requires
        crate::pframe::rtw_ok(rw, ro),
        0 <= n <= rw.len(),
    ensures
        wsum(rw, n) <= crate::pframe::rsum(ro, n) + 7 * n,
    decreases n,
{
    hide(crate::element::tiles);
    hide(crate::element::tags_atts);
    hide(pruvo_xml_spec::element::p_element);
    if n > 0 {
        lemma_wsum_le(rw, ro, n - 1);
        if rw[n - 1].ok {
            let r = ro[n - 1]->Some_0@;
            assert(crate::pframe::rt_text_ok(rw[n - 1], r));
            assert(crate::rtrefs::wrap(r).len() == r.len() + 7);
            assert(rw[n - 1].w@.len() == r.len() + 7);
        }
    }
}

} // verus!
