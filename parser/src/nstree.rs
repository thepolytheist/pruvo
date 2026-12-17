//! The tree side of the two namespace name rules (decision 0018, step 6): `namespaces::tree_qnames`
//! and `namespaces::tree_pi_targets`, without expanding. The tree's start tags and PIs are the own
//! ones of the document element and of every replacement text it reaches in content
//! (`interp::treeitems`, `interp::itemreach`); each is read once, from its events (`ownitems`).

use crate::element::rec_element;
#[cfg(verus_only)]
use crate::element::tiles;
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::nametrace::{ev_seg, lemma_rt_names};
use crate::ownitems::own_walk;
#[cfg(verus_only)]
use crate::ownitems::{dflt_q, pi_ok_f, tag_qn_f, tag_qs_f};
#[cfg(verus_only)]
use crate::rgraph::{lemma_rt_of, node, rw};
#[cfg(verus_only)]
use crate::rtrefs::wrap;
use crate::rtrefs::wrap_x;
#[cfg(verus_only)]
use pruvo_spec::element::{p_content, p_element};
#[cfg(verus_only)]
use pruvo_spec::expansion::rt_of;
#[cfg(verus_only)]
use pruvo_spec::interp::treeitems::{
    is_names_content, lemma_names_content_unique, names_of_content, own_all,
};
#[cfg(verus_only)]
use pruvo_spec::interp::unique::atoms_ok;
use vstd::prelude::*;

verus! {

/// With the defaults' names `QName`s, the own start tags of `r`'s names trace have `tag_qnames`
/// exactly when they have `tag_qn`.
pub open spec fn qs_eq(r: Seq<u32>) -> bool {
    forall|sa: bool, x0: Seq<u32>| #[trigger] dflt_q(sa, x0) ==> own_all(true, tag_qs_f(sa, x0), names_of_content(r)) == own_all(
        true,
        tag_qn_f(),
        names_of_content(r),
    )
}

/// The names trace of a replacement text is what the events of it wrapped contribute.
pub proof fn lemma_names_of_wrap(r: Seq<u32>, evs: Seq<crate::element::Event>)
    requires
        tiles(wrap(r), evs, 0, wrap(r).len() as int),
        p_element()(wrap(r)),
    ensures
        is_names_content(r, names_of_content(r)),
        names_of_content(r) == ev_seg(wrap(r), evs, 1, evs.len() as int),
{
    lemma_rt_names(r, evs);
    let u = ev_seg(wrap(r), evs, 1, evs.len() as int);
    let d = evs.len() as nat;
    assert(is_names_content(r, u));
    let u2 = names_of_content(r);
    let d2 = choose|d2: nat| #[trigger] pruvo_spec::interp::tracerel::g_content(
        pruvo_spec::interp::treeitems::g_names(),
        pruvo_spec::interp::tracerel::g_at(pruvo_spec::interp::treeitems::g_names(), d2),
    )(r, u2);
    lemma_names_content_unique(d, d2, r, u, u2);
}

/// **The own start tags and PIs of a replacement text read in content**: whether every start tag's
/// names are `QName`s and every PI's target an `NCName`, over its names trace. The text wrapped in
/// `<a>` and `</a>`, its events, and `own_walk` after the first. At most `50 * r.len() + 400`
/// steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn content_own(r: &[u32]) -> (res: (bool, bool, Ghost<nat>))
    ensures
        p_content()(r@) ==> is_names_content(r@, names_of_content(r@)),
        p_content()(r@) ==> res.0 == own_all(true, tag_qn_f(), names_of_content(r@)),
        p_content()(r@) ==> res.1 == own_all(false, pi_ok_f(), names_of_content(r@)),
        p_content()(r@) ==> qs_eq(r@),
        res.2@ <= 50 * r@.len() + 400,
{
    let (w, Ghost(c0)) = wrap_x(r);
    let (e, evs, atts, Ghost(c1)) = rec_element(w.as_slice(), 0);
    let len = w.len();
    let ok = match e {
        Some(j) => j == len,
        None => false,
    };
    proof {
        crate::rtrefs::lemma_wrap(r@);
        assert(w@.subrange(0, w@.len() as int) =~= w@);
        assert(ok == p_element()(w@));
    }
    if !ok {
        return (false, false, Ghost(c0 + c1 + 1));
    }
    proof {
        lemma_rt_names(r@, evs@);
    }
    let (tq, tp, Ghost(c2)) = own_walk(w.as_slice(), evs.as_slice(), atts.as_slice(), 1, Ghost(0), Ghost(len as int));
    proof {
        lemma_names_of_wrap(r@, evs@);
        assert forall|sa: bool, x0: Seq<u32>| #[trigger] dflt_q(sa, x0) implies own_all(true, tag_qs_f(sa, x0), names_of_content(r@)) == own_all(
            true,
            tag_qn_f(),
            names_of_content(r@),
        ) by {
            crate::ownitems::lemma_qs_seg(sa, x0, w@, evs@, atts@, 0, len as int, 1, evs@.len() as int);
        }
    }
    (tq, tp, Ghost(c0 + c1 + c2 + 1))
}

// --- Every replacement text reached in content -------------------------------------------------------

/// The replacement text of `n` over `o`, if any, has its own items fine.
pub open spec fn own_at(k: bool, p: spec_fn(Seq<u32>) -> bool, o: Seq<u32>, n: Seq<u32>) -> bool {
    forall|r: Seq<u32>| #[trigger] rt_of(o, n, r) ==> own_all(k, p, names_of_content(r))
}

/// The replacement text of `n` over `o`, if any, has a names trace.
pub open spec fn has_nt(o: Seq<u32>, n: Seq<u32>) -> bool {
    forall|r: Seq<u32>| #[trigger] rt_of(o, n, r) ==> is_names_content(r, names_of_content(r)) && qs_eq(r)
}

/// The own items at the entries marked in content (`marks`): `res.0` for start tags, `res.1` for
/// PIs. Per entry, its mark and, when marked with a replacement text, that text's check
/// (`content_own`). At most `60 * rw(rts) + 410 * |rts| + 2` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
// `g`, `o` and `bs` are read only by the proof; normal builds erase it.
#[allow(unused_variables, clippy::single_match)]
pub fn own_checks(rts: &[Option<Vec<u32>>], marks: &[bool], g: &GeTab, Ghost(o): Ghost<Seq<u32>>, Ghost(bs): Ghost<Seq<int>>) -> (res: (
    bool,
    bool,
    Ghost<nat>,
))
    requires
        atoms_ok(o, bs),
        rts@.len() == g.gnm@.len(),
        forall|i: int| 0 <= i < rts@.len() ==> #[trigger] rt_ok(rts@, g, o, i),
        marks@.len() == 2 * rts@.len(),
        forall|j: int|
            0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] && rts@[j] is Some ==> p_content()(rts@[j]->Some_0@),
    ensures
        res.0 == forall|j: int| 0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] ==> own_at(true, tag_qn_f(), o, g.gnm@[j]),
        res.1 == forall|j: int| 0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] ==> own_at(false, pi_ok_f(), o, g.gnm@[j]),
        forall|j: int| 0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] ==> has_nt(o, g.gnm@[j]),
        res.2@ <= 60 * rw(rts@, rts@.len() as int) + 410 * rts@.len() + 2,
{
    let n = rts.len();
    let ml = marks.len();
    let mut tq = true;
    let mut tp = true;
    let mut j: usize = 0;
    let ghost mut cost: int = 0;
    while j < n
        invariant
            ml == marks@.len(),
            atoms_ok(o, bs),
            n == rts@.len() == g.gnm@.len(),
            forall|i: int| 0 <= i < rts@.len() ==> #[trigger] rt_ok(rts@, g, o, i),
            marks@.len() == 2 * n,
            forall|j2: int|
                0 <= j2 < rts@.len() && #[trigger] marks@[node(j2, false)] && rts@[j2] is Some ==> p_content()(rts@[j2]->Some_0@),
            j <= n,
            tq == forall|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] ==> own_at(true, tag_qn_f(), o, g.gnm@[j2]),
            tp == forall|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] ==> own_at(false, pi_ok_f(), o, g.gnm@[j2]),
            forall|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] ==> has_nt(o, g.gnm@[j2]),
            0 <= cost <= 60 * rw(rts@, j as int) + 410 * j,
        decreases n - j,
    {
        proof {
            crate::rtchecks::lemma_rw_step(rts@, j as int);
            crate::dfltall::lemma_rw_nonneg(rts@, j as int);
            assert(node(j as int, false) == 2 * j);
        }
        let ghost tq0 = tq;
        let ghost tp0 = tp;
        let ghost nm = g.gnm@[j as int];
        if marks[j + j] {
            match &rts[j] {
                Some(r) => {
                    proof {
                        assert(rts@[j as int] is Some && rts@[j as int]->Some_0@ == r@);
                        assert(marks@[node(j as int, false)]);
                        assert(p_content()(r@));
                    }
                    let (a, b, Ghost(c)) = content_own(r.as_slice());
                    proof {
                        assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) == (r2 == r@) by {
                            lemma_rt_of(rts@, g, o, bs, j as int, r2);
                        }
                        assert(rt_of(o, nm, r@));
                        assert(a == own_at(true, tag_qn_f(), o, nm)) by {
                            if a {
                                assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) implies own_all(true, tag_qn_f(), names_of_content(r2)) by {
                                    assert(r2 == r@);
                                }
                            }
                        }
                        assert(b == own_at(false, pi_ok_f(), o, nm)) by {
                            if b {
                                assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) implies own_all(false, pi_ok_f(), names_of_content(r2)) by {
                                    assert(r2 == r@);
                                }
                            }
                        }
                        assert(has_nt(o, nm)) by {
                            assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) implies is_names_content(r2, names_of_content(r2)) && qs_eq(r2) by {
                                assert(r2 == r@);
                            }
                        }
                        cost = cost + c + 3;
                    }
                    tq = tq && a;
                    tp = tp && b;
                },
                None => {
                    proof {
                        assert forall|r2: Seq<u32>| !#[trigger] rt_of(o, nm, r2) by {
                            lemma_rt_of(rts@, g, o, bs, j as int, r2);
                        }
                        cost = cost + 3;
                    }
                },
            }
        } else {
            proof {
                cost = cost + 3;
            }
        }
        proof {
            assert(tq == forall|j2: int| 0 <= j2 < j + 1 && #[trigger] marks@[node(j2, false)] ==> own_at(true, tag_qn_f(), o, g.gnm@[j2])) by {
                if tq0 && !tq {
                    assert(marks@[node(j as int, false)]);
                }
                if !tq0 {
                    let j2 = choose|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] && !own_at(true, tag_qn_f(), o, g.gnm@[j2]);
                }
            }
            assert(tp == forall|j2: int| 0 <= j2 < j + 1 && #[trigger] marks@[node(j2, false)] ==> own_at(false, pi_ok_f(), o, g.gnm@[j2])) by {
                if tp0 && !tp {
                    assert(marks@[node(j as int, false)]);
                }
                if !tp0 {
                    let j2 = choose|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] && !own_at(false, pi_ok_f(), o, g.gnm@[j2]);
                }
            }
        }
        j += 1;
    }
    (tq, tp, Ghost((cost + 2) as nat))
}

} // verus!
