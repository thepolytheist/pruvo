//! The tree side of the two namespace name rules (decision 0018, step 6): `namespaces::tree_qnames`
//! and `namespaces::tree_pi_targets`, without expanding. The tree's start tags and PIs are the own
//! ones of the document element and of every replacement text it reaches in content
//! (`interp::treeitems`, `interp::itemreach`); each is read once, from its events (`ownitems`).

use crate::element::rec_element;
#[cfg(verus_only)]
use crate::element::tiles;
#[cfg(verus_only)]
use crate::nametrace::{ev_seg, lemma_rt_names};
use crate::ownitems::own_walk;
#[cfg(verus_only)]
use crate::ownitems::{pi_ok_f, tag_qn_f};
#[cfg(verus_only)]
use crate::rtrefs::wrap;
use crate::rtrefs::wrap_x;
#[cfg(verus_only)]
use pruvo_spec::element::{p_content, p_element};
#[cfg(verus_only)]
use pruvo_spec::interp::treeitems::{
    is_names_content, lemma_names_content_unique, names_of_content, own_all,
};
use vstd::prelude::*;

verus! {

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
    }
    (tq, tp, Ghost(c0 + c1 + c2 + 1))
}

} // verus!
