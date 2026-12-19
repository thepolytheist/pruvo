//! The defaults of the start tags each entity reads, measured (decision 0018, step 7: the budget
//! over the tree): each replacement text the document element reaches in content is read once,
//! as an element wrapped around it (`rtrefs::wrap_x`, `element::rec_element`), and its names trace
//! summarized (`dwalk::meas_walk`) after those of the entities it references in content, in a
//! topological order of the reference graph. What a reference reads is its replacement text's names
//! trace measured (`treesum::lemma_tm_rt`), so each entity's summary is that of `treesum::tm`.

use crate::atts::Att;
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::dtag::tcap;
#[cfg(verus_only)]
use crate::dwalk::{all_read, dw_rate, qi, walk_ctx};
use crate::firstdef::BGroup;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::nametrace::ev_seg;
#[cfg(verus_only)]
use crate::treesum::fold_ms;
use pruvo_spec::interp::measure::Sx;
#[cfg(verus_only)]
use pruvo_spec::interp::measure::{le_c, summ_ok, sv};
#[cfg(verus_only)]
use pruvo_spec::interp::treeitems::{is_names_content, names_of_content};
use vstd::prelude::*;

verus! {

/// What one replacement text may cost: its wrapping, its reading, and the walk.
pub open spec fn ent_cost(rate: nat, len: int) -> int {
    (rate + 42) * (len + 9)
}

/// **The summary of the names trace of the replacement text `r`** (`dwalk::qi`), when it is [43]
/// `content`: read as an element wrapped around it, then walked from its first event.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn ent_one(
    r: &[u32],
    o: &[u32],
    gs: &[BGroup],
    ge: &[Att],
    tots: &[(u128, u128, u128, u128)],
    sums: &[Sx],
    c: (u128, u128, u128),
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    sm: &[Sx],
    Ghost(sa): Ghost<bool>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(k): Ghost<nat>,
    Ghost(l): Ghost<nat>,
    Ghost(x): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(ok): Ghost<spec_fn(Seq<u32>) -> bool>,
) -> (res: (Sx, Ghost<nat>))
    requires
        r@.len() + 9 <= l,
        walk_ctx(o@, gs@, ge@, tots@, sums@, c, sa, x0, k, nl, ids@, g, x, bs, sm@, ok),
    ensures
        pruvo_spec::element::p_content()(r@) ==> is_names_content(r@, names_of_content(r@)),
        pruvo_spec::element::p_content()(r@) && all_read(x, ok, names_of_content(r@)) ==> summ_ok(
            fold_ms(qi(sa, x0, x, c.0 as nat), names_of_content(r@)),
            sv(res.0),
            tcap(c),
        ),
        le_c(sv(res.0), tcap(c)),
        res.1@ <= ent_cost(dw_rate(l, k, nl.v@.len() as nat), r@.len() as int),
{
    hide(walk_ctx);
    hide(dw_rate);
    hide(crate::element::tiles);
    hide(crate::element::tags_atts);
    hide(pruvo_spec::element::p_content);
    hide(pruvo_spec::element::p_element);
    hide(fold_ms);
    hide(qi);
    let ghost rate = dw_rate(l, k, nl.v@.len() as nat);
    let (w, Ghost(c0)) = crate::rtrefs::wrap_x(r);
    let (e, evs, atts, Ghost(c1)) = crate::element::rec_element(w.as_slice(), 0);
    let len = w.len();
    let ok_el = match e {
        Some(j) => j == len,
        None => false,
    };
    proof {
        crate::rtrefs::lemma_wrap(r@);
        assert(w@.subrange(0, w@.len() as int) =~= w@);
        assert(ok_el == pruvo_spec::element::p_element()(w@));
        assert(w@.len() == r@.len() + 7);
        assert(c1 <= 40 * (len as int) + 56);
        assert((rate + 42) * (r@.len() + 9) >= 42 * (r@.len() + 9)) by (nonlinear_arith);
    }
    if !ok_el {
        proof {
            assert(le_c(Some((0nat, 0nat, 0nat)), tcap(c)));
        }
        return (Some((0, 0, 0)), Ghost(c0 + c1 + 1));
    }
    proof {
        crate::nametrace::lemma_rt_names(r@, evs@);
        crate::nstree::lemma_names_of_wrap(r@, evs@);
    }
    let (acc, Ghost(c2)) = crate::dwalk::meas_walk(
        w.as_slice(),
        evs.as_slice(),
        atts.as_slice(),
        1,
        o,
        gs,
        ge,
        tots,
        sums,
        c,
        nl,
        ids,
        g,
        sm,
        Ghost(0),
        Ghost(len as int),
        Ghost(sa),
        Ghost(x0),
        Ghost(k),
        Ghost(l),
        Ghost(x),
        Ghost(bs),
        Ghost(ok),
    );
    proof {
        assert(c2 <= rate * (len as int) + 1);
        assert(rate * (len as int) + 42 * (len as int) + 2 * rate + 84 <= (rate + 42) * (r@.len() + 9)) by (nonlinear_arith)
            requires
                len == r@.len() + 7,
        ;
        assert(rate >= 1) by {
            reveal(dw_rate);
        }
    }
    (acc, Ghost(c0 + c1 + c2 + 1))
}

} // verus!
