//! The defaults of the DTD as read, for the tree's attributes (decision 0018, step 6: the tree;
//! `tree::defaulted_att`, `tree::default_at`): for each element type, the attributes with a default
//! value, that value normalized, and the order of their binding definitions. Each default-value
//! root's declaration is walked (`attdefs::att_defs`) and its values normalized (`dnorm::dn_root`);
//! the first definition of each element type and attribute name binds (`firstdef::bad_groups`,
//! marked by whether it gives a value, as in `dvtab`). Each entry's `end` field is its definition's
//! place in the flat list of values, which follows the declarations and the definitions in them in
//! order, so the order of the places is the order of the bindings.

use crate::attdefs::def_value;
#[cfg(verus_only)]
use crate::attdefs::{decl_ok, val_at};
use crate::atts::Att;
use crate::badnames::Names;
use crate::bind::Tree;
#[cfg(verus_only)]
use crate::dnorm::dn_ok;
#[cfg(verus_only)]
use crate::dvtab::has_val;
use crate::getab::GeTab;
use crate::oosbtab::RootWalk;
use pruvo_spec::params::DefaultRoot;
use vstd::prelude::*;

verus! {

/// What one row may cost: the walk, the values, and per definition a check and two pushes.
pub open spec fn dnrow_cost(n: nat, l: nat, t: nat, r: int, d: int, ssz: int, has: bool) -> int {
    175 * d + 200 + crate::dnorm::dn_cost(n, l, t, r, d, d, ssz, has) + 5 * d + 1
}

/// **One root's row**: the `AttlistDecl` `o[s..e]`'s element type, its definitions' names as
/// entries whose `end` counts from `off`, whether each gives a value, and each value normalized
/// (`dnorm::dn_ok`), with the length of the replacement texts each reads.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
// The definitions' end is read only by the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, clippy::type_complexity, unused_variables)]
pub fn dn_row(
    o: &[u32],
    s: usize,
    e: usize,
    off: usize,
    tr: &Tree,
    gb: &GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    nl: &Names,
    ids: &[usize],
    rts: &[Option<Vec<u32>>],
    Ghost(r): Ghost<DefaultRoot>,
    Ghost(bs0): Ghost<Seq<int>>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Att, Vec<Att>, Vec<bool>, crate::dnorm::Vals, Ghost<Seq<nat>>, Ghost<RootWalk>, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        off + (e - s) <= usize::MAX,
        r.0 == o@.subrange(0, s as int),
        r.3 == o@.subrange(s as int, e as int),
        pruvo_spec::attlist::p_attlist_decl()(r.3),
        crate::atroots::att_at(o@, s as int, e as int),
        pruvo_spec::interp::dfltlegal::decls(o@),
        crate::dfltchecks::tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        crate::anorm::nctx(nl, ids@, gb, rts@, o@, bs0),
        nl.v@.len() <= crate::dtree::lens(tv),
    ensures
        ({
            let (en0, en1, cc, v) = res.5@;
            &&& decl_ok(o@, s as int, e as int, en0, en1, cc, v)
            &&& res.0.start == en0 && res.0.name_end == en1
            &&& res.1@.len() == v.len() && res.2@.len() == v.len() && res.3@.len() == v.len() && res.4@.len() == v.len()
            &&& v.len() <= e - s
            &&& forall|q: int|
                0 <= q < v.len() ==> (#[trigger] res.1@[q]).start == v[q].ns && res.1@[q].name_end == v[q].ne && res.1@[q].end == off + q
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] res.2@[q] == has_val(o@, v[q])
            &&& forall|q: int| 0 <= q < v.len() ==> dn_ok(o@, v[q], r.0, #[trigger] res.3@[q])
            &&& crate::sortnames::spans_ok(o@, res.1@, 0, v.len() as int)
            &&& res.0.start <= res.0.name_end <= o@.len()
        }),
        res.6@ <= dnrow_cost(
            gb.gnm@.len() as nat,
            crate::dtree::lens(tv),
            tv.len(),
            crate::rgraph::rw(rts@, rts@.len() as int),
            e - s,
            crate::firstdef::frange(res.4@, res.4@.len() as int) as int,
            crate::theorems::root_has_refs(r),
        ),
{
    hide(decl_ok);
    hide(crate::dnorm::dn_cost);
    proof {
        assert(o@.subrange(s as int, e as int) == r.3);
    }
    let (en0, en1, v, cc, Ghost(ca)) = crate::attdefs::att_defs(o, s, e);
    let (vals, Ghost(szs), Ghost(cd)) = crate::dnorm::dn_root(
        o,
        s,
        e,
        v.as_slice(),
        tr,
        gb,
        g2,
        gend,
        nl,
        ids,
        rts,
        Ghost(r),
        Ghost(en0 as int),
        Ghost(en1 as int),
        Ghost(cc as int),
        Ghost(bs0),
        Ghost(gk2),
        Ghost(gq2),
        Ghost(gnm2),
        Ghost(gs),
        Ghost(tv),
    );
    let mut names: Vec<Att> = Vec::new();
    let mut mk: Vec<bool> = Vec::new();
    let mut q: usize = 0;
    let ghost mut cost: int = 0;
    while q < v.len()
        invariant
            decl_ok(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@),
            v@.len() <= e - s,
            off + (e - s) <= usize::MAX,
            q <= v@.len(),
            names@.len() == q && mk@.len() == q,
            forall|q2: int|
                0 <= q2 < q ==> (#[trigger] names@[q2]).start == v@[q2].ns && names@[q2].name_end == v@[q2].ne && names@[q2].end == off + q2,
            forall|q2: int| 0 <= q2 < q ==> #[trigger] mk@[q2] == has_val(o@, v@[q2]),
            0 <= cost <= crate::dvmeas::dpos(v@, en1 as int, q as int) - en1 + 4 * q,
            en1 <= crate::dvmeas::dpos(v@, en1 as int, q as int),
        decreases v@.len() - q,
    {
        let x = v[q];
        proof {
            crate::dvrefs::lemma_decl_facts_all(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@);
            crate::dvmeas::lemma_dpos_next_pub(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@, q as int);
        }
        names.push(Att { start: x.ns, name_end: x.ne, end: off + q });
        let (ov, Ghost(cv)) = def_value(o, x);
        proof {
            match ov {
                Some(vs) => {
                    assert(val_at(o@, x, vs as int));
                },
                None => {
                    assert forall|vs: int| !#[trigger] val_at(o@, x, vs) by {}
                },
            }
            cost = cost + cv + 3;
        }
        mk.push(ov.is_some());
        q += 1;
    }
    proof {
        crate::dvrefs::lemma_decl_facts_all(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@);
        crate::dvmeas::lemma_dpos_end_pub(o@, s as int, e as int, en0 as int, en1 as int, cc as int, v@);
        assert forall|q2: int| 0 <= q2 < v@.len() implies (#[trigger] names@[q2]).start <= names@[q2].name_end <= o@.len() by {
            assert(crate::attdefs::def_ok(o@, v@[q2]));
            reveal(crate::attdefs::def_ok);
        }
        assert(en0 <= en1) by {
            reveal(decl_ok);
        }
        reveal(crate::dnorm::dn_cost);
    }
    (
        Att { start: en0, name_end: en1, end: en1 },
        names,
        mk,
        vals,
        Ghost(szs),
        Ghost((en0 as int, en1 as int, cc as int, v@)),
        Ghost((ca + cd + cost + 1) as nat),
    )
}

} // verus!
