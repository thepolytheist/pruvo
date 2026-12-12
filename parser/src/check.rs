//! The checks before expansion (decision 0018, section 1, "Check A"), read off the skeleton in
//! the order of `outcome::spec_document_result`. So far: the internal subset's rules ([28b] and WFC
//! PEs in Internal Subset, `dtd::spec_int_subset_result`).

use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x, subset_ok};
#[cfg(verus_only)]
use pruvo_spec::dtd::spec_int_subset_result;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::split::lemma_doc_split_unique;
#[cfg(verus_only)]
use pruvo_spec::outcome::{split_at, subset_of};
use pruvo_spec::rules::{Rule, WfResult};
use vstd::prelude::*;

verus! {

/// The internal subset of the document is the one its skeleton records.
pub proof fn lemma_subset_of(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
    ensures
        subset_of(t) == sub_x(t, skel_subset(s)),
{
    let x = sub_x(t, skel_subset(s));
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    assert(split_at(t, x, i, j));
    let (x2, i2, j2) = choose|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j);
    lemma_doc_split_unique(t, x, i, j, x2, i2, j2);
}

/// The spec's verdict on the internal subset of the document whose skeleton is `s`: [28b], then
/// WFC PEs in Internal Subset. Neither needs reading the text again.
pub fn subset_result(_t: &[u32], s: &Skeleton) -> (r: WfResult)
    requires
        skeleton_ok(_t@, *s),
    ensures
        r == spec_int_subset_result(subset_of(_t@)),
{
    proof {
        lemma_subset_of(_t@, *s);
    }
    match &s.doctype {
        Some(d) => match &d.subset {
            Some(sub) => {
                proof {
                    assert(subset_ok(_t@, d.subset, d.name_end as int, d.end as int));
                }
                if sub.pes_ok {
                    WfResult::WellFormed
                } else {
                    WfResult::NotWellFormed(Rule::WfcPEsInInternalSubset)
                }
            },
            None => {
                proof {
                    assert(sub_x(_t@, None).len() == 0);
                }
                WfResult::WellFormed
            },
        },
        None => WfResult::WellFormed,
    }
}

} // verus!
