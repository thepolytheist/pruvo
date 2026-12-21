//! **The whole parser, exact** (decision 0018, step 7; decision 0022): the decode stage, line-end
//! normalization and the document stage (`docresult::document_x`) in turn, proven to give the
//! spec's outcome of the bytes, `outcome::spec_bytes_result` (T5, T6 and T7 of decision 0017),
//! for an input and a budget within decision 0022's limits on a 64-bit platform.
//!
//! The frozen entry point, `parse`, also promises T4b's work bound (`theorems::parse_contract`);
//! it is `parse_exact` with that bound proven, which is still to come. `parse_exact` returns the
//! ghost cost it will be bounded by.

#[cfg(verus_only)]
use crate::sizes::MAX_INPUT;
use pruvo_spec::expansion::Budget;
use pruvo_spec::interp::outcome::OutcomeX;
#[cfg(verus_only)]
use pruvo_spec::normalize::le_norm;
use vstd::prelude::*;

verus! {

/// Normalizing line ends never lengthens a text.
pub proof fn lemma_le_norm_len(s: Seq<u32>)
    ensures
        le_norm(s).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        if s[0] == 0x0D && s.len() >= 2 && s[1] == 0x0A {
            lemma_le_norm_len(s.subrange(2, s.len() as int));
        } else {
            lemma_le_norm_len(s.subrange(1, s.len() as int));
        }
    }
}

/// **The spec's outcome of the bytes `x` under the budget `b`**: T5 (soundness), T6
/// (completeness) and T7 (exact error agreement), for an input and budget fields of at most
/// `sizes::MAX_INPUT` (decision 0022).
pub fn parse_exact(x: &[u8], b: Budget) -> (r: (OutcomeX, Ghost<nat>))
    requires
        x@.len() <= MAX_INPUT,
        b.max_depth <= MAX_INPUT && b.max_count <= MAX_INPUT && b.max_size <= MAX_INPUT,
        usize::MAX == u64::MAX,
    ensures
        crate::theorems::t5_sound(x@, b, r.0),
        crate::theorems::t6_complete(x@, b, r.0),
        crate::theorems::t7_exact(x@, b, r.0),
{
    let (d, Ghost(c0)) = crate::decl::decode(x);
    match d {
        Err(rule) => (OutcomeX::NotWellFormed(rule), Ghost(c0)),
        Ok(s) => {
            let ghost s0 = s@;
            let (t, Ghost(c1)) = crate::normalize::le_norm_in_place(s);
            proof {
                lemma_le_norm_len(s0);
                crate::sizes::lemma_stage_sizes(t@, b, s0);
            }
            let (r, Ghost(c2), _, _) = crate::docresult::document_x(t.as_slice(), b, Ghost(s0));
            (r, Ghost(c0 + c1 + c2))
        },
    }
}

} // verus!
