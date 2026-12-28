//! **The whole parser, exact** (decision 0018, step 7; decision 0022): the decode stage, line-end
//! normalization and the document stage (`docresult::document_x`) in turn, proven to give the
//! spec's outcome of the bytes, `outcome::spec_bytes_result` (T5, T6 and T7 of decision 0017),
//! for an input and a budget within decision 0022's limits on a 64-bit platform.
//!
//! The frozen entry point, `parse`, also promises T4b's work bound (`theorems::parse_contract`):
//! the decode stage's and normalization's linear costs and the document stage's
//! (`wcost::lemma_doc_le`) within `theorems::work_bound`. `parse_exact` is the same parser without
//! the bound.

#[cfg(verus_only)]
use crate::sizes::MAX_INPUT;
use pruvo_xml_spec::expansion::Budget;
use pruvo_xml_spec::interp::outcome::{OutcomeX, rejected_x};
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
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
        Err(rule) => (rejected_x(rule), Ghost(c0)),
        Ok((s, cr)) => {
            let ghost s0 = s@;
            let (t, Ghost(c1)) = crate::normalize::le_norm_in_place(s, cr);
            proof {
                lemma_le_norm_len(s0);
                crate::sizes::lemma_stage_sizes(t@, b, s0);
            }
            let (r, Ghost(c2), _, _) = crate::docresult::document_x(t.as_slice(), b, Ghost(s0));
            (r, Ghost(c0 + c1 + c2))
        },
    }
}


/// The document stage's terms are T4b's: its text no longer than the input, Bind's and the
/// reference graph's work on the internal subset it found those of the input, and the model's size
/// that of the output the spec requires.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_terms(
    x: Seq<u8>,
    b: Budget,
    s0: Seq<u32>,
    r: OutcomeX,
    up: crate::cascade::Upto,
    tl: crate::docresult::Tail,
)
    requires
        pruvo_xml_spec::encoding::bytes_chars(x) == Ok::<Seq<u32>, pruvo_xml_spec::rules::Rule>(s0),
        s0.len() <= x.len(),
        pruvo_xml_spec::interp::outcome::outcome_ok(s0, r, pruvo_xml_spec::outcome::spec_document_result(s0, b)),
        up.skel is Some ==> crate::cascade::skel_facts(le_norm(s0), b, up.skel->Some_0, up.st),
        tl.model ==> r is Accepted && tl.rs == crate::theorems::mevs_size(pruvo_xml_spec::interp::namespaces::mevs(r->Accepted_0.root@)),
        !tl.model ==> tl.rs == 0,
    ensures
        ({
            let t = le_norm(s0);
            let out = crate::theorems::out_size(pruvo_xml_spec::outcome::spec_bytes_result(x, b));
            &&& crate::wcost::n0_of(t, b) + tl.rs <= x.len() + b.max_size + b.max_count + out + 1
            &&& crate::wcost::bw_of(t, up.skel) <= crate::theorems::bind_work(x)
            &&& crate::wcost::rw_of(t, b, up.skel) <= crate::theorems::ref_work(x, b)
        }),
{
    hide(crate::cascade::skel_facts);
    hide(pruvo_xml_spec::outcome::spec_document_result);
    let t = le_norm(s0);
    lemma_le_norm_len(s0);
    if let Some(s) = up.skel {
        assert(crate::skeleton::skeleton_ok(t, s)) by {
            reveal(crate::cascade::skel_facts);
        }
        crate::entexempt::lemma_skel_parts(t, s);
        crate::check::lemma_subset_of(t, s);
    }
    if tl.model {
        let d = r->Accepted_0;
        let o = pruvo_xml_spec::outcome::spec_document_result(s0, b);
        assert(pruvo_xml_spec::interp::docmodel::doc_ok(d, o->Accepted_0));
    }
}

/// **The parser's entry point** (decision 0017, with decision 0022's precondition): the spec's
/// outcome of the bytes `x` under the budget `b` (T5, T6 and T7), within T4b's work bound.
pub fn parse(x: &[u8], b: Budget) -> (r: (OutcomeX, Ghost<nat>))
    requires
        x@.len() <= MAX_INPUT,
        b.max_depth <= MAX_INPUT && b.max_count <= MAX_INPUT && b.max_size <= MAX_INPUT,
        usize::MAX == u64::MAX,
    ensures
        crate::theorems::parse_contract(x@, b, r.0, r.1@),
{
    // The expansion stage's state is only handed through here: its facts stay folded.
    hide(crate::xoutcome::xstate_ok);
    let ghost big = x@.len() + b.max_size + b.max_count + 1;
    proof {
        crate::xcost::lemma_lg_mono(1, big as nat);
    }
    let (d, Ghost(c0)) = crate::decl::decode(x);
    match d {
        Err(rule) => {
            let ghost out = crate::theorems::out_size(pruvo_xml_spec::outcome::spec_bytes_result(x@, b));
            proof {
                let nn = (big + out) as nat;
                crate::xcost::lemma_lg_mono(big as nat, nn);
                assert(c0 <= crate::theorems::WORK_C as nat * nn * (crate::theorems::lg(nn) + 1)) by (nonlinear_arith)
                    requires
                        c0 <= 27 * x@.len() + 200,
                        nn >= x@.len() + 1,
                        crate::theorems::lg(nn) >= 0,
                        crate::theorems::WORK_C == 4194304,
                ;
            }
            (rejected_x(rule), Ghost(c0))
        },
        Ok((s, cr)) => {
            let ghost s0 = s@;
            let (t, Ghost(c1)) = crate::normalize::le_norm_in_place(s, cr);
            proof {
                lemma_le_norm_len(s0);
                crate::sizes::lemma_stage_sizes(t@, b, s0);
            }
            let (r, Ghost(c2), Ghost(up), Ghost(tl)) = crate::docresult::document_x(t.as_slice(), b, Ghost(s0));
            proof {
                let tt = le_norm(s0);
                lemma_terms(x@, b, s0, r, up, tl);
                crate::wcost::lemma_doc_le(s0, b, up, tl);
                let out = crate::theorems::out_size(pruvo_xml_spec::outcome::spec_bytes_result(x@, b));
                let nn = (big + out) as nat;
                let n0 = crate::wcost::n0_of(tt, b);
                crate::xcost::lemma_lg_mono(n0, nn);
                let bw = crate::theorems::bind_work(x@) as int;
                let rw = crate::theorems::ref_work(x@, b) as int;
                let l = crate::theorems::lg(nn) as int + 1;
                let m = (n0 + crate::wcost::bw_of(tt, up.skel) + crate::wcost::rw_of(tt, b, up.skel) + tl.rs) as int;
                let l0 = crate::theorems::lg(n0) as int + 1;
                assert(4000000 * (m * l0) <= 4000000 * ((nn + bw + rw) * l)) by (nonlinear_arith)
                    requires
                        0 <= m <= nn + bw + rw,
                        1 <= l0 <= l,
                ;
                assert(c0 + c1 + 4000000 * ((nn + bw + rw) * l) <= crate::theorems::WORK_C as nat * nn * l + crate::theorems::WORK_C as nat
                    * bw * l + crate::theorems::WORK_C as nat * rw * l) by (nonlinear_arith)
                    requires
                        c0 <= 27 * x@.len() + 200,
                        c1 <= 3 * x@.len() + 1,
                        nn >= x@.len() + 1,
                        bw >= 0,
                        rw >= 0,
                        l >= 1,
                        crate::theorems::WORK_C == 4194304,
                ;
            }
            (r, Ghost(c0 + c1 + c2))
        },
    }
}

} // verus!
