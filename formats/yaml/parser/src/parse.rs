//! The entry point, [`parse`], and the proof of the statements in [`crate::theorems`].
//!
//! The stages follow the spec's order: bytes to characters, the stream's documents as tokens, then a pass over
//! them for each rule, and the nodes last.

use crate::build::documents_of;
use crate::checks::*;
use crate::decode::decode_bytes;
#[cfg(verus_only)]
use crate::folds::*;
use crate::mstream::*;
#[cfg(verus_only)]
use crate::rank::lemma_lg_mono;
use crate::resolve::*;
use crate::result::OutcomeX;
#[cfg(verus_only)]
use crate::result::*;
use crate::table::rows_of;
#[cfg(verus_only)]
use crate::theorems::*;
#[cfg(verus_only)]
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::compose::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::encoding::decode;
#[cfg(verus_only)]
use pruvo_yaml_spec::outcome::*;
use pruvo_yaml_spec::rules::{Limit, Rule};
#[cfg(verus_only)]
use pruvo_yaml_spec::stream::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

// --- Documents ------------------------------------------------------------------------------------

pub proof fn lemma_documents_inj(a: Seq<Document>, b: Seq<Document>)
    requires
        documents(a) == documents(b),
    ensures
        a == b,
{
    assert(documents(a).len() == a.len() && documents(b).len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(documents(a)[i] == Item::Document(a[i]));
        assert(documents(b)[i] == Item::Document(b[i]));
    }
    assert(a =~= b);
}

proof fn lemma_fits_resolved(ds: Seq<Directive>, s: Seq<Tok>, d: int)
    requires
        every(resolve_p(ds), s),
    ensures
        fits_in(resolved_toks(ds, s), d) == fits_in(s, d),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.drop_first();
        let m = resolved_toks(ds, s);
        assert(resolve_p(ds)(s[0]));
        assert(m[0] == resolve_tok(ds, s[0])->0);
        assert(m.drop_first() =~= resolved_toks(ds, r));
        assert(every(resolve_p(ds), r)) by {
            assert forall|i: int| 0 <= i < r.len() implies resolve_p(ds)(#[trigger] r[i]) by {
                assert(r[i] == s[i + 1]);
            }
        }
        lemma_fits_resolved(ds, r, d - 1);
        lemma_fits_resolved(ds, r, d);
        lemma_fits_resolved(ds, r, d + 1);
    }
}

/// Resolving tags does not change how deep a node nests.
proof fn lemma_depth_resolved(ds: Seq<Directive>, n: Node, d: nat)
    requires
        resolve(ds, n) is Some,
    ensures
        (depth(resolve(ds, n)->0) <= d) == (depth(n) <= d),
{
    lemma_resolve(ds, n);
    lemma_nesting(n, d as int);
    lemma_nesting(resolve(ds, n)->0, d as int);
    lemma_fits_resolved(ds, toks(n), d as int);
}

// --- Work -----------------------------------------------------------------------------------------

proof fn lemma_lg_times(a: nat)
    ensures
        a >= 1 ==> lg(2 * a) == lg(a) + 1,
        lg(a + 1) <= lg(a) + 1,
    decreases a,
{
    if a >= 1 {
        assert((2 * a) / 2 == a);
        lemma_lg_mono(a + 1, 2 * a);
    }
}

/// All stages together, for `n` bytes of which there are at most `n` characters, whose tokens have the size `s`.
proof fn lemma_work(n: nat, m: nat, s: nat)
    requires
        m <= n,
        s <= stream_room(m as int),
    ensures
        (2 * n + 1) + (3 * m + 2) + (stream_room(m as int) + 300) + 2 * s + pass_room(18, s, s) + pass_room(
            18,
            s,
            s,
        ) + (pass_room(27, s, s) + 40) + 4 * s <= PARSE_WORK_C as nat * (n + 1) * (lg(n) + 1),
        0 <= pass_room(18, s, s),
        0 <= pass_room(27, s, s),
{
    let u = n + 1;
    let l = lg(n) + 1;
    assert(s <= 200 * u);
    assert(lg(s) <= lg(n) + 9) by {
        lemma_lg_times(n);
        lemma_lg_times(u);
        lemma_lg_times(2 * u);
        lemma_lg_times(4 * u);
        lemma_lg_times(8 * u);
        lemma_lg_times(16 * u);
        lemma_lg_times(32 * u);
        lemma_lg_times(64 * u);
        lemma_lg_times(128 * u);
        lemma_lg_mono(s, 256 * u);
    }
    let z = s * (lg(s) + 1);
    assert(z <= 2000 * (u * l)) by (nonlinear_arith)
        requires
            z == s * (lg(s) + 1),
            0 <= s <= 200 * u,
            0 <= lg(s) + 1 <= 10 * l,
    ;
    assert(u <= u * l) by (nonlinear_arith)
        requires
            0 <= u,
            1 <= l,
    ;
    assert(PARSE_WORK_C as nat * u * l == 140_000 * (u * l)) by (nonlinear_arith)
        requires
            PARSE_WORK_C as nat == 140_000,
    ;
}

// --- The parser -----------------------------------------------------------------------------------

/// What the spec chooses, if a text writes the documents `ds` and no others.
proof fn lemma_only(t: Seq<u32>, ds: Seq<Document>)
    requires
        forall|out: Seq<Item>| #[trigger]
            p_l_yaml_stream()(t, 0, t.len() as int, out) <==> out == documents(ds),
    ensures
        writes(t, ds),
        stream_of(t) == ds,
{
    assert(writes(t, ds));
    let es = stream_of(t);
    assert(writes(t, es));
    lemma_documents_inj(es, ds);
}

/// Parses `x` as a YAML 1.2.2 stream, with sequences and mappings nested at most `max_depth` deep. The
/// outcome is the spec's (T5, T6 and T7), within a number of steps in `n log n` of the length of `x` (T4b).
pub fn parse(x: &[u8], max_depth: usize) -> (r: (OutcomeX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        parse_contract(x@, max_depth as nat, r.0, r.1@),
{
    let ghost n = x@.len();
    let (d, Ghost(c0)) = decode_bytes(x);
    proof {
        lemma_work(n, 0, 0);
    }
    let t = match d {
        None => {
            return (OutcomeX::NotYaml(Rule::IllegalByteSequence), Ghost(c0));
        },
        Some(t) => t,
    };
    let ghost m = t@.len();
    let (rows, Ghost(c1)) = rows_of(&t);
    let (r, Ghost(c2)) = read_stream(&t, &rows);
    proof {
        lemma_work(n, m, 0);
    }
    let docs = match r {
        None => {
            proof {
                assert forall|es: Seq<Document>| !writes(t@, es) by {}
            }
            return (OutcomeX::NotYaml(Rule::Stream), Ghost(c0 + c1 + c2));
        },
        Some(docs) => docs,
    };
    let ghost ds = doc_views(docs@);
    let ghost s = docs_size(docs@);
    proof {
        lemma_only(t@, ds);
        lemma_work(n, m, s);
    }
    let (ok, Ghost(c3)) = escapes_pass(&docs);
    if !ok {
        return (OutcomeX::NotYaml(Rule::Escape), Ghost(c0 + c1 + c2 + c3));
    }
    let (ok, Ghost(c4)) = directives_pass(&docs);
    if !ok {
        return (OutcomeX::NotYaml(Rule::Directive), Ghost(c0 + c1 + c2 + c3 + c4));
    }
    // Resolving the tags takes the tokens apart, so the aliases are looked at first and reported after.
    let (known, Ghost(c5)) = aliases_pass(&docs);
    let (r, Ghost(c6)) = tags(docs);
    let docs = match r {
        None => {
            return (OutcomeX::NotYaml(Rule::Tag), Ghost(c0 + c1 + c2 + c3 + c4 + c5 + c6));
        },
        Some(docs) => docs,
    };
    if !known {
        return (OutcomeX::NotYaml(Rule::Alias), Ghost(c0 + c1 + c2 + c3 + c4 + c5 + c6));
    }
    let ghost es = docs@;
    proof {
        assert forall|i: int| 0 <= i < ds.len() implies (depth((#[trigger] ds[i]).root) <= max_depth) == (
        depth(es[i].root@) <= max_depth) by {
            lemma_depth_resolved(ds[i].directives, ds[i].root, max_depth as nat);
        }
    }
    let (r, Ghost(c7)) = documents_of(docs, max_depth);
    let ghost cost = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7;
    match r {
        None => {
            proof {
                let i = choose|i: int| 0 <= i < es.len() && depth((#[trigger] es[i]).root@) > max_depth;
                assert(depth(ds[i].root) > max_depth);
            }
            (OutcomeX::ResourceLimit(Limit::NestingDepth), Ghost(cost))
        },
        Some(xs) => {
            proof {
                assert(tag_views(es) =~= ds.map_values(|d: Document| resolved(d))) by {
                    assert forall|i: int| 0 <= i < ds.len() implies tag_views(es)[i] == resolved(
                        #[trigger] ds[i],
                    ) by {
                        assert(es[i]@.directives == ds[i].directives);
                    }
                }
                assert forall|i: int| 0 <= i < ds.len() implies depth((#[trigger] ds[i]).root)
                    <= max_depth by {
                    assert(depth(es[i].root@) <= max_depth);
                }
            }
            (OutcomeX::Accepted(xs), Ghost(cost))
        },
    }
}

} // verus!
