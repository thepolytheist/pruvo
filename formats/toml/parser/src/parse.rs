//! The entry point, [`parse`], proven to give the spec's outcome for every input within T4b's bound
//! (`theorems`).

use crate::checks::{date_times, escapes};
use crate::eval::{Read, eval};
#[cfg(verus_only)]
use crate::key::*;
#[cfg(verus_only)]
use crate::line::*;
#[cfg(verus_only)]
use crate::names::lemma_lg_mono;
use crate::names::rank;
#[cfg(verus_only)]
use crate::ops::*;
use crate::read::read_doc;
use crate::result::OutcomeX;
use crate::store::Cell;
#[cfg(verus_only)]
use crate::theorems::*;
use pruvo_core::interp::decode::decode;
#[cfg(verus_only)]
use pruvo_toml_spec::document::{Expression, document_text};
#[cfg(verus_only)]
use pruvo_toml_spec::interp::document::lemma_toml_has_document;
#[cfg(verus_only)]
use pruvo_toml_spec::outcome::document_of;
use pruvo_toml_spec::rules::{Limit, Rule};
#[cfg(verus_only)]
use pruvo_toml_spec::syntax::p_toml;
use vstd::prelude::*;

verus! {

/// The document of a text is the one that `doc_at` finds.
proof fn lemma_document(s: Seq<u32>)
    ensures
        p_toml()(s) <==> doc_at(s, 0) is Some,
        doc_at(s, 0) is Some ==> document_of(s) == doc_at(s, 0)->Some_0,
{
    lemma_toml_has_document(s);
    if let Some(es) = doc_at(s, 0) {
        lemma_doc(s, es);
        lemma_doc(s, document_of(s));
    }
    if p_toml()(s) {
        let es = choose|es: Seq<Expression>| #[trigger] document_text(es)(s);
        lemma_doc(s, es);
    }
}

/// Every stage's cost together. `n` is the number of bytes, `m` of characters, `w` how much there is
/// in the names, `k` how many there are, `z` how much there is in the steps, and `u` in their keys.
proof fn lemma_work(n: nat, m: nat, w: nat, k: nat, z: nat, u: nat)
    requires
        m <= n,
        w <= 2 * m,
        k <= w,
        z <= 5 * m + 1,
        u <= w,
    ensures
        (2 * n + 1) + (20 * m + 20) + (4 * z + 2 * u + 1) + (z + 1) + (14 * w * (lg(k) + 1) + 1) + (40 * z + u * (lg(k) + 116) + 30)
            <= PARSE_WORK_C as nat * (n + 1) * (lg(n) + 1),
{
    let l = lg(n) + 1;
    let g = lg(k);
    lemma_lg_mono(k, 2 * n);
    assert(g <= l) by {
        if n > 0 {
            assert((2 * n) / 2 == n);
        }
    }
    assert(14 * w * (g + 1) <= 56 * n * l) by (nonlinear_arith)
        requires
            0 <= w <= 2 * n,
            0 <= g <= l,
            1 <= l,
    ;
    assert(u * (g + 116) <= 2 * n * l + 232 * n) by (nonlinear_arith)
        requires
            0 <= u <= 2 * n,
            0 <= g <= l,
    ;
    assert(n <= n * l) by (nonlinear_arith)
        requires
            0 <= n,
            1 <= l,
    ;
    assert(600 * (n + 1) * l == 600 * (n * l) + 600 * l) by (nonlinear_arith);
    assert(56 * n * l == 56 * (n * l)) by (nonlinear_arith);
    assert(2 * n * l == 2 * (n * l)) by (nonlinear_arith);
}

/// Parses `x` as TOML 1.1.0, with arrays and tables nested at most `max_depth` deep, the document's own
/// table included. The outcome is the spec's (T5, T6 and T7), within a number of steps in
/// `n log n` of the length of `x` (T4b).
pub fn parse(x: &[u8], max_depth: usize) -> (r: (OutcomeX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        parse_contract(x@, max_depth as nat, r.0, r.1@),
{
    let ghost n = x@.len();
    let (d, Ghost(c0)) = decode(x);
    proof {
        lemma_work(n, 0, 0, 0, 0, 0);
    }
    let s = match d {
        None => {
            return (OutcomeX::NotToml(Rule::IllegalByteSequence), Ghost(c0));
        },
        Some(s) => s,
    };
    if !s.is_empty() && s[0] == 0xFEFF {
        return (OutcomeX::NotToml(Rule::ByteOrderMark), Ghost(c0));
    }
    let ghost m = s@.len();
    proof {
        lemma_document(s@);
        lemma_work(n, m, 0, 0, 0, 0);
    }
    let (r, Ghost(c1)) = read_doc(&s);
    let doc = match r {
        None => {
            return (OutcomeX::NotToml(Rule::Text), Ghost(c0 + c1));
        },
        Some(doc) => doc,
    };
    let ghost lines = doc_at(s@, 0)->Some_0;
    let ghost k = doc.names@.len();
    let ghost w = weight(doc.names@, 0, k as int);
    let ghost z = size(doc.ops@, 0, doc.ops@.len() as int);
    let ghost u = used(doc.ops@, doc.names@, doc.ops@.len() as int);
    proof {
        lemma_weight_split(doc.names@, 0, 0, k as int);
        lemma_work(n, m, w, k, z, u);
        assert(0 <= 14 * w * (lg(k) + 1)) by (nonlinear_arith);
        assert(0 <= u * (lg(k) + 116)) by (nonlinear_arith);
    }
    let (ok, Ghost(c2)) = escapes(&doc.ops, &doc.names, Ghost(lines));
    if !ok {
        return (OutcomeX::NotToml(Rule::Escape), Ghost(c0 + c1 + c2));
    }
    let (ok, Ghost(c3)) = date_times(&doc.ops, Ghost(doc.names@), Ghost(lines));
    if !ok {
        return (OutcomeX::NotToml(Rule::DateTime), Ghost(c0 + c1 + c2 + c3));
    }
    let (ranks, Ghost(c4)) = rank(&doc.names);
    let (r, Ghost(c5)) = eval(doc.ops, &doc.names, &ranks, max_depth, Ghost(lines));
    let o = match r {
        Read::Bad(rule) => OutcomeX::NotToml(rule),
        Read::Value(Cell::Deep) => OutcomeX::ResourceLimit(Limit::NestingDepth),
        Read::Value(Cell::Good(v, _)) => OutcomeX::Accepted(v),
    };
    (o, Ghost(c0 + c1 + c2 + c3 + c4 + c5))
}

} // verus!
