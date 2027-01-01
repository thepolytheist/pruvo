//! Checks basic validity: UTF-8 and duplicate keys. Every two keys of a map are compared.

// The termination measures need the `Vec` itself, which is part of its item.
#![allow(clippy::ptr_arg)]

#[cfg(verus_only)]
use crate::float::*;
use crate::interp::float::*;
#[cfg(verus_only)]
use crate::interp::lists::*;
use crate::interp::result::*;
#[cfg(verus_only)]
use crate::item::*;
use crate::rules::Rule;
#[cfg(verus_only)]
use crate::valid::*;
use pruvo_core::interp::decode::decode;
#[cfg(verus_only)]
use pruvo_core::utf8::utf8_decode;
use vstd::prelude::*;

verus! {

// --- Text -------------------------------------------------------------------------------------------

#[verifier::loop_isolation(false)]
fn text_valid_x(s: &StrX) -> (r: bool)
    ensures
        r == text_valid(str_view(*s)),
{
    match s {
        StrX::Definite(c) => decode(c.data.as_slice()).0.is_some(),
        StrX::Indefinite(cs) => {
            let ghost spec = chunk_views(cs@);
            let mut i = 0;
            while i < cs.len()
                invariant
                    i <= cs@.len(),
                    spec == chunk_views(cs@),
                    forall|k: int| 0 <= k < i ==> utf8_decode((#[trigger] spec[k]).data).1,
                decreases cs@.len() - i,
            {
                assert(spec[i as int].data == cs@[i as int].data@);
                if decode(cs[i].data.as_slice()).0.is_none() {
                    return false;
                }
                i += 1;
            }
            true
        },
    }
}

fn texts_valid_x(t: &ItemX) -> (r: bool)
    ensures
        r == texts_valid(view(*t)),
    decreases t,
{
    match t {
        ItemX::Text(s) => text_valid_x(s),
        ItemX::Array(_, ts) | ItemX::Map(_, ts) => all_texts_valid_x(ts),
        ItemX::Tag(_, _, content) => texts_valid_x(content),
        _ => true,
    }
}

#[verifier::loop_isolation(false)]
fn all_texts_valid_x(ts: &Vec<ItemX>) -> (r: bool)
    ensures
        r == all_texts_valid(views(ts@)),
    decreases ts,
{
    proof {
        lemma_views(ts@);
        lemma_all_texts_valid_iff(views(ts@));
    }
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts@.len() == views(ts@).len(),
            forall|k: int| 0 <= k < ts@.len() ==> #[trigger] views(ts@)[k] == view(ts@[k]),
            forall|k: int| 0 <= k < i ==> texts_valid(#[trigger] views(ts@)[k]),
        decreases ts@.len() - i,
    {
        assert(views(ts@)[i as int] == view(ts@[i as int]));
        if !texts_valid_x(&ts[i]) {
            return false;
        }
        i += 1;
    }
    true
}

// --- Equal keys -------------------------------------------------------------------------------------

/// How keys compare floating-point numbers.
pub open spec fn key_floats() -> SameFloat {
    |m: u64, n: u64| same_number(m, n)
}

#[verifier::loop_isolation(false)]
fn same_bytes(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// The chunks joined.
#[verifier::loop_isolation(false)]
fn content_x(s: &StrX) -> (r: Vec<u8>)
    ensures
        r@ == content(str_view(*s)),
{
    let mut out: Vec<u8> = Vec::new();
    match s {
        StrX::Definite(c) => {
            append(&mut out, &c.data);
            assert(out@ =~= c.data@);
        },
        StrX::Indefinite(cs) => {
            let ghost spec = chunk_views(cs@);
            let mut i = 0;
            assert(out@ + joined(spec.skip(0)) =~= joined(spec)) by {
                assert(spec.skip(0) =~= spec);
            }
            while i < cs.len()
                invariant
                    i <= cs@.len(),
                    spec == chunk_views(cs@),
                    out@ + joined(spec.skip(i as int)) == joined(spec),
                decreases cs@.len() - i,
            {
                let ghost rest = spec.skip(i as int);
                let ghost before = out@;
                append(&mut out, &cs[i].data);
                proof {
                    assert(rest.drop_first() =~= spec.skip(i + 1));
                    assert(rest[0].data == cs@[i as int].data@);
                    assert(before + (rest[0].data + joined(spec.skip(i + 1))) =~= out@ + joined(spec.skip(i + 1)));
                }
                i += 1;
            }
            assert(out@ + joined(spec.skip(i as int)) =~= out@);
        },
    }
    out
}

/// Adds `more` at the end.
#[verifier::loop_isolation(false)]
pub fn append(out: &mut Vec<u8>, more: &Vec<u8>)
    ensures
        final(out)@ == old(out)@ + more@,
{
    let mut i = 0;
    let ghost before = out@;
    while i < more.len()
        invariant
            i <= more@.len(),
            out@ =~= before + more@.take(i as int),
        decreases more@.len() - i,
    {
        out.push(more[i]);
        i += 1;
    }
    assert(more@.take(i as int) =~= more@);
}

/// `float_bits`.
pub fn float_bits_x(t: &ItemX) -> (r: Option<u64>)
    ensures
        r == float_bits(view(*t)),
{
    match t {
        ItemX::Half(f) => Some(widen_half_x(*f)),
        ItemX::Single(f) => Some(widen_single_x(*f)),
        ItemX::Double(f) => Some(*f),
        _ => None,
    }
}

fn same_x(a: &ItemX, b: &ItemX) -> (r: bool)
    ensures
        r == same(view(*a), view(*b), key_floats()),
    decreases a, 0nat,
{
    match (a, b) {
        (ItemX::Unsigned(_, m), ItemX::Unsigned(_, n)) => *m == *n,
        (ItemX::Negative(_, m), ItemX::Negative(_, n)) => *m == *n,
        (ItemX::Bytes(s), ItemX::Bytes(t)) => same_bytes(&content_x(s), &content_x(t)),
        (ItemX::Text(s), ItemX::Text(t)) => same_bytes(&content_x(s), &content_x(t)),
        (ItemX::Array(_, xs), ItemX::Array(_, ys)) => same_all_x(xs, ys),
        (ItemX::Map(_, xs), ItemX::Map(_, ys)) => {
            within_x(xs, ys) && covered_x(xs, ys)
        },
        (ItemX::Tag(_, m, x), ItemX::Tag(_, n, y)) => *m == *n && same_x(x, y),
        (ItemX::Simple(m), ItemX::Simple(n)) => *m == *n,
        _ => match (float_bits_x(a), float_bits_x(b)) {
            (Some(m), Some(n)) => m == n || ((m == 0 || m == 0x8000_0000_0000_0000) && (n == 0 || n
                == 0x8000_0000_0000_0000)),
            _ => false,
        },
    }
}

#[verifier::loop_isolation(false)]
fn same_all_x(xs: &Vec<ItemX>, ys: &Vec<ItemX>) -> (r: bool)
    ensures
        r == same_all(views(xs@), views(ys@), key_floats()),
    decreases xs, 1nat,
{
    proof {
        lemma_views(xs@);
        lemma_views(ys@);
        lemma_same_all_iff(views(xs@), views(ys@), key_floats());
    }
    if xs.len() != ys.len() {
        return false;
    }
    let mut i = 0;
    while i < xs.len()
        invariant
            i <= xs@.len() == ys@.len(),
            views(xs@).len() == xs@.len(),
            forall|k: int| 0 <= k < xs@.len() ==> #[trigger] views(xs@)[k] == view(xs@[k]),
            forall|k: int| 0 <= k < ys@.len() ==> #[trigger] views(ys@)[k] == view(ys@[k]),
            forall|k: int| 0 <= k < i ==> same(#[trigger] views(xs@)[k], views(ys@)[k], key_floats()),
        decreases xs@.len() - i,
    {
        assert(views(xs@)[i as int] == view(xs@[i as int]));
        if !same_x(&xs[i], &ys[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Pair `i` of `xs` equals pair `k` of `ys`.
fn same_pair_x(xs: &Vec<ItemX>, i: usize, ys: &Vec<ItemX>, k: usize) -> (r: bool)
    requires
        2 * i + 1 < xs@.len(),
        2 * k + 1 < ys@.len(),
    ensures
        r == same_pair(views(xs@), i as int, views(ys@), k as int, key_floats()),
    decreases xs, 1nat,
{
    proof {
        lemma_views(xs@);
        lemma_views(ys@);
    }
    let _lengths = (xs.len(), ys.len());
    same_x(&xs[2 * i], &ys[2 * k]) && same_x(&xs[2 * i + 1], &ys[2 * k + 1])
}

/// `pairs_within`.
#[verifier::loop_isolation(false)]
fn within_x(xs: &Vec<ItemX>, ys: &Vec<ItemX>) -> (r: bool)
    ensures
        r == pairs_within(views(xs@), views(ys@), key_floats()),
    decreases xs, 2nat,
{
    proof {
        lemma_views(xs@);
        lemma_views(ys@);
        lemma_pairs_within_iff(views(xs@), views(ys@), key_floats());
    }
    let (n, m) = (xs.len() / 2, ys.len() / 2);
    let mut i = 0;
    while i < n
        invariant
            i <= n == xs@.len() / 2,
            m == ys@.len() / 2,
            views(xs@).len() == xs@.len(),
            views(ys@).len() == ys@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] has_pair(views(xs@), j, views(ys@), key_floats()),
        decreases n - i,
    {
        let mut k = 0;
        let mut found = false;
        while k < m && !found
            invariant
                i < n,
                k <= m,
                found ==> has_pair(views(xs@), i as int, views(ys@), key_floats()),
                !found ==> forall|j: int|
                    0 <= j < k ==> !#[trigger] same_pair(views(xs@), i as int, views(ys@), j, key_floats()),
            decreases m - k,
        {
            if same_pair_x(xs, i, ys, k) {
                assert(is_pair(views(ys@), k as int));
                found = true;
            }
            k += 1;
        }
        if !found {
            assert(is_pair(views(xs@), i as int));
            assert(!has_pair(views(xs@), i as int, views(ys@), key_floats()));
            return false;
        }
        i += 1;
    }
    true
}

/// `pairs_covered`.
#[verifier::loop_isolation(false)]
fn covered_x(xs: &Vec<ItemX>, ys: &Vec<ItemX>) -> (r: bool)
    ensures
        r == pairs_covered(views(xs@), views(ys@), key_floats()),
    decreases xs, 2nat,
{
    proof {
        lemma_views(xs@);
        lemma_views(ys@);
        lemma_pairs_covered_iff(views(xs@), views(ys@), key_floats());
    }
    let (n, m) = (xs.len() / 2, ys.len() / 2);
    let mut k = 0;
    while k < m
        invariant
            n == xs@.len() / 2,
            k <= m == ys@.len() / 2,
            views(xs@).len() == xs@.len(),
            views(ys@).len() == ys@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] covers_pair(views(xs@), views(ys@), j, key_floats()),
        decreases m - k,
    {
        let mut i = 0;
        let mut found = false;
        while i < n && !found
            invariant
                i <= n,
                k < m,
                found ==> covers_pair(views(xs@), views(ys@), k as int, key_floats()),
                !found ==> forall|j: int|
                    0 <= j < i ==> !#[trigger] same_pair(views(xs@), j, views(ys@), k as int, key_floats()),
            decreases n - i,
        {
            if same_pair_x(xs, i, ys, k) {
                assert(is_pair(views(xs@), i as int));
                found = true;
            }
            i += 1;
        }
        if !found {
            assert(is_pair(views(ys@), k as int));
            assert(!covers_pair(views(xs@), views(ys@), k as int, key_floats()));
            return false;
        }
        k += 1;
    }
    true
}

#[verifier::loop_isolation(false)]
fn keys_distinct_x(ts: &Vec<ItemX>) -> (r: bool)
    ensures
        r == keys_distinct(views(ts@)),
{
    proof {
        lemma_views(ts@);
    }
    // The keys are at 0, 2, 4, ...
    let n = ts.len() / 2 + ts.len() % 2;
    let mut j = 0;
    while j < n
        invariant
            j <= n,
            2 * n == ts@.len() + ts@.len() % 2,
            views(ts@).len() == ts@.len(),
            forall|k: int| 0 <= k < ts@.len() ==> #[trigger] views(ts@)[k] == view(ts@[k]),
            forall|a: int, b: int|
                0 <= a < b < j ==> !same_key(#[trigger] views(ts@)[2 * a], #[trigger] views(ts@)[2 * b]),
        decreases n - j,
    {
        let mut i = 0;
        while i < j
            invariant
                i <= j < n,
                2 * n == ts@.len() + ts@.len() % 2,
                views(ts@).len() == ts@.len(),
                forall|k: int| 0 <= k < ts@.len() ==> #[trigger] views(ts@)[k] == view(ts@[k]),
                forall|a: int| 0 <= a < i ==> !same_key(#[trigger] views(ts@)[2 * a], views(ts@)[2 * j]),
            decreases j - i,
        {
            let _length = ts.len();
            assert(same_key(views(ts@)[2 * i], views(ts@)[2 * j]) == same(
                view(ts@[2 * i]),
                view(ts@[2 * j]),
                key_floats(),
            ));
            if same_x(&ts[2 * i], &ts[2 * j]) {
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    true
}

fn maps_valid_x(t: &ItemX) -> (r: bool)
    ensures
        r == maps_valid(view(*t)),
    decreases t,
{
    match t {
        ItemX::Array(_, ts) => all_maps_valid_x(ts),
        ItemX::Map(_, ts) => keys_distinct_x(ts) && all_maps_valid_x(ts),
        ItemX::Tag(_, _, content) => maps_valid_x(content),
        _ => true,
    }
}

#[verifier::loop_isolation(false)]
fn all_maps_valid_x(ts: &Vec<ItemX>) -> (r: bool)
    ensures
        r == all_maps_valid(views(ts@)),
    decreases ts,
{
    proof {
        lemma_views(ts@);
        lemma_all_maps_valid_iff(views(ts@));
    }
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts@.len() == views(ts@).len(),
            forall|k: int| 0 <= k < ts@.len() ==> #[trigger] views(ts@)[k] == view(ts@[k]),
            forall|k: int| 0 <= k < i ==> maps_valid(#[trigger] views(ts@)[k]),
        decreases ts@.len() - i,
    {
        assert(views(ts@)[i as int] == view(ts@[i as int]));
        if !maps_valid_x(&ts[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `invalid`.
pub fn invalid_x(t: &ItemX) -> (r: Option<Rule>)
    ensures
        r == invalid(view(*t)),
{
    if !texts_valid_x(t) {
        Some(Rule::Utf8)
    } else if !maps_valid_x(t) {
        Some(Rule::DuplicateKey)
    } else {
        None
    }
}

} // verus!
