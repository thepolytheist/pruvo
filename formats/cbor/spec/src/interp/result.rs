//! What the checker returns, and the spec item that each result stands for.

use crate::item::*;
#[cfg(verus_only)]
use crate::outcome::Outcome;
use crate::rules::{Limit, Rule};
use vstd::prelude::*;

verus! {

/// A [`Chunk`].
pub struct ChunkX {
    pub width: Width,
    pub data: Vec<u8>,
}

/// A [`Str`].
pub enum StrX {
    Definite(ChunkX),
    Indefinite(Vec<ChunkX>),
}

/// An [`Item`]. Dropping one recurses as deep as the item nests, which is at most the depth limit it was
/// checked with.
pub enum ItemX {
    Unsigned(Width, u64),
    Negative(Width, u64),
    Bytes(StrX),
    Text(StrX),
    Array(Length, Vec<ItemX>),
    Map(Length, Vec<ItemX>),
    Tag(Width, u64, Box<ItemX>),
    Simple(u8),
    Half(u16),
    Single(u32),
    Double(u64),
}

/// An [`Outcome`].
pub enum OutcomeX {
    Accepted(ItemX),
    Rejected(Rule),
    ResourceLimit(Limit),
}

pub open spec fn chunk_view(c: ChunkX) -> Chunk {
    Chunk { width: c.width, data: c.data@ }
}

pub open spec fn chunk_views(cs: Seq<ChunkX>) -> Seq<Chunk> {
    Seq::new(cs.len(), |i: int| chunk_view(cs[i]))
}

pub open spec fn str_view(s: StrX) -> Str {
    match s {
        StrX::Definite(c) => Str::Definite(chunk_view(c)),
        StrX::Indefinite(cs) => Str::Indefinite(chunk_views(cs@)),
    }
}

/// The spec item `t` stands for.
pub open spec fn view(t: ItemX) -> Item
    decreases t,
{
    match t {
        ItemX::Unsigned(w, n) => Item::Unsigned(w, n),
        ItemX::Negative(w, n) => Item::Negative(w, n),
        ItemX::Bytes(s) => Item::Bytes(str_view(s)),
        ItemX::Text(s) => Item::Text(str_view(s)),
        ItemX::Array(l, ts) => Item::Array(l, views(ts@)),
        ItemX::Map(l, ts) => Item::Map(l, views(ts@)),
        ItemX::Tag(w, n, content) => Item::Tag(w, n, Box::new(view(*content))),
        ItemX::Simple(v) => Item::Simple(v),
        ItemX::Half(f) => Item::Half(f),
        ItemX::Single(f) => Item::Single(f),
        ItemX::Double(f) => Item::Double(f),
    }
}

/// The spec items of `ts`, in order.
pub open spec fn views(ts: Seq<ItemX>) -> Seq<Item>
    decreases ts,
{
    if ts.len() == 0 {
        Seq::empty()
    } else {
        seq![view(ts[0])] + views(ts.drop_first())
    }
}

/// The spec outcome `r` stands for.
pub open spec fn outcome_view(r: OutcomeX) -> Outcome {
    match r {
        OutcomeX::Accepted(t) => Outcome::Accepted(view(t)),
        OutcomeX::Rejected(rule) => Outcome::Rejected(rule),
        OutcomeX::ResourceLimit(l) => Outcome::ResourceLimit(l),
    }
}

/// `views` is `view` of every item.
pub proof fn lemma_views(ts: Seq<ItemX>)
    ensures
        views(ts).len() == ts.len(),
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] views(ts)[i] == view(ts[i]),
    decreases ts.len(),
{
    if ts.len() > 0 {
        lemma_views(ts.drop_first());
        assert forall|i: int| 0 <= i < ts.len() implies #[trigger] views(ts)[i] == view(ts[i]) by {
            if i > 0 {
                assert(views(ts)[i] == views(ts.drop_first())[i - 1]);
            }
        }
    }
}

} // verus!
