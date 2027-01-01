//! Checks the core deterministic encoding requirements.

// The termination measures need the `Vec` itself, which is part of its item.
#![allow(clippy::ptr_arg)]

#[cfg(verus_only)]
use crate::deterministic::*;
use crate::interp::float::*;
#[cfg(verus_only)]
use crate::interp::lists::*;
use crate::interp::result::*;
use crate::interp::valid::append;
use crate::item::*;
use crate::rules::Rule;
use vstd::prelude::*;

verus! {

// --- Arguments --------------------------------------------------------------------------------------

fn shortest_x(w: Width, n: u64) -> (r: bool)
    ensures
        r == shortest(w, n as nat),
{
    match w {
        Width::Direct => true,
        Width::One => n >= 24,
        Width::Two => n >= 0x100,
        Width::Four => n >= 0x1_0000,
        Width::Eight => n >= 0x1_0000_0000,
    }
}

fn length_shortest_x(l: Length, n: usize) -> (r: bool)
    ensures
        r == match l {
            Length::Definite(w) => shortest(w, n as nat),
            Length::Indefinite => true,
        },
{
    match l {
        Length::Definite(w) => shortest_x(w, n as u64),
        Length::Indefinite => true,
    }
}

#[verifier::loop_isolation(false)]
fn str_shortest_x(s: &StrX) -> (r: bool)
    ensures
        r == str_shortest(str_view(*s)),
{
    match s {
        StrX::Definite(c) => shortest_x(c.width, c.data.len() as u64),
        StrX::Indefinite(cs) => {
            let ghost spec = chunk_views(cs@);
            let mut i = 0;
            while i < cs.len()
                invariant
                    i <= cs@.len(),
                    spec == chunk_views(cs@),
                    forall|k: int| 0 <= k < i ==> shortest((#[trigger] spec[k]).width, spec[k].data.len()),
                decreases cs@.len() - i,
            {
                assert(spec[i as int] == chunk_view(cs@[i as int]));
                if !shortest_x(cs[i].width, cs[i].data.len() as u64) {
                    return false;
                }
                i += 1;
            }
            true
        },
    }
}

fn arguments_shortest_x(t: &ItemX) -> (r: bool)
    ensures
        r == arguments_shortest(view(*t)),
    decreases t,
{
    match t {
        ItemX::Unsigned(w, n) => shortest_x(*w, *n),
        ItemX::Negative(w, n) => shortest_x(*w, *n),
        ItemX::Bytes(s) => str_shortest_x(s),
        ItemX::Text(s) => str_shortest_x(s),
        ItemX::Array(l, ts) => {
            proof {
                lemma_views(ts@);
            }
            length_shortest_x(*l, ts.len()) && all_arguments_shortest_x(ts)
        },
        ItemX::Map(l, ts) => {
            proof {
                lemma_views(ts@);
            }
            length_shortest_x(*l, ts.len() / 2) && all_arguments_shortest_x(ts)
        },
        ItemX::Tag(w, n, content) => shortest_x(*w, *n) && arguments_shortest_x(content),
        _ => true,
    }
}

#[verifier::loop_isolation(false)]
fn all_arguments_shortest_x(ts: &Vec<ItemX>) -> (r: bool)
    ensures
        r == all_arguments_shortest(views(ts@)),
    decreases ts,
{
    proof {
        lemma_views(ts@);
        lemma_all_arguments_shortest_iff(views(ts@));
    }
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts@.len() == views(ts@).len(),
            forall|k: int| 0 <= k < ts@.len() ==> #[trigger] views(ts@)[k] == view(ts@[k]),
            forall|k: int| 0 <= k < i ==> arguments_shortest(#[trigger] views(ts@)[k]),
        decreases ts@.len() - i,
    {
        assert(views(ts@)[i as int] == view(ts@[i as int]));
        if !arguments_shortest_x(&ts[i]) {
            return false;
        }
        i += 1;
    }
    true
}

// --- Floating-point numbers and lengths -------------------------------------------------------------

fn floats_shortest_x(t: &ItemX) -> (r: bool)
    ensures
        r == floats_shortest(view(*t)),
    decreases t,
{
    match t {
        ItemX::Single(f) => !has_half_x(widen_single_x(*f)),
        ItemX::Double(f) => !has_half_x(*f) && !has_single_x(*f),
        ItemX::Array(_, ts) | ItemX::Map(_, ts) => all_floats_shortest_x(ts),
        ItemX::Tag(_, _, content) => floats_shortest_x(content),
        _ => true,
    }
}

#[verifier::loop_isolation(false)]
fn all_floats_shortest_x(ts: &Vec<ItemX>) -> (r: bool)
    ensures
        r == all_floats_shortest(views(ts@)),
    decreases ts,
{
    proof {
        lemma_views(ts@);
        lemma_all_floats_shortest_iff(views(ts@));
    }
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts@.len() == views(ts@).len(),
            forall|k: int| 0 <= k < ts@.len() ==> #[trigger] views(ts@)[k] == view(ts@[k]),
            forall|k: int| 0 <= k < i ==> floats_shortest(#[trigger] views(ts@)[k]),
        decreases ts@.len() - i,
    {
        assert(views(ts@)[i as int] == view(ts@[i as int]));
        if !floats_shortest_x(&ts[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn lengths_definite_x(t: &ItemX) -> (r: bool)
    ensures
        r == lengths_definite(view(*t)),
    decreases t,
{
    match t {
        ItemX::Bytes(StrX::Indefinite(_)) | ItemX::Text(StrX::Indefinite(_)) => false,
        ItemX::Array(Length::Indefinite, _) | ItemX::Map(Length::Indefinite, _) => false,
        ItemX::Array(Length::Definite(_), ts) | ItemX::Map(Length::Definite(_), ts) => all_lengths_definite_x(ts),
        ItemX::Tag(_, _, content) => lengths_definite_x(content),
        _ => true,
    }
}

#[verifier::loop_isolation(false)]
fn all_lengths_definite_x(ts: &Vec<ItemX>) -> (r: bool)
    ensures
        r == all_lengths_definite(views(ts@)),
    decreases ts,
{
    proof {
        lemma_views(ts@);
        lemma_all_lengths_definite_iff(views(ts@));
    }
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts@.len() == views(ts@).len(),
            forall|k: int| 0 <= k < ts@.len() ==> #[trigger] views(ts@)[k] == view(ts@[k]),
            forall|k: int| 0 <= k < i ==> lengths_definite(#[trigger] views(ts@)[k]),
        decreases ts@.len() - i,
    {
        assert(views(ts@)[i as int] == view(ts@[i as int]));
        if !lengths_definite_x(&ts[i]) {
            return false;
        }
        i += 1;
    }
    true
}

// --- Writing keys -----------------------------------------------------------------------------------

fn write_big_endian(out: &mut Vec<u8>, n: u64, k: usize)
    ensures
        final(out)@ == old(out)@ + big_endian(n as nat, k as nat),
    decreases k,
{
    let ghost before = out@;
    if k > 0 {
        write_big_endian(out, n / 256, k - 1);
        out.push((n % 256) as u8);
    }
    assert(out@ =~= before + big_endian(n as nat, k as nat));
}

fn write_head(out: &mut Vec<u8>, m: u8, w: Width, n: u64)
    requires
        m < 8,
        fits(w, n as nat),
    ensures
        final(out)@ == old(out)@ + head(m as int, w, n as nat),
{
    let ghost before = out@;
    let (ai, k) = match w {
        Width::Direct => (n as u8, 0),
        Width::One => (24, 1),
        Width::Two => (25, 2),
        Width::Four => (26, 4),
        Width::Eight => (27, 8),
    };
    out.push(m * 32 + ai);
    write_big_endian(out, n, k);
    assert(out@ =~= before + head(m as int, w, n as nat));
}

fn write_indefinite_head(out: &mut Vec<u8>, m: u8)
    requires
        m < 8,
    ensures
        final(out)@ == old(out)@ + indefinite_head(m as int),
{
    let ghost before = out@;
    out.push(m * 32 + 31);
    assert(out@ =~= before + indefinite_head(m as int));
}

fn write_chunk_x(out: &mut Vec<u8>, m: u8, c: &ChunkX)
    requires
        m < 8,
        chunk_ok(chunk_view(*c)),
    ensures
        final(out)@ == old(out)@ + write_chunk(m as int, chunk_view(*c)),
{
    let ghost before = out@;
    write_head(out, m, c.width, c.data.len() as u64);
    append(out, &c.data);
    assert(out@ =~= before + write_chunk(m as int, chunk_view(*c)));
}

#[verifier::loop_isolation(false)]
fn write_str_x(out: &mut Vec<u8>, m: u8, s: &StrX)
    requires
        m < 8,
        str_ok(str_view(*s)),
    ensures
        final(out)@ == old(out)@ + write_str(m as int, str_view(*s)),
{
    match s {
        StrX::Definite(c) => write_chunk_x(out, m, c),
        StrX::Indefinite(cs) => {
            let ghost spec = chunk_views(cs@);
            let ghost before = out@;
            assert(str_ok(Str::Indefinite(spec)));
            assert forall|k: int| 0 <= k < spec.len() implies chunk_ok(#[trigger] spec[k]) by {}
            write_indefinite_head(out, m);
            let ghost start = out@;
            let mut i = 0;
            proof {
                assert(spec.skip(0) =~= spec);
            }
            while i < cs.len()
                invariant
                    m < 8,
                    i <= cs@.len(),
                    spec == chunk_views(cs@),
                    forall|k: int| 0 <= k < spec.len() ==> chunk_ok(#[trigger] spec[k]),
                    out@ + write_chunks(m as int, spec.skip(i as int)) =~= start + write_chunks(m as int, spec),
                decreases cs@.len() - i,
            {
                let ghost rest = spec.skip(i as int);
                proof {
                    assert(rest.drop_first() =~= spec.skip(i + 1));
                    assert(rest[0] == spec[i as int]);
                    assert(spec[i as int] == chunk_view(cs@[i as int]));
                }
                write_chunk_x(out, m, &cs[i]);
                i += 1;
            }
            out.push(0xFF);
            assert(out@ =~= before + write_str(m as int, str_view(*s)));
        },
    }
}

fn write_x(out: &mut Vec<u8>, t: &ItemX)
    requires
        item_ok(view(*t)),
    ensures
        final(out)@ == old(out)@ + write(view(*t)),
    decreases t,
{
    let ghost before = out@;
    match t {
        ItemX::Unsigned(w, n) => write_head(out, 0, *w, *n),
        ItemX::Negative(w, n) => write_head(out, 1, *w, *n),
        ItemX::Bytes(s) => write_str_x(out, 2, s),
        ItemX::Text(s) => write_str_x(out, 3, s),
        ItemX::Array(l, ts) => {
            proof {
                lemma_views(ts@);
            }
            write_list(out, 4, *l, ts.len() as u64, ts);
        },
        ItemX::Map(l, ts) => {
            proof {
                lemma_views(ts@);
            }
            write_list(out, 5, *l, (ts.len() / 2) as u64, ts);
        },
        ItemX::Tag(w, n, content) => {
            write_head(out, 6, *w, *n);
            write_x(out, content);
        },
        ItemX::Simple(v) => if *v < 24 {
            write_head(out, 7, Width::Direct, *v as u64)
        } else {
            write_head(out, 7, Width::One, *v as u64)
        },
        ItemX::Half(f) => write_head(out, 7, Width::Two, *f as u64),
        ItemX::Single(f) => write_head(out, 7, Width::Four, *f as u64),
        ItemX::Double(f) => write_head(out, 7, Width::Eight, *f),
    }
    assert(out@ =~= before + write(view(*t)));
}

/// An array or a map, with the argument `n` if its length is definite.
#[verifier::loop_isolation(false)]
fn write_list(out: &mut Vec<u8>, m: u8, l: Length, n: u64, ts: &Vec<ItemX>)
    requires
        m < 8,
        all_ok(views(ts@)),
        l matches Length::Definite(w) ==> fits(w, n as nat),
    ensures
        final(out)@ == old(out)@ + match l {
            Length::Definite(w) => head(m as int, w, n as nat) + write_all(views(ts@)),
            Length::Indefinite => indefinite_head(m as int) + write_all(views(ts@)) + break_code(),
        },
    decreases ts,
{
    let ghost before = out@;
    let ghost spec = views(ts@);
    match l {
        Length::Definite(w) => write_head(out, m, w, n),
        Length::Indefinite => write_indefinite_head(out, m),
    }
    let ghost start = out@;
    proof {
        lemma_views(ts@);
        lemma_all_ok_iff(spec);
        assert(spec.skip(0) =~= spec);
    }
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts@.len() == spec.len(),
            forall|k: int| 0 <= k < ts@.len() ==> #[trigger] spec[k] == view(ts@[k]),
            forall|k: int| 0 <= k < spec.len() ==> item_ok(#[trigger] spec[k]),
            out@ + write_all(spec.skip(i as int)) =~= start + write_all(spec),
        decreases ts@.len() - i,
    {
        let ghost rest = spec.skip(i as int);
        proof {
            assert(rest.drop_first() =~= spec.skip(i + 1));
            assert(rest[0] == spec[i as int]);
        }
        write_x(out, &ts[i]);
        i += 1;
    }
    if let Length::Indefinite = l {
        out.push(0xFF);
    }
    assert(write_all(spec.skip(i as int)) =~= Seq::empty());
    assert(out@ =~= before + match l {
        Length::Definite(w) => head(m as int, w, n as nat) + write_all(spec),
        Length::Indefinite => indefinite_head(m as int) + write_all(spec) + break_code(),
    });
}

// --- The order of keys ------------------------------------------------------------------------------

#[verifier::loop_isolation(false)]
fn bytes_before_x(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures
        r == bytes_before(a@, b@),
{
    let mut i = 0;
    proof {
        assert(a@.skip(0) =~= a@ && b@.skip(0) =~= b@);
    }
    while i < a.len() && i < b.len()
        invariant
            i <= a@.len(),
            i <= b@.len(),
            bytes_before(a@, b@) == bytes_before(a@.skip(i as int), b@.skip(i as int)),
        decreases a@.len() - i,
    {
        let ghost (c, d) = (a@.skip(i as int), b@.skip(i as int));
        assert(c[0] == a@[i as int] && d[0] == b@[i as int]);
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        assert(c.drop_first() =~= a@.skip(i + 1) && d.drop_first() =~= b@.skip(i + 1));
        i += 1;
    }
    i < b.len()
}

#[verifier::loop_isolation(false)]
fn keys_sorted_x(ts: &Vec<ItemX>) -> (r: bool)
    requires
        all_ok(views(ts@)),
    ensures
        r == keys_sorted(views(ts@)),
{
    let ghost spec = views(ts@);
    proof {
        lemma_views(ts@);
        lemma_all_ok_iff(spec);
    }
    if ts.is_empty() {
        return true;
    }
    let n = (ts.len() - 1) / 2;
    let mut last: Vec<u8> = Vec::new();
    write_x(&mut last, &ts[0]);
    assert(last@ =~= write(spec[0]));
    let mut i = 0;
    while i < n
        invariant
            i <= n == (ts@.len() - 1) / 2,
            ts@.len() > 0,
            spec.len() == ts@.len(),
            forall|k: int| 0 <= k < ts@.len() ==> #[trigger] spec[k] == view(ts@[k]),
            forall|k: int| 0 <= k < spec.len() ==> item_ok(#[trigger] spec[k]),
            last@ == write(spec[2 * i]),
            forall|k: int| 0 <= k < i ==> bytes_before(write(#[trigger] spec[2 * k]), write(spec[2 * k + 2])),
        decreases n - i,
    {
        let _length = ts.len();
        let mut next: Vec<u8> = Vec::new();
        assert(spec[2 * i + 2] == view(ts@[2 * i + 2]));
        write_x(&mut next, &ts[2 * i + 2]);
        assert(next@ =~= write(spec[2 * i + 2]));
        if !bytes_before_x(&last, &next) {
            return false;
        }
        last = next;
        i += 1;
    }
    true
}

fn maps_sorted_x(t: &ItemX) -> (r: bool)
    requires
        item_ok(view(*t)),
    ensures
        r == maps_sorted(view(*t)),
    decreases t,
{
    match t {
        ItemX::Array(_, ts) => all_maps_sorted_x(ts),
        ItemX::Map(_, ts) => keys_sorted_x(ts) && all_maps_sorted_x(ts),
        ItemX::Tag(_, _, content) => maps_sorted_x(content),
        _ => true,
    }
}

#[verifier::loop_isolation(false)]
fn all_maps_sorted_x(ts: &Vec<ItemX>) -> (r: bool)
    requires
        all_ok(views(ts@)),
    ensures
        r == all_maps_sorted(views(ts@)),
    decreases ts,
{
    proof {
        lemma_views(ts@);
        lemma_all_ok_iff(views(ts@));
        lemma_all_maps_sorted_iff(views(ts@));
    }
    let mut i = 0;
    while i < ts.len()
        invariant
            i <= ts@.len() == views(ts@).len(),
            forall|k: int| 0 <= k < ts@.len() ==> #[trigger] views(ts@)[k] == view(ts@[k]),
            forall|k: int| 0 <= k < ts@.len() ==> item_ok(#[trigger] views(ts@)[k]),
            forall|k: int| 0 <= k < i ==> maps_sorted(#[trigger] views(ts@)[k]),
        decreases ts@.len() - i,
    {
        assert(views(ts@)[i as int] == view(ts@[i as int]));
        if !maps_sorted_x(&ts[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `not_deterministic`.
pub fn not_deterministic_x(t: &ItemX) -> (r: Option<Rule>)
    requires
        item_ok(view(*t)),
    ensures
        r == not_deterministic(view(*t)),
{
    if !arguments_shortest_x(t) {
        Some(Rule::DetArgument)
    } else if !floats_shortest_x(t) {
        Some(Rule::DetFloat)
    } else if !lengths_definite_x(t) {
        Some(Rule::DetLength)
    } else if !maps_sorted_x(t) {
        Some(Rule::DetKeyOrder)
    } else {
        None
    }
}

} // verus!
