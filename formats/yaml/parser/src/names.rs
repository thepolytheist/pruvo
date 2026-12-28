//! Reading names, tags, properties and directives.

#[cfg(verus_only)]
use crate::blank::*;
use crate::chars::*;
#[cfg(verus_only)]
use crate::directive::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::props::*;
use crate::result::DirectiveX;
#[cfg(verus_only)]
use crate::result::directive_view;
use crate::table::*;
#[cfg(verus_only)]
use crate::tags::*;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

// --- Names ----------------------------------------------------------------------------------------

/// The kinds of characters that a word can have here.
#[derive(Clone, Copy)]
pub enum Kind {
    /// `ns-char`.
    Solid,
    /// `ns-anchor-char`.
    Name,
    /// `ns-word-char`.
    Word,
    Digit,
}

pub open spec fn kind(k: Kind) -> spec_fn(u32) -> bool {
    match k {
        Kind::Solid => ns(),
        Kind::Name => names(),
        Kind::Word => words(),
        Kind::Digit => digits(),
    }
}

fn is_kind(k: Kind, c: u32) -> (r: bool)
    ensures
        r == kind(k)(c),
{
    match k {
        Kind::Solid => solid_char(c),
        Kind::Name => safe_char(true, c),
        Kind::Word => (0x30 <= c && c <= 0x39) || (0x41 <= c && c <= 0x5A) || (0x61 <= c && c <= 0x7A) || c
            == 0x2D,
        Kind::Digit => 0x30 <= c && c <= 0x39,
    }
}

/// Where the characters of a kind end.
pub fn word(x: &Text, k: Kind, i: usize) -> (r: (usize, Ghost<nat>))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        r.0 == cend(kind(k), x.s(), i as int),
        i <= r.0 <= x.s().len(),
        r.1@ == r.0 - i,
{
    let mut j = i;
    while j < x.len() && is_kind(k, x.at(j))
        invariant
            x.wf(),
            i <= j <= x.s().len(),
            cend(kind(k), x.s(), j as int) == cend(kind(k), x.s(), i as int),
        decreases x.s().len() - j,
    {
        j += 1;
    }
    (j, Ghost((j - i) as nat))
}

/// `name_end`, with the name.
pub fn name(x: &Text, i: usize) -> (r: (Option<(usize, Vec<u32>)>, Ghost<nat>))
    requires
        x.wf(),
        i < x.s().len(),
    ensures
        match r.0 {
            Some((j, a)) => name_end(x.s(), i as int) == Some(j as int) && a@ == x.s().subrange(
                i + 1,
                j as int,
            ) && i + 1 < j <= x.s().len() && r.1@ <= 2 * (j - i) && a@.len() <= r.1@ && inside(x.s(), j as int),
            None => name_end(x.s(), i as int) is None && r.1@ == 0,
        },
{
    let (j, Ghost(g)) = word(x, Kind::Name, i + 1);
    if j > i + 1 {
        proof {
            lemma_cend(names(), x.s(), i + 1);
            assert(names()(x.s()[j - 1]));
        }
        let (a, Ghost(g1)) = part(x, i + 1, j);
        (Some((j, a)), Ghost(g + g1))
    } else {
        (None, Ghost(g))
    }
}

// --- Tags -----------------------------------------------------------------------------------------

/// `uri_len`.
fn one_uri(x: &Text, tag: bool, i: usize) -> (r: usize)
    requires
        x.wf(),
    ensures
        r == uri_len(tag, x.s(), i as int),
        r <= 3,
        r > 0 ==> i + r <= x.s().len(),
{
    if i >= x.len() {
        return 0;
    }
    let c = x.at(i);
    if c == 0x25 {
        if x.len() - i > 2 && hex(x.at(i + 1)).is_some() && hex(x.at(i + 2)).is_some() {
            3
        } else {
            0
        }
    } else if (is_kind(Kind::Word, c) || c == 0x23 || c == 0x3B || c == 0x2F || c == 0x3F || c == 0x3A || c
        == 0x40 || c == 0x26 || c == 0x3D || c == 0x2B || c == 0x24 || c == 0x2C || c == 0x5F || c == 0x2E
        || c == 0x21 || c == 0x7E || c == 0x2A || c == 0x27 || c == 0x28 || c == 0x29 || c == 0x5B || c
        == 0x5D) && !(tag && (c == 0x21 || c == 0x2C || c == 0x5B || c == 0x5D || c == 0x7B || c == 0x7D)) {
        1
    } else {
        0
    }
}

/// `uri_end`.
fn uri(x: &Text, tag: bool, i: usize) -> (r: (usize, Ghost<nat>))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        r.0 == uri_end(tag, x.s(), i as int),
        i <= r.0 <= x.s().len(),
        r.1@ <= r.0 - i,
{
    let mut j = i;
    let ghost mut cost: nat = 0;
    loop
        invariant
            x.wf(),
            i <= j <= x.s().len(),
            uri_end(tag, x.s(), j as int) == uri_end(tag, x.s(), i as int),
            cost <= j - i,
        decreases x.s().len() - j,
    {
        let k = one_uri(x, tag, j);
        if k == 0 {
            return (j, Ghost(cost));
        }
        j += k;
        proof {
            cost = cost + 1;
        }
    }
}

/// `handle_end`, before what is not in the words that the handle has.
fn handle(x: &Text, i: usize) -> (r: (usize, Ghost<nat>))
    requires
        x.wf(),
        i < x.s().len(),
    ensures
        r.0 == handle_end(x.s(), i as int),
        i < r.0 <= x.s().len(),
        r.1@ <= x.s().len() - i,
        r.1@ <= (r.0 - i) + (uri_end(true, x.s(), r.0 as int) - r.0),
{
    let (w, g) = word(x, Kind::Word, i + 1);
    proof {
        lemma_words_uri(x.s(), i + 1);
        lemma_uri_end(true, x.s(), i + 1);
    }
    if x.is(w, 0x21) {
        proof {
            lemma_uri_end(true, x.s(), w + 1);
        }
        (w + 1, g)
    } else {
        (i + 1, g)
    }
}

/// The characters of words can all be in a tag.
proof fn lemma_words_uri(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        cend(words(), t, i) <= uri_end(true, t, i),
    decreases t.len() - i,
{
    lemma_uri_end(true, t, i);
    if i < t.len() && words()(t[i]) {
        assert(uri_len(true, t, i) == 1);
        lemma_words_uri(t, i + 1);
    }
}

/// The characters of a tag up to where they end are such characters on their own.
proof fn lemma_uri_part(t: Seq<u32>, h: int, i: int, j: int)
    requires
        0 <= h <= i <= t.len(),
        uri_end(true, t, i) == j,
    ensures
        i <= j <= t.len(),
        uri_end(true, t.subrange(h, j), i - h) == j - h,
    decreases t.len() - i,
{
    lemma_uri_end(true, t, i);
    let n = uri_len(true, t, i);
    if n > 0 {
        lemma_uri_part(t, h, i + n, j);
        let s = t.subrange(h, j);
        assert(forall|k: int| h <= k < j ==> s[k - h] == #[trigger] t[k]);
        assert(s[i - h] == t[i]);
        if n == 3 {
            assert(s[i - h + 1] == t[i + 1] && s[i - h + 2] == t[i + 2]);
        }
        assert(uri_len(true, s, i - h) == n);
    }
}

/// `tag_at`.
fn tag(x: &Text, i: usize) -> (r: (Option<(usize, RawTag)>, Ghost<nat>))
    requires
        x.wf(),
        i < x.s().len(),
    ensures
        match r.0 {
            Some((j, a)) => tag_at(x.s(), i as int) == Some((j as int, a@)) && i < j <= x.s().len()
                && r.1@ <= 3 * (j - i) && tag_size(a) <= r.1@,
            None => tag_at(x.s(), i as int) is None && r.1@ <= 3 * (x.s().len() - i),
        },
{
    if x.is(i + 1, 0x3C) {
        let (j, Ghost(g)) = uri(x, false, i + 2);
        if i + 2 < j && x.is(j, 0x3E) {
            let (a, Ghost(g1)) = part(x, i + 2, j);
            (Some((j + 1, RawTag::Full(a))), Ghost(g + g1))
        } else {
            (None, Ghost(g))
        }
    } else {
        let (h, Ghost(g)) = handle(x, i);
        let (j, Ghost(g1)) = uri(x, true, h);
        if j > h {
            let (handle, Ghost(g2)) = part(x, i, h);
            let (suffix, Ghost(g3)) = part(x, h, j);
            proof {
                lemma_uri_part(x.s(), h as int, h as int, j as int);
            }
            let suffix = Suffix::new(suffix);
            (Some((j, RawTag::Shorthand { handle, suffix })), Ghost(g + g1 + g2 + g3))
        } else if h == i + 1 {
            (Some((h, RawTag::NonSpecific)), Ghost(g + g1))
        } else {
            (None, Ghost(g + g1))
        }
    }
}

/// `prop_at`.
pub fn prop(x: &Text, i: usize) -> (r: (Option<(usize, Prop)>, Ghost<nat>))
    requires
        x.wf(),
        i < x.s().len(),
    ensures
        match r.0 {
            Some((j, a)) => prop_at(x.s(), i as int) == Some((j as int, a@)) && i < j <= x.s().len()
                && r.1@ <= 3 * (j - i) && a.size() <= r.1@ && inside(x.s(), j as int),
            None => prop_at(x.s(), i as int) is None && r.1@ <= 3 * (x.s().len() - i),
        },
{
    proof {
        lemma_prop_at(x.s(), i as int);
    }
    let c = x.at(i);
    if c == 0x21 {
        let (r, g) = tag(x, i);
        match r {
            Some((j, a)) => (Some((j, Prop::Tag(a))), g),
            None => (None, g),
        }
    } else if c == 0x26 {
        let (r, g) = name(x, i);
        match r {
            Some((j, a)) => (Some((j, Prop::Anchor(a))), g),
            None => (None, g),
        }
    } else {
        (None, Ghost(0))
    }
}

// --- Directives -----------------------------------------------------------------------------------

/// `a` is `b`.
#[allow(clippy::ptr_arg)]
fn same(a: &Vec<u32>, b: [u32; 4], n: usize) -> (r: (bool, Ghost<nat>))
    requires
        n <= 4,
    ensures
        r.0 == (a@ == b@.take(n as int)),
        r.1@ <= 4,
{
    if a.len() != n {
        return (false, Ghost(0));
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n <= 4,
            i <= n,
            a@.len() == n,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases n - i,
    {
        if a[i] != b[i] {
            proof {
                assert(a@[i as int] != b@.take(n as int)[i as int]);
            }
            return (false, Ghost(i as nat));
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@.take(n as int));
    }
    (true, Ghost(4))
}

fn version(x: &Text, i: usize) -> (r: (Option<(usize, DirectiveX)>, Ghost<nat>))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        match r.0 {
            Some((j, d)) => version_at(x.s(), i as int) == Some((j as int, directive_view(d))) && i < j
                <= x.s().len() && r.1@ <= 2 * (j - i) && directive_size(d) <= r.1@ + 1 && version_ok(d),
            None => version_at(x.s(), i as int) is None && r.1@ <= 2 * (x.s().len() - i),
        },
{
    let (a, Ghost(g)) = word(x, Kind::Digit, i);
    if a == i || !x.is(a, 0x2E) {
        return (None, Ghost(g));
    }
    let (b, Ghost(g1)) = word(x, Kind::Digit, a + 1);
    if b == a + 1 {
        return (None, Ghost(g + g1));
    }
    let (major, Ghost(g2)) = part(x, i, a);
    proof {
        lemma_cend(digits(), x.s(), i as int);
        assert forall|k: int| 0 <= k < major@.len() implies 0x30 <= #[trigger] major@[k] <= 0x39 by {
            assert(major@[k] == x.s()[i + k]);
            assert(digits()(x.s()[i + k]));
        }
    }
    let (minor, Ghost(g3)) = part(x, a + 1, b);
    (Some((b, DirectiveX::Yaml { major, minor })), Ghost(g + g1 + g2 + g3))
}

fn tag_directive(x: &Text, i: usize) -> (r: (Option<(usize, DirectiveX)>, Ghost<nat>))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        match r.0 {
            Some((j, d)) => handle_and_prefix(x.s(), i as int) == Some((j as int, directive_view(d))) && i
                < j <= x.s().len() && r.1@ <= 4 * (x.s().len() - i) && directive_size(d) <= r.1@ + 1 && version_ok(d),
            None => handle_and_prefix(x.s(), i as int) is None && r.1@ <= 4 * (x.s().len() - i),
        },
        r.0 is Some ==> r.1@ <= 4 * ((r.0->0).0 - i),
{
    if !x.is(i, 0x21) {
        return (None, Ghost(0));
    }
    let (h, Ghost(g)) = word(x, Kind::Word, i + 1);
    let h = if x.is(h, 0x21) {
        h + 1
    } else {
        i + 1
    };
    let v = x.wend(h);
    if v == h || v >= x.len() {
        return (None, Ghost(g));
    }
    if !(x.at(v) == 0x21 || one_uri(x, true, v) > 0) {
        return (None, Ghost(g));
    }
    proof {
        // After the words there is white space, so nothing was read twice.
        lemma_cend(words(), x.s(), i + 1);
        lemma_cend(whites(), x.s(), h as int);
        assert(whites()(x.s()[h as int]));
        if h == i + 1 {
            assert(g <= 1) by {
                if g > 0 {
                    assert(words()(x.s()[i + 1]));
                }
            }
        }
    }
    let (z, Ghost(g1)) = uri(x, false, v);
    let (handle, Ghost(g2)) = part(x, i, h);
    let (prefix, Ghost(g3)) = part(x, v, z);
    proof {
        assert(uri_len(false, x.s(), v as int) > 0);
        lemma_uri_end(false, x.s(), v + uri_len(false, x.s(), v as int));
    }
    (Some((z, DirectiveX::Tag { handle, prefix })), Ghost(g + g1 + g2 + g3))
}

/// `parameters`.
fn params(x: &Text, i: usize) -> (r: (usize, Vec<Vec<u32>>, Ghost<nat>))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        parameters(x.s(), i as int) == (r.0 as int, r.1@.map_values(|p: Vec<u32>| p@)),
        i <= r.0 <= x.s().len(),
        r.2@ <= 4 * (r.0 - i),
{
    let ghost s = x.s();
    let ghost f = |p: Vec<u32>| p@;
    let mut out: Vec<Vec<u32>> = Vec::new();
    let mut j = i;
    let ghost mut cost: nat = 0;
    proof {
        assert(out@.map_values(f) + parameters(s, i as int).1 =~= parameters(s, i as int).1);
    }
    loop
        invariant
            x.wf(),
            s == x.s(),
            f == |p: Vec<u32>| p@,
            i <= j <= s.len(),
            parameters(s, j as int).0 == parameters(s, i as int).0,
            out@.map_values(f) + parameters(s, j as int).1 == parameters(s, i as int).1,
            cost <= 4 * (j - i),
        decreases s.len() - j,
    {
        let v = x.wend(j);
        if v == j || v >= x.len() || x.at(v) == 0x23 || !solid_char(x.at(v)) {
            proof {
                assert(out@.map_values(f) + Seq::<Seq<u32>>::empty() =~= out@.map_values(f));
            }
            return (j, out, Ghost(cost));
        }
        let (z, Ghost(g)) = word(x, Kind::Solid, v);
        proof {
            lemma_cend(ns(), s, v + 1);
        }
        let ghost before = out@;
        let (p, Ghost(g1)) = part(x, v, z);
        out.push(p);
        proof {
            let r = parameters(s, z as int).1;
            assert(out@.map_values(f) =~= before.map_values(f) + seq![p@]);
            assert(out@.map_values(f) + r =~= before.map_values(f) + (seq![p@] + r));
            cost = cost + g + g1 + 1;
        }
        j = z;
    }
}

/// A version has digits.
pub open spec fn version_ok(d: DirectiveX) -> bool {
    match d {
        DirectiveX::Yaml { major, .. } => forall|k: int|
            0 <= k < major@.len() ==> 0x30 <= #[trigger] major@[k] <= 0x39,
        _ => true,
    }
}

/// What a later look at a directive takes, but for a factor.
pub open spec fn directive_size(d: DirectiveX) -> nat {
    match d {
        DirectiveX::Yaml { major, minor } => 1 + major@.len() + minor@.len(),
        DirectiveX::Tag { handle, prefix } => 1 + handle@.len() + prefix@.len(),
        DirectiveX::Reserved { .. } => 1,
    }
}

/// `directive_at`.
pub fn directive(x: &Text, i: usize) -> (r: (Option<(usize, DirectiveX)>, Ghost<nat>))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        match r.0 {
            Some((j, d)) => directive_at(x.s(), i as int) == Some((j as int, directive_view(d))) && i < j
                <= x.s().len() && r.1@ <= 16 * (j - i) && directive_size(d) <= r.1@ + 1 && version_ok(d),
            None => directive_at(x.s(), i as int) is None && r.1@ <= 16 * (x.s().len() - i),
        },
{
    let (a, Ghost(g)) = word(x, Kind::Solid, i);
    if a == i {
        return (None, Ghost(0));
    }
    let v = x.wend(a);
    let (name, Ghost(g1)) = part(x, i, a);
    let y: [u32; 4] = [0x59, 0x41, 0x4D, 0x4C];
    let (yaml, Ghost(g2)) = same(&name, y, 4);
    proof {
        assert(y@.take(4) =~= yaml_name());
    }
    if yaml {
        if v == a {
            return (None, Ghost(g + g1 + g2));
        }
        let (r, Ghost(g3)) = version(x, v);
        return (r, Ghost(g + g1 + g2 + g3));
    }
    let y: [u32; 4] = [0x54, 0x41, 0x47, 0];
    let (tag, Ghost(g3)) = same(&name, y, 3);
    proof {
        assert(y@.take(3) =~= tag_name());
    }
    if tag {
        if v == a {
            return (None, Ghost(g + g1 + g2 + g3));
        }
        let (r, Ghost(g4)) = tag_directive(x, v);
        return (r, Ghost(g + g1 + g2 + g3 + g4));
    }
    let (j, parameters, Ghost(g4)) = params(x, a);
    (Some((j, DirectiveX::Reserved { name, parameters })), Ghost(g + g1 + g2 + g3 + g4))
}

} // verus!
