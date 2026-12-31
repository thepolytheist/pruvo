//! The classes of characters of `pruvo_html_spec::chars`, and copying and comparing strings.

#[cfg(verus_only)]
use pruvo_html_spec::chars::*;
#[cfg(verus_only)]
use pruvo_html_spec::entities::has_at;
use pruvo_html_spec::errors::Error;
#[cfg(verus_only)]
use pruvo_html_spec::input;
use vstd::prelude::*;

verus! {

pub fn is_space(c: u32) -> (r: bool)
    ensures
        r == space(c),
{
    c == 0x20 || c == 0xA || c == 0x9 || c == 0xC
}

pub fn is_digit(c: u32) -> (r: bool)
    ensures
        r == digit(c),
{
    0x30 <= c && c <= 0x39
}

pub fn is_upper_hex(c: u32) -> (r: bool)
    ensures
        r == upper_hex(c),
{
    0x41 <= c && c <= 0x46
}

pub fn is_lower_hex(c: u32) -> (r: bool)
    ensures
        r == lower_hex(c),
{
    0x61 <= c && c <= 0x66
}

pub fn is_alpha(c: u32) -> (r: bool)
    ensures
        r == alpha(c),
{
    (0x61 <= c && c <= 0x7A) || (0x41 <= c && c <= 0x5A)
}

pub fn is_alphanumeric(c: u32) -> (r: bool)
    ensures
        r == alphanumeric(c),
{
    is_alpha(c) || is_digit(c)
}

pub fn to_lowercase(c: u32) -> (r: u32)
    ensures
        r == lowercase(c),
{
    if 0x41 <= c && c <= 0x5A {
        c + 0x20
    } else {
        c
    }
}

pub fn is_surrogate(c: u32) -> (r: bool)
    ensures
        r == surrogate(c as int),
{
    0xD800 <= c && c <= 0xDFFF
}

pub fn is_noncharacter(c: u32) -> (r: bool)
    ensures
        r == noncharacter(c as int),
{
    (0xFDD0 <= c && c <= 0xFDEF) || (0xFFFE <= c && c <= 0x10FFFF && c % 0x10000 >= 0xFFFE)
}

pub fn is_whitespace(c: u32) -> (r: bool)
    ensures
        r == whitespace(c as int),
{
    is_space(c) || c == 0xD
}

/// A control that is not whitespace.
pub fn is_odd_control(c: u32) -> (r: bool)
    ensures
        r == (control(c as int) && !whitespace(c as int)),
{
    (c <= 0x1F && !is_whitespace(c)) || (0x7F <= c && c <= 0x9F)
}

/// The error that `c` is in the input.
pub fn input_error(c: u32) -> (r: Option<Error>)
    ensures
        r == input::input_error(c),
{
    if 0x20 <= c && c < 0x7F {
        None
    } else if is_surrogate(c) {
        Some(Error::SurrogateInInputStream)
    } else if is_noncharacter(c) {
        Some(Error::NoncharacterInInputStream)
    } else if is_odd_control(c) && c != 0 {
        Some(Error::ControlCharacterInInputStream)
    } else {
        None
    }
}

/// `a` and `b` are the same string.
pub fn same(a: &[u32], b: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (a@ == b@),
        r.1@ <= a@.len() + 1,
        r.1@ <= b@.len() + 1,
{
    if a.len() != b.len() {
        return (false, Ghost(1));
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            assert(a@[i as int] != b@[i as int]);
            return (false, Ghost(i as nat + 1));
        }
        i += 1;
    }
    assert(a@ =~= b@);
    (true, Ghost(i as nat + 1))
}

/// `x` has the string `s` at `i`.
pub fn has(x: &[u32], i: usize, s: &[u32]) -> (r: (bool, Ghost<nat>))
    requires
        i <= x@.len(),
    ensures
        r.0 == has_at(x@, i as int, s@),
        r.1@ <= s@.len() + 1,
{
    if x.len() - i < s.len() {
        return (false, Ghost(1));
    }
    let mut j: usize = 0;
    let ghost t = x@.subrange(i as int, i + s@.len());
    while j < s.len()
        invariant
            j <= s@.len(),
            i + s@.len() <= x@.len(),
            t == x@.subrange(i as int, i + s@.len()),
            forall|k: int| 0 <= k < j ==> t[k] == s@[k],
        decreases s@.len() - j,
    {
        assert(i + j < x.len());
        if x[i + j] != s[j] {
            assert(t[j as int] != s@[j as int]);
            return (false, Ghost(j as nat + 1));
        }
        j += 1;
    }
    assert(t =~= s@);
    (true, Ghost(j as nat + 1))
}

/// The characters of `x` from `i` on are an ASCII case-insensitive match for `s`, which is in lower case,
/// as far as `s` goes.
pub fn has_ignoring_case(x: &[u32], i: usize, s: &[u32]) -> (r: (bool, Ghost<nat>))
    requires
        i <= x@.len(),
    ensures
        r.0 == (i + s@.len() <= x@.len() && matches_ignoring_case(x@.subrange(i as int, i + s@.len()), s@)),
        r.1@ <= s@.len() + 1,
{
    if x.len() - i < s.len() {
        return (false, Ghost(1));
    }
    let mut j: usize = 0;
    let ghost t = x@.subrange(i as int, i + s@.len()).map_values(|c: u32| lowercase(c));
    while j < s.len()
        invariant
            j <= s@.len(),
            i + s@.len() <= x@.len(),
            t == x@.subrange(i as int, i + s@.len()).map_values(|c: u32| lowercase(c)),
            forall|k: int| 0 <= k < j ==> t[k] == s@[k],
        decreases s@.len() - j,
    {
        assert(i + j < x.len());
        if to_lowercase(x[i + j]) != s[j] {
            assert(t[j as int] != s@[j as int]);
            return (false, Ghost(j as nat + 1));
        }
        j += 1;
    }
    assert(t =~= s@);
    (true, Ghost(j as nat + 1))
}

/// Adds the characters of `s` to `v`: a step for each.
pub fn append(v: &mut Vec<u32>, s: &[u32]) -> (r: Ghost<nat>)
    ensures
        final(v)@ == old(v)@ + s@,
        r@ == 2 * s@.len(),
{
    let ghost v0 = v@;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            v@ == v0 + s@.take(i as int),
        decreases s@.len() - i,
    {
        v.push(s[i]);
        i += 1;
        proof {
            assert(s@.take(i as int) =~= s@.take(i - 1).push(s@[i - 1]));
            assert(v@ =~= v0 + s@.take(i as int));
        }
    }
    proof {
        assert(s@.take(i as int) =~= s@);
        assert(v@ =~= v0 + s@);
    }
    Ghost(2 * s@.len())
}

} // verus!
