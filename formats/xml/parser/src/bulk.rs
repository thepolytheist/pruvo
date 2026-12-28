//! Copying and searching runs of characters in bulk: what the stages do to every character of a
//! document, written so the compiler can use block copies and vector instructions.

use vstd::prelude::*;

verus! {

/// Appends the characters `s` to `v`: two steps per character, the copy and the growth.
pub fn push_all(v: &mut Vec<u32>, s: &[u32]) -> (c: Ghost<nat>)
    ensures
        final(v)@ == old(v)@ + s@,
        c@ == 2 * s@.len(),
{
    let ghost v0 = v@;
    v.extend_from_slice(s);
    proof {
        assert forall|i: int| 0 <= i < s@.len() implies #[trigger] v@[v0.len() + i] == s@[i] by {
            assert(cloned::<u32>(s@[i], v@[v0.len() + i]));
        }
        assert(v@ =~= v0 + s@);
    }
    Ghost(2 * s@.len())
}

/// Appends `t[a..b]` to `v`: two steps per character, the copy and the growth.
pub fn push_range(v: &mut Vec<u32>, t: &[u32], a: usize, b: usize) -> (c: Ghost<nat>)
    requires
        a <= b <= t@.len(),
    ensures
        final(v)@ == old(v)@ + t@.subrange(a as int, b as int),
        c@ == 2 * (b - a),
{
    push_all(v, vstd::slice::slice_subrange(t, a, b))
}

/// Whether `c` is in `s`. It reads every character whatever it finds, so the compiler can compare
/// several at a time: a step per character.
pub fn has_char(s: &[u32], c: u32) -> (r: (bool, Ghost<nat>))
    ensures
        r.1@ == s@.len(),
        r.0 == exists|k: int| 0 <= k < s@.len() && #[trigger] s@[k] == c,
{
    let mut found = false;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            found == exists|k: int| 0 <= k < i && #[trigger] s@[k] == c,
        decreases s@.len() - i,
    {
        let hit = s[i] == c;
        let ghost f0 = found;
        found |= hit;
        proof {
            if f0 {
                let k = choose|k: int| 0 <= k < i && #[trigger] s@[k] == c;
                assert(0 <= k < i + 1 && s@[k] == c);
            }
            if hit {
                assert(s@[i as int] == c);
            }
        }
        i += 1;
    }
    (found, Ghost(s@.len()))
}

/// Whether two texts are the same: one step per character and one more. No early exit and no branch,
/// so that the compiler compares several characters at a time.
pub fn same_chars(a: &[u32], b: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (a@ == b@),
        r.1@ <= a@.len() + 1,
{
    let n = a.len();
    if n != b.len() {
        return (false, Ghost(1));
    }
    let mut same = true;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == a@.len() == b@.len(),
            same == forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k],
        decreases n - i,
    {
        same &= a[i] == b[i];
        i += 1;
    }
    proof {
        if same {
            assert(a@ =~= b@);
        }
    }
    (same, Ghost(n as nat + 1))
}

/// A character of a text that no stage stops at: a `Char` from the space up to the surrogates that
/// is no `&`, `<` or `]`. Most characters of a text are.
pub open spec fn plain(c: u32) -> bool {
    0x20 <= c && c <= 0xD7FF && c != 0x26 && c != 0x3C && c != 0x5D
}

/// `plain`, with no branch.
#[inline(always)]
fn is_plain(c: u32) -> (r: bool)
    ensures
        r == plain(c),
{
    (0x20 <= c) & (c <= 0xD7FF) & (c != 0x26) & (c != 0x3C) & (c != 0x5D)
}

/// Whether the sixteen characters of `t` from `i` are all `plain`. It does not loop, so it costs one
/// step; the compiler compares them several at a time.
#[inline(always)]
fn plain16(t: &[u32], i: usize) -> (r: bool)
    requires
        i + 16 <= t@.len(),
    ensures
        r ==> forall|q: int| i <= q < i + 16 ==> plain(#[trigger] t@[q]),
{
    let _n = t.len();
    let s = vstd::slice::slice_subrange(t, i, i + 16);
    let ok = is_plain(s[0])
        & is_plain(s[1])
        & is_plain(s[2])
        & is_plain(s[3])
        & is_plain(s[4])
        & is_plain(s[5])
        & is_plain(s[6])
        & is_plain(s[7])
        & is_plain(s[8])
        & is_plain(s[9])
        & is_plain(s[10])
        & is_plain(s[11])
        & is_plain(s[12])
        & is_plain(s[13])
        & is_plain(s[14])
        & is_plain(s[15]);
    proof {
        if ok {
            assert forall|q: int| i <= q < i + 16 implies plain(#[trigger] t@[q]) by {
                assert(s@[q - i] == t@[q]);
            }
        }
    }
    ok
}

/// Whether none of the sixteen characters of `t` from `i` is `&` or `<`, as `plain16`.
#[inline(always)]
fn no_markup16(t: &[u32], i: usize) -> (r: bool)
    requires
        i + 16 <= t@.len(),
    ensures
        r ==> forall|q: int| i <= q < i + 16 ==> no_markup(#[trigger] t@[q]),
{
    let _n = t.len();
    let s = vstd::slice::slice_subrange(t, i, i + 16);
    let ok = (s[0] != 0x26)
        & (s[1] != 0x26)
        & (s[2] != 0x26)
        & (s[3] != 0x26)
        & (s[4] != 0x26)
        & (s[5] != 0x26)
        & (s[6] != 0x26)
        & (s[7] != 0x26)
        & (s[8] != 0x26)
        & (s[9] != 0x26)
        & (s[10] != 0x26)
        & (s[11] != 0x26)
        & (s[12] != 0x26)
        & (s[13] != 0x26)
        & (s[14] != 0x26)
        & (s[15] != 0x26)
        & (s[0] != 0x3C)
        & (s[1] != 0x3C)
        & (s[2] != 0x3C)
        & (s[3] != 0x3C)
        & (s[4] != 0x3C)
        & (s[5] != 0x3C)
        & (s[6] != 0x3C)
        & (s[7] != 0x3C)
        & (s[8] != 0x3C)
        & (s[9] != 0x3C)
        & (s[10] != 0x3C)
        & (s[11] != 0x3C)
        & (s[12] != 0x3C)
        & (s[13] != 0x3C)
        & (s[14] != 0x3C)
        & (s[15] != 0x3C);
    proof {
        if ok {
            assert forall|q: int| i <= q < i + 16 implies no_markup(#[trigger] t@[q]) by {
                assert(s@[q - i] == t@[q]);
            }
        }
    }
    ok
}

/// A character that is no `&` and no `<`.
pub open spec fn no_markup(c: u32) -> bool {
    c != 0x26 && c != 0x3C
}

/// Characters of `t` from `i` that are `plain`, up to `r.0`, which need not be all of the run: the
/// first sixteen one at a time, since most texts are short, then blocks of sixteen. One step per
/// character passed.
#[inline(always)]
pub fn skip_plain(t: &[u32], i: usize) -> (r: (usize, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        i <= r.0 <= t@.len(),
        forall|q: int| i <= q < r.0 ==> plain(#[trigger] t@[q]),
        r.1@ == r.0 - i,
{
    let mut k = i;
    while k < t.len() && k - i < 16 && 0x20 <= t[k] && t[k] <= 0xD7FF && t[k] != 0x26 && t[k] != 0x3C && t[k] != 0x5D
        invariant
            i <= k <= t@.len(),
            forall|q: int| i <= q < k ==> plain(#[trigger] t@[q]),
        decreases t@.len() - k,
    {
        k += 1;
    }
    if k - i == 16 {
        while t.len() - k >= 16 && plain16(t, k)
            invariant
                i <= k <= t@.len(),
                forall|q: int| i <= q < k ==> plain(#[trigger] t@[q]),
            decreases t@.len() - k,
        {
            k += 16;
        }
    }
    (k, Ghost((k - i) as nat))
}

/// The end of the run of characters of `t` from `i` that are no `&` and no `<`: the first sixteen
/// one at a time, then blocks of sixteen, then the rest. One step per character passed.
#[inline(always)]
pub fn skip_no_markup(t: &[u32], i: usize) -> (r: (usize, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        i <= r.0 <= t@.len(),
        forall|q: int| i <= q < r.0 ==> no_markup(#[trigger] t@[q]),
        r.0 < t@.len() ==> !no_markup(t@[r.0 as int]),
        r.1@ == r.0 - i,
{
    let mut k = i;
    while k < t.len() && k - i < 16 && t[k] != 0x26 && t[k] != 0x3C
        invariant
            i <= k <= t@.len(),
            k - i <= 16,
            forall|q: int| i <= q < k ==> no_markup(#[trigger] t@[q]),
        decreases t@.len() - k,
    {
        k += 1;
    }
    if k - i == 16 {
        while t.len() - k >= 16 && no_markup16(t, k)
            invariant
                i <= k <= t@.len(),
                forall|q: int| i <= q < k ==> no_markup(#[trigger] t@[q]),
            decreases t@.len() - k,
        {
            k += 16;
        }
        while k < t.len() && t[k] != 0x26 && t[k] != 0x3C
            invariant
                i <= k <= t@.len(),
                forall|q: int| i <= q < k ==> no_markup(#[trigger] t@[q]),
            decreases t@.len() - k,
        {
            k += 1;
        }
    }
    (k, Ghost((k - i) as nat))
}

} // verus!
