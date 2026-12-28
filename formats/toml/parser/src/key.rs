//! Reading a key: its parts, bare or quoted, with dots between them.

use crate::scalar::copy;
use crate::string::read_quoted;
#[cfg(verus_only)]
use crate::string::*;
use crate::ws::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::pos::*;
#[cfg(verus_only)]
use pruvo_toml_spec::document::*;
#[cfg(verus_only)]
use pruvo_toml_spec::scalar::string;
#[cfg(verus_only)]
use pruvo_toml_spec::syntax::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- One part -------------------------------------------------------------------------------------

/// A character of an `unquoted-key`.
pub open spec fn word(c: u32) -> bool {
    0x41 <= c <= 0x5A || 0x61 <= c <= 0x7A || 0x30 <= c <= 0x39 || c == 0x2D || c == 0x5F
}

/// The rule for one of them.
spec fn p_word() -> Lang {
    alt(p_alpha(), alt(p_digit(), alt(ch(0x2D), ch(0x5F))))
}

proof fn lemma_word(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_word(), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && word(s[i])),
{
    lemma_class_at(|c: u32| 0x41 <= c <= 0x5A || 0x61 <= c <= 0x7A, s, i, j);
    lemma_class_at(|c: u32| 0x30 <= c <= 0x39, s, i, j);
    lemma_ch(0x2D, s, i, j);
    lemma_ch(0x5F, s, i, j);
}

/// Where the characters of an `unquoted-key` from `i` end.
pub open spec fn word_end(s: Seq<u32>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && word(s[i]) {
        word_end(s, i + 1)
    } else {
        i
    }
}

proof fn lemma_word_end(s: Seq<u32>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= word_end(s, i) <= s.len(),
        at(star(p_word()), s, i, word_end(s, i)),
    decreases s.len() - i,
{
    if i < s.len() && word(s[i]) {
        lemma_word_end(s, i + 1);
        lemma_word(s, i, i + 1);
        lemma_star_cons(p_word(), s, i, i + 1, word_end(s, i));
    } else {
        lemma_star_none(p_word(), s, i);
    }
}

proof fn lemma_word_to(s: Seq<u32>, i: int, j: int)
    requires
        at(star(p_word()), s, i, j),
    ensures
        word_end(s, i) == word_end(s, j),
    decreases j - i,
{
    if i < j {
        let m = lemma_star_first(p_word(), s, i, j);
        lemma_word(s, i, m);
        lemma_word_to(s, m, j);
    }
}

/// The name that the `simple-key` at `k` stands for, and where it ends.
pub open spec fn name_at(s: Seq<u32>, k: int) -> Option<(Seq<u32>, int)> {
    if !(0 <= k < s.len()) {
        None
    } else if s[k] == 0x22 || s[k] == 0x27 {
        quoted(s, k, s[k], false)
    } else if word(s[k]) {
        Some((s.subrange(k, word_end(s, k)), word_end(s, k)))
    } else {
        None
    }
}

/// A part of a key, before a character that a part does not go on with, is the one `name_at` finds.
proof fn lemma_name_complete(s: Seq<u32>, k: int, j: int, c: Seq<u32>)
    requires
        at(simple_key_text(c), s, k, j),
        j < s.len() ==> !word(s[j]),
    ensures
        name_at(s, k) == Some((c, j)),
        k < j,
        solid(s[k]),
{
    if at(p_unquoted_key(), s, k, j) && s.subrange(k, j) == c {
        assert(at(plus(p_word()), s, k, j));
        let m = lemma_cut(p_word(), star(p_word()), s, k, j);
        lemma_word(s, k, m);
        lemma_word_to(s, m, j);
    } else {
        lemma_single(s, k, j, 0x22);
        lemma_single(s, k, j, 0x27);
        assert(at(p_quoted_key(), s, k, j));
        assert(at(single(0x22), s, k, j) || at(single(0x27), s, k, j));
        lemma_single(s, k, j, s[k]);
    }
}

proof fn lemma_name_sound(s: Seq<u32>, k: int)
    requires
        name_at(s, k) is Some,
    ensures
        at(simple_key_text(name_at(s, k)->Some_0.0), s, k, name_at(s, k)->Some_0.1),
        k < name_at(s, k)->Some_0.1 <= s.len(),
        solid(s[k]),
{
    let (c, j) = name_at(s, k)->Some_0;
    if s[k] == 0x22 || s[k] == 0x27 {
        lemma_single(s, k, j, s[k]);
        assert(at(p_quoted_key(), s, k, j));
        assert(quoted(s, k, s[k], false) == Some((string(s.subrange(k, j)), j)));
    } else {
        lemma_word(s, k, k + 1);
        lemma_word_end(s, k + 1);
        lemma_glue(p_word(), star(p_word()), s, k, k + 1, j);
        assert(at(plus(p_word()), s, k, j));
    }
}

// --- All of them ----------------------------------------------------------------------------------

/// `r` with `pre` in front of its key.
pub open spec fn after_parts(pre: Key, r: Option<(Key, int)>) -> Option<(Key, int)> {
    match r {
        Some((k, e)) => Some((pre + k, e)),
        None => None,
    }
}

/// The `key` at `k`, read as far as it goes, and where its last part ends.
pub open spec fn key_at(s: Seq<u32>, k: int) -> Option<(Key, int)>
    decreases s.len() - k,
    via key_moves
{
    match name_at(s, k) {
        Some((c, j)) => {
            let q = ws_end(s, j);
            if q < s.len() && s[q] == 0x2E {
                after_parts(seq![c], key_at(s, ws_end(s, q + 1)))
            } else {
                Some((seq![c], j))
            }
        },
        None => None,
    }
}

#[via_fn]
proof fn key_moves(s: Seq<u32>, k: int) {
    if name_at(s, k) is Some {
        lemma_name_sound(s, k);
        let j = name_at(s, k)->Some_0.1;
        lemma_ws_end(s, j);
        let q = ws_end(s, j);
        if q < s.len() {
            lemma_ws_end(s, q + 1);
        }
    }
}

/// White space and then a character that can follow a key.
pub open spec fn key_follows(s: Seq<u32>, j: int) -> bool {
    let q = ws_end(s, j);
    q < s.len() && (s[q] == 0x3D || s[q] == 0x5D)
}

/// A key before `=` or `]` is the one that `key_at` finds.
pub proof fn lemma_key_complete(s: Seq<u32>, k: int, j: int, key: Key)
    requires
        at(key_text(key), s, k, j),
        key_follows(s, j),
    ensures
        key_at(s, k) == Some((key, j)),
        k < j,
        solid(s[k]),
    decreases key.len(),
{
    if key.len() == 1 {
        assert(j < s.len() ==> !word(s[j])) by {
            lemma_ws_end(s, j);
        }
        lemma_name_complete(s, k, j, key[0]);
        assert(key =~= seq![key[0]]);
    } else {
        let rest = key.drop_first();
        let dot = cat(ch(0x2E), p_ws());
        let m = lemma_cut(simple_key_text(key[0]), cat(p_dot_sep(), key_text(rest)), s, k, j);
        let n = lemma_cut(p_dot_sep(), key_text(rest), s, m, j);
        let p = lemma_cut(p_ws(), dot, s, m, n);
        let o = lemma_cut(ch(0x2E), p_ws(), s, p, n);
        lemma_ch(0x2E, s, p, o);
        lemma_ws_to(s, m, p);
        lemma_key_complete(s, n, j, rest);
        lemma_ws_to(s, o, n);
        lemma_ws_end(s, m);
        lemma_name_complete(s, k, m, key[0]);
        assert(key =~= seq![key[0]] + rest);
    }
}

pub proof fn lemma_key_sound(s: Seq<u32>, k: int)
    requires
        key_at(s, k) is Some,
    ensures
        key_at(s, k)->Some_0.0.len() > 0,
        at(key_text(key_at(s, k)->Some_0.0), s, k, key_at(s, k)->Some_0.1),
        k < key_at(s, k)->Some_0.1 <= s.len(),
        solid(s[k]),
    decreases s.len() - k,
{
    let (key, e) = key_at(s, k)->Some_0;
    let (c, j) = name_at(s, k)->Some_0;
    lemma_name_sound(s, k);
    lemma_ws_end(s, j);
    let q = ws_end(s, j);
    if q < s.len() && s[q] == 0x2E {
        let n = ws_end(s, q + 1);
        lemma_ws_end(s, q + 1);
        lemma_key_sound(s, n);
        let rest = key_at(s, n)->Some_0.0;
        assert(key.drop_first() =~= rest);
        lemma_ch(0x2E, s, q, q + 1);
        lemma_glue(ch(0x2E), p_ws(), s, q, q + 1, n);
        lemma_glue(p_ws(), cat(ch(0x2E), p_ws()), s, j, q, n);
        lemma_glue(p_dot_sep(), key_text(rest), s, j, n, e);
        lemma_glue(simple_key_text(c), cat(p_dot_sep(), key_text(rest)), s, k, j, e);
    }
}

// --- The names read so far ------------------------------------------------------------------------

/// The names of the whole document's keys are kept in one list, and a key is a part of it.
#[derive(Clone, Copy)]
pub struct KeyX {
    pub start: usize,
    pub end: usize,
}

/// `k` is a part of a list of `n` names, and not empty.
pub open spec fn key_ok(k: KeyX, n: int) -> bool {
    k.start < k.end <= n
}

/// The names from `a` to `b`.
pub open spec fn names_view(names: Seq<Vec<u32>>, a: int, b: int) -> Key {
    Seq::new((b - a) as nat, |i: int| names[a + i]@)
}

/// The key that `k` is.
pub open spec fn key_view(names: Seq<Vec<u32>>, k: KeyX) -> Key {
    names_view(names, k.start as int, k.end as int)
}

/// `a` is the start of `b`.
pub open spec fn grows(a: Seq<Vec<u32>>, b: Seq<Vec<u32>>) -> bool {
    a.len() <= b.len() && b.subrange(0, a.len() as int) == a
}

pub proof fn lemma_grows(a: Seq<Vec<u32>>, b: Seq<Vec<u32>>, k: KeyX)
    requires
        grows(a, b),
        key_ok(k, a.len() as int),
    ensures
        key_ok(k, b.len() as int),
        key_view(a, k) == key_view(b, k),
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
        assert(b.subrange(0, a.len() as int)[i] == b[i]);
    }
    assert(key_view(a, k) =~= key_view(b, k));
}

/// The weight of the names from `i` to `j`: their characters, and one for each.
pub open spec fn weight(names: Seq<Vec<u32>>, i: int, j: int) -> nat
    decreases j - i,
{
    if j <= i {
        0
    } else {
        weight(names, i, j - 1) + names[j - 1]@.len() + 1
    }
}

pub proof fn lemma_weight_same(a: Seq<Vec<u32>>, b: Seq<Vec<u32>>, i: int, j: int)
    requires
        0 <= i,
        j <= a.len(),
        grows(a, b),
    ensures
        weight(a, i, j) == weight(b, i, j),
    decreases j - i,
{
    if i < j {
        lemma_weight_same(a, b, i, j - 1);
        assert(b.subrange(0, a.len() as int)[j - 1] == b[j - 1]);
    }
}

pub proof fn lemma_weight_split(names: Seq<Vec<u32>>, i: int, m: int, j: int)
    requires
        i <= m <= j,
    ensures
        weight(names, i, j) == weight(names, i, m) + weight(names, m, j),
        weight(names, m, j) >= j - m,
    decreases j - m,
{
    if m < j {
        lemma_weight_split(names, i, m, j - 1);
    }
}

// --- The reader -----------------------------------------------------------------------------------

/// The part of a key at `k`, and the position after it.
fn read_name(s: &[u32], k: usize) -> (r: (Option<(Vec<u32>, usize)>, Ghost<nat>))
    requires
        k <= s@.len(),
    ensures
        match r.0 {
            Some((c, j)) => name_at(s@, k as int) == Some((c@, j as int)) && k < j <= s@.len() && c@.len() <= j - k && r.1@ <= 4 * (j
                - k),
            None => name_at(s@, k as int) is None && r.1@ <= 4 * (s@.len() - k),
        },
{
    if k >= s.len() {
        return (None, Ghost(0));
    }
    if s[k] == 0x22 || s[k] == 0x27 {
        return read_quoted(s, k, s[k], false);
    }
    let mut j = k;
    while j < s.len() && ((0x41 <= s[j] && s[j] <= 0x5A) || (0x61 <= s[j] && s[j] <= 0x7A) || (0x30 <= s[j] && s[j] <= 0x39) || s[j]
        == 0x2D || s[j] == 0x5F)
        invariant
            k <= j <= s@.len(),
            word_end(s@, j as int) == word_end(s@, k as int),
        decreases s@.len() - j,
    {
        j += 1;
    }
    if j == k {
        return (None, Ghost(0));
    }
    assert(word(s@[k as int])) by {
        reveal_with_fuel(word_end, 2);
    }
    let (c, Ghost(n)) = copy(slice_subrange(s, k, j));
    (Some((c, j)), Ghost((n + (j - k)) as nat))
}

/// The key at `k`, its names added to `names`, and the position after it and the white space that
/// follows it.
pub fn read_key(s: &[u32], k: usize, names: &mut Vec<Vec<u32>>) -> (r: (Option<(KeyX, usize)>, Ghost<nat>))
    requires
        k <= s@.len(),
    ensures
        grows(old(names)@, final(names)@),
        match r.0 {
            Some((x, m)) => {
                &&& key_at(s@, k as int) is Some
                &&& key_at(s@, k as int)->Some_0.0 == key_view(final(names)@, x)
                &&& m == ws_end(s@, key_at(s@, k as int)->Some_0.1)
                &&& x.start == old(names)@.len()
                &&& x.end == final(names)@.len()
                &&& key_ok(x, final(names)@.len() as int)
                &&& k < m <= s@.len()
                &&& weight(final(names)@, x.start as int, x.end as int) <= 2 * (m - k)
                &&& r.1@ <= 6 * (m - k)
            },
            None => key_at(s@, k as int) is None && r.1@ <= 6 * (s@.len() - k) + 1,
        },
{
    let ghost t = s@;
    let ghost k0 = k as int;
    let ghost old_names = names@;
    let start = names.len();
    let mut i = k;
    let ghost mut cost: nat = 0;
    assert(names@.subrange(0, names@.len() as int) =~= names@);
    proof {
        let r = key_at(t, k0);
        assert(names_view(names@, start as int, start as int) =~= Seq::empty());
        if r is Some {
            assert(Seq::empty() + r->Some_0.0 =~= r->Some_0.0);
        }
    }
    loop
        invariant
            t == s@,
            k0 == k <= i <= t.len(),
            start == old_names.len(),
            old_names == old(names)@,
            grows(old_names, names@),
            key_at(t, k0) == after_parts(names_view(names@, start as int, names@.len() as int), key_at(t, i as int)),
            weight(names@, start as int, names@.len() as int) <= 2 * (i - k0),
            cost <= 6 * (i - k0),
        decreases t.len() - i,
    {
        let ghost before = names@;
        let (r, Ghost(n)) = read_name(s, i);
        let (c, j) = match r {
            Some(p) => p,
            None => {
                return (None, Ghost(cost + n + 1));
            },
        };
        let ghost cv = c@;
        names.push(c);
        proof {
            assert(names@.subrange(0, start as int) =~= old_names);
            assert(names@.subrange(0, before.len() as int) =~= before);
            lemma_weight_same(before, names@, start as int, before.len() as int);
            assert(names_view(names@, start as int, names@.len() as int) =~= names_view(before, start as int, before.len() as int) + seq![cv]);
        }
        let (q, Ghost(n1)) = skip_ws(s, j);
        if q < s.len() && s[q] == 0x2E {
            let (m, Ghost(n2)) = skip_ws(s, q + 1);
            proof {
                let r = key_at(t, m as int);
                if r is Some {
                    assert(names_view(before, start as int, before.len() as int) + (seq![cv] + r->Some_0.0) =~= names_view(
                        names@,
                        start as int,
                        names@.len() as int,
                    ) + r->Some_0.0);
                }
                cost = cost + n + n1 + n2 + 2;
            }
            i = m;
        } else {
            let end = names.len();
            return (Some((KeyX { start, end }, q)), Ghost(cost + n + n1 + 2));
        }
    }
}

} // verus!
