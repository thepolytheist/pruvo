//! Reading a value that holds no other value.
//!
//! A string ends at its closing marks. Any other scalar is a run of the characters `number::bare`
//! allows, with a space in it only between a date and a time; [`bare_end`] finds where it ends, and
//! what it is depends on those characters alone.

#[cfg(verus_only)]
use crate::date::*;
use crate::date::{is_date, read_date_time};
#[cfg(verus_only)]
use crate::number::*;
use crate::number::{Kind, read_number};
use crate::result::ScalarX;
#[cfg(verus_only)]
use crate::result::scalar_view;
use crate::string::read_quoted;
#[cfg(verus_only)]
use crate::string::*;
#[cfg(verus_only)]
use crate::ws::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::pos::*;
#[cfg(verus_only)]
use pruvo_toml_spec::scalar::*;
#[cfg(verus_only)]
use pruvo_toml_spec::syntax::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Where a scalar that is no string ends --------------------------------------------------------

/// Where the `bare` characters from `i` end.
pub open spec fn bare_run(s: Seq<u32>, i: int) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && bare(s[i]) {
        bare_run(s, i + 1)
    } else {
        i
    }
}

proof fn lemma_run(s: Seq<u32>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        i <= bare_run(s, i) <= s.len(),
        all_bare(s, i, bare_run(s, i)),
    decreases s.len() - i,
{
    if i < s.len() && bare(s[i]) {
        lemma_run(s, i + 1);
    }
}

proof fn lemma_run_is(s: Seq<u32>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
        all_bare(s, i, j),
        j < s.len() ==> !bare(s[j]),
    ensures
        bare_run(s, i) == j,
    decreases j - i,
{
    if i < j {
        lemma_run_is(s, i + 1, j);
    }
}

/// A date at `k` with a space and a digit after it, so the digit starts its time.
pub open spec fn date_then_time(s: Seq<u32>, k: int) -> bool {
    date_at(s, k) && bare_run(s, k) == k + 10 && char_at(s, k + 10, 0x20) && d1(s, k + 11)
}

/// Where the scalar at `k` ends, if it is no string.
pub open spec fn bare_end(s: Seq<u32>, k: int) -> int {
    if date_then_time(s, k) {
        bare_run(s, k + 11)
    } else {
        bare_run(s, k)
    }
}

// --- What it is -----------------------------------------------------------------------------------

/// The scalar that the characters `t` are, if they are one and no string.
pub open spec fn classify(t: Seq<u32>) -> Option<Scalar> {
    if t == seq![0x74u32, 0x72, 0x75, 0x65] {
        Some(Scalar::Boolean(true))
    } else if t == seq![0x66u32, 0x61, 0x6C, 0x73, 0x65] {
        Some(Scalar::Boolean(false))
    } else if is_date_time(t) {
        Some(Scalar::DateTime(date_time(t)))
    } else if is_integer(t) {
        Some(Scalar::Integer(t))
    } else if is_float(t) {
        Some(Scalar::Float(t))
    } else {
        None
    }
}

/// The scalar's texts are the ones `classify` says.
proof fn lemma_classify(t: Seq<u32>, x: Scalar)
    ensures
        !(x is String) ==> (scalar_text(x)(t) <==> classify(t) == Some(x)),
{
    lemma_date_time(t);
    lemma_integer(t);
    lemma_float(t);
    lemma_integer_or_float(t);
    lemma_date_or_number(t);
    if t.len() > 0 && (t[0] == 0x74 || t[0] == 0x66) {
        assert(!is_date_time(t));
        assert(!is_integer(t));
        assert(!is_float(t));
    }
}

/// The scalar at `k`, and where it ends.
pub open spec fn scalar_at(s: Seq<u32>, k: int) -> Option<(Scalar, int)> {
    if !(0 <= k < s.len()) {
        None
    } else if s[k] == 0x22 || s[k] == 0x27 {
        match string_at(s, k) {
            Some((c, j)) => Some((Scalar::String(c), j)),
            None => None,
        }
    } else {
        match classify(s.subrange(k, bare_end(s, k))) {
            Some(x) => Some((x, bare_end(s, k))),
            None => None,
        }
    }
}

/// The characters of a scalar that is no string.
proof fn lemma_classify_bare(t: Seq<u32>)
    requires
        classify(t) is Some,
    ensures
        t.len() > 0,
        t[0] != 0x22,
        t[0] != 0x27,
        solid(t[0]),
        t[0] != 0x5B,
        t[0] != 0x7B,
        t[0] != 0x5D,
        t[0] != 0x7D,
        all_bare(t, 0, t.len() as int) || (t.len() > 11 && date_at(t, 0) && t[10] == 0x20 && d1(t, 11) && all_bare(t, 0, 10) && all_bare(
            t,
            11,
            t.len() as int,
        )),
{
    if is_date_time(t) {
        lemma_date_bare(t);
    }
    lemma_number_bare(t);
    if all_bare(t, 0, t.len() as int) && t.len() > 0 {
        assert(bare(t[0]));
    }
}

/// `bare_end` is not before `k`.
proof fn lemma_bare_end(s: Seq<u32>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        k <= bare_end(s, k) <= s.len(),
{
    lemma_run(s, k);
    if date_then_time(s, k) {
        lemma_run(s, k + 11);
    }
}

/// A scalar that is no string and ends where one can ends at `bare_end`.
proof fn lemma_bare_ends(s: Seq<u32>, k: int, j: int)
    requires
        0 <= k <= j <= s.len(),
        classify(s.subrange(k, j)) is Some,
        follows(s, j),
    ensures
        bare_end(s, k) == j,
{
    let t = s.subrange(k, j);
    lemma_classify_bare(t);
    assert(j < s.len() ==> !bare(s[j]) && (is_ws(s[j]) || stop(s[j])));
    if all_bare(t, 0, t.len() as int) {
        assert forall|m: int| k <= m < j implies bare(#[trigger] s[m]) by {
            assert(bare(t[m - k]));
        }
        lemma_run_is(s, k, j);
        if date_then_time(s, k) {
            assert(ws_end(s, j) == j + 1) by {
                reveal_with_fuel(ws_end, 3);
            }
            assert(false);
        }
    } else {
        assert forall|m: int| k <= m < k + 10 implies bare(#[trigger] s[m]) by {
            assert(bare(t[m - k]));
        }
        assert(s[k + 10] == t[10]);
        lemma_run_is(s, k, k + 10);
        assert forall|m: int| k + 11 <= m < j implies bare(#[trigger] s[m]) by {
            assert(bare(t[m - k]));
        }
        lemma_run_is(s, k + 11, j);
        assert(forall|i: int| 0 <= i < 12 ==> #[trigger] t[i] == s[k + i]);
        assert(date_at(s, k)) by {
            assert(t[0] == s[k] && t[1] == s[k + 1] && t[2] == s[k + 2] && t[3] == s[k + 3] && t[4] == s[k + 4]);
            assert(t[5] == s[k + 5] && t[6] == s[k + 6] && t[7] == s[k + 7] && t[8] == s[k + 8] && t[9] == s[k + 9]);
        }
        assert(t[11] == s[k + 11]);
    }
}

/// A scalar that ends where one can is the one that `scalar_at` finds.
pub proof fn lemma_scalar_complete(s: Seq<u32>, k: int, j: int, x: Scalar)
    requires
        at(scalar_text(x), s, k, j),
        follows(s, j),
    ensures
        scalar_at(s, k) == Some((x, j)),
{
    match x {
        Scalar::String(c) => {
            assert(at(p_string(), s, k, j));
            lemma_string(s, k, j);
        },
        _ => {
            let t = s.subrange(k, j);
            lemma_classify(t, x);
            lemma_classify_bare(t);
            lemma_bare_ends(s, k, j);
            assert(t[0] == s[k]);
        },
    }
}

/// What `scalar_at` finds is there.
pub proof fn lemma_scalar_sound(s: Seq<u32>, k: int)
    requires
        scalar_at(s, k) is Some,
    ensures
        at(scalar_text(scalar_at(s, k)->Some_0.0), s, k, scalar_at(s, k)->Some_0.1),
        k < scalar_at(s, k)->Some_0.1 <= s.len(),
        solid(s[k]),
        s[k] != 0x5B,
        s[k] != 0x7B,
        s[k] != 0x5D,
        s[k] != 0x7D,
{
    let (x, j) = scalar_at(s, k)->Some_0;
    if s[k] == 0x22 || s[k] == 0x27 {
        lemma_string(s, k, j);
    } else {
        let t = s.subrange(k, j);
        lemma_bare_end(s, k);
        lemma_classify(t, x);
        lemma_classify_bare(t);
        assert(t[0] == s[k]);
        assert(!(x is String));
    }
}

// --- The reader -----------------------------------------------------------------------------------

/// Skips `bare` characters.
fn skip_run(s: &[u32], i: usize) -> (r: (usize, Ghost<nat>))
    requires
        i <= s@.len(),
    ensures
        r.0 == bare_run(s@, i as int),
        i <= r.0 <= s@.len(),
        r.1@ == r.0 - i,
{
    let mut j = i;
    while j < s.len() && ((0x30 <= s[j] && s[j] <= 0x3A) || (0x41 <= s[j] && s[j] <= 0x5A) || (0x61 <= s[j] && s[j] <= 0x7A) || s[j]
        == 0x2B || s[j] == 0x2D || s[j] == 0x5F || s[j] == 0x2E)
        invariant
            i <= j <= s@.len(),
            bare_run(s@, j as int) == bare_run(s@, i as int),
        decreases s@.len() - j,
    {
        j += 1;
    }
    (j, Ghost((j - i) as nat))
}

/// The characters of `t`. The cost is two steps for each.
pub fn copy(t: &[u32]) -> (r: (Vec<u32>, Ghost<nat>))
    ensures
        r.0@ == t@,
        r.1@ == 2 * t@.len(),
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            out@ =~= t@.subrange(0, i as int),
        decreases t@.len() - i,
    {
        out.push(t[i]);
        i += 1;
    }
    assert(out@ =~= t@);
    (out, Ghost((2 * t@.len()) as nat))
}

/// `classify`.
fn read_bare(t: &[u32]) -> (r: (Option<ScalarX>, Ghost<nat>))
    ensures
        match r.0 {
            Some(x) => classify(t@) == Some(scalar_view(x)) && !(x is String),
            None => classify(t@) is None,
        },
        r.1@ <= 5 * t@.len(),
{
    let ghost g = t@;
    if t.len() == 4 && t[0] == 0x74 && t[1] == 0x72 && t[2] == 0x75 && t[3] == 0x65 {
        assert(g =~= seq![0x74u32, 0x72, 0x75, 0x65]);
        return (Some(ScalarX::Boolean(true)), Ghost(0));
    }
    assert(g != seq![0x74u32, 0x72, 0x75, 0x65]) by {
        let w = seq![0x74u32, 0x72, 0x75, 0x65];
        assert(w.len() == 4 && w[0] == 0x74 && w[1] == 0x72 && w[2] == 0x75 && w[3] == 0x65);
    }
    if t.len() == 5 && t[0] == 0x66 && t[1] == 0x61 && t[2] == 0x6C && t[3] == 0x73 && t[4] == 0x65 {
        assert(g =~= seq![0x66u32, 0x61, 0x6C, 0x73, 0x65]);
        return (Some(ScalarX::Boolean(false)), Ghost(0));
    }
    assert(g != seq![0x66u32, 0x61, 0x6C, 0x73, 0x65]) by {
        let w = seq![0x66u32, 0x61, 0x6C, 0x73, 0x65];
        assert(w.len() == 5 && w[0] == 0x66 && w[1] == 0x61 && w[2] == 0x6C && w[3] == 0x73 && w[4] == 0x65);
    }
    let (d, Ghost(n1)) = read_date_time(t);
    if d.is_some() {
        return (d, Ghost(n1));
    }
    let (k, Ghost(n2)) = read_number(t);
    match k {
        Kind::Integer => {
            let (c, Ghost(n3)) = copy(t);
            (Some(ScalarX::Integer(c)), Ghost(n1 + n2 + n3))
        },
        Kind::Float => {
            let (c, Ghost(n3)) = copy(t);
            proof {
                lemma_integer_or_float(g);
            }
            (Some(ScalarX::Float(c)), Ghost(n1 + n2 + n3))
        },
        Kind::Neither => (None, Ghost(n1 + n2)),
    }
}

/// The scalar at `k`, and the position after it.
pub fn read_scalar(s: &[u32], k: usize) -> (r: (Option<(ScalarX, usize)>, Ghost<nat>))
    requires
        k <= s@.len(),
    ensures
        match r.0 {
            Some((x, j)) => {
                &&& scalar_at(s@, k as int) == Some((scalar_view(x), j as int))
                &&& k < j <= s@.len()
                &&& r.1@ <= 6 * (j - k)
                &&& x is String ==> x->String_0@.len() < j - k
            },
            None => scalar_at(s@, k as int) is None && r.1@ <= 6 * (s@.len() - k),
        },
{
    if k >= s.len() {
        return (None, Ghost(0));
    }
    let q = s[k];
    if q == 0x22 || q == 0x27 {
        let ml = s.len() - k >= 3 && s[k + 1] == q && s[k + 2] == q;
        let (r, Ghost(n)) = read_quoted(s, k, q, ml);
        return match r {
            Some((c, j)) => (Some((ScalarX::String(c), j)), Ghost(n)),
            None => (None, Ghost(n)),
        };
    }
    let (e, Ghost(n1)) = skip_run(s, k);
    let (j, Ghost(n2)) = if e - k == 10 && s.len() - k > 11 && s[k + 10] == 0x20 && 0x30 <= s[k + 11] && s[k + 11] <= 0x39 && is_date(s, k) {
        skip_run(s, k + 11)
    } else {
        (e, Ghost(0nat))
    };
    assert(j == bare_end(s@, k as int));
    let t = slice_subrange(s, k, j);
    let (r, Ghost(n3)) = read_bare(t);
    match r {
        Some(x) => {
            proof {
                lemma_classify_bare(t@);
            }
            (Some((x, j)), Ghost(n1 + n2 + n3))
        },
        None => (None, Ghost(n1 + n2 + n3)),
    }
}

} // verus!
