//! From bytes to characters: UTF-8, UTF-16 and UTF-32, as the first bytes show
//! (`pruvo_yaml_spec::encoding`).

use pruvo_core::interp::decode::decode as decode_utf8;
#[cfg(verus_only)]
use pruvo_core::utf8::*;
use pruvo_yaml_spec::encoding::Encoding;
#[cfg(verus_only)]
use pruvo_yaml_spec::encoding::*;
use vstd::prelude::*;

verus! {

/// `encoding::detect`.
#[allow(clippy::if_same_then_else)]
fn encoding_of(x: &[u8]) -> (r: Encoding)
    ensures
        r == detect(x@),
{
    let n = x.len();
    if n >= 4 && x[0] == 0x00 && x[1] == 0x00 && x[2] == 0xFE && x[3] == 0xFF {
        Encoding::Utf32Be
    } else if n >= 4 && x[0] == 0x00 && x[1] == 0x00 && x[2] == 0x00 {
        Encoding::Utf32Be
    } else if n >= 4 && x[0] == 0xFF && x[1] == 0xFE && x[2] == 0x00 && x[3] == 0x00 {
        Encoding::Utf32Le
    } else if n >= 4 && x[1] == 0x00 && x[2] == 0x00 && x[3] == 0x00 {
        Encoding::Utf32Le
    } else if n >= 2 && x[0] == 0xFE && x[1] == 0xFF {
        Encoding::Utf16Be
    } else if n >= 2 && x[0] == 0x00 {
        Encoding::Utf16Be
    } else if n >= 2 && x[0] == 0xFF && x[1] == 0xFE {
        Encoding::Utf16Le
    } else if n >= 2 && x[1] == 0x00 {
        Encoding::Utf16Le
    } else {
        Encoding::Utf8
    }
}

/// One character of UTF-16 or UTF-32.
pub open spec fn first_of(wide: bool, be: bool) -> spec_fn(Seq<u8>) -> Option<(u32, int)> {
    |y: Seq<u8>|
        if wide {
            utf32_first(y, be)
        } else {
            utf16_first(y, be)
        }
}

proof fn lemma_decode_with_len(f: spec_fn(Seq<u8>) -> Option<(u32, int)>, x: Seq<u8>)
    ensures
        decode_with(f, x).0.len() <= x.len(),
    decreases x.len(),
{
    if x.len() > 0 {
        if let Some((_, n)) = f(x) {
            if 1 <= n <= x.len() {
                lemma_decode_with_len(f, x.subrange(n, x.len() as int));
            }
        }
    }
}

proof fn lemma_utf8_len(x: Seq<u8>)
    ensures
        utf8_decode(x).0.len() <= x.len(),
    decreases x.len(),
{
    if x.len() > 0 {
        if let Some((_, n)) = utf8_first(x) {
            if 1 <= n <= x.len() {
                lemma_utf8_len(x.subrange(n, x.len() as int));
            }
        }
    }
}

/// There are no more characters than bytes.
pub proof fn lemma_decode_len(x: Seq<u8>)
    ensures
        decode(x).0.len() <= x.len(),
{
    lemma_utf8_len(x);
    lemma_decode_with_len(|y: Seq<u8>| utf16_first(y, true), x);
    lemma_decode_with_len(|y: Seq<u8>| utf16_first(y, false), x);
    lemma_decode_with_len(|y: Seq<u8>| utf32_first(y, true), x);
    lemma_decode_with_len(|y: Seq<u8>| utf32_first(y, false), x);
}

proof fn lemma_same_first(
    f: spec_fn(Seq<u8>) -> Option<(u32, int)>,
    g: spec_fn(Seq<u8>) -> Option<(u32, int)>,
    x: Seq<u8>,
)
    requires
        forall|y: Seq<u8>| #[trigger] f(y) == g(y),
    ensures
        decode_with(f, x) == decode_with(g, x),
    decreases x.len(),
{
    if x.len() > 0 {
        assert(f(x) == g(x));
        if let Some((c, n)) = f(x) {
            if 1 <= n <= x.len() {
                lemma_same_first(f, g, x.subrange(n, x.len() as int));
            }
        }
    }
}

#[allow(unused_variables)]
fn unit(x: &[u8], i: usize, be: bool) -> (r: u32)
    requires
        i + 2 <= x@.len(),
    ensures
        r == utf16_unit(x@, i as int, be),
{
    let n = x.len();
    let (a, b) = if be {
        (x[i], x[i + 1])
    } else {
        (x[i + 1], x[i])
    };
    let a = a as u32;
    let b = b as u32;
    assert(a <= 0xFF && b <= 0xFF);
    a * 0x100 + b
}

/// The character at `i` and its length.
fn one(x: &[u8], i: usize, wide: bool, be: bool) -> (r: Option<(u32, usize)>)
    requires
        i < x@.len(),
    ensures
        match r {
            Some((c, n)) => first_of(wide, be)(x@.subrange(i as int, x@.len() as int)) == Some((c, n as int)) && 1 <= n
                && i + n <= x@.len(),
            None => first_of(wide, be)(x@.subrange(i as int, x@.len() as int)) is None,
        },
{
    let ghost y = x@.subrange(i as int, x@.len() as int);
    let n = x.len() - i;
    if wide {
        if n < 4 {
            return None;
        }
        proof {
            assert(y[0] == x@[i as int] && y[1] == x@[i + 1] && y[2] == x@[i + 2] && y[3] == x@[i + 3]);
        }
        let (a, b, c, d) = if be {
            (x[i], x[i + 1], x[i + 2], x[i + 3])
        } else {
            (x[i + 3], x[i + 2], x[i + 1], x[i])
        };
        let u = a as u32 * 0x1000000 + b as u32 * 0x10000 + c as u32 * 0x100 + d as u32;
        if u <= 0xD7FF || (0xE000 <= u && u <= 0x10FFFF) {
            Some((u, 4))
        } else {
            None
        }
    } else {
        if n < 2 {
            return None;
        }
        proof {
            assert(y[0] == x@[i as int] && y[1] == x@[i + 1]);
        }
        let u = unit(x, i, be);
        if u <= 0xD7FF || 0xE000 <= u {
            return Some((u, 2));
        }
        if u > 0xDBFF || n < 4 {
            return None;
        }
        proof {
            assert(y[2] == x@[i + 2] && y[3] == x@[i + 3]);
        }
        let v = unit(x, i + 2, be);
        if 0xDC00 <= v && v <= 0xDFFF {
            Some((0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00), 4))
        } else {
            None
        }
    }
}

fn decode_units(x: &[u8], wide: bool, be: bool) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    ensures
        match r.0 {
            Some(s) => decode_with(first_of(wide, be), x@) == (s@, true) && s@.len() <= x@.len(),
            None => !decode_with(first_of(wide, be), x@).1,
        },
        r.1@ <= 2 * x@.len() + 1,
{
    let ghost f = first_of(wide, be);
    let ghost all = decode_with(f, x@);
    let ghost len = x@.len() as int;
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        assert(x@.subrange(0, len) =~= x@);
        assert(out@ + all.0 =~= all.0);
    }
    while i < x.len()
        invariant
            i <= x@.len(),
            len == x@.len(),
            out@.len() <= i,
            f == first_of(wide, be),
            all == decode_with(f, x@),
            cost <= 2 * i,
            all.0 == out@ + decode_with(f, x@.subrange(i as int, len)).0,
            all.1 == decode_with(f, x@.subrange(i as int, len)).1,
        decreases x@.len() - i,
    {
        let ghost y = x@.subrange(i as int, len);
        let ghost before = out@;
        match one(x, i, wide, be) {
            None => {
                return (None, Ghost(cost + 1));
            },
            Some((c, n)) => {
                out.push(c);
                proof {
                    assert(y.subrange(n as int, y.len() as int) =~= x@.subrange(i + n, len));
                    let r = decode_with(f, x@.subrange(i + n, len));
                    assert(decode_with(f, y) == (seq![c] + r.0, r.1));
                    assert(before + (seq![c] + r.0) =~= out@ + r.0);
                    cost = cost + 2;
                }
                i += n;
            },
        }
    }
    proof {
        assert(x@.subrange(i as int, len) =~= Seq::empty());
        assert(out@ + Seq::<u32>::empty() =~= out@);
    }
    (Some(out), Ghost(cost))
}

/// The text of `x`, or `None` if it is not well-formed in its encoding.
pub fn decode_bytes(x: &[u8]) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    ensures
        match r.0 {
            Some(s) => decode(x@) == (s@, true) && s@.len() <= x@.len(),
            None => !decode(x@).1,
        },
        r.1@ <= 2 * x@.len() + 1,
{
    let (wide, be) = match encoding_of(x) {
        Encoding::Utf8 => {
            return decode_utf8(x);
        },
        Encoding::Utf16Be => (false, true),
        Encoding::Utf16Le => (false, false),
        Encoding::Utf32Be => (true, true),
        Encoding::Utf32Le => (true, false),
    };
    proof {
        let g = first_of(wide, be);
        if wide {
            if be {
                lemma_same_first(|y: Seq<u8>| utf32_first(y, true), g, x@);
            } else {
                lemma_same_first(|y: Seq<u8>| utf32_first(y, false), g, x@);
            }
        } else if be {
            lemma_same_first(|y: Seq<u8>| utf16_first(y, true), g, x@);
        } else {
            lemma_same_first(|y: Seq<u8>| utf16_first(y, false), g, x@);
        }
    }
    decode_units(x, wide, be)
}

} // verus!
