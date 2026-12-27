//! Reading a string, RFC 8259 §7: where it ends and the code points it stands for.

#[cfg(verus_only)]
use crate::pos::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_json_spec::syntax::*;
#[cfg(verus_only)]
use pruvo_json_spec::value::*;
use vstd::prelude::*;

verus! {

// --- One `char` -----------------------------------------------------------------------------------

/// `unescaped`.
pub open spec fn plain(c: u32) -> bool {
    0x20 <= c <= 0x21 || 0x23 <= c <= 0x5B || 0x5D <= c <= 0x10FFFF
}

/// The second character of a two-character escape.
pub open spec fn short(c: u32) -> bool {
    c == 0x22 || c == 0x5C || c == 0x2F || c == 0x62 || c == 0x66 || c == 0x6E || c == 0x72 || c == 0x74
}

/// `HEXDIG`.
pub open spec fn hex(c: u32) -> bool {
    0x30 <= c <= 0x39 || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66
}

/// A `\u` escape at `i`, with its four digits.
pub open spec fn u_at(s: Seq<u32>, i: int) -> bool {
    0 <= i && i + 6 <= s.len() && s[i] == 0x5C && s[i + 1] == 0x75 && hex(s[i + 2]) && hex(s[i + 3]) && hex(s[i + 4]) && hex(s[i + 5])
}

/// The three shapes of a `char` from `i` to `j`. At most one `j` fits.
pub open spec fn char_shape(s: Seq<u32>, i: int, j: int) -> bool {
    &&& 0 <= i < j <= s.len()
    &&& {
        ||| j == i + 1 && plain(s[i])
        ||| j == i + 2 && s[i] == 0x5C && short(s[i + 1])
        ||| j == i + 6 && u_at(s, i)
    }
}

/// One `HEXDIG`.
proof fn lemma_hex(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_hexdig(), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && hex(s[i])),
{
    if 0 <= i <= j <= s.len() {
        assert(s.subrange(i, j).len() == j - i);
        if j == i + 1 {
            assert(s.subrange(i, j)[0] == s[i]);
        }
    }
}

/// `4HEXDIG`.
proof fn lemma_hex4(s: Seq<u32>, i: int, j: int)
    ensures
        at(cat(p_hexdig(), cat(p_hexdig(), cat(p_hexdig(), p_hexdig()))), s, i, j) <==> (0 <= i && j == i + 4 && j <= s.len() && hex(
            s[i],
        ) && hex(s[i + 1]) && hex(s[i + 2]) && hex(s[i + 3])),
{
    let h = p_hexdig();
    if at(cat(h, cat(h, cat(h, h))), s, i, j) {
        let a = lemma_cut(h, cat(h, cat(h, h)), s, i, j);
        let b = lemma_cut(h, cat(h, h), s, a, j);
        let c = lemma_cut(h, h, s, b, j);
        lemma_hex(s, i, a);
        lemma_hex(s, a, b);
        lemma_hex(s, b, c);
        lemma_hex(s, c, j);
    }
    if 0 <= i && j == i + 4 && j <= s.len() && hex(s[i]) && hex(s[i + 1]) && hex(s[i + 2]) && hex(s[i + 3]) {
        lemma_hex(s, i, i + 1);
        lemma_hex(s, i + 1, i + 2);
        lemma_hex(s, i + 2, i + 3);
        lemma_hex(s, i + 3, i + 4);
        lemma_glue(h, h, s, i + 2, i + 3, i + 4);
        lemma_glue(h, cat(h, h), s, i + 1, i + 2, i + 4);
        lemma_glue(h, cat(h, cat(h, h)), s, i, i + 1, i + 4);
    }
}

/// What may follow the backslash.
pub open spec fn after_escape() -> Lang {
    alt(
        ch(0x22),
        alt(
            ch(0x5C),
            alt(
                ch(0x2F),
                alt(
                    ch(0x62),
                    alt(
                        ch(0x66),
                        alt(
                            ch(0x6E),
                            alt(
                                ch(0x72),
                                alt(ch(0x74), cat(ch(0x75), cat(p_hexdig(), cat(p_hexdig(), cat(p_hexdig(), p_hexdig()))))),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
}

/// After the backslash: one of eight characters, or `u` and four digits.
proof fn lemma_after_escape(s: Seq<u32>, i: int, j: int)
    ensures
        at(after_escape(), s, i, j) <==> (0 <= i < j <= s.len() && ((j == i + 1 && short(s[i])) || (j == i + 5 && s[i] == 0x75 && hex(
            s[i + 1],
        ) && hex(s[i + 2]) && hex(s[i + 3]) && hex(s[i + 4])))),
{
    let h4 = cat(p_hexdig(), cat(p_hexdig(), cat(p_hexdig(), p_hexdig())));
    lemma_ch(0x22, s, i, j);
    lemma_ch(0x5C, s, i, j);
    lemma_ch(0x2F, s, i, j);
    lemma_ch(0x62, s, i, j);
    lemma_ch(0x66, s, i, j);
    lemma_ch(0x6E, s, i, j);
    lemma_ch(0x72, s, i, j);
    lemma_ch(0x74, s, i, j);
    if at(cat(ch(0x75), h4), s, i, j) {
        let a = lemma_cut(ch(0x75), h4, s, i, j);
        lemma_ch(0x75, s, i, a);
        lemma_hex4(s, a, j);
    }
    if 0 <= i && j == i + 5 && j <= s.len() && s[i] == 0x75 && hex(s[i + 1]) && hex(s[i + 2]) && hex(s[i + 3]) && hex(s[i + 4]) {
        lemma_ch(0x75, s, i, i + 1);
        lemma_hex4(s, i + 1, j);
        lemma_glue(ch(0x75), h4, s, i, i + 1, j);
    }
}

/// `char` is its three shapes.
pub proof fn lemma_char(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_char(), s, i, j) <==> char_shape(s, i, j),
{
    assert(p_char() == alt(p_unescaped(), cat(ch(0x5C), after_escape())));
    if 0 <= i <= j <= s.len() {
        assert(s.subrange(i, j).len() == j - i);
        if j == i + 1 {
            assert(s.subrange(i, j)[0] == s[i]);
        }
    }
    assert(at(p_unescaped(), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && plain(s[i])));
    if at(cat(ch(0x5C), after_escape()), s, i, j) {
        let a = lemma_cut(ch(0x5C), after_escape(), s, i, j);
        lemma_ch(0x5C, s, i, a);
        lemma_after_escape(s, a, j);
    }
    if char_shape(s, i, j) && s[i] == 0x5C {
        lemma_ch(0x5C, s, i, i + 1);
        lemma_after_escape(s, i + 1, j);
        lemma_glue(ch(0x5C), after_escape(), s, i, i + 1, j);
    }
}

// --- `*char` and the closing quotation mark -------------------------------------------------------

/// `*char` from `i` to a quotation mark at `j`.
pub open spec fn body(s: Seq<u32>, i: int, j: int) -> bool {
    at(star(p_char()), s, i, j) && j < s.len() && s[j] == 0x22
}

/// A `string` is a quotation mark, a body and the body's closing mark.
pub proof fn lemma_string_body(s: Seq<u32>, k: int, j: int)
    ensures
        at(p_string(), s, k, j) <==> (0 <= k < s.len() && s[k] == 0x22 && body(s, k + 1, j - 1)),
{
    let st = star(p_char());
    if at(p_string(), s, k, j) {
        let a = lemma_cut(ch(0x22), cat(st, ch(0x22)), s, k, j);
        lemma_ch(0x22, s, k, a);
        let b = lemma_cut(st, ch(0x22), s, a, j);
        lemma_ch(0x22, s, b, j);
    }
    if 0 <= k < s.len() && s[k] == 0x22 && body(s, k + 1, j - 1) {
        lemma_ch(0x22, s, k, k + 1);
        lemma_ch(0x22, s, j - 1, j);
        lemma_glue(st, ch(0x22), s, k + 1, j - 1, j);
        lemma_glue(ch(0x22), cat(st, ch(0x22)), s, k, k + 1, j);
    }
}

/// Past one `char`, the rest of the body is the same.
pub proof fn lemma_body_step(s: Seq<u32>, i: int, n: int, j: int)
    requires
        char_shape(s, i, n),
    ensures
        body(s, i, j) <==> body(s, n, j),
{
    let c = p_char();
    if body(s, i, j) {
        let m = lemma_body_first(s, i, j);
        assert(m == n);
    }
    if body(s, n, j) {
        let t = s.subrange(i, j);
        lemma_char(s, i, n);
        assert(t.subrange(0, n - i) =~= s.subrange(i, n));
        assert(t.subrange(n - i, t.len() as int) =~= s.subrange(n, j));
        assert(in_star(c, t));
    }
}

/// A body is empty, at a quotation mark, or starts with a `char`.
pub proof fn lemma_body_first(s: Seq<u32>, i: int, j: int) -> (m: int)
    requires
        body(s, i, j),
    ensures
        i == j ==> m == j,
        i < j ==> char_shape(s, i, m) && m <= j && body(s, m, j),
        s[i] == 0x22 ==> i == j,
{
    let c = p_char();
    let t = s.subrange(i, j);
    if i == j {
        j
    } else {
        let p = choose|p: int| 1 <= p <= t.len() && #[trigger] c(t.subrange(0, p)) && in_star(c, t.subrange(p, t.len() as int));
        assert(t.subrange(0, p) =~= s.subrange(i, i + p));
        assert(t.subrange(p, t.len() as int) =~= s.subrange(i + p, j));
        lemma_char(s, i, i + p);
        i + p
    }
}

/// The code points of `s[i..j]`.
pub open spec fn dec(s: Seq<u32>, i: int, j: int) -> Seq<u32> {
    decoded(s.subrange(i, j))
}

/// What reading one `char`, or a pair of surrogate escapes, adds to the decoded string.
proof fn lemma_dec_step(s: Seq<u32>, i: int, n: int, j: int, c: u32)
    requires
        0 <= i < n <= j <= s.len(),
        ({
            ||| n == i + 1 && s[i] != 0x5C && c == s[i]
            ||| n == i + 2 && s[i] == 0x5C && s[i + 1] != 0x75 && c == short_escape(s[i + 1])
            ||| n == i + 6 && u_escape_at(s, i) && c == u_code(s, i) && !(i + 12 <= j && pair_from(s, i))
            ||| n == i + 12 && pair_from(s, i) && c == 0x10000 + (u_code(s, i) - 0xD800) * 0x400 + (u_code(s, i + 6) - 0xDC00)
        }),
    ensures
        dec(s, i, j) == seq![c] + dec(s, n, j),
{
    let t = s.subrange(i, j);
    assert(t.subrange(n - i, t.len() as int) =~= s.subrange(n, j));
    assert forall|m: int| 0 <= m < t.len() implies #[trigger] t[m] == s[i + m] by {}
    if n == i + 12 {
        assert(pair_at_start(t));
    } else if n == i + 6 {
        assert(u_escape_at(t, 0));
        assert(u_code(t, 0) == u_code(s, i));
        if pair_at_start(t) {
            assert(pair_from(s, i));
        }
    } else if n == i + 2 {
        assert(!u_escape_at(t, 0));
    }
}

/// A pair of surrogate escapes from `i`.
pub open spec fn pair_from(s: Seq<u32>, i: int) -> bool {
    &&& u_escape_at(s, i)
    &&& u_escape_at(s, i + 6)
    &&& 0xD800 <= u_code(s, i) <= 0xDBFF
    &&& 0xDC00 <= u_code(s, i + 6) <= 0xDFFF
}

/// Two bodies from `i` end at the same place.
proof fn lemma_body_same(s: Seq<u32>, i: int, j: int, j2: int)
    requires
        body(s, i, j),
        body(s, i, j2),
    ensures
        j == j2,
    decreases j - i,
{
    let m = lemma_body_first(s, i, j);
    let m2 = lemma_body_first(s, i, j2);
    if i < j {
        assert(m == m2);
        lemma_body_same(s, m, j, j2);
    }
}

/// Two strings at `k` are the same one.
pub proof fn lemma_string_same(s: Seq<u32>, k: int, c: Seq<u32>, j: int, c2: Seq<u32>, j2: int)
    requires
        at(string_text(c), s, k, j),
        at(string_text(c2), s, k, j2),
    ensures
        c == c2,
        j == j2,
{
    assert(at(p_string(), s, k, j) && at(p_string(), s, k, j2));
    lemma_string_body(s, k, j);
    lemma_string_body(s, k, j2);
    lemma_body_same(s, k + 1, j - 1, j2 - 1);
}

// --- The reader -----------------------------------------------------------------------------------

/// The value of a `HEXDIG`, or `None` for another character.
fn hex_value(c: u32) -> (r: Option<u32>)
    ensures
        match r {
            Some(d) => hex(c) && d == hex_digit(c) && d < 16,
            None => !hex(c),
        },
{
    if 0x30 <= c && c <= 0x39 {
        Some(c - 0x30)
    } else if 0x41 <= c && c <= 0x46 {
        Some(c - 0x41 + 10)
    } else if 0x61 <= c && c <= 0x66 {
        Some(c - 0x61 + 10)
    } else {
        None
    }
}

/// The code of the `\u` escape at `i`, or `None` if there is none.
fn u_value(s: &[u32], i: usize) -> (r: Option<u32>)
    requires
        i <= s@.len(),
    ensures
        match r {
            Some(c) => u_at(s@, i as int) && c == u_code(s@, i as int) && c <= 0xFFFF,
            None => !u_at(s@, i as int),
        },
{
    if s.len() - i < 6 || s[i] != 0x5C || s[i + 1] != 0x75 {
        return None;
    }
    match (hex_value(s[i + 2]), hex_value(s[i + 3]), hex_value(s[i + 4]), hex_value(s[i + 5])) {
        (Some(a), Some(b), Some(c), Some(d)) => Some(a * 4096 + b * 256 + c * 16 + d),
        _ => None,
    }
}

/// The character a two-character escape stands for, or `None` if `c` is not one's second character.
fn short_value(c: u32) -> (r: Option<u32>)
    ensures
        match r {
            Some(d) => short(c) && d == short_escape(c),
            None => !short(c),
        },
{
    if c == 0x22 || c == 0x5C || c == 0x2F {
        Some(c)
    } else if c == 0x62 {
        Some(0x08)
    } else if c == 0x66 {
        Some(0x0C)
    } else if c == 0x6E {
        Some(0x0A)
    } else if c == 0x72 {
        Some(0x0D)
    } else if c == 0x74 {
        Some(0x09)
    } else {
        None
    }
}

/// One `char` at `i`, or a pair of surrogate escapes: the code point and the position after it.
fn next_char(s: &[u32], i: usize) -> (r: Option<(u32, usize)>)
    requires
        i < s@.len(),
        s@[i as int] != 0x22,
    ensures
        match r {
            Some((c, n)) => i < n <= s@.len() && (forall|j: int| #[trigger] body(s@, i as int, j) <==> body(s@, n as int, j)) && (forall|j: int| #[trigger]
                body(s@, i as int, j) ==> n <= j && dec(s@, i as int, j) == seq![c] + dec(s@, n as int, j)),
            None => forall|j: int| ! #[trigger] body(s@, i as int, j),
        },
{
    let ghost t = s@;
    let ghost k = i as int;
    let a = s[i];
    if a != 0x5C {
        if a < 0x20 || a > 0x10FFFF {
            proof {
                lemma_no_char(t, k);
            }
            return None;
        }
        proof {
            assert(char_shape(t, k, k + 1));
            assert forall|j: int| #[trigger] body(t, k, j) implies k + 1 <= j && dec(t, k, j) == seq![a] + dec(t, k + 1, j) by {
                let m = lemma_body_first(t, k, j);
                lemma_dec_step(t, k, k + 1, j, a);
            }
            assert forall|j: int| #[trigger] body(t, k, j) <==> body(t, k + 1, j) by {
                lemma_body_step(t, k, k + 1, j);
            }
        }
        return Some((a, i + 1));
    }
    if s.len() - i < 2 {
        proof {
            lemma_no_char(t, k);
        }
        return None;
    }
    if s[i + 1] != 0x75 {
        return match short_value(s[i + 1]) {
            None => {
                proof {
                    lemma_no_char(t, k);
                }
                None
            },
            Some(c) => {
                proof {
                    assert(char_shape(t, k, k + 2));
                    assert forall|j: int| #[trigger] body(t, k, j) implies k + 2 <= j && dec(t, k, j) == seq![c] + dec(t, k + 2, j) by {
                        let m = lemma_body_first(t, k, j);
                        lemma_dec_step(t, k, k + 2, j, c);
                    }
                    assert forall|j: int| #[trigger] body(t, k, j) <==> body(t, k + 2, j) by {
                        lemma_body_step(t, k, k + 2, j);
                    }
                }
                Some((c, i + 2))
            },
        };
    }
    match u_value(s, i) {
        None => {
            proof {
                lemma_no_char(t, k);
            }
            None
        },
        Some(c) => {
            proof {
                assert(char_shape(t, k, k + 6));
                assert forall|j: int| #[trigger] body(t, k, j) <==> body(t, k + 6, j) by {
                    lemma_body_step(t, k, k + 6, j);
                }
            }
            let next = if 0xD800 <= c && c <= 0xDBFF {
                u_value(s, i + 6)
            } else {
                None
            };
            match next {
                Some(d) if 0xDC00 <= d && d <= 0xDFFF => {
                    let e: u32 = 0x10000 + (c - 0xD800) * 0x400 + (d - 0xDC00);
                    proof {
                        assert(char_shape(t, k + 6, k + 12));
                        assert forall|j: int| #[trigger] body(t, k, j) <==> body(t, k + 12, j) by {
                            lemma_body_step(t, k, k + 6, j);
                            lemma_body_step(t, k + 6, k + 12, j);
                        }
                        assert forall|j: int| #[trigger] body(t, k, j) implies k + 12 <= j && dec(t, k, j) == seq![e] + dec(t, k + 12, j) by {
                            let m = lemma_body_first(t, k, j);
                            lemma_body_step(t, k, k + 6, j);
                            let m2 = lemma_body_first(t, k + 6, j);
                            assert(pair_from(t, k));
                            lemma_dec_step(t, k, k + 12, j, e);
                        }
                    }
                    return Some((e, i + 12));
                },
                _ => {},
            }
            proof {
                assert forall|j: int| #[trigger] body(t, k, j) implies k + 6 <= j && dec(t, k, j) == seq![c] + dec(t, k + 6, j) by {
                    let m = lemma_body_first(t, k, j);
                    lemma_body_step(t, k, k + 6, j);
                    if k + 12 <= j && pair_from(t, k) {
                        let m2 = lemma_body_first(t, k + 6, j);
                        assert(u_at(t, k + 6));
                    }
                    lemma_dec_step(t, k, k + 6, j, c);
                }
            }
            Some((c, i + 6))
        },
    }
}

/// Where no `char` starts and there is no quotation mark, there is no body.
proof fn lemma_no_char(s: Seq<u32>, i: int)
    requires
        0 <= i < s.len(),
        s[i] != 0x22,
        forall|j: int| ! #[trigger] char_shape(s, i, j),
    ensures
        forall|j: int| ! #[trigger] body(s, i, j),
{
    assert forall|j: int| ! #[trigger] body(s, i, j) by {
        if body(s, i, j) {
            let m = lemma_body_first(s, i, j);
        }
    }
}

/// The string at `k`: its code points and the position after it, the only ones there are, or `None` if
/// there is none. The cost is at most two steps for each character read.
pub fn read_string(s: &[u32], k: usize) -> (r: (Option<(Vec<u32>, usize)>, Ghost<nat>))
    requires
        k <= s@.len(),
    ensures
        match r.0 {
            Some((c, e)) => {
                &&& k < e <= s@.len()
                &&& at(string_text(c@), s@, k as int, e as int)
                &&& forall|c2: Seq<u32>, j: int| #[trigger] at(string_text(c2), s@, k as int, j) ==> c2 == c@ && j == e
                &&& r.1@ <= 2 * (e - k)
            },
            None => {
                &&& forall|c2: Seq<u32>, j: int| ! #[trigger] at(string_text(c2), s@, k as int, j)
                &&& r.1@ <= 2 * (s@.len() - k) + 1
            },
        },
{
    let ghost t = s@;
    let ghost b = k + 1;
    if k >= s.len() || s[k] != 0x22 {
        proof {
            assert forall|c2: Seq<u32>, j: int| ! #[trigger] at(string_text(c2), t, k as int, j) by {
                lemma_string_body(t, k as int, j);
            }
        }
        return (None, Ghost(1));
    }
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = k + 1;
    let ghost mut cost: nat = 0;
    proof {
        assert forall|j: int| #[trigger] body(t, b, j) implies dec(t, b, j) == out@ + dec(t, i as int, j) by {
            assert(out@ + dec(t, b, j) =~= dec(t, b, j));
        }
    }
    while i < s.len() && s[i] != 0x22
        invariant
            t == s@,
            b == k + 1,
            b <= i <= t.len(),
            k < t.len(),
            t[k as int] == 0x22,
            cost <= 2 * (i - b),
            forall|j: int| #[trigger] body(t, b, j) <==> body(t, i as int, j),
            forall|j: int| #[trigger] body(t, b, j) ==> dec(t, b, j) == out@ + dec(t, i as int, j),
        decreases t.len() - i,
    {
        let ghost before = out@;
        let ghost i0 = i as int;
        match next_char(s, i) {
            None => {
                proof {
                    assert forall|c2: Seq<u32>, j: int| ! #[trigger] at(string_text(c2), t, k as int, j) by {
                        lemma_string_body(t, k as int, j);
                        assert(body(t, b, j - 1) <==> body(t, i0, j - 1));
                    }
                }
                return (None, Ghost(cost + 1));
            },
            Some((c, n)) => {
                out.push(c);
                proof {
                    assert forall|j: int| #[trigger] body(t, b, j) <==> body(t, n as int, j) by {
                        assert(body(t, i0, j) <==> body(t, n as int, j));
                    }
                    assert forall|j: int| #[trigger] body(t, b, j) implies dec(t, b, j) == out@ + dec(t, n as int, j) by {
                        assert(body(t, i0, j));
                        assert(before + (seq![c] + dec(t, n as int, j)) =~= out@ + dec(t, n as int, j));
                    }
                    cost = cost + 2;
                }
                i = n;
            },
        }
    }
    let ghost e = i as int;
    if i >= s.len() {
        proof {
            assert forall|c2: Seq<u32>, j: int| ! #[trigger] at(string_text(c2), t, k as int, j) by {
                lemma_string_body(t, k as int, j);
                assert(body(t, b, j - 1) <==> body(t, e, j - 1));
            }
        }
        return (None, Ghost(cost + 1));
    }
    proof {
        assert(t.subrange(e, e).len() == 0);
        assert(body(t, e, e));
        assert(body(t, b, e));
        assert(dec(t, e, e) =~= Seq::empty());
        assert(out@ + dec(t, e, e) =~= out@);
        lemma_string_body(t, k as int, e + 1);
        assert forall|c2: Seq<u32>, j: int| #[trigger] at(string_text(c2), t, k as int, j) implies c2 == out@ && j == e + 1 by {
            lemma_string_body(t, k as int, j);
            assert(body(t, b, j - 1) <==> body(t, e, j - 1));
            let m = lemma_body_first(t, e, j - 1);
            assert(t.subrange(k as int, j).subrange(1, j - k - 1) =~= t.subrange(b, j - 1));
        }
        assert(t.subrange(k as int, e + 1).subrange(1, e + 1 - k - 1) =~= t.subrange(b, e));
    }
    (Some((out, i + 1)), Ghost(cost + 1))
}

} // verus!
