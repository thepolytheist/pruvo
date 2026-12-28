//! Quoted scalars: [107] to [125]. `dq` is whether it is double-quoted.

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::fold::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::keys::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::quotes1::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::interp::recursion::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

pub open spec fn quote(dq: bool) -> u32 {
    if dq {
        0x22
    } else {
        0x27
    }
}

pub open spec fn quote_char(dq: bool) -> char {
    if dq {
        '"'
    } else {
        '\''
    }
}

/// `nb-double-char` or `nb-single-char`.
pub open spec fn text_char(dq: bool) -> P {
    if dq {
        p_nb_double_char()
    } else {
        p_nb_single_char()
    }
}

/// `m` hexadecimal digits from `i` on.
pub open spec fn hexes(t: Seq<u32>, i: int, m: int) -> bool {
    i + m <= t.len() && forall|k: int| i <= k < i + m ==> is_ns_hex_digit(#[trigger] t[k])
}

/// How many digits the escape with the letter `c` has.
pub open spec fn hex_len(c: u32) -> int {
    if c == 'x' as u32 {
        2
    } else if c == 'u' as u32 {
        4
    } else if c == 'U' as u32 {
        8
    } else {
        0
    }
}

/// The character of a quoted scalar at `i`: where it ends, and what it stands for.
pub open spec fn quoted_at(dq: bool, t: Seq<u32>, i: int) -> Option<(int, u32)> {
    if !(0 <= i < t.len()) {
        None
    } else if dq && t[i] == 0x5C {
        if i + 1 >= t.len() {
            None
        } else if short_escape(t[i + 1]) is Some {
            Some((i + 2, short_escape(t[i + 1])->0))
        } else if hex_len(t[i + 1]) > 0 && hexes(t, i + 2, hex_len(t[i + 1])) {
            Some(
                (
                    i + 2 + hex_len(t[i + 1]),
                    hex_value(t.subrange(i + 2, i + 2 + hex_len(t[i + 1]))) as u32,
                ),
            )
        } else {
            None
        }
    } else if t[i] == quote(dq) {
        if !dq && i + 1 < t.len() && t[i + 1] == 0x27 {
            Some((i + 2, 0x27))
        } else {
            None
        }
    } else if is_nb_json(t[i]) {
        Some((i + 1, t[i]))
    } else {
        None
    }
}

/// What follows a single-quoted scalar is no `'`.
pub open spec fn unquoted(dq: bool, t: Seq<u32>, k: K) -> bool {
    dq || forall|j: int, o: Seq<Item>|
        0 < j < t.len() && t[j - 1] == 0x27 && t[j] == 0x27 ==> #[trigger] k(j, o) == none()
}

// --- One character --------------------------------------------------------------------------------

/// `m` digits, then `m` digits.
proof fn run_hexes(m: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        m == 2 || m == 4 || m == 8,
    ensures
        run(
            if m == 2 {
                hex2()
            } else if m == 4 {
                hex4()
            } else {
                hex8()
            },
            t,
            i,
            k,
        ) == when(hexes(t, i, m), k(i + m, cs(t, i, i + m))),
    decreases m,
{
    let h = |c: u32| is_ns_hex_digit(c);
    if m == 2 {
        let l = then(emit(h), t, k);
        run_cat(emit(h), emit(h), t, i, k);
        run_emits(h, t, i, l);
        if i < t.len() {
            let one = seq![Item::Char(t[i])];
            assert(l(i + 1, one) == run(emit(h), t, i + 1, pre(one, k)));
            run_emits(h, t, i + 1, pre(one, k));
            if i + 1 < t.len() {
                lemma_cs_one(t, i);
                lemma_cs_one(t, i + 1);
                lemma_cs_add(t, i, i + 1, i + 2);
            }
        }
        if hexes(t, i, 2) {
            assert(is_ns_hex_digit(t[i]) && is_ns_hex_digit(t[i + 1]));
        }
    } else {
        let d = m / 2;
        let a = if m == 4 {
            hex2()
        } else {
            hex4()
        };
        let l = then(a, t, k);
        run_cat(a, a, t, i, k);
        run_hexes(d, t, i, l);
        if hexes(t, i, d) {
            let o = cs(t, i, i + d);
            run_hexes(d, t, i + d, pre(o, k));
            if hexes(t, i + d, d) {
                lemma_cs_add(t, i, i + d, i + m);
            }
        }
        if hexes(t, i, m) {
            assert(hexes(t, i, d) && hexes(t, i + d, d));
        }
        if hexes(t, i, d) && hexes(t, i + d, d) {
            assert forall|k: int| i <= k < i + m implies is_ns_hex_digit(#[trigger] t[k]) by {
                if k < i + d {
                } else {
                }
            }
        }
    }
}

/// `wrapped` where `w` gives one item for each text.
pub proof fn wrapped_one(w: spec_fn(Seq<Item>, Item) -> bool, k: K, j: int, o: Seq<Item>, x: Item)
    requires
        w(o, x),
        forall|y: Item| #[trigger] w(o, y) ==> y == x,
    ensures
        wrapped(w, k)(j, o) == k(j, seq![x]),
{
    assert(wrapped(w, k)(j, o) =~= k(j, seq![x]));
}

pub proof fn lemma_chars_inj(a: Seq<u32>, b: Seq<u32>)
    requires
        chars(a) == chars(b),
    ensures
        a == b,
{
    assert(chars(a).len() == a.len() && chars(b).len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(chars(a)[i] == Item::Char(a[i]));
        assert(chars(b)[i] == Item::Char(b[i]));
    }
    assert(a =~= b);
}

proof fn run_hex_char(m: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        m == 2 || m == 4 || m == 8,
    ensures
        run(
            hex_char(
                if m == 2 {
                    hex2()
                } else if m == 4 {
                    hex4()
                } else {
                    hex8()
                },
            ),
            t,
            i,
            k,
        ) == when(
            hexes(t, i, m),
            k(i + m, seq![Item::Char(hex_value(t.subrange(i, i + m)) as u32)]),
        ),
{
    let a = if m == 2 {
        hex2()
    } else if m == 4 {
        hex4()
    } else {
        hex8()
    };
    let w = |o: Seq<Item>, x: Item|
        exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Char(hex_value(c) as u32);
    assert(hex_char(a) == g_node(a, w));
    run_node(a, w, t, i, k);
    run_hexes(m, t, i, wrapped(w, k));
    if hexes(t, i, m) {
        let c = t.subrange(i, i + m);
        let x = Item::Char(hex_value(c) as u32);
        assert(w(chars(c), x));
        assert forall|y: Item| #[trigger] w(chars(c), y) implies y == x by {
            let d = choose|d: Seq<u32>| chars(c) == #[trigger] chars(d) && y == Item::Char(
                hex_value(d) as u32,
            );
            lemma_chars_inj(c, d);
        }
        wrapped_one(w, k, i + m, chars(c), x);
    }
}

proof fn run_letter_hex(c: char, m: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        m == 2 || m == 4 || m == 8,
    ensures
        run(
            g_cat(
                ch(c),
                hex_char(
                    if m == 2 {
                        hex2()
                    } else if m == 4 {
                        hex4()
                    } else {
                        hex8()
                    },
                ),
            ),
            t,
            i,
            k,
        ) == when(
            i < t.len() && t[i] == c as u32 && hexes(t, i + 1, m),
            k(i + 1 + m, seq![Item::Char(hex_value(t.subrange(i + 1, i + 1 + m)) as u32)]),
        ),
{
    let h = hex_char(
        if m == 2 {
            hex2()
        } else if m == 4 {
            hex4()
        } else {
            hex8()
        },
    );
    let l = then(h, t, k);
    run_cat(ch(c), h, t, i, k);
    run_ch(c, t, i, l);
    if i < t.len() {
        assert(l(i + 1, e()) == run(h, t, i + 1, pre(e(), k)));
        run_hex_char(m, t, i + 1, k);
    }
}

pub proof fn run_text_char(dq: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(text_char(dq), t, i, k) == match quoted_at(dq, t, i) {
            Some((m, c)) => k(m, seq![Item::Char(c)]),
            None => none(),
        },
{
    if dq {
        let a = |c: u32| is_nb_json(c) && c != '\\' as u32 && c != '"' as u32;
        let s = |c: u32| short_escape(c) is Some;
        let v = |c: u32| seq![Item::Char(short_escape(c)->0)];
        let r2 = g_alt(p_ns_esc_16_bit(), p_ns_esc_32_bit());
        let r1 = g_alt(p_ns_esc_8_bit(), r2);
        let r0 = g_alt(g_emit(s, v), r1);
        run_alt(p_c_ns_esc_char(), emit(a), t, i, k);
        run_emits(a, t, i, k);
        run_cat(ch('\\'), r0, t, i, k);
        run_ch('\\', t, i, then(r0, t, k));
        if i < t.len() {
            assert(then(r0, t, k)(i + 1, e()) == run(r0, t, i + 1, pre(e(), k)));
            run_alt(g_emit(s, v), r1, t, i + 1, k);
            run_alt(p_ns_esc_8_bit(), r2, t, i + 1, k);
            run_alt(p_ns_esc_16_bit(), p_ns_esc_32_bit(), t, i + 1, k);
            run_emit(s, v, t, i + 1, k);
            run_letter_hex('x', 2, t, i + 1, k);
            run_letter_hex('u', 4, t, i + 1, k);
            run_letter_hex('U', 8, t, i + 1, k);
        }
    } else {
        let a = |c: u32| is_nb_json(c) && c != '\'' as u32;
        run_alt(p_c_quoted_quote(), emit(a), t, i, k);
        run_emits(a, t, i, k);
        let l = then(emit_ch('\''), t, k);
        run_cat(ch('\''), emit_ch('\''), t, i, k);
        run_ch('\'', t, i, l);
        if i < t.len() {
            assert(l(i + 1, e()) == run(emit_ch('\''), t, i + 1, pre(e(), k)));
            run_emit_ch('\'', t, i + 1, k);
        }
    }
}

pub proof fn lemma_quoted_at(dq: bool, t: Seq<u32>, i: int)
    ensures
        quoted_at(dq, t, i) is Some ==> 0 <= i < (quoted_at(dq, t, i)->0).0 <= t.len(),
{
}

/// The same, without white space.
pub proof fn run_solid_char(dq: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(solid_part(text_char(dq)), t, i, k) == match quoted_at(dq, t, i) {
            Some((m, c)) => when(!is_s_white(t[i]), k(m, seq![Item::Char(c)])),
            None => none(),
        },
{
    let d = text_char(dq);
    let b = skip(|c: u32| is_s_white(c));
    run_text_char(dq, t, i, k);
    if i < t.len() && is_s_white(t[i]) {
        double_whites();
        single_whites();
        assert forall|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] solid_part(d)(t, i, j, o) implies k(j, o) == none() by {
            assert(white_content()(t, i, j, o));
            assert(b(t, i, j, e()));
        }
        run_none(solid_part(d), t, i, k);
    } else {
        run_same(solid_part(d), d, t, i, k, k);
    }
}

// --- The lines ------------------------------------------------------------------------------------

/// [115] or [124]: the next line.
pub open spec fn next_line(dq: bool, n: int) -> P {
    if dq {
        p_s_double_next_line(n)
    } else {
        p_s_single_next_line(n)
    }
}

/// `s-double-next-line(n) | s-white*`, after the words of a line.
pub open spec fn line_end(dq: bool, n: int) -> P {
    g_alt(next_line(dq, n), g_star(white_content()))
}

/// The rest of a scalar inside a line, with its closing quote.
pub open spec fn in_quotes(dq: bool, n: int) -> P {
    g_cat(g_cat(words(text_char(dq)), line_end(dq, n)), ch(quote_char(dq)))
}

/// What a line has, after its white space.
pub open spec fn line_text(dq: bool, n: int) -> P {
    g_opt(cat3(solid_part(text_char(dq)), words(text_char(dq)), line_end(dq, n)))
}

/// The rest of a scalar where a line starts, after its white space.
pub open spec fn at_line(dq: bool, n: int) -> P {
    g_cat(line_text(dq, n), ch(quote_char(dq)))
}

/// Where a scalar's closing quote is.
pub open spec fn closes(dq: bool, t: Seq<u32>, i: int) -> bool {
    0 <= i < t.len() && t[i] == quote(dq) && quoted_at(dq, t, i) is None
}

/// An escaped line break at `w`, [112]: where the text goes on, and how many empty lines there are.
pub open spec fn escaped_break(n: int, t: Seq<u32>, w: int) -> Option<(int, nat)> {
    let q = w + 1 + brk(t, w + 1);
    let p = after_empties(true, n, t, q);
    if 0 <= w < t.len() && t[w] == 0x5C && brk(t, w + 1) > 0 && spaces(t, p) >= n {
        Some((wend(t, p), empties(true, n, t, q)))
    } else {
        None
    }
}

proof fn run_close(dq: bool, t: Seq<u32>, i: int, k: K)
    ensures
        run(ch(quote_char(dq)), t, i, k) == when(0 <= i < t.len() && t[i] == quote(dq), k(i + 1, e())),
{
    run_ch(quote_char(dq), t, i, k);
}

/// The start of a line's text.
pub proof fn run_at_line(dq: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        unquoted(dq, t, k),
    ensures
        run(at_line(dq, n), t, i, k) == (if closes(dq, t, i) {
            k(i + 1, e())
        } else {
            match quoted_at(dq, t, i) {
                Some((m, c)) => when(
                    !is_s_white(t[i]),
                    run(in_quotes(dq, n), t, m, pre(seq![Item::Char(c)], k)),
                ),
                None => none(),
            }
        }),
{
    let q = ch(quote_char(dq));
    let d = text_char(dq);
    let l = then(q, t, k);
    let u = g_cat(words(d), line_end(dq, n));
    run_cat(line_text(dq, n), q, t, i, k);
    run_opt(g_cat(solid_part(d), u), t, i, l);
    assert(l(i, e()) == run(q, t, i, pre(e(), k)));
    run_close(dq, t, i, k);
    run_cat(solid_part(d), u, t, i, l);
    run_solid_char(dq, t, i, then(u, t, l));
    match quoted_at(dq, t, i) {
        Some((m, c)) => {
            let one = seq![Item::Char(c)];
            lemma_then_pre(q, t, one, k);
            run_cat(u, q, t, m, pre(one, k));
        },
        None => {},
    }
}

/// [113] or [74]: the line break, and what it stands for.
proof fn run_line_break(dq: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        tight(t, k),
    ensures
        run(
            if dq {
                p_s_double_break(n)
            } else {
                p_s_flow_folded(n)
            },
            t,
            i,
            k,
        ) == (if dq && escaped_break(n, t, wend(t, i)) is Some {
            let (j, c) = escaped_break(n, t, wend(t, i))->0;
            k(j, cs(t, i, wend(t, i)) + chars(lfs(c)))
        } else {
            match folded(n, t, i) {
                Some((j, x)) => k(j, chars(x)),
                None => none(),
            }
        }),
{
    run_folded(n, t, i, k);
    lemma_cend(whites(), t, i);
    if dq {
        let w = wend(t, i);
        let g = g_cat(g_star(p_l_empty(n, Ctx::FlowIn)), p_s_flow_line_prefix(n));
        let h = g_cat(p_b_non_content(), g);
        let u = g_cat(ch('\\'), h);
        let l = then(u, t, k);
        assert(white_content() == emit(whites()));
        run_alt(p_s_double_escaped(n), p_s_flow_folded(n), t, i, k);
        run_cat(g_star(white_content()), u, t, i, k);
        assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() && !(j < t.len() && t[j] == 0x5C) implies #[trigger] l(
            j,
            o,
        ) == none() by {
            run_cat(ch('\\'), h, t, j, pre(o, k));
            run_ch('\\', t, j, then(h, t, pre(o, k)));
        }
        assert forall|j: int| i <= j < w implies #[trigger] l(j, cs(t, i, j)) == none() by {
            assert(is_s_white(t[j]));
        }
        run_star_emit(whites(), t, i, l);
        if w < t.len() && t[w] == 0x5C {
            let o = cs(t, i, w);
            let m = pre(o, k);
            run_cat(ch('\\'), h, t, w, m);
            run_ch('\\', t, w, then(h, t, m));
            assert(then(h, t, m)(w + 1, e()) == run(h, t, w + 1, pre(e(), m)));
            run_cat(p_b_non_content(), g, t, w + 1, m);
            run_b_break(t, w + 1, then(g, t, m));
            if brk(t, w + 1) > 0 {
                lemma_brk_starts(t, w + 1);
                let q = w + 1 + brk(t, w + 1);
                assert(then(g, t, m)(q, e()) == run(g, t, q, pre(e(), m)));
                lemma_tight_pre(t, k, o);
                run_empties_prefix(n, t, q, m);
            }
        }
    }
}

/// The next line of the scalar, and what follows it.
proof fn run_next_line(dq: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        tight(t, then(line_text(dq, n), t, k)),
    ensures
        run(next_line(dq, n), t, i, k) == (if dq && escaped_break(n, t, wend(t, i)) is Some {
            let (j, c) = escaped_break(n, t, wend(t, i))->0;
            then(line_text(dq, n), t, k)(j, cs(t, i, wend(t, i)) + chars(lfs(c)))
        } else {
            match folded(n, t, i) {
                Some((j, x)) => then(line_text(dq, n), t, k)(j, chars(x)),
                None => none(),
            }
        }),
{
    let b = if dq {
        p_s_double_break(n)
    } else {
        p_s_flow_folded(n)
    };
    let u = g_cat(b, line_text(dq, n));
    assert forall|j: int, o: Seq<Item>|
        0 <= i <= j <= t.len() implies #[trigger] next_line(dq, n)(t, i, j, o) == u(t, i, j, o) by {
        if dq {
            lemma_double_next_line(n, t, i, j, o);
        } else {
            lemma_single_next_line(n, t, i, j, o);
        }
    }
    run_same(next_line(dq, n), u, t, i, k, k);
    run_cat(b, line_text(dq, n), t, i, k);
    run_line_break(dq, n, t, i, then(line_text(dq, n), t, k));
}

/// `s-white* a`, before what follows.
proof fn run_word(dq: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(g_cat(g_star(white_content()), solid_part(text_char(dq))), t, i, k) == match quoted_at(
            dq,
            t,
            wend(t, i),
        ) {
            Some((m, c)) => k(m, cs(t, i, wend(t, i)).push(Item::Char(c))),
            None => none(),
        },
{
    let a = solid_part(text_char(dq));
    let l = then(a, t, k);
    let w = wend(t, i);
    assert(white_content() == emit(whites()));
    run_cat(g_star(white_content()), a, t, i, k);
    lemma_cend(whites(), t, i);
    assert forall|j: int| i <= j < w implies #[trigger] l(j, cs(t, i, j)) == none() by {
        assert(is_s_white(t[j]));
        run_solid_char(dq, t, j, pre(cs(t, i, j), k));
    }
    run_star_emit(whites(), t, i, l);
    run_solid_char(dq, t, w, pre(cs(t, i, w), k));
    match quoted_at(dq, t, w) {
        Some((m, c)) => {
            assert(cs(t, i, w) + seq![Item::Char(c)] =~= cs(t, i, w).push(Item::Char(c)));
        },
        None => {},
    }
}

/// One step inside a line: a character, the closing quote, or a line break.
pub proof fn run_in_quotes(dq: bool, n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= 0,
        unquoted(dq, t, k),
    ensures
        run(in_quotes(dq, n), t, i, k) == ({
            let w = wend(t, i);
            if closes(dq, t, w) {
                k(w + 1, cs(t, i, w))
            } else if quoted_at(dq, t, w) is Some {
                let (m, c) = quoted_at(dq, t, w)->0;
                run(in_quotes(dq, n), t, m, pre(cs(t, i, w).push(Item::Char(c)), k))
            } else if dq && escaped_break(n, t, w) is Some {
                let (j, c) = escaped_break(n, t, w)->0;
                run(at_line(dq, n), t, j, pre(cs(t, i, w) + chars(lfs(c)), k))
            } else {
                match folded(n, t, i) {
                    Some((j, x)) => run(at_line(dq, n), t, j, pre(chars(x), k)),
                    None => none(),
                }
            }
        }),
{
    let q = ch(quote_char(dq));
    let word = g_cat(g_star(white_content()), solid_part(text_char(dq)));
    let en = line_end(dq, n);
    let l = then(q, t, k);
    let m = then(en, t, l);
    let w = wend(t, i);
    lemma_cend(whites(), t, i);
    run_cat(g_cat(words(text_char(dq)), en), q, t, i, k);
    run_cat(words(text_char(dq)), en, t, i, l);
    run_star(word, t, i, m);
    run_word(dq, t, i, again(word, t, i, m));
    assert(m(i, e()) == run(en, t, i, pre(e(), l)));
    run_alt(next_line(dq, n), g_star(white_content()), t, i, l);
    // White space, then the closing quote.
    assert forall|j: int, o: Seq<Item>| #[trigger] l(j, o) == when(
        0 <= j < t.len() && t[j] == quote(dq),
        k(j + 1, o),
    ) by {
        run_close(dq, t, j, pre(o, k));
        assert(o + e() =~= o);
    }
    assert(white_content() == emit(whites()));
    assert forall|j: int| i <= j < w implies #[trigger] l(j, cs(t, i, j)) == none() by {
        assert(is_s_white(t[j]));
    }
    run_star_emit(whites(), t, i, l);
    // The next line.
    let z = then(line_text(dq, n), t, l);
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] z(j, o) == run(
        at_line(dq, n),
        t,
        j,
        pre(o, k),
    ) by {
        run_cat(line_text(dq, n), q, t, j, pre(o, k));
        lemma_then_pre(q, t, o, k);
    }
    assert(tight(t, z)) by {
        assert forall|j: int, o: Seq<Item>|
            !(0 <= j < t.len()) || is_s_white(t[j]) || is_b_char(t[j]) implies #[trigger] z(j, o)
            == none() by {
            if 0 <= j <= t.len() {
                lemma_unquoted_pre(dq, t, k, o);
                run_at_line(dq, n, t, j, pre(o, k));
            } else {
                run_none(line_text(dq, n), t, j, pre(o, l));
            }
        }
    }
    run_next_line(dq, n, t, i, l);
    lemma_folded(n, t, i);
    if quoted_at(dq, t, w) is Some {
        let (v, c) = quoted_at(dq, t, w)->0;
        let o = cs(t, i, w).push(Item::Char(c));
        run_cat(g_cat(words(text_char(dq)), en), q, t, v, pre(o, k));
        run_cat(words(text_char(dq)), en, t, v, then(q, t, pre(o, k)));
        lemma_then_pre(q, t, o, k);
        lemma_then_pre(en, t, o, l);
        assert(l(w, cs(t, i, w)) == none());
    }
    if escaped_break(n, t, w) is Some {
        let (j, c) = escaped_break(n, t, w)->0;
        lemma_escaped_break(n, t, w);
    }
}

pub proof fn lemma_unquoted_pre(dq: bool, t: Seq<u32>, k: K, o: Seq<Item>)
    requires
        unquoted(dq, t, k),
    ensures
        unquoted(dq, t, pre(o, k)),
{
}

pub proof fn lemma_escaped_break(n: int, t: Seq<u32>, w: int)
    ensures
        escaped_break(n, t, w) is Some ==> w < (escaped_break(n, t, w)->0).0 <= t.len()
            && (escaped_break(n, t, w)->0).1 <= (escaped_break(n, t, w)->0).0 - w,
{
    if 0 <= w < t.len() && t[w] == 0x5C && brk(t, w + 1) > 0 {
        lemma_brk_starts(t, w + 1);
        let q = w + 1 + brk(t, w + 1);
        lemma_after_empties(true, n, t, q);
        lemma_cend(whites(), t, after_empties(true, n, t, q));
    }
}

/// [109] or [120], before it is made a scalar.
pub proof fn run_quoted(dq: bool, n: int, inner: bool, t: Seq<u32>, i: int, k: K)
    ensures
        run(
            if dq {
                cat3(ch('"'), p_nb_double_text(n, node_ctx(inner)), ch('"'))
            } else {
                cat3(ch('\''), p_nb_single_text(n, node_ctx(inner)), ch('\''))
            },
            t,
            i,
            k,
        ) == when(
            0 <= i < t.len() && t[i] == quote(dq),
            run(in_quotes(dq, n), t, i + 1, k),
        ),
{
    let q = ch(quote_char(dq));
    let r = in_quotes(dq, n);
    run_cat(q, r, t, i, k);
    run_close(dq, t, i, then(r, t, k));
    assert(then(r, t, k)(i + 1, e()) == run(r, t, i + 1, pre(e(), k)));
}

} // verus!
