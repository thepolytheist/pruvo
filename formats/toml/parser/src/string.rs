//! Reading a string: where it ends and the code points it stands for.
//!
//! The four kinds differ in their quotation mark, `"` or `'`, and in how many of them delimit it, one
//! or three. [`scan`] finds the end of any of them as a function of the position. `lemma_*_complete`
//! and `lemma_*_sound` prove that it finds exactly the ends the grammar allows, and `read_quoted`
//! computes it.

#[cfg(verus_only)]
use crate::ws::*;
use crate::ws::{newline, skip_ws};
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::pos::*;
#[cfg(verus_only)]
use pruvo_toml_spec::scalar::*;
#[cfg(verus_only)]
use pruvo_toml_spec::syntax::*;
use vstd::prelude::*;

verus! {

// --- The content of a string, piece by piece ------------------------------------------------------

/// `c` stands for itself in a string between marks `q`.
pub open spec fn plain(c: u32, q: u32) -> bool {
    in_comment(c) && c != q && !(q == 0x22 && c == 0x5C)
}

/// `HEXDIG`.
pub open spec fn hex(c: u32) -> bool {
    0x30 <= c <= 0x39 || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66
}

/// The `n` characters from `a` are hexadecimal digits.
pub open spec fn hexes(s: Seq<u32>, a: int, n: int) -> bool {
    0 <= a && a + n <= s.len() && forall|m: int| a <= m < a + n ==> hex(#[trigger] s[m])
}

/// The second character of a two-character escape.
pub open spec fn short(c: u32) -> bool {
    c == 0x22 || c == 0x5C || c == 0x62 || c == 0x65 || c == 0x66 || c == 0x6E || c == 0x72 || c == 0x74
}

/// The length of the escape at `i`, 0 if there is none.
pub open spec fn escape_len(s: Seq<u32>, i: int) -> int {
    if !(0 <= i && i + 1 < s.len() && s[i] == 0x5C) {
        0
    } else if short(s[i + 1]) {
        2
    } else if s[i + 1] == 0x78 && hexes(s, i + 2, 2) {
        4
    } else if s[i + 1] == 0x75 && hexes(s, i + 2, 4) {
        6
    } else if s[i + 1] == 0x55 && hexes(s, i + 2, 8) {
        10
    } else {
        0
    }
}

/// Where the white space and newlines from `p` end.
pub open spec fn blank_end(s: Seq<u32>, p: int) -> int
    decreases s.len() - p,
{
    if 0 <= p < s.len() && is_ws(s[p]) {
        blank_end(s, p + 1)
    } else if nl(s, p) > 0 {
        blank_end(s, p + nl(s, p))
    } else {
        p
    }
}

/// The length of the backslash at `i` with the newline after it, and all the white space and newlines
/// around that, 0 if no newline ends its line.
pub open spec fn trim_len(s: Seq<u32>, i: int) -> int {
    let q = ws_end(s, i + 1);
    if 0 <= i < s.len() && s[i] == 0x5C && nl(s, q) > 0 {
        blank_end(s, q + nl(s, q)) - i
    } else {
        0
    }
}

/// The length of the piece of content at `i`, 0 if there is none: a character that stands for itself,
/// an escape, a newline or a trimmed one. `ml` is whether the string has three marks on each side.
pub open spec fn piece(s: Seq<u32>, i: int, q: u32, ml: bool) -> int {
    if !(0 <= i < s.len()) {
        0
    } else if plain(s[i], q) {
        1
    } else if q == 0x22 && s[i] == 0x5C {
        if escape_len(s, i) > 0 {
            escape_len(s, i)
        } else if ml {
            trim_len(s, i)
        } else {
            0
        }
    } else if ml && s[i] != q {
        nl(s, i)
    } else {
        0
    }
}

/// How many marks `q` there are in a row from `i`.
pub open spec fn marks(s: Seq<u32>, i: int, q: u32) -> int
    decreases s.len() - i,
{
    if 0 <= i < s.len() && s[i] == q {
        1 + marks(s, i + 1, q)
    } else {
        0
    }
}

/// How many marks end a string.
pub open spec fn delim(ml: bool) -> int {
    if ml {
        3
    } else {
        1
    }
}

/// Where the string whose content goes on at `i` ends, after its closing marks. One or two marks are
/// content of a string with three on each side, also just before the closing ones.
pub open spec fn scan(s: Seq<u32>, i: int, q: u32, ml: bool) -> Option<int>
    decreases s.len() - i,
    via scan_moves
{
    if !(0 <= i < s.len()) {
        None
    } else if s[i] == q {
        let r = marks(s, i, q);
        if !ml {
            Some(i + 1)
        } else if r >= 5 {
            Some(i + 5)
        } else if r >= 3 {
            Some(i + r)
        } else if r >= 1 {
            scan(s, i + r, q, ml)
        } else {
            None
        }
    } else if piece(s, i, q, ml) > 0 {
        scan(s, i + piece(s, i, q, ml), q, ml)
    } else {
        None
    }
}

#[via_fn]
proof fn scan_moves(s: Seq<u32>, i: int, q: u32, ml: bool) {
    if 0 <= i < s.len() {
        lemma_piece(s, i, q, ml);
        lemma_marks(s, i, q);
    }
}

proof fn lemma_blank_end(s: Seq<u32>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        p <= blank_end(s, p) <= s.len(),
        nl(s, blank_end(s, p)) == 0,
        blank_end(s, p) < s.len() ==> !is_ws(s[blank_end(s, p)]),
        forall|m: int| p <= m < blank_end(s, p) ==> blank()(#[trigger] s[m]),
        at(star(alt(p_wschar(), p_newline())), s, p, blank_end(s, p)),
    decreases s.len() - p,
{
    let l = alt(p_wschar(), p_newline());
    if p < s.len() && is_ws(s[p]) {
        lemma_blank_end(s, p + 1);
        lemma_wschar(s, p, p + 1);
        assert(at(l, s, p, p + 1));
        lemma_star_cons(l, s, p, p + 1, blank_end(s, p));
    } else if nl(s, p) > 0 {
        let n = p + nl(s, p);
        lemma_blank_end(s, n);
        lemma_nl(s, p, n);
        assert(at(l, s, p, n));
        lemma_star_cons(l, s, p, n, blank_end(s, p));
    } else {
        lemma_star_none(l, s, p);
    }
}

/// White space from `i` to the end of the line, a newline at `n`, and what follows it.
proof fn lemma_trim(s: Seq<u32>, i: int)
    requires
        trim_len(s, i) > 0,
    ensures
        i + 2 <= i + trim_len(s, i) <= s.len(),
        i + 1 <= ws_end(s, i + 1),
        nl(s, ws_end(s, i + 1)) > 0,
        ws_end(s, i + 1) + nl(s, ws_end(s, i + 1)) <= i + trim_len(s, i),
{
    lemma_ws_end(s, i + 1);
    let q = ws_end(s, i + 1);
    lemma_blank_end(s, q + nl(s, q));
}

/// A piece stays inside the text.
pub proof fn lemma_piece(s: Seq<u32>, i: int, q: u32, ml: bool)
    requires
        0 <= i <= s.len(),
    ensures
        0 <= piece(s, i, q, ml),
        i + piece(s, i, q, ml) <= s.len(),
{
    if i < s.len() && s[i] == 0x5C && trim_len(s, i) != 0 {
        let p = ws_end(s, i + 1);
        lemma_ws_end(s, i + 1);
        lemma_blank_end(s, p + nl(s, p));
        lemma_trim(s, i);
    }
}

pub proof fn lemma_marks(s: Seq<u32>, i: int, q: u32)
    requires
        0 <= i <= s.len(),
    ensures
        0 <= marks(s, i, q),
        i + marks(s, i, q) <= s.len(),
        forall|m: int| i <= m < i + marks(s, i, q) ==> #[trigger] s[m] == q,
        i + marks(s, i, q) < s.len() ==> s[i + marks(s, i, q)] != q,
    decreases s.len() - i,
{
    if i < s.len() && s[i] == q {
        lemma_marks(s, i + 1, q);
    }
}

/// Marks from `i` to `m` and no more.
proof fn lemma_marks_are(s: Seq<u32>, i: int, m: int, q: u32)
    requires
        0 <= i <= m <= s.len(),
        forall|k: int| i <= k < m ==> #[trigger] s[k] == q,
        m < s.len() ==> s[m] != q,
    ensures
        marks(s, i, q) == m - i,
    decreases m - i,
{
    if i < m {
        lemma_marks_are(s, i + 1, m, q);
    }
}

/// The end is after the closing marks.
pub proof fn lemma_scan_past(s: Seq<u32>, i: int, q: u32, ml: bool)
    requires
        scan(s, i, q, ml) is Some,
    ensures
        i + delim(ml) <= scan(s, i, q, ml)->Some_0 <= s.len(),
    decreases s.len() - i,
{
    if s[i] == q {
        lemma_marks(s, i, q);
        if ml && marks(s, i, q) < 3 {
            lemma_scan_past(s, i + marks(s, i, q), q, ml);
        }
    } else {
        lemma_piece(s, i, q, ml);
        lemma_scan_past(s, i + piece(s, i, q, ml), q, ml);
    }
}

// --- The pieces are the grammar's -----------------------------------------------------------------

/// The rule for one piece of content.
pub open spec fn content(q: u32, ml: bool) -> Lang {
    if q == 0x22 {
        if ml {
            p_mlb_content()
        } else {
            p_basic_char()
        }
    } else {
        if ml {
            p_mll_content()
        } else {
            p_literal_char()
        }
    }
}

proof fn lemma_hex(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_hexdig(), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && hex(s[i])),
{
    lemma_class_at(|c: u32| 0x30 <= c <= 0x39 || 0x41 <= c <= 0x46 || 0x61 <= c <= 0x66, s, i, j);
}

/// Two matches of `a`, each of which is `n` hexadecimal digits, are `2n` of them.
proof fn lemma_hex_twice(a: Lang, n: int, s: Seq<u32>, i: int, j: int)
    requires
        n > 0,
        forall|x: int, y: int| #[trigger] at(a, s, x, y) <==> (y == x + n && hexes(s, x, n)),
    ensures
        at(cat(a, a), s, i, j) <==> (j == i + 2 * n && hexes(s, i, 2 * n)),
{
    if at(cat(a, a), s, i, j) {
        let m = lemma_cut(a, a, s, i, j);
        assert(hexes(s, i, n) && hexes(s, i + n, n));
    }
    if j == i + 2 * n && hexes(s, i, 2 * n) {
        assert(at(a, s, i, i + n));
        assert(at(a, s, i + n, j));
        lemma_glue(a, a, s, i, i + n, j);
    }
}

proof fn lemma_hexdigs(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_2hexdig(), s, i, j) <==> (j == i + 2 && hexes(s, i, 2)),
        at(p_4hexdig(), s, i, j) <==> (j == i + 4 && hexes(s, i, 4)),
        at(p_8hexdig(), s, i, j) <==> (j == i + 8 && hexes(s, i, 8)),
{
    assert forall|x: int, y: int| #[trigger] at(p_hexdig(), s, x, y) <==> (y == x + 1 && hexes(s, x, 1)) by {
        lemma_hex(s, x, y);
        assert(hexes(s, x, 1) ==> hex(s[x]));
    }
    assert forall|x: int, y: int| #[trigger] at(p_2hexdig(), s, x, y) <==> (y == x + 2 && hexes(s, x, 2)) by {
        lemma_hex_twice(p_hexdig(), 1, s, x, y);
    }
    assert forall|x: int, y: int| #[trigger] at(p_4hexdig(), s, x, y) <==> (y == x + 4 && hexes(s, x, 4)) by {
        lemma_hex_twice(p_2hexdig(), 2, s, x, y);
    }
    lemma_hex_twice(p_4hexdig(), 4, s, i, j);
}

/// A letter and its hexadecimal digits.
proof fn lemma_hex_escape(c: u32, l: Lang, n: int, s: Seq<u32>, i: int, j: int)
    requires
        n > 0,
        forall|x: int, y: int| #[trigger] at(l, s, x, y) <==> (y == x + n && hexes(s, x, n)),
    ensures
        at(cat(ch(c), l), s, i, j) <==> (0 <= i < s.len() && s[i] == c && j == i + 1 + n && hexes(s, i + 1, n)),
{
    if at(cat(ch(c), l), s, i, j) {
        let m = lemma_cut(ch(c), l, s, i, j);
        lemma_ch(c, s, i, m);
    }
    if 0 <= i < s.len() && s[i] == c && j == i + 1 + n && hexes(s, i + 1, n) {
        lemma_ch(c, s, i, i + 1);
        assert(at(l, s, i + 1, j));
        lemma_glue(ch(c), l, s, i, i + 1, j);
    }
}

/// `escape-seq-char` after a backslash at `i - 1`.
proof fn lemma_escape_seq(s: Seq<u32>, i: int, j: int)
    requires
        0 < i,
        i <= s.len(),
        s[i - 1] == 0x5C,
    ensures
        at(p_escape_seq_char(), s, i, j) <==> (escape_len(s, i - 1) > 0 && j == i - 1 + escape_len(s, i - 1)),
{
    let f = |c: u32| c == 0x22 || c == 0x5C || c == 0x62 || c == 0x65 || c == 0x66 || c == 0x6E || c == 0x72 || c == 0x74;
    lemma_class_at(f, s, i, j);
    assert forall|x: int, y: int| #[trigger] at(p_2hexdig(), s, x, y) <==> (y == x + 2 && hexes(s, x, 2)) by {
        lemma_hexdigs(s, x, y);
    }
    assert forall|x: int, y: int| #[trigger] at(p_4hexdig(), s, x, y) <==> (y == x + 4 && hexes(s, x, 4)) by {
        lemma_hexdigs(s, x, y);
    }
    assert forall|x: int, y: int| #[trigger] at(p_8hexdig(), s, x, y) <==> (y == x + 8 && hexes(s, x, 8)) by {
        lemma_hexdigs(s, x, y);
    }
    lemma_hex_escape(0x78, p_2hexdig(), 2, s, i, j);
    lemma_hex_escape(0x75, p_4hexdig(), 4, s, i, j);
    lemma_hex_escape(0x55, p_8hexdig(), 8, s, i, j);
}

/// `escaped`.
proof fn lemma_escaped(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_escaped(), s, i, j) <==> (escape_len(s, i) > 0 && j == i + escape_len(s, i)),
{
    if at(p_escaped(), s, i, j) {
        let m = lemma_cut(ch(0x5C), p_escape_seq_char(), s, i, j);
        lemma_ch(0x5C, s, i, m);
        lemma_escape_seq(s, m, j);
    }
    if escape_len(s, i) > 0 && j == i + escape_len(s, i) {
        lemma_ch(0x5C, s, i, i + 1);
        lemma_escape_seq(s, i + 1, j);
        lemma_glue(ch(0x5C), p_escape_seq_char(), s, i, i + 1, j);
    }
}

/// A character that stands for itself.
proof fn lemma_plain(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_basic_unescaped(), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && plain(s[i], 0x22)),
        at(p_literal_char(), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && plain(s[i], 0x27)),
{
    lemma_wschar(s, i, j);
    lemma_class_at(|c: u32| c == 0x21 || 0x23 <= c <= 0x5B || 0x5D <= c <= 0x7E || non_ascii(c), s, i, j);
    lemma_class_at(|c: u32| c == 0x09 || 0x20 <= c <= 0x26 || 0x28 <= c <= 0x7E || non_ascii(c), s, i, j);
}

/// `mlb-escaped-nl`: the piece takes all it can, and the rule may stop earlier, in the white space and
/// newlines after the first newline.
proof fn lemma_escaped_nl(s: Seq<u32>, i: int, j: int) -> (n: int)
    requires
        at(p_mlb_escaped_nl(), s, i, j),
    ensures
        trim_len(s, i) > 0,
        s[i] == 0x5C,
        i < n <= j,
        blank_end(s, n) == i + trim_len(s, i),
        at(star(alt(p_wschar(), p_newline())), s, n, j),
{
    let bl = star(alt(p_wschar(), p_newline()));
    let a = lemma_cut(ch(0x5C), cat(p_ws(), cat(p_newline(), bl)), s, i, j);
    lemma_ch(0x5C, s, i, a);
    let b = lemma_cut(p_ws(), cat(p_newline(), bl), s, a, j);
    let n = lemma_cut(p_newline(), bl, s, b, j);
    lemma_nl(s, b, n);
    lemma_ws_to(s, a, b);
    lemma_blank_end(s, n);
    n
}

/// White space and newlines read one by one or skipped at once lead to the same end.
proof fn lemma_blank_scan(s: Seq<u32>, i: int, j: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
        at(star(alt(p_wschar(), p_newline())), s, i, j),
    ensures
        blank_end(s, i) == blank_end(s, j),
        scan(s, i, q, true) == scan(s, j, q, true),
    decreases j - i,
{
    let l = alt(p_wschar(), p_newline());
    if i < j {
        let m = lemma_star_first(l, s, i, j);
        lemma_wschar(s, i, m);
        lemma_nl(s, i, m);
        assert(at(p_wschar(), s, i, m) || at(p_newline(), s, i, m));
        assert(piece(s, i, q, true) == m - i);
        lemma_blank_scan(s, m, j, q);
    }
}

proof fn lemma_blank_end_scan(s: Seq<u32>, i: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
        0 <= i <= s.len(),
    ensures
        scan(s, i, q, true) == scan(s, blank_end(s, i), q, true),
{
    lemma_blank_end(s, i);
    lemma_blank_scan(s, i, blank_end(s, i), q);
}

/// Content by the grammar leads to the same end.
proof fn lemma_content_scan(s: Seq<u32>, i: int, j: int, q: u32, ml: bool)
    requires
        q == 0x22 || q == 0x27,
        at(content(q, ml), s, i, j),
    ensures
        i < j,
        s[i] != q,
        scan(s, i, q, ml) == scan(s, j, q, ml),
{
    lemma_plain(s, i, j);
    lemma_nl(s, i, j);
    if q == 0x22 {
        lemma_escaped(s, i, j);
        if ml {
            if at(p_mlb_escaped_nl(), s, i, j) {
                let n = lemma_escaped_nl(s, i, j);
                lemma_trim(s, i);
                lemma_blank_end_scan(s, n, q);
                lemma_blank_scan(s, n, j, q);
                assert(escape_len(s, i) == 0) by {
                    lemma_ws_end(s, i + 1);
                }
                assert(piece(s, i, q, ml) == trim_len(s, i));
            } else {
                assert(at(p_basic_unescaped(), s, i, j) || at(p_escaped(), s, i, j) || at(p_newline(), s, i, j));
                assert(piece(s, i, q, ml) == j - i);
            }
        } else {
            assert(at(p_basic_unescaped(), s, i, j) || at(p_escaped(), s, i, j));
            assert(piece(s, i, q, ml) == j - i);
        }
    } else {
        if ml {
            assert(at(p_literal_char(), s, i, j) || at(p_newline(), s, i, j));
        }
        assert(piece(s, i, q, ml) == j - i);
    }
}

proof fn lemma_contents_scan(s: Seq<u32>, i: int, j: int, q: u32, ml: bool)
    requires
        q == 0x22 || q == 0x27,
        at(star(content(q, ml)), s, i, j),
    ensures
        i < j ==> s[i] != q,
        scan(s, i, q, ml) == scan(s, j, q, ml),
    decreases j - i,
{
    if i < j {
        let m = lemma_star_first(content(q, ml), s, i, j);
        lemma_content_scan(s, i, m, q, ml);
        lemma_contents_scan(s, m, j, q, ml);
    }
}

/// A piece is content by the grammar.
proof fn lemma_piece_content(s: Seq<u32>, i: int, q: u32, ml: bool)
    requires
        q == 0x22 || q == 0x27,
        piece(s, i, q, ml) > 0,
    ensures
        at(content(q, ml), s, i, i + piece(s, i, q, ml)),
{
    let j = i + piece(s, i, q, ml);
    lemma_plain(s, i, j);
    lemma_nl(s, i, j);
    lemma_escaped(s, i, j);
    if q == 0x22 && s[i] == 0x5C && escape_len(s, i) == 0 {
        let a = i + 1;
        let b = ws_end(s, a);
        let n = b + nl(s, b);
        let bl = star(alt(p_wschar(), p_newline()));
        lemma_ws_end(s, a);
        lemma_nl(s, b, n);
        lemma_blank_end(s, n);
        lemma_ch(0x5C, s, i, a);
        lemma_glue(p_newline(), bl, s, b, n, j);
        lemma_glue(p_ws(), cat(p_newline(), bl), s, a, b, j);
        lemma_glue(ch(0x5C), cat(p_ws(), cat(p_newline(), bl)), s, i, a, j);
        assert(at(p_mlb_escaped_nl(), s, i, j));
    }
}

// --- One mark on each side ------------------------------------------------------------------------

/// The string after its opening mark.
pub open spec fn single_rest(q: u32) -> Lang {
    cat(star(content(q, false)), ch(q))
}

proof fn lemma_single_complete(s: Seq<u32>, i: int, j: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
        at(single_rest(q), s, i, j),
    ensures
        scan(s, i, q, false) == Some(j),
{
    let m = lemma_cut(star(content(q, false)), ch(q), s, i, j);
    lemma_ch(q, s, m, j);
    lemma_contents_scan(s, i, m, q, false);
}

proof fn lemma_single_sound(s: Seq<u32>, i: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
        scan(s, i, q, false) is Some,
    ensures
        at(single_rest(q), s, i, scan(s, i, q, false)->Some_0),
    decreases s.len() - i,
{
    let c = content(q, false);
    let j = scan(s, i, q, false)->Some_0;
    if s[i] == q {
        lemma_ch(q, s, i, j);
        lemma_star_none(c, s, i);
        lemma_glue(star(c), ch(q), s, i, i, j);
    } else {
        let n = i + piece(s, i, q, false);
        lemma_piece(s, i, q, false);
        lemma_single_sound(s, n, q);
        let m = lemma_cut(star(c), ch(q), s, n, j);
        lemma_piece_content(s, i, q, false);
        lemma_star_cons(c, s, i, n, m);
        lemma_glue(star(c), ch(q), s, i, m, j);
    }
}

// --- Three marks on each side ---------------------------------------------------------------------

/// One or two marks.
pub open spec fn few(q: u32) -> Lang {
    alt(ch(q), lit(seq![q, q]))
}

/// Marks, then content.
pub open spec fn few_then(q: u32) -> Lang {
    cat(few(q), plus(content(q, true)))
}

/// The body of the string.
pub open spec fn body(q: u32) -> Lang {
    cat(star(content(q, true)), cat(star(few_then(q)), opt(few(q))))
}

/// The string after its opening marks and first newline.
pub open spec fn multi_rest(q: u32) -> Lang {
    cat(body(q), lit(seq![q, q, q]))
}

/// The parts of `multi_rest` from `i` to `j`: content to `a`, marks and content to `b`, marks to `c`,
/// and the closing marks.
spec fn multi_parts(s: Seq<u32>, i: int, a: int, b: int, c: int, j: int, q: u32) -> bool {
    &&& at(star(content(q, true)), s, i, a)
    &&& at(star(few_then(q)), s, a, b)
    &&& at(opt(few(q)), s, b, c)
    &&& at(lit(seq![q, q, q]), s, c, j)
}

proof fn lemma_few(s: Seq<u32>, i: int, j: int, q: u32)
    ensures
        at(few(q), s, i, j) <==> (0 <= i < j <= s.len() && j <= i + 2 && s[i] == q && s[j - 1] == q),
{
    lemma_ch(q, s, i, j);
    lemma_lit2(q, q, s, i, j);
}

proof fn lemma_multi_glue(s: Seq<u32>, i: int, a: int, b: int, c: int, j: int, q: u32)
    requires
        multi_parts(s, i, a, b, c, j, q),
    ensures
        at(multi_rest(q), s, i, j),
{
    lemma_glue(star(few_then(q)), opt(few(q)), s, a, b, c);
    lemma_glue(star(content(q, true)), cat(star(few_then(q)), opt(few(q))), s, i, a, c);
    lemma_glue(body(q), lit(seq![q, q, q]), s, i, c, j);
}

/// Marks and content by the grammar lead to the same end.
proof fn lemma_few_scan(s: Seq<u32>, a: int, b: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
        at(star(few_then(q)), s, a, b),
    ensures
        a < b ==> s[a] == q,
        scan(s, a, q, true) == scan(s, b, q, true),
    decreases b - a,
{
    if a < b {
        let c = content(q, true);
        let m = lemma_star_first(few_then(q), s, a, b);
        let x = lemma_cut(few(q), plus(c), s, a, m);
        lemma_few(s, a, x, q);
        let y = lemma_cut(c, star(c), s, x, m);
        lemma_content_scan(s, x, y, q, true);
        lemma_contents_scan(s, y, m, q, true);
        lemma_marks_are(s, a, x, q);
        lemma_few_scan(s, m, b, q);
    }
}

/// The parts of `multi_rest`.
proof fn lemma_multi_cut(s: Seq<u32>, i: int, j: int, q: u32) -> (r: (int, int, int))
    requires
        at(multi_rest(q), s, i, j),
    ensures
        multi_parts(s, i, r.0, r.1, r.2, j, q),
{
    let c = lemma_cut(body(q), lit(seq![q, q, q]), s, i, j);
    let a = lemma_cut(star(content(q, true)), cat(star(few_then(q)), opt(few(q))), s, i, c);
    let b = lemma_cut(star(few_then(q)), opt(few(q)), s, a, c);
    (a, b, c)
}

/// The closing marks, with one or two before them that are content.
proof fn lemma_multi_end(s: Seq<u32>, b: int, c: int, j: int, q: u32)
    requires
        at(opt(few(q)), s, b, c),
        at(lit(seq![q, q, q]), s, c, j),
        j < s.len() ==> s[j] != q,
    ensures
        scan(s, b, q, true) == Some(j),
{
    lemma_lit3(q, q, q, s, c, j);
    lemma_few(s, b, c, q);
    assert(b < c ==> at(few(q), s, b, c));
    lemma_marks_are(s, b, j, q);
}

proof fn lemma_multi_complete(s: Seq<u32>, i: int, j: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
        at(multi_rest(q), s, i, j),
        j < s.len() ==> s[j] != q,
    ensures
        scan(s, i, q, true) == Some(j),
{
    let (a, b, c) = lemma_multi_cut(s, i, j, q);
    lemma_contents_scan(s, i, a, q, true);
    lemma_few_scan(s, a, b, q);
    lemma_multi_end(s, b, c, j, q);
}

proof fn lemma_multi_sound(s: Seq<u32>, i: int, q: u32) -> (r: (int, int, int))
    requires
        q == 0x22 || q == 0x27,
        scan(s, i, q, true) is Some,
    ensures
        multi_parts(s, i, r.0, r.1, r.2, scan(s, i, q, true)->Some_0, q),
    decreases s.len() - i,
{
    let c = content(q, true);
    let j = scan(s, i, q, true)->Some_0;
    let r = marks(s, i, q);
    if s[i] == q {
        lemma_marks(s, i, q);
        if r >= 3 {
            lemma_star_none(c, s, i);
            lemma_star_none(few_then(q), s, i);
            lemma_few(s, i, j - 3, q);
            lemma_lit3(q, q, q, s, j - 3, j);
            (i, i, j - 3)
        } else {
            let n = i + r;
            let (x, y, z) = lemma_multi_sound(s, n, q);
            if x == n {
                lemma_few_scan(s, x, y, q);
                lemma_few(s, y, z, q);
                lemma_lit3(q, q, q, s, z, j);
                assert(false);
            }
            let m = lemma_star_first(c, s, n, x);
            lemma_glue(c, star(c), s, n, m, x);
            lemma_few(s, i, n, q);
            lemma_glue(few(q), plus(c), s, i, n, x);
            lemma_star_cons(few_then(q), s, i, x, y);
            lemma_star_none(c, s, i);
            (i, y, z)
        }
    } else {
        let n = i + piece(s, i, q, true);
        lemma_piece(s, i, q, true);
        let (x, y, z) = lemma_multi_sound(s, n, q);
        lemma_piece_content(s, i, q, true);
        lemma_star_cons(c, s, i, n, x);
        (x, y, z)
    }
}

// --- What the content stands for ------------------------------------------------------------------

/// The code points that the characters `t` between marks `q` stand for.
pub open spec fn meaning(t: Seq<u32>, q: u32) -> Seq<u32> {
    if q == 0x22 {
        unescaped(t)
    } else {
        t
    }
}

/// The code points that the piece at `i` stands for.
pub open spec fn piece_value(s: Seq<u32>, i: int, q: u32) -> Seq<u32> {
    if q == 0x22 && s[i] == 0x5C {
        let k = escape_digits(s[i + 1]);
        if escape_len(s, i) == 0 {
            Seq::empty()
        } else if k == 0 {
            seq![short_escape(s[i + 1])]
        } else {
            seq![digits(s.subrange(i + 2, i + 2 + k), 16) as u32]
        }
    } else if nl(s, i) == 2 {
        seq![s[i], s[i + 1]]
    } else {
        seq![s[i]]
    }
}

/// A character that is no backslash stands for itself.
proof fn lemma_meaning_one(s: Seq<u32>, i: int, e: int, q: u32)
    requires
        0 <= i < e <= s.len(),
        q == 0x22 ==> s[i] != 0x5C,
    ensures
        meaning(s.subrange(i, e), q) == seq![s[i]] + meaning(s.subrange(i + 1, e), q),
{
    let t = s.subrange(i, e);
    assert(t.subrange(1, t.len() as int) =~= s.subrange(i + 1, e));
    assert(t =~= seq![s[i]] + s.subrange(i + 1, e));
}

pub proof fn lemma_find(t: Seq<u32>, i: int, m: int, p: spec_fn(u32) -> bool)
    requires
        0 <= i <= m <= t.len(),
        forall|k: int| i <= k < m ==> !p(#[trigger] t[k]),
        m < t.len() ==> p(t[m]),
    ensures
        find(t, i, p) == m,
    decreases m - i,
{
    if i < m {
        lemma_find(t, i + 1, m, p);
    }
}

/// The first piece of what is left, and the rest.
proof fn lemma_meaning_piece(s: Seq<u32>, i: int, e: int, q: u32, ml: bool)
    requires
        q == 0x22 || q == 0x27,
        piece(s, i, q, ml) > 0,
        i + piece(s, i, q, ml) <= e <= s.len(),
        // The string goes on after the piece, or its closing marks are there.
        scan(s, i + piece(s, i, q, ml), q, ml) is Some,
    ensures
        meaning(s.subrange(i, e), q) == piece_value(s, i, q) + meaning(s.subrange(i + piece(s, i, q, ml), e), q),
{
    let n = i + piece(s, i, q, ml);
    let t = s.subrange(i, e);
    if q == 0x22 && s[i] == 0x5C {
        assert(t[0] == s[i]);
        assert(t.subrange(n - i, t.len() as int) =~= s.subrange(n, e));
        if escape_len(s, i) > 0 {
            assert(t[1] == s[i + 1]);
            let k = escape_digits(s[i + 1]);
            assert(!blank()(s[i + 1]));
            if k > 0 {
                assert(t.subrange(2, 2 + k) =~= s.subrange(i + 2, i + 2 + k));
            }
        } else {
            lemma_trim(s, i);
            lemma_ws_end(s, i + 1);
            let b = ws_end(s, i + 1);
            lemma_blank_end(s, b + nl(s, b));
            assert(t[1] == s[i + 1]);
            assert(blank()(s[i + 1])) by {
                if b > i + 1 {
                    lemma_ws_all(s, i + 1);
                }
            }
            let p = |c: u32| !blank()(c);
            assert forall|k: int| 1 <= k < n - i implies !p(#[trigger] t[k]) by {
                lemma_ws_all(s, i + 1);
                assert(t[k] == s[i + k]);
            }
            if n < e {
                assert(t[n - i] == s[n]);
                assert(s[n] != 0x0D);
            }
            lemma_find(t, 1, n - i, p);
            assert(Seq::<u32>::empty() + unescaped(s.subrange(n, e)) =~= unescaped(s.subrange(n, e)));
        }
    } else {
        lemma_meaning_one(s, i, e, q);
        if n == i + 2 {
            lemma_meaning_one(s, i + 1, e, q);
            assert(seq![s[i]] + (seq![s[i + 1]] + meaning(s.subrange(n, e), q)) =~= seq![s[i], s[i + 1]] + meaning(s.subrange(n, e), q));
        }
    }
}

proof fn lemma_ws_all(s: Seq<u32>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        forall|m: int| p <= m < ws_end(s, p) ==> is_ws(#[trigger] s[m]),
    decreases s.len() - p,
{
    if p < s.len() && is_ws(s[p]) {
        lemma_ws_all(s, p + 1);
    }
}

// --- Whole strings --------------------------------------------------------------------------------

/// Three marks `q` at `k`.
pub open spec fn three(s: Seq<u32>, k: int, q: u32) -> bool {
    0 <= k && k + 3 <= s.len() && s[k] == q && s[k + 1] == q && s[k + 2] == q
}

/// Where the content of the string at `k` starts.
pub open spec fn content_start(s: Seq<u32>, k: int, ml: bool) -> int {
    if ml {
        k + 3 + nl(s, k + 3)
    } else {
        k + 1
    }
}

/// The string at `k` with marks `q`, and where it ends.
pub open spec fn quoted(s: Seq<u32>, k: int, q: u32, ml: bool) -> Option<(Seq<u32>, int)> {
    let i = content_start(s, k, ml);
    match scan(s, i, q, ml) {
        Some(j) => Some((meaning(s.subrange(i, j - delim(ml)), q), j)),
        None => None,
    }
}

/// `basic-string` and `literal-string`.
pub open spec fn single(q: u32) -> Lang {
    cat(ch(q), single_rest(q))
}

/// `ml-basic-string` and `ml-literal-string`.
pub open spec fn multi(q: u32) -> Lang {
    cat(lit(seq![q, q, q]), cat(opt(p_newline()), multi_rest(q)))
}

proof fn lemma_kinds()
    ensures
        single(0x22) == p_basic_string(),
        single(0x27) == p_literal_string(),
        multi(0x22) == p_ml_basic_string(),
        multi(0x27) == p_ml_literal_string(),
{
}

/// A string with one mark on each side, and what `scalar::string` reads in it.
pub proof fn lemma_single(s: Seq<u32>, k: int, j: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
    ensures
        at(single(q), s, k, j) ==> 0 <= k < s.len() && s[k] == q && quoted(s, k, q, false) == Some((string(s.subrange(k, j)), j)),
        0 <= k < s.len() && s[k] == q && quoted(s, k, q, false) is Some && quoted(s, k, q, false)->Some_0.1 == j ==> at(single(q), s, k, j)
            && k + 2 <= j <= s.len(),
{
    if at(single(q), s, k, j) {
        let m = lemma_cut(ch(q), single_rest(q), s, k, j);
        lemma_ch(q, s, k, m);
        lemma_single_complete(s, m, j, q);
    }
    if 0 <= k < s.len() && s[k] == q && quoted(s, k, q, false) is Some && quoted(s, k, q, false)->Some_0.1 == j {
        lemma_single_sound(s, k + 1, q);
        lemma_ch(q, s, k, k + 1);
        lemma_glue(ch(q), single_rest(q), s, k, k + 1, j);
        lemma_scan_past(s, k + 1, q, false);
        let t = s.subrange(k, j);
        assert(t[0] == q);
        assert(t.subrange(1, t.len() - 1) =~= s.subrange(k + 1, j - 1));
        if s[k + 1] == q {
            assert(j == k + 2);
        }
        assert(t[1] == s[k + 1]);
    }
}

/// A string with three marks on each side.
pub proof fn lemma_multi(s: Seq<u32>, k: int, j: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
    ensures
        at(multi(q), s, k, j) && (j < s.len() ==> s[j] != q) ==> three(s, k, q) && quoted(s, k, q, true) == Some((string(s.subrange(k, j)), j)),
        three(s, k, q) && quoted(s, k, q, true) is Some && quoted(s, k, q, true)->Some_0.1 == j ==> at(multi(q), s, k, j) && k + 6 <= j
            <= s.len() && quoted(s, k, q, true) == Some((string(s.subrange(k, j)), j)),
{
    let d = lit(seq![q, q, q]);
    if at(multi(q), s, k, j) && (j < s.len() ==> s[j] != q) {
        let a = lemma_cut(d, cat(opt(p_newline()), multi_rest(q)), s, k, j);
        lemma_lit3(q, q, q, s, k, a);
        let b = lemma_cut(opt(p_newline()), multi_rest(q), s, a, j);
        lemma_nl(s, a, b);
        lemma_multi_complete(s, b, j, q);
        if a == b && nl(s, a) > 0 {
            assert(piece(s, a, q, true) == nl(s, a));
        }
        lemma_multi_value(s, k, j, q);
    }
    if three(s, k, q) && quoted(s, k, q, true) is Some && quoted(s, k, q, true)->Some_0.1 == j {
        let a = k + 3;
        let b = content_start(s, k, true);
        let (x, y, z) = lemma_multi_sound(s, b, q);
        lemma_multi_glue(s, b, x, y, z, j, q);
        lemma_nl(s, a, b);
        lemma_glue(opt(p_newline()), multi_rest(q), s, a, b, j);
        lemma_lit3(q, q, q, s, k, a);
        lemma_glue(d, cat(opt(p_newline()), multi_rest(q)), s, k, a, j);
        lemma_multi_value(s, k, j, q);
    }
}

proof fn lemma_multi_value(s: Seq<u32>, k: int, j: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
        three(s, k, q),
        scan(s, content_start(s, k, true), q, true) == Some(j),
    ensures
        k + 6 <= j <= s.len(),
        string(s.subrange(k, j)) == meaning(s.subrange(content_start(s, k, true), j - 3), q),
{
    let b = content_start(s, k, true);
    lemma_scan_past(s, b, q, true);
    let t = s.subrange(k, j);
    let u = t.subrange(3, t.len() - 3);
    assert(t[0] == s[k] && t[1] == s[k + 1] && t[2] == s[k + 2]);
    assert(u =~= s.subrange(k + 3, j - 3));
    if u.len() >= 1 {
        assert(u[0] == s[k + 3]);
    }
    if u.len() >= 2 {
        assert(u[1] == s[k + 4]);
    }
    assert(without_first_newline(u) =~= s.subrange(b, j - 3));
}

/// The string at `k` that a value can be, and where it ends.
pub open spec fn string_at(s: Seq<u32>, k: int) -> Option<(Seq<u32>, int)> {
    quoted(s, k, s[k], three(s, k, s[k]))
}

/// A string value that ends where one can is the one that `string_at` finds.
pub proof fn lemma_string(s: Seq<u32>, k: int, j: int)
    ensures
        at(p_string(), s, k, j) && follows(s, j) ==> 0 <= k < s.len() && (s[k] == 0x22 || s[k] == 0x27) && string_at(s, k) == Some(
            (string(s.subrange(k, j)), j),
        ),
        0 <= k < s.len() && (s[k] == 0x22 || s[k] == 0x27) && string_at(s, k) is Some && string_at(s, k)->Some_0.1 == j ==> at(
            p_string(),
            s,
            k,
            j,
        ) && k < j <= s.len() && string_at(s, k)->Some_0.0 == string(s.subrange(k, j)),
{
    lemma_kinds();
    lemma_single(s, k, j, 0x22);
    lemma_single(s, k, j, 0x27);
    lemma_multi(s, k, j, 0x22);
    lemma_multi(s, k, j, 0x27);
    if at(p_string(), s, k, j) && follows(s, j) {
        assert(at(single(0x22), s, k, j) || at(single(0x27), s, k, j) || at(multi(0x22), s, k, j) || at(multi(0x27), s, k, j));
        assert(j < s.len() ==> s[j] != 0x22 && s[j] != 0x27) by {
            if j < s.len() {
                assert(is_ws(s[j]) || stop(s[j]));
            }
        }
        if 0 <= k < s.len() && three(s, k, s[k]) && (at(single(0x22), s, k, j) || at(single(0x27), s, k, j)) {
            assert(j == k + 2);
        }
    }
}

// --- The reader -----------------------------------------------------------------------------------

/// The value of a hexadecimal digit, or `None`.
fn hex_value(c: u32) -> (r: Option<u32>)
    ensures
        match r {
            Some(d) => hex(c) && d == digit(c) && d < 16,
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

/// `16^n`.
spec fn p16(n: int) -> int
    decreases n,
{
    if n <= 0 {
        1
    } else {
        16 * p16(n - 1)
    }
}

proof fn lemma_p16(n: int)
    requires
        n <= 8,
    ensures
        1 <= p16(n) <= 0x1_0000_0000,
    decreases 8 - n,
{
    assert(p16(8) == 0x1_0000_0000) by (compute);
    if n < 8 {
        lemma_p16(n + 1);
        if n >= 0 {
            assert(p16(n + 1) == 16 * p16(n));
        }
    }
}

/// The number that the `n` hexadecimal digits from `a` stand for, or `None` if they are not `n`
/// digits.
fn hex_number(s: &[u32], a: usize, n: usize) -> (r: (Option<u32>, Ghost<nat>))
    requires
        a <= s@.len(),
        n <= 8,
    ensures
        match r.0 {
            Some(v) => hexes(s@, a as int, n as int) && v == digits(s@.subrange(a as int, a + n), 16),
            None => !hexes(s@, a as int, n as int),
        },
        r.1@ <= n,
{
    if s.len() - a < n {
        return (None, Ghost(0));
    }
    let mut v: u64 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n <= 8,
            a + n <= s@.len() <= usize::MAX,
            hexes(s@, a as int, i as int),
            v == digits(s@.subrange(a as int, a + i), 16),
            v < p16(i as int),
        decreases n - i,
    {
        proof {
            lemma_p16(i + 1);
            let t = s@.subrange(a as int, a + i + 1);
            assert(t.drop_last() =~= s@.subrange(a as int, a + i));
            assert(t.last() == s@[a + i]);
        }
        match hex_value(s[a + i]) {
            None => {
                assert(!hex(s@[a + i]));
                return (None, Ghost((i + 1) as nat));
            },
            Some(d) => {
                v = v * 16 + d as u64;
            },
        }
        i += 1;
    }
    proof {
        lemma_p16(n as int);
    }
    (Some(v as u32), Ghost(n as nat))
}

/// What an escape reads as.
enum Escape {
    /// The code and the position after the escape.
    Code(u32, usize),
    Bad,
}

/// The escape whose backslash is at `i`. The cost is within a step for each character of it.
fn read_escape(s: &[u32], i: usize) -> (r: (Escape, Ghost<nat>))
    requires
        i < s@.len(),
        s@[i as int] == 0x5C,
    ensures
        match r.0 {
            Escape::Code(c, n) => escape_len(s@, i as int) > 0 && n == i + escape_len(s@, i as int) && n <= s@.len() && piece_value(
                s@,
                i as int,
                0x22,
            ) == seq![c] && r.1@ <= n - i,
            Escape::Bad => escape_len(s@, i as int) == 0 && r.1@ <= s@.len() - i && (i + 1 < s@.len() && blank()(s@[i + 1]) ==> r.1@ == 0),
        },
{
    if s.len() - i < 2 {
        return (Escape::Bad, Ghost(0));
    }
    let c = s[i + 1];
    let k: usize = if c == 0x78 {
        2
    } else if c == 0x75 {
        4
    } else if c == 0x55 {
        8
    } else {
        let v = if c == 0x22 || c == 0x5C {
            c
        } else if c == 0x62 {
            0x08
        } else if c == 0x65 {
            0x1B
        } else if c == 0x66 {
            0x0C
        } else if c == 0x6E {
            0x0A
        } else if c == 0x72 {
            0x0D
        } else if c == 0x74 {
            0x09
        } else {
            return (Escape::Bad, Ghost(0));
        };
        return (Escape::Code(v, i + 2), Ghost(0));
    };
    if s.len() - i - 2 < k {
        return (Escape::Bad, Ghost(0));
    }
    let (r, Ghost(n)) = hex_number(s, i + 2, k);
    match r {
        Some(v) => (Escape::Code(v, i + 2 + k), Ghost(n)),
        None => (Escape::Bad, Ghost(n)),
    }
}

/// Skips white space and newlines.
fn skip_blank(s: &[u32], p: usize) -> (r: (usize, Ghost<nat>))
    requires
        p <= s@.len(),
    ensures
        r.0 == blank_end(s@, p as int),
        p <= r.0 <= s@.len(),
        r.1@ <= r.0 - p,
{
    let mut q = p;
    let ghost mut cost: nat = 0;
    loop
        invariant
            p <= q <= s@.len(),
            blank_end(s@, q as int) == blank_end(s@, p as int),
            cost <= q - p,
        decreases s@.len() - q,
    {
        let l = if q < s.len() && (s[q] == 0x20 || s[q] == 0x09) {
            1
        } else {
            newline(s, q)
        };
        if l == 0 {
            return (q, Ghost(cost));
        }
        proof {
            cost = cost + 1;
        }
        q += l;
    }
}

/// What the loop of `read_quoted` keeps: the content from `i0` to `i` reads as `out`.
spec fn read_so_far(s: Seq<u32>, i0: int, i: int, q: u32, ml: bool, out: Seq<u32>) -> bool {
    &&& i0 <= i <= s.len()
    &&& scan(s, i0, q, ml) == scan(s, i, q, ml)
    &&& scan(s, i0, q, ml) is Some ==> {
        let e = scan(s, i0, q, ml)->Some_0 - delim(ml);
        i <= e && meaning(s.subrange(i0, e), q) == out + meaning(s.subrange(i, e), q)
    }
}

/// One piece more.
proof fn lemma_read_piece(s: Seq<u32>, i0: int, i: int, q: u32, ml: bool, out: Seq<u32>)
    requires
        q == 0x22 || q == 0x27,
        0 <= i0,
        read_so_far(s, i0, i, q, ml, out),
        i < s.len(),
        s[i] != q,
        piece(s, i, q, ml) > 0,
    ensures
        read_so_far(s, i0, i + piece(s, i, q, ml), q, ml, out + piece_value(s, i, q)),
{
    let n = i + piece(s, i, q, ml);
    lemma_piece(s, i, q, ml);
    if scan(s, i0, q, ml) is Some {
        let e = scan(s, i0, q, ml)->Some_0 - delim(ml);
        lemma_scan_past(s, n, q, ml);
        lemma_meaning_piece(s, i, e, q, ml);
        assert(out + (piece_value(s, i, q) + meaning(s.subrange(n, e), q)) =~= out + piece_value(s, i, q) + meaning(s.subrange(n, e), q));
    }
}

/// `n` marks.
spec fn row(q: u32, n: int) -> Seq<u32> {
    Seq::new(n as nat, |k: int| q)
}

/// Marks that are content stand for themselves.
proof fn lemma_meaning_marks(s: Seq<u32>, i: int, n: int, e: int, q: u32)
    requires
        q == 0x22 || q == 0x27,
        0 <= n,
        0 <= i,
        i + n <= e <= s.len(),
        forall|x: int| i <= x < i + n ==> #[trigger] s[x] == q,
    ensures
        meaning(s.subrange(i, e), q) == row(q, n) + meaning(s.subrange(i + n, e), q),
    decreases n,
{
    if n == 0 {
        assert(row(q, 0) + meaning(s.subrange(i, e), q) =~= meaning(s.subrange(i, e), q));
    } else {
        lemma_meaning_one(s, i, e, q);
        lemma_meaning_marks(s, i + 1, n - 1, e, q);
        assert(seq![q] + (row(q, n - 1) + meaning(s.subrange(i + n, e), q)) =~= row(q, n) + meaning(s.subrange(i + n, e), q));
    }
}

/// Marks in a row, `n` of them or five if there are more: content if there are one or two, and
/// otherwise the end, with those before the last three content.
proof fn lemma_read_marks(s: Seq<u32>, i0: int, i: int, n: int, q: u32, out: Seq<u32>)
    requires
        q == 0x22 || q == 0x27,
        0 <= i0,
        read_so_far(s, i0, i, q, true, out),
        i < s.len(),
        s[i] == q,
        n == marks(s, i, q) || n == 5 <= marks(s, i, q),
        n <= 5,
    ensures
        i < i + n <= s.len(),
        n < 3 ==> read_so_far(s, i0, i + n, q, true, out + row(q, n)),
        n >= 3 ==> scan(s, i0, q, true) == Some(i + n) && meaning(s.subrange(i0, i + n - 3), q) == out + row(q, n - 3),
{
    lemma_marks(s, i, q);
    if n < 3 {
        if scan(s, i0, q, true) is Some {
            let e = scan(s, i0, q, true)->Some_0 - 3;
            lemma_scan_past(s, i + n, q, true);
            lemma_meaning_marks(s, i, n, e, q);
            assert(out + (row(q, n) + meaning(s.subrange(i + n, e), q)) =~= out + row(q, n) + meaning(s.subrange(i + n, e), q));
        }
    } else {
        let e = i + n - 3;
        assert(scan(s, i, q, true) == Some(i + n));
        assert(meaning(s.subrange(i0, e), q) == out + meaning(s.subrange(i, e), q));
        lemma_meaning_marks(s, i, n - 3, e, q);
        assert(i + (n - 3) == e);
        assert(s.subrange(e, e) =~= Seq::empty());
        assert(meaning(s.subrange(e, e), q) =~= Seq::empty());
        assert(out + (row(q, n - 3) + Seq::<u32>::empty()) =~= out + row(q, n - 3));
    }
}

/// How many marks there are in a row from `i`, up to five.
fn count_marks(s: &[u32], i: usize, q: u32) -> (n: usize)
    requires
        i < s@.len(),
        s@[i as int] == q,
    ensures
        n == marks(s@, i as int, q) || n == 5 <= marks(s@, i as int, q),
        1 <= n <= 5,
        i + n <= s@.len(),
{
    let ghost t = s@;
    let mut n: usize = 1;
    while n < 5 && n < s.len() - i && s[i + n] == q
        invariant
            t == s@,
            1 <= n <= 5,
            i + n <= t.len(),
            marks(t, i as int, q) == n + marks(t, i + n, q),
        decreases 5 - n,
    {
        n += 1;
    }
    proof {
        lemma_marks(t, i + n, q);
    }
    n
}

/// Adds `n` marks.
fn push_marks(out: &mut Vec<u32>, q: u32, n: usize)
    ensures
        final(out)@ == old(out)@ + row(q, n as int),
{
    let ghost before = out@;
    let mut m: usize = 0;
    while m < n
        invariant
            m <= n,
            out@ =~= before + row(q, m as int),
        decreases n - m,
    {
        out.push(q);
        m += 1;
    }
}

/// The string at `k`, whose opening marks are there, and the position after it. The cost is within
/// four steps for each character of it, or of the text left if there is no string.
pub fn read_quoted(s: &[u32], k: usize, q: u32, ml: bool) -> (r: (Option<(Vec<u32>, usize)>, Ghost<nat>))
    requires
        q == 0x22 || q == 0x27,
        k + delim(ml) <= s@.len(),
    ensures
        match r.0 {
            Some((c, j)) => quoted(s@, k as int, q, ml) == Some((c@, j as int)) && k < j <= s@.len() && c@.len() < j - k && r.1@ <= 4 * (j
                - k),
            None => quoted(s@, k as int, q, ml) is None && r.1@ <= 4 * (s@.len() - k),
        },
{
    let ghost t = s@;
    let len = s.len();
    let mut i = if ml {
        k + 3 + newline(s, k + 3)
    } else {
        k + 1
    };
    let ghost i0 = i as int;
    let mut out: Vec<u32> = Vec::new();
    let ghost mut cost: nat = 0;
    proof {
        if scan(t, i0, q, ml) is Some {
            lemma_scan_past(t, i0, q, ml);
            let m = meaning(t.subrange(i0, scan(t, i0, q, ml)->Some_0 - delim(ml)), q);
            assert(out@ + m =~= m);
        }
    }
    loop
        invariant
            t == s@,
            len == t.len(),
            q == 0x22 || q == 0x27,
            0 <= k < i0 == content_start(t, k as int, ml),
            read_so_far(t, i0, i as int, q, ml, out@),
            out@.len() <= i - i0,
            cost <= 4 * (i - i0),
        decreases t.len() - i,
    {
        if i >= len {
            return (None, Ghost(cost + 1));
        }
        let c = s[i];
        if c == q {
            if !ml {
                proof {
                    assert(t.subrange(i as int, i as int) =~= Seq::empty());
                    assert(out@ + Seq::<u32>::empty() =~= out@);
                }
                return (Some((out, i + 1)), Ghost(cost + 1));
            }
            // At most ten steps for five marks, and one or two for one.
            let n = count_marks(s, i, q);
            proof {
                lemma_read_marks(t, i0, i as int, n as int, q, out@);
            }
            if n >= 3 {
                push_marks(&mut out, q, n - 3);
                return (Some((out, i + n)), Ghost((cost + 3 * n) as nat));
            }
            push_marks(&mut out, q, n);
            proof {
                cost = (cost + 3 * n + 1) as nat;
            }
            i += n;
        } else if c == 0x09 || (0x20 <= c && c <= 0x7E && !(q == 0x22 && c == 0x5C)) || (0x80 <= c && c <= 0xD7FF) || (0xE000 <= c && c
            <= 0x10FFFF) {
            proof {
                lemma_read_piece(t, i0, i as int, q, ml, out@);
                assert(out@ + seq![c] =~= out@.push(c));
                cost = cost + 2;
            }
            out.push(c);
            i += 1;
        } else if q == 0x22 && c == 0x5C {
            let (r, Ghost(n1)) = read_escape(s, i);
            match r {
                Escape::Code(v, n) => {
                    proof {
                        lemma_read_piece(t, i0, i as int, q, ml, out@);
                        assert(out@ + seq![v] =~= out@.push(v));
                        cost = cost + n1 + 2;
                    }
                    out.push(v);
                    i = n;
                },
                Escape::Bad => {
                    if !ml {
                        return (None, Ghost(cost + n1 + 1));
                    }
                    let (w, Ghost(n2)) = skip_ws(s, i + 1);
                    let l = newline(s, w);
                    if l == 0 {
                        return (None, Ghost(cost + n1 + n2 + 1));
                    }
                    let (n, Ghost(n3)) = skip_blank(s, w + l);
                    proof {
                        lemma_read_piece(t, i0, i as int, q, ml, out@);
                        assert(out@ + Seq::<u32>::empty() =~= out@);
                        // Nothing was read as an escape's digits.
                        assert(blank()(t[i + 1])) by {
                            lemma_ws_end(t, i + 1);
                            lemma_ws_all(t, i + 1);
                        }
                        cost = cost + n1 + n2 + n3 + 2;
                    }
                    i = n;
                },
            }
        } else {
            let l = if ml {
                newline(s, i)
            } else {
                0
            };
            if l == 0 {
                return (None, Ghost(cost + 1));
            }
            let ghost before = out@;
            proof {
                lemma_read_piece(t, i0, i as int, q, ml, out@);
            }
            out.push(c);
            if l == 2 {
                out.push(s[i + 1]);
            }
            proof {
                assert(out@ =~= before + piece_value(t, i as int, q));
                cost = (cost + l + 1) as nat;
            }
            i += l;
        }
    }
}

} // verus!
