//! The grammar's rules by position: `at(l, s, i, j)` says that the characters of `s` from `i` to `j`
//! match `l`. Lemmas for white space, the structural characters and the first character of a value.

#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::ends::{cat_split, lemma_cat_at};
#[cfg(verus_only)]
use pruvo_core::interp::grammar::lemma_star_class;
#[cfg(verus_only)]
use pruvo_json_spec::syntax::*;
#[cfg(verus_only)]
use pruvo_json_spec::value::*;
use vstd::prelude::*;

verus! {

/// `s[i..j]` matches `l`.
pub open spec fn at(l: Lang, s: Seq<u32>, i: int, j: int) -> bool {
    0 <= i <= j <= s.len() && l(s.subrange(i, j))
}

/// Where a match of `A B` splits.
pub proof fn lemma_cut(a: Lang, b: Lang, s: Seq<u32>, i: int, j: int) -> (m: int)
    requires
        at(cat(a, b), s, i, j),
    ensures
        i <= m <= j,
        at(a, s, i, m),
        at(b, s, m, j),
{
    lemma_cat_at(a, b, s, i, j);
    let m = choose|m: int| #[trigger] cat_split(a, b, s, i, m, j);
    m
}

/// Two matches in a row are a match of `A B`.
pub proof fn lemma_glue(a: Lang, b: Lang, s: Seq<u32>, i: int, m: int, j: int)
    requires
        at(a, s, i, m),
        at(b, s, m, j),
    ensures
        at(cat(a, b), s, i, j),
{
    lemma_cat_at(a, b, s, i, j);
    assert(cat_split(a, b, s, i, m, j));
}

/// One character.
pub proof fn lemma_ch(c: u32, s: Seq<u32>, i: int, j: int)
    ensures
        at(ch(c), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && s[i] == c),
{
    if at(ch(c), s, i, j) {
        assert(s.subrange(i, j).len() == 1);
        assert(s.subrange(i, j)[0] == s[i]);
    }
    if 0 <= i < s.len() && j == i + 1 && s[i] == c {
        assert(s.subrange(i, j) =~= seq![c]);
    }
}

// --- White space ----------------------------------------------------------------------------------

/// A character of `ws`.
pub open spec fn is_ws(c: u32) -> bool {
    c == 0x20 || c == 0x09 || c == 0x0A || c == 0x0D
}

/// The characters from `i` to `j` are white space.
pub open spec fn blank(s: Seq<u32>, i: int, j: int) -> bool {
    forall|m: int| i <= m < j ==> is_ws(#[trigger] s[m])
}

/// `q` is where the white space from `p` ends.
pub open spec fn skipped(s: Seq<u32>, p: int, q: int) -> bool {
    &&& 0 <= p <= q <= s.len()
    &&& blank(s, p, q)
    &&& q < s.len() ==> !is_ws(s[q])
}

/// `ws` is any run of white space.
pub proof fn lemma_ws(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_ws(), s, i, j) <==> (0 <= i <= j <= s.len() && blank(s, i, j)),
{
    let c = |x: u32| is_ws(x);
    let one = alt(ch(0x20), alt(ch(0x09), alt(ch(0x0A), ch(0x0D))));
    assert forall|t: Seq<u32>| #[trigger] one(t) == class(c)(t) by {
        if t.len() == 1 {
            assert(t =~= seq![t[0]]);
        }
        assert(seq![0x20u32][0] == 0x20 && seq![0x09u32][0] == 0x09 && seq![0x0Au32][0] == 0x0A && seq![0x0Du32][0] == 0x0D);
    }
    assert(one =~= class(c));
    if 0 <= i <= j <= s.len() {
        let t = s.subrange(i, j);
        lemma_star_class(c, t);
        if star(class(c))(t) {
            assert forall|m: int| i <= m < j implies is_ws(#[trigger] s[m]) by {
                assert(c(t[m - i]));
            }
        }
        if blank(s, i, j) {
            assert forall|m: int| 0 <= m < t.len() implies c(#[trigger] t[m]) by {
                assert(t[m] == s[i + m]);
            }
        }
    }
}

// --- Structural characters ------------------------------------------------------------------------

/// A structural character: `ws %xNN ws`.
pub open spec fn tok(c: u32) -> Lang {
    cat(p_ws(), cat(ch(c), p_ws()))
}

/// The character `c` at `a`, with white space from `i` to it and from it to `j`.
pub open spec fn tok_at(c: u32, s: Seq<u32>, i: int, a: int, j: int) -> bool {
    0 <= i <= a < j <= s.len() && blank(s, i, a) && s[a] == c && blank(s, a + 1, j)
}

/// Where the character of a structural token is.
pub proof fn lemma_tok_find(c: u32, s: Seq<u32>, i: int, j: int) -> (a: int)
    requires
        at(tok(c), s, i, j),
    ensures
        tok_at(c, s, i, a, j),
{
    let a = lemma_cut(p_ws(), cat(ch(c), p_ws()), s, i, j);
    let b = lemma_cut(ch(c), p_ws(), s, a, j);
    lemma_ch(c, s, a, b);
    lemma_ws(s, i, a);
    lemma_ws(s, b, j);
    a
}

/// A structural token from its parts.
pub proof fn lemma_tok_make(c: u32, s: Seq<u32>, i: int, a: int, j: int)
    requires
        tok_at(c, s, i, a, j),
    ensures
        at(tok(c), s, i, j),
{
    lemma_ws(s, i, a);
    lemma_ch(c, s, a, a + 1);
    lemma_ws(s, a + 1, j);
    lemma_glue(ch(c), p_ws(), s, a, a + 1, j);
    lemma_glue(p_ws(), cat(ch(c), p_ws()), s, i, a, j);
}

/// White space in front of a structural token does not matter.
pub proof fn lemma_tok_skip(c: u32, s: Seq<u32>, p: int, q: int, m: int)
    requires
        0 <= p <= q <= s.len(),
        blank(s, p, q),
        !is_ws(c),
    ensures
        at(tok(c), s, p, m) <==> at(tok(c), s, q, m),
{
    if at(tok(c), s, p, m) {
        let a = lemma_tok_find(c, s, p, m);
        assert(q <= a);
        lemma_tok_make(c, s, q, a, m);
    }
    if at(tok(c), s, q, m) {
        let a = lemma_tok_find(c, s, q, m);
        lemma_tok_make(c, s, p, a, m);
    }
}

/// From a character that is not white space, a structural token is that character and then white
/// space.
pub proof fn lemma_tok_here(c: u32, s: Seq<u32>, q: int, m: int)
    requires
        0 <= q <= s.len(),
        q < s.len() ==> !is_ws(s[q]),
    ensures
        at(tok(c), s, q, m) <==> (q < m <= s.len() && s[q] == c && blank(s, q + 1, m)),
{
    if at(tok(c), s, q, m) {
        let a = lemma_tok_find(c, s, q, m);
        assert(a == q);
    }
    if q < m <= s.len() && s[q] == c && blank(s, q + 1, m) {
        lemma_tok_make(c, s, q, q, m);
    }
}

// --- The first character of a value ---------------------------------------------------------------

/// `c` can start a number.
pub open spec fn number_start(c: u32) -> bool {
    c == 0x2D || 0x30 <= c <= 0x39
}

/// A string text starts with a quotation mark.
pub proof fn lemma_string_first(s: Seq<u32>, i: int, j: int)
    requires
        at(p_string(), s, i, j),
    ensures
        i + 2 <= j,
        s[i] == 0x22,
{
    let a = lemma_cut(ch(0x22), cat(star(p_char()), ch(0x22)), s, i, j);
    lemma_ch(0x22, s, i, a);
    let b = lemma_cut(star(p_char()), ch(0x22), s, a, j);
    lemma_ch(0x22, s, b, j);
}

/// A number text starts with a minus sign or a digit.
pub proof fn lemma_number_first(s: Seq<u32>, i: int, j: int)
    requires
        at(p_number(), s, i, j),
    ensures
        i < j,
        number_start(s[i]),
{
    let rest = cat(opt(p_frac()), opt(p_exp()));
    let a = lemma_cut(opt(ch(0x2D)), cat(p_int(), rest), s, i, j);
    let b = lemma_cut(p_int(), rest, s, a, j);
    if a > i {
        lemma_ch(0x2D, s, i, a);
    } else {
        lemma_ch(0x30, s, a, b);
        if !at(ch(0x30), s, a, b) {
            let c = lemma_cut(p_digit1_9(), star(p_digit()), s, a, b);
            assert(s.subrange(a, c)[0] == s[a]);
        }
    }
}

/// The first character of a text of `v`, which tells what kind of value it is. An array or object
/// text starts with its bracket, white space in front of it aside.
pub open spec fn starts_as(v: Value, s: Seq<u32>, i: int) -> bool {
    match v {
        Value::Null => s[i] == 0x6E,
        Value::Bool(b) => s[i] == if b {
            0x74u32
        } else {
            0x66u32
        },
        Value::Number(_) => number_start(s[i]),
        Value::String(_) => s[i] == 0x22,
        Value::Array(_) => is_ws(s[i]) || s[i] == 0x5B,
        Value::Object(_) => is_ws(s[i]) || s[i] == 0x7B,
    }
}

/// Every text of a value is non-empty and starts as its kind does.
pub proof fn lemma_first(v: Value, s: Seq<u32>, i: int, j: int)
    requires
        at(text_of(v), s, i, j),
    ensures
        i < j,
        starts_as(v, s, i),
{
    let t = s.subrange(i, j);
    match v {
        Value::Null | Value::Bool(_) => {
            assert(t.len() > 0);
            assert(t[0] == s[i]);
        },
        Value::Number(_) => lemma_number_first(s, i, j),
        Value::String(_) => lemma_string_first(s, i, j),
        Value::Array(vs) => {
            let r = if vs.len() == 0 {
                p_end_array()
            } else {
                cat(values_text(vs), p_end_array())
            };
            let m = lemma_cut(p_begin_array(), r, s, i, j);
            let a = lemma_tok_find(0x5B, s, i, m);
        },
        Value::Object(ms) => {
            let r = if ms.len() == 0 {
                p_end_object()
            } else {
                cat(members_text(ms), p_end_object())
            };
            let m = lemma_cut(p_begin_object(), r, s, i, j);
            let a = lemma_tok_find(0x7B, s, i, m);
        },
    }
}

/// White space in front of a value's text can only be part of an array's or object's text, which
/// matches without it too.
pub proof fn lemma_value_skip(v: Value, s: Seq<u32>, p: int, q: int, j: int)
    requires
        at(text_of(v), s, p, j),
        skipped(s, p, q),
    ensures
        q < j,
        at(text_of(v), s, q, j),
{
    lemma_first(v, s, p, j);
    if p < q {
        assert(is_ws(s[p]));
        match v {
            Value::Array(vs) => {
                let r = if vs.len() == 0 {
                    p_end_array()
                } else {
                    cat(values_text(vs), p_end_array())
                };
                let m = lemma_cut(p_begin_array(), r, s, p, j);
                lemma_tok_skip(0x5B, s, p, q, m);
                let a = lemma_tok_find(0x5B, s, q, m);
                lemma_glue(p_begin_array(), r, s, q, m, j);
            },
            Value::Object(ms) => {
                let r = if ms.len() == 0 {
                    p_end_object()
                } else {
                    cat(members_text(ms), p_end_object())
                };
                let m = lemma_cut(p_begin_object(), r, s, p, j);
                lemma_tok_skip(0x7B, s, p, q, m);
                let a = lemma_tok_find(0x7B, s, q, m);
                lemma_glue(p_begin_object(), r, s, q, m, j);
            },
            _ => {},
        }
    }
}

} // verus!
