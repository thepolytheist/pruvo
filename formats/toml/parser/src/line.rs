//! Lines and the whole document, by position: [`line_at`] reads one, [`doc_at`] all of them.
//!
//! `lemma_doc` proves that a text writes a document exactly when `doc_at` finds it, so no text writes
//! two (`theorems::document_unique`).

#[cfg(verus_only)]
use crate::key::*;
#[cfg(verus_only)]
use crate::machine::*;
#[cfg(verus_only)]
use crate::theorems::document_unique;
#[cfg(verus_only)]
use crate::ws::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::pos::*;
#[cfg(verus_only)]
use pruvo_toml_spec::document::*;
#[cfg(verus_only)]
use pruvo_toml_spec::syntax::*;
use vstd::prelude::*;

verus! {

// --- One line -------------------------------------------------------------------------------------

/// Where the line ends, if only white space and a comment are left of it from `j`.
pub open spec fn line_rest(s: Seq<u32>, j: int) -> Option<int> {
    let e = comment_end(s, ws_end(s, j));
    if eol(s, e) {
        Some(e)
    } else {
        None
    }
}

/// The pair `key = value` at `p`, and where its value ends.
pub open spec fn pair_at(s: Seq<u32>, p: int) -> Option<(KeyVal, int)> {
    match key_at(s, p) {
        Some((key, a)) => {
            let c = ws_end(s, a);
            if c < s.len() && s[c] == 0x3D {
                match go(s, ws_end(s, c + 1), Seq::empty()) {
                    Some((val, j)) => Some((KeyVal { key, val }, j)),
                    None => None,
                }
            } else {
                None
            }
        },
        None => None,
    }
}

/// The key of a header whose opening brackets, `n` of them, start at `p`, and where the closing ones
/// end.
pub open spec fn header_at(s: Seq<u32>, p: int, n: int) -> Option<(Key, int)> {
    match key_at(s, ws_end(s, p + n)) {
        Some((key, a)) => {
            let c = ws_end(s, a);
            if c + n <= s.len() && s[c] == 0x5D && s[c + n - 1] == 0x5D {
                Some((key, c + n))
            } else {
                None
            }
        },
        None => None,
    }
}

/// The expression at `k`, before the white space and comment that may follow it, and where it ends.
pub open spec fn part_at(s: Seq<u32>, k: int) -> Option<(Expression, int)> {
    let p = ws_end(s, k);
    if eol(s, p) || s[p] == 0x23 {
        Some((Expression::Blank, p))
    } else if s[p] == 0x5B && p + 1 < s.len() && s[p + 1] == 0x5B {
        match header_at(s, p, 2) {
            Some((key, j)) => Some((Expression::ArrayTable(key), j)),
            None => None,
        }
    } else if s[p] == 0x5B {
        match header_at(s, p, 1) {
            Some((key, j)) => Some((Expression::Table(key), j)),
            None => None,
        }
    } else {
        match pair_at(s, p) {
            Some((kv, j)) => Some((Expression::KeyVal(kv), j)),
            None => None,
        }
    }
}

/// The expression at `k`, and where its line ends.
pub open spec fn line_at(s: Seq<u32>, k: int) -> Option<(Expression, int)> {
    match part_at(s, k) {
        Some((e, j)) => match line_rest(s, j) {
            Some(m) => Some((e, m)),
            None => None,
        },
        None => None,
    }
}

/// `[ comment ]` with white space in front.
spec fn p_end() -> Lang {
    cat(p_ws(), opt(p_comment()))
}

proof fn lemma_rest(s: Seq<u32>, j: int, m: int)
    ensures
        at(p_end(), s, j, m) && eol(s, m) ==> line_rest(s, j) == Some(m) && follows(s, j),
        0 <= j <= s.len() && line_rest(s, j) == Some(m) ==> at(p_end(), s, j, m) && j <= m <= s.len() && eol(s, m),
{
    if at(p_end(), s, j, m) && eol(s, m) {
        let x = lemma_cut(p_ws(), opt(p_comment()), s, j, m);
        lemma_comment_to(s, x, m);
        if x < m {
            let y = lemma_cut(ch(0x23), star(p_non_eol()), s, x, m);
            lemma_ch(0x23, s, x, y);
        }
        lemma_ws_to(s, j, x);
        assert(x == ws_end(s, j));
    }
    if 0 <= j <= s.len() && line_rest(s, j) == Some(m) {
        let x = ws_end(s, j);
        lemma_ws_end(s, j);
        lemma_comment_end(s, x);
        lemma_glue(p_ws(), opt(p_comment()), s, j, x, m);
    }
}

/// The opening brackets of a header, and the closing ones.
spec fn brackets(c: u32, n: int) -> Lang {
    if n == 1 {
        ch(c)
    } else {
        lit(seq![c, c])
    }
}

proof fn lemma_brackets(c: u32, n: int, s: Seq<u32>, i: int, j: int)
    requires
        n == 1 || n == 2,
    ensures
        at(brackets(c, n), s, i, j) <==> (0 <= i && j == i + n && j <= s.len() && s[i] == c && s[i + n - 1] == c),
{
    lemma_ch(c, s, i, j);
    lemma_lit2(c, c, s, i, j);
}

/// `std-table` and `array-table`, with the key `k`.
spec fn header_text(k: Key, n: int) -> Lang {
    cat(cat(brackets(0x5B, n), p_ws()), cat(key_text(k), cat(p_ws(), brackets(0x5D, n))))
}

proof fn lemma_header(s: Seq<u32>, p: int, j: int, n: int, key: Key)
    requires
        n == 1 || n == 2,
    ensures
        at(header_text(key, n), s, p, j) ==> header_at(s, p, n) == Some((key, j)) && s[p] == 0x5B && s[p + n - 1] == 0x5B && p + n
            < s.len() && (n == 1 ==> s[p + 1] != 0x5B),
        0 <= p && p + n <= s.len() && s[p] == 0x5B && s[p + n - 1] == 0x5B && header_at(s, p, n) == Some((key, j)) ==> at(
            header_text(key, n),
            s,
            p,
            j,
        ) && p < j <= s.len(),
{
    let o = brackets(0x5B, n);
    let c = brackets(0x5D, n);
    if at(header_text(key, n), s, p, j) {
        let k = lemma_cut(cat(o, p_ws()), cat(key_text(key), cat(p_ws(), c)), s, p, j);
        let i = lemma_cut(o, p_ws(), s, p, k);
        lemma_brackets(0x5B, n, s, p, i);
        let a = lemma_cut(key_text(key), cat(p_ws(), c), s, k, j);
        let b = lemma_cut(p_ws(), c, s, a, j);
        lemma_brackets(0x5D, n, s, b, j);
        lemma_ws_to(s, a, b);
        lemma_key_complete(s, k, a, key);
        lemma_ws_to(s, i, k);
        lemma_bracket_key(s, k);
        if i < k {
            assert(is_ws(s[i])) by {
                let x = lemma_star_first(p_wschar(), s, i, k);
                lemma_wschar(s, i, x);
            }
        }
    }
    if 0 <= p && p + n <= s.len() && s[p] == 0x5B && s[p + n - 1] == 0x5B && header_at(s, p, n) == Some((key, j)) {
        let i = p + n;
        let k = ws_end(s, i);
        lemma_ws_end(s, i);
        lemma_key_sound(s, k);
        let a = key_at(s, k)->Some_0.1;
        let b = ws_end(s, a);
        lemma_ws_end(s, a);
        lemma_brackets(0x5B, n, s, p, i);
        lemma_brackets(0x5D, n, s, b, j);
        lemma_glue(o, p_ws(), s, p, i, k);
        lemma_glue(p_ws(), c, s, a, b, j);
        lemma_glue(key_text(key), cat(p_ws(), c), s, k, a, j);
        lemma_glue(cat(o, p_ws()), cat(key_text(key), cat(p_ws(), c)), s, p, k, j);
    }
}

/// A key starts with no bracket.
proof fn lemma_bracket_key(s: Seq<u32>, k: int)
    requires
        key_at(s, k) is Some,
    ensures
        0 <= k < s.len(),
        s[k] != 0x5B,
        solid(s[k]),
{
    lemma_key_sound(s, k);
}

proof fn lemma_pair(s: Seq<u32>, p: int, j: int, kv: KeyVal)
    ensures
        at(keyval_text(kv), s, p, j) && follows(s, j) ==> pair_at(s, p) == Some((kv, j)) && 0 <= p < s.len() && s[p] != 0x5B && solid(
            s[p],
        ),
        pair_at(s, p) == Some((kv, j)) ==> at(keyval_text(kv), s, p, j) && p < j <= s.len(),
{
    let eq = cat(ch(0x3D), p_ws());
    if at(keyval_text(kv), s, p, j) && follows(s, j) {
        let a = lemma_cut(key_text(kv.key), cat(p_keyval_sep(), val_text(kv.val)), s, p, j);
        let b = lemma_cut(p_keyval_sep(), val_text(kv.val), s, a, j);
        let c = lemma_cut(p_ws(), eq, s, a, b);
        let d = lemma_cut(ch(0x3D), p_ws(), s, c, b);
        lemma_ch(0x3D, s, c, d);
        lemma_ws_to(s, a, c);
        lemma_key_complete(s, p, a, kv.key);
        lemma_val_go(s, b, j, Seq::empty(), kv.val);
        lemma_ws_to(s, d, b);
        lemma_bracket_key(s, p);
        assert(after(s, j, Seq::empty(), kv.val) == Some((kv.val, j)));
    }
    if pair_at(s, p) == Some((kv, j)) {
        let a = key_at(s, p)->Some_0.1;
        let c = ws_end(s, a);
        let b = ws_end(s, c + 1);
        lemma_key_sound(s, p);
        lemma_ws_end(s, a);
        lemma_ws_end(s, c + 1);
        let (v, e) = lemma_go_val(s, b, Seq::empty());
        assert(after(s, e, Seq::empty(), v) == Some((v, e)));
        lemma_ch(0x3D, s, c, c + 1);
        lemma_glue(ch(0x3D), p_ws(), s, c, c + 1, b);
        lemma_glue(p_ws(), eq, s, a, c, b);
        lemma_glue(p_keyval_sep(), val_text(kv.val), s, a, b, j);
        lemma_glue(key_text(kv.key), cat(p_keyval_sep(), val_text(kv.val)), s, p, a, j);
    }
}

/// An expression that ends where a line does is the one that `line_at` finds.
proof fn lemma_line_complete(s: Seq<u32>, k: int, m: int, e: Expression)
    requires
        at(expression_text(e), s, k, m),
        eol(s, m),
    ensures
        line_at(s, k) == Some((e, m)),
{
    match e {
        Expression::Blank => {
            assert(at(p_end(), s, k, m));
            lemma_rest(s, k, m);
            lemma_ws_end(s, k);
            let p = ws_end(s, k);
            assert(comment_end(s, p) == m);
        },
        Expression::KeyVal(kv) => {
            let p = lemma_cut(p_ws(), cat(keyval_text(kv), p_end()), s, k, m);
            let j = lemma_cut(keyval_text(kv), p_end(), s, p, m);
            lemma_rest(s, j, m);
            lemma_pair(s, p, j, kv);
            lemma_ws_to(s, k, p);
        },
        Expression::Table(key) => {
            assert(at(cat(p_ws(), cat(header_text(key, 1), p_end())), s, k, m));
            let p = lemma_cut(p_ws(), cat(header_text(key, 1), p_end()), s, k, m);
            let j = lemma_cut(header_text(key, 1), p_end(), s, p, m);
            lemma_rest(s, j, m);
            lemma_header(s, p, j, 1, key);
            lemma_ws_to(s, k, p);
        },
        Expression::ArrayTable(key) => {
            assert(at(cat(p_ws(), cat(header_text(key, 2), p_end())), s, k, m));
            let p = lemma_cut(p_ws(), cat(header_text(key, 2), p_end()), s, k, m);
            let j = lemma_cut(header_text(key, 2), p_end(), s, p, m);
            lemma_rest(s, j, m);
            lemma_header(s, p, j, 2, key);
            lemma_ws_to(s, k, p);
        },
    }
}

/// What `line_at` finds is there.
pub proof fn lemma_line_sound(s: Seq<u32>, k: int)
    requires
        0 <= k <= s.len(),
        line_at(s, k) is Some,
    ensures
        at(expression_text(line_at(s, k)->Some_0.0), s, k, line_at(s, k)->Some_0.1),
        k <= line_at(s, k)->Some_0.1 <= s.len(),
        eol(s, line_at(s, k)->Some_0.1),
{
    let (e, m) = line_at(s, k)->Some_0;
    let p = ws_end(s, k);
    let j = part_at(s, k)->Some_0.1;
    lemma_ws_end(s, k);
    match e {
        Expression::Blank => {
            assert(line_rest(s, k) == Some(m));
            lemma_rest(s, k, m);
        },
        Expression::KeyVal(kv) => {
            lemma_pair(s, p, j, kv);
            lemma_rest(s, j, m);
            lemma_glue(keyval_text(kv), p_end(), s, p, j, m);
            lemma_glue(p_ws(), cat(keyval_text(kv), p_end()), s, k, p, m);
        },
        Expression::Table(key) => {
            lemma_header(s, p, j, 1, key);
            lemma_rest(s, j, m);
            lemma_glue(header_text(key, 1), p_end(), s, p, j, m);
            lemma_glue(p_ws(), cat(header_text(key, 1), p_end()), s, k, p, m);
        },
        Expression::ArrayTable(key) => {
            lemma_header(s, p, j, 2, key);
            lemma_rest(s, j, m);
            lemma_glue(header_text(key, 2), p_end(), s, p, j, m);
            lemma_glue(p_ws(), cat(header_text(key, 2), p_end()), s, k, p, m);
        },
    }
}

// --- The document ---------------------------------------------------------------------------------

/// `r` with `pre` in front.
pub open spec fn after_lines(pre: Seq<Expression>, r: Option<Seq<Expression>>) -> Option<Seq<Expression>> {
    match r {
        Some(es) => Some(pre + es),
        None => None,
    }
}

/// The lines from `k` to the end of the text.
pub open spec fn doc_at(s: Seq<u32>, k: int) -> Option<Seq<Expression>>
    decreases s.len() - k,
    via doc_moves
{
    if !(0 <= k <= s.len()) {
        None
    } else {
        match line_at(s, k) {
            Some((e, m)) => if m == s.len() {
                Some(seq![e])
            } else {
                after_lines(seq![e], doc_at(s, m + nl(s, m)))
            },
            None => None,
        }
    }
}

#[via_fn]
proof fn doc_moves(s: Seq<u32>, k: int) {
    if 0 <= k <= s.len() && line_at(s, k) is Some {
        lemma_line_sound(s, k);
    }
}

proof fn lemma_doc_complete(s: Seq<u32>, k: int, es: Seq<Expression>)
    requires
        at(document_text(es), s, k, s.len() as int),
    ensures
        doc_at(s, k) == Some(es),
    decreases es.len(),
{
    let n = s.len() as int;
    if es.len() == 1 {
        lemma_line_complete(s, k, n, es[0]);
        assert(es =~= seq![es[0]]);
    } else {
        let rest = es.drop_first();
        let m = lemma_cut(expression_text(es[0]), cat(p_newline(), document_text(rest)), s, k, n);
        let i = lemma_cut(p_newline(), document_text(rest), s, m, n);
        lemma_nl(s, m, i);
        lemma_line_complete(s, k, m, es[0]);
        lemma_doc_complete(s, i, rest);
        assert(es =~= seq![es[0]] + rest);
    }
}

proof fn lemma_doc_sound(s: Seq<u32>, k: int)
    requires
        0 <= k <= s.len(),
        doc_at(s, k) is Some,
    ensures
        doc_at(s, k)->Some_0.len() > 0,
        at(document_text(doc_at(s, k)->Some_0), s, k, s.len() as int),
    decreases s.len() - k,
{
    let n = s.len() as int;
    let (e, m) = line_at(s, k)->Some_0;
    lemma_line_sound(s, k);
    if m != n {
        let i = m + nl(s, m);
        lemma_doc_sound(s, i);
        let rest = doc_at(s, i)->Some_0;
        assert((seq![e] + rest).drop_first() =~= rest);
        lemma_nl(s, m, i);
        lemma_glue(p_newline(), document_text(rest), s, m, i, n);
        lemma_glue(expression_text(e), cat(p_newline(), document_text(rest)), s, k, m, n);
    }
}

/// A text writes the document `es` exactly when `doc_at` finds it.
pub proof fn lemma_doc(s: Seq<u32>, es: Seq<Expression>)
    ensures
        document_text(es)(s) <==> doc_at(s, 0) == Some(es),
{
    assert(s.subrange(0, s.len() as int) =~= s);
    if document_text(es)(s) {
        lemma_doc_complete(s, 0, es);
    }
    if doc_at(s, 0) == Some(es) {
        lemma_doc_sound(s, 0);
    }
}

/// **One document per text.**
pub proof fn lemma_document_unique()
    ensures
        document_unique(),
{
    assert forall|s: Seq<u32>, d: Seq<Expression>, e: Seq<Expression>| #[trigger]
        document_text(d)(s) && #[trigger] document_text(e)(s) implies d == e by {
        lemma_doc(s, d);
        lemma_doc(s, e);
    }
}

} // verus!
