//! Values, arrays and inline tables, as a machine that reads from left to right.
//!
//! A frame is an array or inline table that has been opened and not closed, with what it holds so far.
//! [`go`] reads a value at a position, [`member`] a pair of an inline table, and [`after`] goes on once a
//! value has been read. Together they are what the parser's loop does, a step for a step, so proving
//! that the loop follows them is easy. The work is here: `lemma_val_complete` and `lemma_val_sound`
//! prove that they find exactly the values that the grammar allows. So a text writes at most one value.

#[cfg(verus_only)]
use crate::key::*;
#[cfg(verus_only)]
use crate::scalar::*;
#[cfg(verus_only)]
use crate::ws::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::pos::*;
#[cfg(verus_only)]
use pruvo_toml_spec::document::*;
use pruvo_toml_spec::document::{Key, KeyVal, Val};
#[cfg(verus_only)]
use pruvo_toml_spec::syntax::*;
use vstd::prelude::*;

verus! {

/// An open array with its values so far, or an open inline table with its pairs so far and the key
/// whose value comes next.
pub enum Frame {
    Arr(Seq<Val>),
    Obj(Seq<KeyVal>, Key),
}

/// Reads the value at `k`, inside `st`, and goes on until everything in `st` is closed. Gives the
/// outermost value and where it ends.
pub open spec fn go(s: Seq<u32>, k: int, st: Seq<Frame>) -> Option<(Val, int)>
    decreases s.len() - k,
    via go_moves
{
    if !(0 <= k < s.len()) {
        None
    } else if s[k] == 0x5B {
        let q = wcn_end(s, k + 1);
        if q < s.len() && s[q] == 0x5D {
            after(s, q + 1, st, Val::Array(Seq::empty()))
        } else {
            go(s, q, st.push(Frame::Arr(Seq::empty())))
        }
    } else if s[k] == 0x7B {
        let q = wcn_end(s, k + 1);
        if q < s.len() && s[q] == 0x7D {
            after(s, q + 1, st, Val::InlineTable(Seq::empty()))
        } else {
            member(s, q, st, Seq::empty())
        }
    } else {
        match scalar_at(s, k) {
            Some((x, j)) => after(s, j, st, Val::Scalar(x)),
            None => None,
        }
    }
}

/// Reads a key at `k` and its value, for an inline table inside `st` that holds `kvs`, and goes on.
pub open spec fn member(s: Seq<u32>, k: int, st: Seq<Frame>, kvs: Seq<KeyVal>) -> Option<(Val, int)>
    decreases s.len() - k,
    via member_moves
{
    match key_at(s, k) {
        Some((key, j)) => {
            let m = ws_end(s, j);
            if m < s.len() && s[m] == 0x3D {
                go(s, ws_end(s, m + 1), st.push(Frame::Obj(kvs, key)))
            } else {
                None
            }
        },
        None => None,
    }
}

/// Goes on after the value `v`, which ends at `j`: the innermost frame closes, or a comma leads to its
/// next part or to its end.
pub open spec fn after(s: Seq<u32>, j: int, st: Seq<Frame>, v: Val) -> Option<(Val, int)>
    decreases s.len() - j,
    via after_moves
{
    let q = wcn_end(s, j);
    let q2 = wcn_end(s, q + 1);
    if st.len() == 0 {
        Some((v, j))
    } else if !(0 <= j && q < s.len()) {
        None
    } else {
        let up = st.drop_last();
        match st.last() {
            Frame::Arr(vs) => {
                let all = vs.push(v);
                if s[q] == 0x5D {
                    after(s, q + 1, up, Val::Array(all))
                } else if s[q] != 0x2C {
                    None
                } else if q2 < s.len() && s[q2] == 0x5D {
                    after(s, q2 + 1, up, Val::Array(all))
                } else {
                    go(s, q2, up.push(Frame::Arr(all)))
                }
            },
            Frame::Obj(kvs, key) => {
                let all = kvs.push(KeyVal { key, val: v });
                if s[q] == 0x7D {
                    after(s, q + 1, up, Val::InlineTable(all))
                } else if s[q] != 0x2C {
                    None
                } else if q2 < s.len() && s[q2] == 0x7D {
                    after(s, q2 + 1, up, Val::InlineTable(all))
                } else {
                    member(s, q2, up, all)
                }
            },
        }
    }
}

#[via_fn]
proof fn go_moves(s: Seq<u32>, k: int, st: Seq<Frame>) {
    if 0 <= k < s.len() {
        lemma_wcn_end(s, k + 1);
        if scalar_at(s, k) is Some {
            lemma_scalar_sound(s, k);
        }
    }
}

#[via_fn]
proof fn member_moves(s: Seq<u32>, k: int, st: Seq<Frame>, kvs: Seq<KeyVal>) {
    if key_at(s, k) is Some {
        lemma_key_sound(s, k);
        let j = key_at(s, k)->Some_0.1;
        lemma_ws_end(s, j);
        if ws_end(s, j) < s.len() {
            lemma_ws_end(s, ws_end(s, j) + 1);
        }
    }
}

#[via_fn]
proof fn after_moves(s: Seq<u32>, j: int, st: Seq<Frame>, v: Val) {
    if 0 <= j <= s.len() {
        lemma_wcn_end(s, j);
        if wcn_end(s, j) < s.len() {
            lemma_wcn_end(s, wcn_end(s, j) + 1);
        }
    } else if 0 <= j {
        assert(wcn_end(s, j) == j);
    }
}

// --- The grammar's values are found ---------------------------------------------------------------

/// `ws-comment-newline` and the closing bracket `c`.
pub open spec fn close(c: u32) -> Lang {
    cat(p_ws_comment_newline(), ch(c))
}

proof fn lemma_close(c: u32, s: Seq<u32>, i: int, j: int)
    requires
        solid(c),
    ensures
        at(close(c), s, i, j) <==> (0 <= i <= s.len() && wcn_end(s, i) < s.len() && s[wcn_end(s, i)] == c && j == wcn_end(s, i) + 1),
{
    if at(close(c), s, i, j) {
        let m = lemma_cut(p_ws_comment_newline(), ch(c), s, i, j);
        lemma_ch(c, s, m, j);
        lemma_wcn_to(s, i, m);
    }
    if 0 <= i <= s.len() && wcn_end(s, i) < s.len() && s[wcn_end(s, i)] == c && j == wcn_end(s, i) + 1 {
        lemma_wcn_end(s, i);
        lemma_ch(c, s, j - 1, j);
        lemma_glue(p_ws_comment_newline(), ch(c), s, i, j - 1, j);
    }
}

/// The parts of a list's first item and what follows it: white space to `a`, the item to `b`, white
/// space to `c`, and then the closing bracket, a comma and the closing bracket, or a comma and more.
spec fn item_parts(item: Lang, more: Lang, last: bool, e: u32, s: Seq<u32>, p: int, a: int, b: int, m: int) -> bool {
    &&& at(p_ws_comment_newline(), s, p, a)
    &&& at(item, s, a, b)
    &&& wcn_end(s, b) < s.len()
    &&& {
        let q = wcn_end(s, b);
        if last {
            ||| s[q] == e && m == q + 1
            ||| s[q] == 0x2C && at(close(e), s, q + 1, m)
        } else {
            s[q] == 0x2C && at(cat(more, close(e)), s, q + 1, m)
        }
    }
}

/// The last item of a list with an optional comma, and the closing bracket.
spec fn last_item(item: Lang) -> Lang {
    cat(p_ws_comment_newline(), cat(item, cat(p_ws_comment_newline(), opt(ch(0x2C)))))
}

/// An item that is not the last, and `more`.
spec fn next_item(item: Lang, more: Lang) -> Lang {
    cat(p_ws_comment_newline(), cat(item, cat(p_ws_comment_newline(), cat(ch(0x2C), more))))
}

proof fn lemma_last_cut(item: Lang, e: u32, s: Seq<u32>, p: int, m: int) -> (r: (int, int))
    requires
        solid(e),
        at(cat(last_item(item), close(e)), s, p, m),
    ensures
        item_parts(item, item, true, e, s, p, r.0, r.1, m),
{
    let w = p_ws_comment_newline();
    let x = lemma_cut(last_item(item), close(e), s, p, m);
    let a = lemma_cut(w, cat(item, cat(w, opt(ch(0x2C)))), s, p, x);
    let b = lemma_cut(item, cat(w, opt(ch(0x2C))), s, a, x);
    let c = lemma_cut(w, opt(ch(0x2C)), s, b, x);
    lemma_wcn_to(s, b, c);
    lemma_close(e, s, x, m);
    if c < x {
        lemma_ch(0x2C, s, c, x);
    }
    (a, b)
}

proof fn lemma_last_glue(item: Lang, e: u32, s: Seq<u32>, p: int, a: int, b: int, m: int)
    requires
        solid(e),
        e != 0x2C,
        item_parts(item, item, true, e, s, p, a, b, m),
    ensures
        at(cat(last_item(item), close(e)), s, p, m),
{
    let w = p_ws_comment_newline();
    let q = wcn_end(s, b);
    lemma_wcn_end(s, b);
    let x = if s[q] == e {
        q
    } else {
        q + 1
    };
    lemma_ch(0x2C, s, q, x);
    assert(at(opt(ch(0x2C)), s, q, x));
    lemma_close(e, s, x, m);
    lemma_glue(w, opt(ch(0x2C)), s, b, q, x);
    lemma_glue(item, cat(w, opt(ch(0x2C))), s, a, b, x);
    lemma_glue(w, cat(item, cat(w, opt(ch(0x2C)))), s, p, a, x);
    lemma_glue(last_item(item), close(e), s, p, x, m);
}

proof fn lemma_next_cut(item: Lang, more: Lang, e: u32, s: Seq<u32>, p: int, m: int) -> (r: (int, int))
    requires
        solid(e),
        at(cat(next_item(item, more), close(e)), s, p, m),
    ensures
        item_parts(item, more, false, e, s, p, r.0, r.1, m),
{
    let w = p_ws_comment_newline();
    let cm = cat(ch(0x2C), more);
    let x = lemma_cut(next_item(item, more), close(e), s, p, m);
    let a = lemma_cut(w, cat(item, cat(w, cm)), s, p, x);
    let b = lemma_cut(item, cat(w, cm), s, a, x);
    let c = lemma_cut(w, cm, s, b, x);
    let d = lemma_cut(ch(0x2C), more, s, c, x);
    lemma_ch(0x2C, s, c, d);
    lemma_wcn_to(s, b, c);
    lemma_glue(more, close(e), s, d, x, m);
    (a, b)
}

proof fn lemma_next_glue(item: Lang, more: Lang, e: u32, s: Seq<u32>, p: int, a: int, b: int, m: int)
    requires
        item_parts(item, more, false, e, s, p, a, b, m),
    ensures
        at(cat(next_item(item, more), close(e)), s, p, m),
{
    let w = p_ws_comment_newline();
    let cm = cat(ch(0x2C), more);
    let q = wcn_end(s, b);
    lemma_wcn_end(s, b);
    let x = lemma_cut(more, close(e), s, q + 1, m);
    lemma_ch(0x2C, s, q, q + 1);
    lemma_glue(ch(0x2C), more, s, q, q + 1, x);
    lemma_glue(w, cm, s, b, q, x);
    lemma_glue(item, cat(w, cm), s, a, b, x);
    lemma_glue(w, cat(item, cat(w, cm)), s, p, a, x);
    lemma_glue(next_item(item, more), close(e), s, p, x, m);
}

/// The first character of a value or key: no white space, newline or comment, and no closing bracket.
pub open spec fn starts(s: Seq<u32>, k: int) -> bool {
    0 <= k < s.len() && solid(s[k]) && s[k] != 0x5D && s[k] != 0x7D
}

/// A value that ends where one can is the one that `go` reads.
pub proof fn lemma_val_go(s: Seq<u32>, k: int, j: int, st: Seq<Frame>, v: Val)
    requires
        at(val_text(v), s, k, j),
        follows(s, j),
    ensures
        go(s, k, st) == after(s, j, st, v),
        k < j,
        starts(s, k),
    decreases v,
{
    match v {
        Val::Scalar(x) => {
            lemma_scalar_complete(s, k, j, x);
            lemma_scalar_sound(s, k);
        },
        Val::Array(vs) => {
            let r = if vs.len() == 0 {
                close(0x5D)
            } else {
                cat(vals_text(vs), close(0x5D))
            };
            let a = lemma_cut(ch(0x5B), r, s, k, j);
            lemma_ch(0x5B, s, k, a);
            if vs.len() == 0 {
                lemma_close(0x5D, s, a, j);
                assert(vs =~= Seq::empty());
            } else {
                lemma_vals_go(s, a, j, st, Seq::empty(), vs);
                assert(Seq::empty() + vs =~= vs);
            }
        },
        Val::InlineTable(kvs) => {
            let r = if kvs.len() == 0 {
                close(0x7D)
            } else {
                cat(keyvals_text(kvs), close(0x7D))
            };
            let a = lemma_cut(ch(0x7B), r, s, k, j);
            lemma_ch(0x7B, s, k, a);
            if kvs.len() == 0 {
                lemma_close(0x7D, s, a, j);
                assert(kvs =~= Seq::empty());
            } else {
                lemma_keyvals_go(s, a, j, st, Seq::empty(), kvs);
                assert(Seq::empty() + kvs =~= kvs);
            }
        },
    }
}

/// The values of an array from `p`, and its end.
proof fn lemma_vals_go(s: Seq<u32>, p: int, m: int, st: Seq<Frame>, pre: Seq<Val>, vs: Seq<Val>)
    requires
        vs.len() > 0,
        at(cat(vals_text(vs), close(0x5D)), s, p, m),
    ensures
        go(s, wcn_end(s, p), st.push(Frame::Arr(pre))) == after(s, m, st, Val::Array(pre + vs)),
        starts(s, wcn_end(s, p)),
    decreases vs,
{
    let v = vs[0];
    let rest = vs.drop_first();
    let st2 = st.push(Frame::Arr(pre));
    assert(st2.drop_last() =~= st);
    let (a, b) = if vs.len() == 1 {
        lemma_last_cut(val_text(v), 0x5D, s, p, m)
    } else {
        lemma_next_cut(val_text(v), vals_text(rest), 0x5D, s, p, m)
    };
    lemma_follows(s, b);
    lemma_val_go(s, a, b, st2, v);
    lemma_wcn_to(s, p, a);
    let q = wcn_end(s, b);
    if vs.len() == 1 {
        assert(pre.push(v) =~= pre + vs);
        if s[q] == 0x2C {
            lemma_close(0x5D, s, q + 1, m);
        }
    } else {
        lemma_vals_go(s, q + 1, m, st, pre.push(v), rest);
        assert(pre.push(v) + rest =~= pre + vs);
    }
}

/// A key, `=` and a value.
proof fn lemma_keyval_go(s: Seq<u32>, k: int, j: int, st: Seq<Frame>, pre: Seq<KeyVal>, kv: KeyVal)
    requires
        at(keyval_text(kv), s, k, j),
        follows(s, j),
    ensures
        member(s, k, st, pre) == after(s, j, st.push(Frame::Obj(pre, kv.key)), kv.val),
        k < j,
        starts(s, k),
    decreases kv,
{
    let st2 = st.push(Frame::Obj(pre, kv.key));
    let eq = cat(ch(0x3D), p_ws());
    let a = lemma_cut(key_text(kv.key), cat(p_keyval_sep(), val_text(kv.val)), s, k, j);
    let b = lemma_cut(p_keyval_sep(), val_text(kv.val), s, a, j);
    let c = lemma_cut(p_ws(), eq, s, a, b);
    let d = lemma_cut(ch(0x3D), p_ws(), s, c, b);
    lemma_ch(0x3D, s, c, d);
    lemma_ws_to(s, a, c);
    lemma_key_complete(s, k, a, kv.key);
    lemma_val_go(s, b, j, st2, kv.val);
    lemma_ws_to(s, d, b);
    lemma_key_start(s, k);
}

/// A key starts with no closing bracket.
proof fn lemma_key_start(s: Seq<u32>, k: int)
    requires
        key_at(s, k) is Some,
    ensures
        starts(s, k),
{
    lemma_key_sound(s, k);
}

/// The pairs of an inline table from `p`, and its end.
proof fn lemma_keyvals_go(s: Seq<u32>, p: int, m: int, st: Seq<Frame>, pre: Seq<KeyVal>, kvs: Seq<KeyVal>)
    requires
        kvs.len() > 0,
        at(cat(keyvals_text(kvs), close(0x7D)), s, p, m),
    ensures
        member(s, wcn_end(s, p), st, pre) == after(s, m, st, Val::InlineTable(pre + kvs)),
        starts(s, wcn_end(s, p)),
    decreases kvs,
{
    let kv = kvs[0];
    let rest = kvs.drop_first();
    let st2 = st.push(Frame::Obj(pre, kv.key));
    assert(st2.drop_last() =~= st);
    let (a, b) = if kvs.len() == 1 {
        lemma_last_cut(keyval_text(kv), 0x7D, s, p, m)
    } else {
        lemma_next_cut(keyval_text(kv), keyvals_text(rest), 0x7D, s, p, m)
    };
    lemma_follows(s, b);
    lemma_keyval_go(s, a, b, st, pre, kv);
    lemma_wcn_to(s, p, a);
    let q = wcn_end(s, b);
    assert(KeyVal { key: kv.key, val: kv.val } == kv);
    if kvs.len() == 1 {
        assert(pre.push(kv) =~= pre + kvs);
        if s[q] == 0x2C {
            lemma_close(0x7D, s, q + 1, m);
        }
    } else {
        lemma_keyvals_go(s, q + 1, m, st, pre.push(kv), rest);
        assert(pre.push(kv) + rest =~= pre + kvs);
    }
}

// --- What is found is the grammar's ---------------------------------------------------------------

/// What `go` reads at `k` starts with a value.
pub proof fn lemma_go_val(s: Seq<u32>, k: int, st: Seq<Frame>) -> (r: (Val, int))
    requires
        go(s, k, st) is Some,
    ensures
        at(val_text(r.0), s, k, r.1),
        k < r.1 <= s.len(),
        after(s, r.1, st, r.0) == go(s, k, st),
    decreases s.len() - k, 0int,
{
    if s[k] == 0x5B {
        let q = wcn_end(s, k + 1);
        lemma_wcn_end(s, k + 1);
        lemma_ch(0x5B, s, k, k + 1);
        if q < s.len() && s[q] == 0x5D {
            lemma_close(0x5D, s, k + 1, q + 1);
            lemma_glue(ch(0x5B), close(0x5D), s, k, k + 1, q + 1);
            (Val::Array(Seq::empty()), q + 1)
        } else {
            let (vs, m) = lemma_go_vals(s, k + 1, st, Seq::empty());
            assert(Seq::empty() + vs =~= vs);
            lemma_glue(ch(0x5B), cat(vals_text(vs), close(0x5D)), s, k, k + 1, m);
            (Val::Array(vs), m)
        }
    } else if s[k] == 0x7B {
        let q = wcn_end(s, k + 1);
        lemma_wcn_end(s, k + 1);
        lemma_ch(0x7B, s, k, k + 1);
        if q < s.len() && s[q] == 0x7D {
            lemma_close(0x7D, s, k + 1, q + 1);
            lemma_glue(ch(0x7B), close(0x7D), s, k, k + 1, q + 1);
            (Val::InlineTable(Seq::empty()), q + 1)
        } else {
            let (kvs, m) = lemma_go_keyvals(s, k + 1, st, Seq::empty());
            assert(Seq::empty() + kvs =~= kvs);
            lemma_glue(ch(0x7B), cat(keyvals_text(kvs), close(0x7D)), s, k, k + 1, m);
            (Val::InlineTable(kvs), m)
        }
    } else {
        lemma_scalar_sound(s, k);
        let (x, j) = scalar_at(s, k)->Some_0;
        (Val::Scalar(x), j)
    }
}

/// What `go` reads in an array starts with its values and its end.
proof fn lemma_go_vals(s: Seq<u32>, p: int, st: Seq<Frame>, pre: Seq<Val>) -> (r: (Seq<Val>, int))
    requires
        0 <= p <= s.len(),
        go(s, wcn_end(s, p), st.push(Frame::Arr(pre))) is Some,
    ensures
        r.0.len() > 0,
        at(cat(vals_text(r.0), close(0x5D)), s, p, r.1),
        p < r.1 <= s.len(),
        after(s, r.1, st, Val::Array(pre + r.0)) == go(s, wcn_end(s, p), st.push(Frame::Arr(pre))),
    decreases s.len() - p, 1int,
{
    let st2 = st.push(Frame::Arr(pre));
    assert(st2.drop_last() =~= st);
    let a = wcn_end(s, p);
    lemma_wcn_end(s, p);
    let (v, b) = lemma_go_val(s, a, st2);
    lemma_wcn_end(s, b);
    let q = wcn_end(s, b);
    let one = seq![v];
    assert(one[0] == v);
    assert(pre.push(v) =~= pre + one);
    if s[q] == 0x5D {
        lemma_last_glue(val_text(v), 0x5D, s, p, a, b, q + 1);
        (one, q + 1)
    } else {
        let q2 = wcn_end(s, q + 1);
        lemma_wcn_end(s, q + 1);
        if q2 < s.len() && s[q2] == 0x5D {
            lemma_close(0x5D, s, q + 1, q2 + 1);
            lemma_last_glue(val_text(v), 0x5D, s, p, a, b, q2 + 1);
            (one, q2 + 1)
        } else {
            let (rest, m) = lemma_go_vals(s, q + 1, st, pre.push(v));
            let vs = one + rest;
            assert(vs.drop_first() =~= rest);
            assert(pre.push(v) + rest =~= pre + vs);
            lemma_next_glue(val_text(v), vals_text(rest), 0x5D, s, p, a, b, m);
            (vs, m)
        }
    }
}

/// What `member` reads at `k` starts with a pair.
pub proof fn lemma_member_keyval(s: Seq<u32>, k: int, st: Seq<Frame>, pre: Seq<KeyVal>) -> (r: (KeyVal, int))
    requires
        member(s, k, st, pre) is Some,
    ensures
        at(keyval_text(r.0), s, k, r.1),
        k < r.1 <= s.len(),
        after(s, r.1, st.push(Frame::Obj(pre, r.0.key)), r.0.val) == member(s, k, st, pre),
        r.0.key.len() > 0,
    decreases s.len() - k, 0int,
{
    let (key, a) = key_at(s, k)->Some_0;
    lemma_key_sound(s, k);
    lemma_ws_end(s, a);
    let c = ws_end(s, a);
    lemma_ws_end(s, c + 1);
    let b = ws_end(s, c + 1);
    let (v, j) = lemma_go_val(s, b, st.push(Frame::Obj(pre, key)));
    lemma_ch(0x3D, s, c, c + 1);
    lemma_glue(ch(0x3D), p_ws(), s, c, c + 1, b);
    lemma_glue(p_ws(), cat(ch(0x3D), p_ws()), s, a, c, b);
    lemma_glue(p_keyval_sep(), val_text(v), s, a, b, j);
    lemma_glue(key_text(key), cat(p_keyval_sep(), val_text(v)), s, k, a, j);
    (KeyVal { key, val: v }, j)
}

/// What `member` reads in an inline table starts with its pairs and its end.
#[verifier::spinoff_prover]
proof fn lemma_go_keyvals(s: Seq<u32>, p: int, st: Seq<Frame>, pre: Seq<KeyVal>) -> (r: (Seq<KeyVal>, int))
    requires
        0 <= p <= s.len(),
        member(s, wcn_end(s, p), st, pre) is Some,
    ensures
        r.0.len() > 0,
        at(cat(keyvals_text(r.0), close(0x7D)), s, p, r.1),
        p < r.1 <= s.len(),
        after(s, r.1, st, Val::InlineTable(pre + r.0)) == member(s, wcn_end(s, p), st, pre),
    decreases s.len() - p, 1int,
{
    let a = wcn_end(s, p);
    lemma_wcn_end(s, p);
    let (kv, b) = lemma_member_keyval(s, a, st, pre);
    let st2 = st.push(Frame::Obj(pre, kv.key));
    assert(st2.drop_last() =~= st);
    assert(KeyVal { key: kv.key, val: kv.val } == kv);
    lemma_wcn_end(s, b);
    let q = wcn_end(s, b);
    let one = seq![kv];
    assert(one[0] == kv);
    assert(pre.push(kv) =~= pre + one);
    if s[q] == 0x7D {
        lemma_last_glue(keyval_text(kv), 0x7D, s, p, a, b, q + 1);
        (one, q + 1)
    } else {
        let q2 = wcn_end(s, q + 1);
        lemma_wcn_end(s, q + 1);
        if q2 < s.len() && s[q2] == 0x7D {
            lemma_close(0x7D, s, q + 1, q2 + 1);
            lemma_last_glue(keyval_text(kv), 0x7D, s, p, a, b, q2 + 1);
            (one, q2 + 1)
        } else {
            let (rest, m) = lemma_go_keyvals(s, q + 1, st, pre.push(kv));
            let kvs = one + rest;
            assert(kvs.drop_first() =~= rest);
            assert(pre.push(kv) + rest =~= pre + kvs);
            lemma_next_glue(keyval_text(kv), keyvals_text(rest), 0x7D, s, p, a, b, m);
            (kvs, m)
        }
    }
}

} // verus!
