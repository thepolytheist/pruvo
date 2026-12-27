//! What is left to read, and the value it leads to.
//!
//! A frame is an array or object that has been opened and not closed, with what it holds so far. For
//! a position `k` and the open frames `st`, `need(s, k, st, w)` says that the text from `k` starts
//! with a value and goes on to complete the whole value `w`; `done(s, j, st, v, w)` says the same just
//! after a value `v`. The parser keeps one of them equal to "`s` is a text of `w`", for every `w`, so
//! when it stops it has found the only value there is, or that there is none. Each lemma here says how
//! one of the parser's steps keeps that equality.

#[cfg(verus_only)]
use crate::pos::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_json_spec::syntax::*;
#[cfg(verus_only)]
use pruvo_json_spec::value::*;
use pruvo_json_spec::value::{Member, Value};
use vstd::prelude::*;

verus! {

/// An open array with its values so far, or an open object with its members so far and the name whose
/// value comes next.
pub enum Frame {
    Arr(Seq<Value>),
    Obj(Seq<Member>, Seq<u32>),
}

/// From `k`, a value and then the rest of the text that completes `w`.
pub open spec fn need(s: Seq<u32>, k: int, st: Seq<Frame>, w: Value) -> bool
    decreases s.len() - k,
{
    exists|v: Value, j: int| k < j <= s.len() && #[trigger] at(text_of(v), s, k, j) && done(s, j, st, v, w)
}

/// From `k`, a member's name and value, for an object inside `st` that holds `ms`, and then the rest.
pub open spec fn need_member(s: Seq<u32>, k: int, st: Seq<Frame>, ms: Seq<Member>, w: Value) -> bool
    decreases s.len() - k,
{
    exists|c: Seq<u32>, j: int, m: int|
        k < j < m <= s.len() && #[trigger] at(string_text(c), s, k, j) && #[trigger] at(p_name_separator(), s, j, m) && need(
            s,
            m,
            st.push(Frame::Obj(ms, c)),
            w,
        )
}

/// After the value `v`, from `j`, the rest of the text that completes `w`: white space if nothing is
/// open, and otherwise the end of the innermost frame, or a separator and its next part.
pub open spec fn done(s: Seq<u32>, j: int, st: Seq<Frame>, v: Value, w: Value) -> bool
    decreases s.len() - j,
{
    if st.len() == 0 {
        w == v && at(p_ws(), s, j, s.len() as int)
    } else {
        let up = st.drop_last();
        match st.last() {
            Frame::Arr(vs) => {
                ||| exists|m: int| j < m <= s.len() && #[trigger] at(p_end_array(), s, j, m) && done(s, m, up, Value::Array(vs.push(v)), w)
                ||| exists|m: int| j < m <= s.len() && #[trigger] at(p_value_separator(), s, j, m) && need(s, m, up.push(Frame::Arr(vs.push(v))), w)
            },
            Frame::Obj(ms, n) => {
                let all = ms.push(Member { name: n, value: v });
                ||| exists|m: int| j < m <= s.len() && #[trigger] at(p_end_object(), s, j, m) && done(s, m, up, Value::Object(all), w)
                ||| exists|m: int| j < m <= s.len() && #[trigger] at(p_value_separator(), s, j, m) && need_member(s, m, up, all, w)
            },
        }
    }
}

// --- White space ----------------------------------------------------------------------------------

/// White space after a value does not matter.
pub proof fn lemma_done_skip(s: Seq<u32>, p: int, q: int, st: Seq<Frame>, v: Value, w: Value)
    requires
        0 <= p <= q <= s.len(),
        blank(s, p, q),
    ensures
        done(s, p, st, v, w) == done(s, q, st, v, w),
{
    lemma_ws(s, p, s.len() as int);
    lemma_ws(s, q, s.len() as int);
    assert forall|m: int| #[trigger] at(p_end_array(), s, p, m) == at(p_end_array(), s, q, m) by {
        lemma_tok_skip(0x5D, s, p, q, m);
    }
    assert forall|m: int| #[trigger] at(p_end_object(), s, p, m) == at(p_end_object(), s, q, m) by {
        lemma_tok_skip(0x7D, s, p, q, m);
    }
    assert forall|m: int| #[trigger] at(p_value_separator(), s, p, m) == at(p_value_separator(), s, q, m) by {
        lemma_tok_skip(0x2C, s, p, q, m);
    }
    assert forall|m: int| #[trigger] at(p_end_array(), s, q, m) implies q < m by {
        let a = lemma_tok_find(0x5D, s, q, m);
    }
    assert forall|m: int| #[trigger] at(p_end_object(), s, q, m) implies q < m by {
        let a = lemma_tok_find(0x7D, s, q, m);
    }
    assert forall|m: int| #[trigger] at(p_value_separator(), s, q, m) implies q < m by {
        let a = lemma_tok_find(0x2C, s, q, m);
    }
    if done(s, p, st, v, w) && st.len() > 0 {
        match st.last() {
            Frame::Arr(vs) => {
                if exists|m: int| p < m <= s.len() && #[trigger] at(p_end_array(), s, p, m) && done(s, m, st.drop_last(), Value::Array(vs.push(v)), w) {
                    let m = choose|m: int| p < m <= s.len() && #[trigger] at(p_end_array(), s, p, m) && done(s, m, st.drop_last(), Value::Array(vs.push(v)), w);
                    assert(at(p_end_array(), s, q, m));
                } else {
                    let m = choose|m: int| p < m <= s.len() && #[trigger] at(p_value_separator(), s, p, m) && need(s, m, st.drop_last().push(Frame::Arr(vs.push(v))), w);
                    assert(at(p_value_separator(), s, q, m));
                }
            },
            Frame::Obj(ms, n) => {
                let all = ms.push(Member { name: n, value: v });
                if exists|m: int| p < m <= s.len() && #[trigger] at(p_end_object(), s, p, m) && done(s, m, st.drop_last(), Value::Object(all), w) {
                    let m = choose|m: int| p < m <= s.len() && #[trigger] at(p_end_object(), s, p, m) && done(s, m, st.drop_last(), Value::Object(all), w);
                    assert(at(p_end_object(), s, q, m));
                } else {
                    let m = choose|m: int| p < m <= s.len() && #[trigger] at(p_value_separator(), s, p, m) && need_member(s, m, st.drop_last(), all, w);
                    assert(at(p_value_separator(), s, q, m));
                }
            },
        }
    }
    if done(s, q, st, v, w) && st.len() > 0 {
        match st.last() {
            Frame::Arr(vs) => {
                if exists|m: int| q < m <= s.len() && #[trigger] at(p_end_array(), s, q, m) && done(s, m, st.drop_last(), Value::Array(vs.push(v)), w) {
                    let m = choose|m: int| q < m <= s.len() && #[trigger] at(p_end_array(), s, q, m) && done(s, m, st.drop_last(), Value::Array(vs.push(v)), w);
                    assert(at(p_end_array(), s, p, m));
                } else {
                    let m = choose|m: int| q < m <= s.len() && #[trigger] at(p_value_separator(), s, q, m) && need(s, m, st.drop_last().push(Frame::Arr(vs.push(v))), w);
                    assert(at(p_value_separator(), s, p, m));
                }
            },
            Frame::Obj(ms, n) => {
                let all = ms.push(Member { name: n, value: v });
                if exists|m: int| q < m <= s.len() && #[trigger] at(p_end_object(), s, q, m) && done(s, m, st.drop_last(), Value::Object(all), w) {
                    let m = choose|m: int| q < m <= s.len() && #[trigger] at(p_end_object(), s, q, m) && done(s, m, st.drop_last(), Value::Object(all), w);
                    assert(at(p_end_object(), s, p, m));
                } else {
                    let m = choose|m: int| q < m <= s.len() && #[trigger] at(p_value_separator(), s, q, m) && need_member(s, m, st.drop_last(), all, w);
                    assert(at(p_value_separator(), s, p, m));
                }
            },
        }
    }
}

/// White space before a value does not matter, once all of it is skipped.
pub proof fn lemma_need_skip(s: Seq<u32>, p: int, q: int, st: Seq<Frame>, w: Value)
    requires
        need(s, p, st, w),
        skipped(s, p, q),
    ensures
        need(s, q, st, w),
{
    let (v, j) = choose|v: Value, j: int| p < j <= s.len() && #[trigger] at(text_of(v), s, p, j) && done(s, j, st, v, w);
    lemma_value_skip(v, s, p, q, j);
}

/// A member's name starts at once, so there is no white space before it.
pub proof fn lemma_member_skip(s: Seq<u32>, p: int, q: int, st: Seq<Frame>, ms: Seq<Member>, w: Value)
    requires
        need_member(s, p, st, ms, w),
        skipped(s, p, q),
    ensures
        need_member(s, q, st, ms, w),
{
    let (c, j, m) = choose|c: Seq<u32>, j: int, m: int|
        p < j < m <= s.len() && #[trigger] at(string_text(c), s, p, j) && #[trigger] at(p_name_separator(), s, j, m) && need(
            s,
            m,
            st.push(Frame::Obj(ms, c)),
            w,
        );
    assert(at(p_string(), s, p, j));
    lemma_string_first(s, p, j);
    assert(p == q);
}

// --- A value of one token -------------------------------------------------------------------------

/// If `v` and `j` are the only value and end there can be at `k`, reading it leaves `done`.
pub proof fn lemma_need_scalar(s: Seq<u32>, k: int, j: int, st: Seq<Frame>, v: Value, w: Value)
    requires
        k < j <= s.len(),
        at(text_of(v), s, k, j),
        forall|v2: Value, j2: int| #[trigger] at(text_of(v2), s, k, j2) && follows(s, j2) ==> v2 == v && j2 == j,
    ensures
        need(s, k, st, w) == done(s, j, st, v, w),
{
    if need(s, k, st, w) {
        let (v2, j2) = choose|v2: Value, j2: int| k < j2 <= s.len() && #[trigger] at(text_of(v2), s, k, j2) && done(s, j2, st, v2, w);
        lemma_done_follows(s, j2, st, v2, w);
    }
}

/// If no value can start at `k`, nothing completes the text.
pub proof fn lemma_need_none(s: Seq<u32>, k: int, st: Seq<Frame>, w: Value)
    requires
        forall|v2: Value, j2: int| #[trigger] at(text_of(v2), s, k, j2) ==> !follows(s, j2),
    ensures
        !need(s, k, st, w),
{
    if need(s, k, st, w) {
        let (v2, j2) = choose|v2: Value, j2: int| k < j2 <= s.len() && #[trigger] at(text_of(v2), s, k, j2) && done(s, j2, st, v2, w);
        lemma_done_follows(s, j2, st, v2, w);
    }
}

/// `j` is the end of the text, or the character there can follow a value.
pub open spec fn follows(s: Seq<u32>, j: int) -> bool {
    j < s.len() ==> is_ws(s[j]) || s[j] == 0x2C || s[j] == 0x5D || s[j] == 0x7D
}

/// What `done` needs from the next character.
pub proof fn lemma_done_follows(s: Seq<u32>, j: int, st: Seq<Frame>, v: Value, w: Value)
    requires
        done(s, j, st, v, w),
        0 <= j <= s.len(),
    ensures
        follows(s, j),
{
    if j < s.len() && !is_ws(s[j]) {
        if st.len() == 0 {
            lemma_ws(s, j, s.len() as int);
        } else {
            assert forall|m: int| #[trigger] at(p_end_array(), s, j, m) implies s[j] == 0x5D by {
                lemma_tok_here(0x5D, s, j, m);
            }
            assert forall|m: int| #[trigger] at(p_end_object(), s, j, m) implies s[j] == 0x7D by {
                lemma_tok_here(0x7D, s, j, m);
            }
            assert forall|m: int| #[trigger] at(p_value_separator(), s, j, m) implies s[j] == 0x2C by {
                lemma_tok_here(0x2C, s, j, m);
            }
        }
    }
}

// --- After a value --------------------------------------------------------------------------------

/// With nothing open, the text must end.
pub proof fn lemma_done_end(s: Seq<u32>, q: int, v: Value, w: Value)
    requires
        0 <= q <= s.len(),
        q < s.len() ==> !is_ws(s[q]),
    ensures
        done(s, q, Seq::empty(), v, w) == (q == s.len() && w == v),
{
    lemma_ws(s, q, s.len() as int);
}

/// In an array, `]` ends it.
pub proof fn lemma_arr_close(s: Seq<u32>, q: int, st: Seq<Frame>, vs: Seq<Value>, v: Value, w: Value)
    requires
        0 <= q < s.len(),
        s[q] == 0x5D,
    ensures
        done(s, q, st.push(Frame::Arr(vs)), v, w) == done(s, q + 1, st, Value::Array(vs.push(v)), w),
{
    let st2 = st.push(Frame::Arr(vs));
    let a = Value::Array(vs.push(v));
    assert(st2.drop_last() =~= st);
    assert forall|m: int| #[trigger] at(p_value_separator(), s, q, m) implies false by {
        lemma_tok_here(0x2C, s, q, m);
    }
    if done(s, q, st2, v, w) {
        let m = choose|m: int| q < m <= s.len() && #[trigger] at(p_end_array(), s, q, m) && done(s, m, st, a, w);
        lemma_tok_here(0x5D, s, q, m);
        lemma_done_skip(s, q + 1, m, st, a, w);
    }
    if done(s, q + 1, st, a, w) {
        lemma_tok_here(0x5D, s, q, q + 1);
        assert(at(p_end_array(), s, q, q + 1));
    }
}

/// In an array, `,` leads to another value.
pub proof fn lemma_arr_comma(s: Seq<u32>, q: int, q2: int, st: Seq<Frame>, vs: Seq<Value>, v: Value, w: Value)
    requires
        0 <= q < s.len(),
        s[q] == 0x2C,
        skipped(s, q + 1, q2),
    ensures
        done(s, q, st.push(Frame::Arr(vs)), v, w) == need(s, q2, st.push(Frame::Arr(vs.push(v))), w),
{
    let st2 = st.push(Frame::Arr(vs));
    let st3 = st.push(Frame::Arr(vs.push(v)));
    assert(st2.drop_last() =~= st);
    assert forall|m: int| #[trigger] at(p_end_array(), s, q, m) implies false by {
        lemma_tok_here(0x5D, s, q, m);
    }
    if done(s, q, st2, v, w) {
        let m = choose|m: int| q < m <= s.len() && #[trigger] at(p_value_separator(), s, q, m) && need(s, m, st3, w);
        lemma_tok_here(0x2C, s, q, m);
        lemma_within(s, q + 1, m, q2);
        lemma_need_skip(s, m, q2, st3, w);
    }
    if need(s, q2, st3, w) {
        lemma_tok_here(0x2C, s, q, q2);
        assert(at(p_value_separator(), s, q, q2));
    }
}

/// White space from `p` that ends at `m` leaves the rest up to `q`.
proof fn lemma_within(s: Seq<u32>, p: int, m: int, q: int)
    requires
        skipped(s, p, q),
        p <= m <= s.len(),
        blank(s, p, m),
    ensures
        skipped(s, m, q),
{
    if q < m {
        assert(is_ws(s[q]));
    }
}

/// In an array, nothing else can follow a value.
pub proof fn lemma_arr_bad(s: Seq<u32>, q: int, st: Seq<Frame>, vs: Seq<Value>, v: Value, w: Value)
    requires
        0 <= q <= s.len(),
        q < s.len() ==> !is_ws(s[q]) && s[q] != 0x5D && s[q] != 0x2C,
    ensures
        !done(s, q, st.push(Frame::Arr(vs)), v, w),
{
    assert forall|m: int| #[trigger] at(p_end_array(), s, q, m) implies false by {
        lemma_tok_here(0x5D, s, q, m);
    }
    assert forall|m: int| #[trigger] at(p_value_separator(), s, q, m) implies false by {
        lemma_tok_here(0x2C, s, q, m);
    }
}

/// In an object, `}` ends it.
pub proof fn lemma_obj_close(s: Seq<u32>, q: int, st: Seq<Frame>, ms: Seq<Member>, n: Seq<u32>, v: Value, w: Value)
    requires
        0 <= q < s.len(),
        s[q] == 0x7D,
    ensures
        done(s, q, st.push(Frame::Obj(ms, n)), v, w) == done(s, q + 1, st, Value::Object(ms.push(Member { name: n, value: v })), w),
{
    let st2 = st.push(Frame::Obj(ms, n));
    let a = Value::Object(ms.push(Member { name: n, value: v }));
    assert(st2.drop_last() =~= st);
    assert forall|m: int| #[trigger] at(p_value_separator(), s, q, m) implies false by {
        lemma_tok_here(0x2C, s, q, m);
    }
    if done(s, q, st2, v, w) {
        let m = choose|m: int| q < m <= s.len() && #[trigger] at(p_end_object(), s, q, m) && done(s, m, st, a, w);
        lemma_tok_here(0x7D, s, q, m);
        lemma_done_skip(s, q + 1, m, st, a, w);
    }
    if done(s, q + 1, st, a, w) {
        lemma_tok_here(0x7D, s, q, q + 1);
        assert(at(p_end_object(), s, q, q + 1));
    }
}

/// In an object, `,` leads to another member.
pub proof fn lemma_obj_comma(s: Seq<u32>, q: int, q2: int, st: Seq<Frame>, ms: Seq<Member>, n: Seq<u32>, v: Value, w: Value)
    requires
        0 <= q < s.len(),
        s[q] == 0x2C,
        skipped(s, q + 1, q2),
    ensures
        done(s, q, st.push(Frame::Obj(ms, n)), v, w) == need_member(s, q2, st, ms.push(Member { name: n, value: v }), w),
{
    let st2 = st.push(Frame::Obj(ms, n));
    let all = ms.push(Member { name: n, value: v });
    assert(st2.drop_last() =~= st);
    assert forall|m: int| #[trigger] at(p_end_object(), s, q, m) implies false by {
        lemma_tok_here(0x7D, s, q, m);
    }
    if done(s, q, st2, v, w) {
        let m = choose|m: int| q < m <= s.len() && #[trigger] at(p_value_separator(), s, q, m) && need_member(s, m, st, all, w);
        lemma_tok_here(0x2C, s, q, m);
        lemma_within(s, q + 1, m, q2);
        lemma_member_skip(s, m, q2, st, all, w);
    }
    if need_member(s, q2, st, all, w) {
        lemma_tok_here(0x2C, s, q, q2);
        assert(at(p_value_separator(), s, q, q2));
    }
}

/// In an object, nothing else can follow a value.
pub proof fn lemma_obj_bad(s: Seq<u32>, q: int, st: Seq<Frame>, ms: Seq<Member>, n: Seq<u32>, v: Value, w: Value)
    requires
        0 <= q <= s.len(),
        q < s.len() ==> !is_ws(s[q]) && s[q] != 0x7D && s[q] != 0x2C,
    ensures
        !done(s, q, st.push(Frame::Obj(ms, n)), v, w),
{
    assert forall|m: int| #[trigger] at(p_end_object(), s, q, m) implies false by {
        lemma_tok_here(0x7D, s, q, m);
    }
    assert forall|m: int| #[trigger] at(p_value_separator(), s, q, m) implies false by {
        lemma_tok_here(0x2C, s, q, m);
    }
}

// --- A member's name ------------------------------------------------------------------------------

/// A name, then `:`, leads to the member's value.
pub proof fn lemma_name(s: Seq<u32>, k: int, j: int, c: Seq<u32>, q: int, q2: int, st: Seq<Frame>, ms: Seq<Member>, w: Value)
    requires
        at(string_text(c), s, k, j),
        forall|c2: Seq<u32>, j2: int| #[trigger] at(string_text(c2), s, k, j2) ==> c2 == c && j2 == j,
        skipped(s, j, q),
        q < s.len(),
        s[q] == 0x3A,
        skipped(s, q + 1, q2),
    ensures
        need_member(s, k, st, ms, w) == need(s, q2, st.push(Frame::Obj(ms, c)), w),
{
    let st2 = st.push(Frame::Obj(ms, c));
    assert(at(p_string(), s, k, j));
    lemma_string_first(s, k, j);
    if need_member(s, k, st, ms, w) {
        let (c2, j2, m) = choose|c2: Seq<u32>, j2: int, m: int|
            k < j2 < m <= s.len() && #[trigger] at(string_text(c2), s, k, j2) && #[trigger] at(p_name_separator(), s, j2, m) && need(
                s,
                m,
                st.push(Frame::Obj(ms, c2)),
                w,
            );
        lemma_tok_skip(0x3A, s, j, q, m);
        lemma_tok_here(0x3A, s, q, m);
        lemma_within(s, q + 1, m, q2);
        lemma_need_skip(s, m, q2, st2, w);
    }
    if need(s, q2, st2, w) {
        lemma_tok_here(0x3A, s, q, q2);
        lemma_tok_skip(0x3A, s, j, q, q2);
        assert(at(p_name_separator(), s, j, q2));
    }
}

/// Without a name, or a `:` after it, there is no member.
pub proof fn lemma_name_bad(s: Seq<u32>, k: int, j: int, q: int, st: Seq<Frame>, ms: Seq<Member>, w: Value)
    requires
        (forall|c2: Seq<u32>, j2: int| ! #[trigger] at(string_text(c2), s, k, j2)) || ((forall|c2: Seq<u32>, j2: int| #[trigger]
            at(string_text(c2), s, k, j2) ==> j2 == j) && skipped(s, j, q) && (q < s.len() ==> s[q] != 0x3A)),
    ensures
        !need_member(s, k, st, ms, w),
{
    if need_member(s, k, st, ms, w) {
        let (c2, j2, m) = choose|c2: Seq<u32>, j2: int, m: int|
            k < j2 < m <= s.len() && #[trigger] at(string_text(c2), s, k, j2) && #[trigger] at(p_name_separator(), s, j2, m) && need(
                s,
                m,
                st.push(Frame::Obj(ms, c2)),
                w,
            );
        lemma_tok_skip(0x3A, s, j, q, m);
        lemma_tok_here(0x3A, s, q, m);
    }
}

// --- Opening an array -----------------------------------------------------------------------------

/// The values of an array and its end, read one by one.
proof fn lemma_values_in(s: Seq<u32>, b: int, c: int, m: int, st: Seq<Frame>, pre: Seq<Value>, rest: Seq<Value>, w: Value)
    requires
        rest.len() > 0,
        at(values_text(rest), s, b, c),
        at(p_end_array(), s, c, m),
        done(s, m, st, Value::Array(pre + rest), w),
    ensures
        need(s, b, st.push(Frame::Arr(pre)), w),
    decreases rest.len(),
{
    let st2 = st.push(Frame::Arr(pre));
    assert(st2.drop_last() =~= st);
    let v = rest[0];
    let more = rest.drop_first();
    if rest.len() == 1 {
        assert(pre + rest =~= pre.push(v));
        let a = lemma_tok_find(0x5D, s, c, m);
        lemma_first(v, s, b, c);
        assert(done(s, c, st2, v, w));
        assert(at(text_of(v), s, b, c));
    } else {
        let c1 = lemma_cut(text_of(v), cat(p_value_separator(), values_text(more)), s, b, c);
        let c2 = lemma_cut(p_value_separator(), values_text(more), s, c1, c);
        assert(pre.push(v) + more =~= pre + rest);
        lemma_values_in(s, c2, c, m, st, pre.push(v), more, w);
        let a = lemma_tok_find(0x2C, s, c1, c2);
        lemma_first(v, s, b, c1);
        assert(done(s, c1, st2, v, w));
        assert(at(text_of(v), s, b, c1));
    }
}

/// What an open array still needs is values and its end.
proof fn lemma_values_out(s: Seq<u32>, b: int, st: Seq<Frame>, pre: Seq<Value>, w: Value) -> (r: (Seq<Value>, int, int))
    requires
        0 <= b,
        need(s, b, st.push(Frame::Arr(pre)), w),
    ensures
        r.0.len() > 0,
        at(values_text(r.0), s, b, r.1),
        at(p_end_array(), s, r.1, r.2),
        done(s, r.2, st, Value::Array(pre + r.0), w),
    decreases s.len() - b,
{
    let st2 = st.push(Frame::Arr(pre));
    assert(st2.drop_last() =~= st);
    let (v, j) = choose|v: Value, j: int| b < j <= s.len() && #[trigger] at(text_of(v), s, b, j) && done(s, j, st2, v, w);
    if exists|m: int| j < m <= s.len() && #[trigger] at(p_end_array(), s, j, m) && done(s, m, st, Value::Array(pre.push(v)), w) {
        let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_end_array(), s, j, m) && done(s, m, st, Value::Array(pre.push(v)), w);
        let rest = seq![v];
        assert(pre + rest =~= pre.push(v));
        (rest, j, m)
    } else {
        let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_value_separator(), s, j, m) && need(s, m, st.push(Frame::Arr(pre.push(v))), w);
        let (more, c, e) = lemma_values_out(s, m, st, pre.push(v), w);
        let rest = seq![v] + more;
        assert(rest.drop_first() =~= more);
        assert(pre.push(v) + more =~= pre + rest);
        lemma_glue(p_value_separator(), values_text(more), s, j, m, c);
        lemma_glue(text_of(v), cat(p_value_separator(), values_text(more)), s, b, j, c);
        (rest, c, e)
    }
}

/// `[` and `]`: an empty array.
pub proof fn lemma_arr_empty(s: Seq<u32>, k: int, q: int, st: Seq<Frame>, w: Value)
    requires
        0 <= k < s.len(),
        s[k] == 0x5B,
        skipped(s, k + 1, q),
        q < s.len(),
        s[q] == 0x5D,
    ensures
        need(s, k, st, w) == done(s, q + 1, st, Value::Array(Seq::empty()), w),
{
    let e = Value::Array(Seq::empty());
    if need(s, k, st, w) {
        let (v, j) = choose|v: Value, j: int| k < j <= s.len() && #[trigger] at(text_of(v), s, k, j) && done(s, j, st, v, w);
        lemma_first(v, s, k, j);
        let vs = v->Array_0;
        let r = if vs.len() == 0 {
            p_end_array()
        } else {
            cat(values_text(vs), p_end_array())
        };
        let b = lemma_cut(p_begin_array(), r, s, k, j);
        lemma_tok_here(0x5B, s, k, b);
        lemma_within(s, k + 1, b, q);
        if vs.len() == 0 {
            assert(vs =~= Seq::empty());
            lemma_tok_skip(0x5D, s, b, q, j);
            lemma_tok_here(0x5D, s, q, j);
            lemma_done_skip(s, q + 1, j, st, e, w);
        } else {
            let c = lemma_cut(values_text(vs), p_end_array(), s, b, j);
            let c1 = if vs.len() == 1 {
                c
            } else {
                lemma_cut(text_of(vs[0]), cat(p_value_separator(), values_text(vs.drop_first())), s, b, c)
            };
            lemma_value_skip(vs[0], s, b, q, c1);
            lemma_first(vs[0], s, q, c1);
        }
    }
    if done(s, q + 1, st, e, w) {
        lemma_tok_here(0x5B, s, k, q);
        lemma_tok_here(0x5D, s, q, q + 1);
        lemma_glue(p_begin_array(), p_end_array(), s, k, q, q + 1);
        assert(at(text_of(e), s, k, q + 1));
    }
}

/// `[` and no `]`: an array whose first value comes next.
pub proof fn lemma_arr_open(s: Seq<u32>, k: int, q: int, st: Seq<Frame>, w: Value)
    requires
        0 <= k < s.len(),
        s[k] == 0x5B,
        skipped(s, k + 1, q),
        q < s.len() ==> s[q] != 0x5D,
    ensures
        need(s, k, st, w) == need(s, q, st.push(Frame::Arr(Seq::empty())), w),
{
    let none = Seq::<Value>::empty();
    let st2 = st.push(Frame::Arr(none));
    if need(s, k, st, w) {
        let (v, j) = choose|v: Value, j: int| k < j <= s.len() && #[trigger] at(text_of(v), s, k, j) && done(s, j, st, v, w);
        lemma_first(v, s, k, j);
        let vs = v->Array_0;
        let r = if vs.len() == 0 {
            p_end_array()
        } else {
            cat(values_text(vs), p_end_array())
        };
        let b = lemma_cut(p_begin_array(), r, s, k, j);
        lemma_tok_here(0x5B, s, k, b);
        lemma_within(s, k + 1, b, q);
        if vs.len() == 0 {
            lemma_tok_skip(0x5D, s, b, q, j);
            lemma_tok_here(0x5D, s, q, j);
        } else {
            let c = lemma_cut(values_text(vs), p_end_array(), s, b, j);
            assert(none + vs =~= vs);
            lemma_values_in(s, b, c, j, st, none, vs, w);
            lemma_need_skip(s, b, q, st2, w);
        }
    }
    if need(s, q, st2, w) {
        let (vs, c, m) = lemma_values_out(s, q, st, none, w);
        assert(none + vs =~= vs);
        let v = Value::Array(vs);
        let (v0, j0) = choose|v0: Value, j0: int| q < j0 <= s.len() && #[trigger] at(text_of(v0), s, q, j0) && done(s, j0, st2, v0, w);
        lemma_tok_here(0x5B, s, k, q);
        lemma_glue(values_text(vs), p_end_array(), s, q, c, m);
        lemma_glue(p_begin_array(), cat(values_text(vs), p_end_array()), s, k, q, m);
        assert(at(text_of(v), s, k, m));
    }
}

// --- Opening an object ----------------------------------------------------------------------------

/// The members of an object and its end, read one by one.
proof fn lemma_members_in(s: Seq<u32>, b: int, c: int, m: int, st: Seq<Frame>, pre: Seq<Member>, rest: Seq<Member>, w: Value)
    requires
        rest.len() > 0,
        at(members_text(rest), s, b, c),
        at(p_end_object(), s, c, m),
        done(s, m, st, Value::Object(pre + rest), w),
    ensures
        need_member(s, b, st, pre, w),
    decreases rest.len(),
{
    let x = rest[0];
    let more = rest.drop_first();
    let st2 = st.push(Frame::Obj(pre, x.name));
    assert(st2.drop_last() =~= st);
    assert(Member { name: x.name, value: x.value } == x);
    let c1 = if rest.len() == 1 {
        c
    } else {
        lemma_cut(member_text(x), cat(p_value_separator(), members_text(more)), s, b, c)
    };
    assert(at(member_text(x), s, b, c1));
    let j = lemma_cut(string_text(x.name), cat(p_name_separator(), text_of(x.value)), s, b, c1);
    let k = lemma_cut(p_name_separator(), text_of(x.value), s, j, c1);
    assert(at(p_string(), s, b, j));
    lemma_string_first(s, b, j);
    let a1 = lemma_tok_find(0x3A, s, j, k);
    lemma_first(x.value, s, k, c1);
    if rest.len() == 1 {
        assert(pre + rest =~= pre.push(x));
        let a = lemma_tok_find(0x7D, s, c, m);
        assert(done(s, c1, st2, x.value, w));
    } else {
        let c2 = lemma_cut(p_value_separator(), members_text(more), s, c1, c);
        assert(pre.push(x) + more =~= pre + rest);
        lemma_members_in(s, c2, c, m, st, pre.push(x), more, w);
        let a = lemma_tok_find(0x2C, s, c1, c2);
        assert(done(s, c1, st2, x.value, w));
    }
    assert(need(s, k, st2, w));
}

/// What an open object still needs is members and its end.
proof fn lemma_members_out(s: Seq<u32>, b: int, st: Seq<Frame>, pre: Seq<Member>, w: Value) -> (r: (Seq<Member>, int, int))
    requires
        0 <= b,
        need_member(s, b, st, pre, w),
    ensures
        r.0.len() > 0,
        at(members_text(r.0), s, b, r.1),
        at(p_end_object(), s, r.1, r.2),
        done(s, r.2, st, Value::Object(pre + r.0), w),
    decreases s.len() - b,
{
    let (n, i, k) = choose|c: Seq<u32>, j: int, m: int|
        b < j < m <= s.len() && #[trigger] at(string_text(c), s, b, j) && #[trigger] at(p_name_separator(), s, j, m) && need(
            s,
            m,
            st.push(Frame::Obj(pre, c)),
            w,
        );
    let st2 = st.push(Frame::Obj(pre, n));
    assert(st2.drop_last() =~= st);
    let (v, j) = choose|v: Value, j: int| k < j <= s.len() && #[trigger] at(text_of(v), s, k, j) && done(s, j, st2, v, w);
    let x = Member { name: n, value: v };
    lemma_glue(p_name_separator(), text_of(v), s, i, k, j);
    lemma_glue(string_text(n), cat(p_name_separator(), text_of(v)), s, b, i, j);
    assert(at(member_text(x), s, b, j));
    if exists|m: int| j < m <= s.len() && #[trigger] at(p_end_object(), s, j, m) && done(s, m, st, Value::Object(pre.push(x)), w) {
        let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_end_object(), s, j, m) && done(s, m, st, Value::Object(pre.push(x)), w);
        let rest = seq![x];
        assert(pre + rest =~= pre.push(x));
        (rest, j, m)
    } else {
        let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_value_separator(), s, j, m) && need_member(s, m, st, pre.push(x), w);
        let (more, c, e) = lemma_members_out(s, m, st, pre.push(x), w);
        let rest = seq![x] + more;
        assert(rest.drop_first() =~= more);
        assert(pre.push(x) + more =~= pre + rest);
        lemma_glue(p_value_separator(), members_text(more), s, j, m, c);
        lemma_glue(member_text(x), cat(p_value_separator(), members_text(more)), s, b, j, c);
        (rest, c, e)
    }
}

/// `{` and `}`: an empty object.
pub proof fn lemma_obj_empty(s: Seq<u32>, k: int, q: int, st: Seq<Frame>, w: Value)
    requires
        0 <= k < s.len(),
        s[k] == 0x7B,
        skipped(s, k + 1, q),
        q < s.len(),
        s[q] == 0x7D,
    ensures
        need(s, k, st, w) == done(s, q + 1, st, Value::Object(Seq::empty()), w),
{
    let e = Value::Object(Seq::empty());
    if need(s, k, st, w) {
        let (v, j) = choose|v: Value, j: int| k < j <= s.len() && #[trigger] at(text_of(v), s, k, j) && done(s, j, st, v, w);
        lemma_first(v, s, k, j);
        let ms = v->Object_0;
        let r = if ms.len() == 0 {
            p_end_object()
        } else {
            cat(members_text(ms), p_end_object())
        };
        let b = lemma_cut(p_begin_object(), r, s, k, j);
        lemma_tok_here(0x7B, s, k, b);
        lemma_within(s, k + 1, b, q);
        if ms.len() == 0 {
            assert(ms =~= Seq::empty());
            lemma_tok_skip(0x7D, s, b, q, j);
            lemma_tok_here(0x7D, s, q, j);
            lemma_done_skip(s, q + 1, j, st, e, w);
        } else {
            let c = lemma_cut(members_text(ms), p_end_object(), s, b, j);
            assert(Seq::<Member>::empty() + ms =~= ms);
            lemma_members_in(s, b, c, j, st, Seq::empty(), ms, w);
            lemma_member_skip(s, b, q, st, Seq::empty(), w);
            lemma_member_first(s, q, st, Seq::empty(), w);
        }
    }
    if done(s, q + 1, st, e, w) {
        lemma_tok_here(0x7B, s, k, q);
        lemma_tok_here(0x7D, s, q, q + 1);
        lemma_glue(p_begin_object(), p_end_object(), s, k, q, q + 1);
        assert(at(text_of(e), s, k, q + 1));
    }
}

/// A member starts with a quotation mark.
pub proof fn lemma_member_first(s: Seq<u32>, k: int, st: Seq<Frame>, ms: Seq<Member>, w: Value)
    requires
        need_member(s, k, st, ms, w),
    ensures
        0 <= k < s.len(),
        s[k] == 0x22,
{
    let (c, j, m) = choose|c: Seq<u32>, j: int, m: int|
        k < j < m <= s.len() && #[trigger] at(string_text(c), s, k, j) && #[trigger] at(p_name_separator(), s, j, m) && need(
            s,
            m,
            st.push(Frame::Obj(ms, c)),
            w,
        );
    assert(at(p_string(), s, k, j));
    lemma_string_first(s, k, j);
}

/// `{` and no `}`: an object whose first member comes next.
pub proof fn lemma_obj_open(s: Seq<u32>, k: int, q: int, st: Seq<Frame>, w: Value)
    requires
        0 <= k < s.len(),
        s[k] == 0x7B,
        skipped(s, k + 1, q),
        q < s.len() ==> s[q] != 0x7D,
    ensures
        need(s, k, st, w) == need_member(s, q, st, Seq::empty(), w),
{
    let none = Seq::<Member>::empty();
    if need(s, k, st, w) {
        let (v, j) = choose|v: Value, j: int| k < j <= s.len() && #[trigger] at(text_of(v), s, k, j) && done(s, j, st, v, w);
        lemma_first(v, s, k, j);
        let ms = v->Object_0;
        let r = if ms.len() == 0 {
            p_end_object()
        } else {
            cat(members_text(ms), p_end_object())
        };
        let b = lemma_cut(p_begin_object(), r, s, k, j);
        lemma_tok_here(0x7B, s, k, b);
        lemma_within(s, k + 1, b, q);
        if ms.len() == 0 {
            lemma_tok_skip(0x7D, s, b, q, j);
            lemma_tok_here(0x7D, s, q, j);
        } else {
            let c = lemma_cut(members_text(ms), p_end_object(), s, b, j);
            assert(none + ms =~= ms);
            lemma_members_in(s, b, c, j, st, none, ms, w);
            lemma_member_skip(s, b, q, st, none, w);
        }
    }
    if need_member(s, q, st, none, w) {
        let (ms, c, m) = lemma_members_out(s, q, st, none, w);
        lemma_member_first(s, q, st, none, w);
        assert(none + ms =~= ms);
        let v = Value::Object(ms);
        let a = lemma_tok_find(0x7D, s, c, m);
        lemma_tok_here(0x7B, s, k, q);
        lemma_glue(members_text(ms), p_end_object(), s, q, c, m);
        lemma_glue(p_begin_object(), cat(members_text(ms), p_end_object()), s, k, q, m);
        assert(at(text_of(v), s, k, m));
    }
}

// --- The whole text -------------------------------------------------------------------------------

/// A `JSON-text` of `w` is white space and then a value that completes `w` with nothing open.
pub proof fn lemma_start(s: Seq<u32>, q: int, w: Value)
    requires
        skipped(s, 0, q),
    ensures
        json_text_of(w)(s) == need(s, q, Seq::empty(), w),
{
    let n = s.len() as int;
    let none = Seq::<Frame>::empty();
    assert(s.subrange(0, n) =~= s);
    if json_text_of(w)(s) {
        let a = lemma_cut(p_ws(), cat(text_of(w), p_ws()), s, 0, n);
        let b = lemma_cut(text_of(w), p_ws(), s, a, n);
        lemma_ws(s, 0, a);
        lemma_first(w, s, a, b);
        lemma_within(s, 0, a, q);
        assert(done(s, b, none, w, w));
        assert(need(s, a, none, w));
        lemma_need_skip(s, a, q, none, w);
    }
    if need(s, q, none, w) {
        let (v, j) = choose|v: Value, j: int| q < j <= s.len() && #[trigger] at(text_of(v), s, q, j) && done(s, j, none, v, w);
        lemma_ws(s, 0, q);
        lemma_glue(text_of(w), p_ws(), s, q, j, n);
        lemma_glue(p_ws(), cat(text_of(w), p_ws()), s, 0, q, n);
    }
}

} // verus!
