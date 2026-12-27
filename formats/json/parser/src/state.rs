//! The parser's state as the proof sees it, and how deep the value it leads to nests.

#[cfg(verus_only)]
use crate::cont::*;
#[cfg(verus_only)]
use crate::pos::*;
#[cfg(verus_only)]
use pruvo_json_spec::syntax::*;
#[cfg(verus_only)]
use pruvo_json_spec::value::*;
use vstd::prelude::*;

verus! {

/// `s` is a `JSON-text` of `w`.
pub open spec fn is_text(s: Seq<u32>, w: Value) -> bool {
    json_text_of(w)(s)
}

/// With the text read up to `k` and `st` open, the rest completes `w`: after the value `g`, or, if
/// there is none, before one.
pub open spec fn state(s: Seq<u32>, k: int, st: Seq<Frame>, g: Option<Value>, w: Value) -> bool {
    match g {
        None => need(s, k, st, w),
        Some(v) => done(s, k, st, v, w),
    }
}

/// The values the state leads to are exactly those that `s` is a text of.
pub open spec fn exact(s: Seq<u32>, k: int, st: Seq<Frame>, g: Option<Value>) -> bool {
    forall|w: Value| #[trigger] is_text(s, w) == state(s, k, st, g, w)
}

/// `s` is no value's text.
pub open spec fn no_text(s: Seq<u32>) -> bool {
    forall|w: Value| ! #[trigger] is_text(s, w)
}

// --- Depth ----------------------------------------------------------------------------------------

/// The greatest depth of the values a frame holds.
pub open spec fn held(f: Frame) -> nat {
    match f {
        Frame::Arr(vs) => values_depth(vs),
        Frame::Obj(ms, _) => members_depth(ms),
    }
}

/// Everything read so far nests at most `max` deep.
pub open spec fn fits(st: Seq<Frame>, max: nat) -> bool {
    forall|i: int| 0 <= i < st.len() ==> #[trigger] held(st[i]) + i + 1 <= max
}

/// The depth of values with one more.
pub proof fn lemma_values_depth_push(vs: Seq<Value>, v: Value)
    ensures
        values_depth(vs.push(v)) == if values_depth(vs) >= depth(v) {
            values_depth(vs)
        } else {
            depth(v)
        },
    decreases vs.len(),
{
    let all = vs.push(v);
    if vs.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(all[0] == v);
        assert(values_depth(all.drop_first()) == 0);
    } else {
        assert(all.drop_first() =~= vs.drop_first().push(v));
        assert(all[0] == vs[0]);
        lemma_values_depth_push(vs.drop_first(), v);
    }
}

/// The depth of members with one more.
pub proof fn lemma_members_depth_push(ms: Seq<Member>, m: Member)
    ensures
        members_depth(ms.push(m)) == if members_depth(ms) >= depth(m.value) {
            members_depth(ms)
        } else {
            depth(m.value)
        },
    decreases ms.len(),
{
    let all = ms.push(m);
    if ms.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(all[0] == m);
        assert(members_depth(all.drop_first()) == 0);
    } else {
        assert(all.drop_first() =~= ms.drop_first().push(m));
        assert(all[0] == ms[0]);
        lemma_members_depth_push(ms.drop_first(), m);
    }
}

/// A value read inside `st` ends up that deep.
proof fn lemma_need_deep(s: Seq<u32>, k: int, st: Seq<Frame>, w: Value)
    requires
        need(s, k, st, w),
    ensures
        depth(w) >= st.len(),
    decreases s.len() - k, 1int,
{
    let (v, j) = choose|v: Value, j: int| k < j <= s.len() && #[trigger] at(text_of(v), s, k, j) && done(s, j, st, v, w);
    lemma_done_deep(s, j, st, v, w);
}

/// And so does everything in it.
proof fn lemma_done_deep(s: Seq<u32>, j: int, st: Seq<Frame>, v: Value, w: Value)
    requires
        done(s, j, st, v, w),
    ensures
        depth(w) >= st.len() + depth(v),
    decreases s.len() - j, 0int,
{
    if st.len() > 0 {
        let up = st.drop_last();
        match st.last() {
            Frame::Arr(vs) => {
                lemma_values_depth_push(vs, v);
                if exists|m: int| j < m <= s.len() && #[trigger] at(p_end_array(), s, j, m) && done(s, m, up, Value::Array(vs.push(v)), w) {
                    let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_end_array(), s, j, m) && done(s, m, up, Value::Array(vs.push(v)), w);
                    lemma_done_deep(s, m, up, Value::Array(vs.push(v)), w);
                } else {
                    let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_value_separator(), s, j, m) && need(s, m, up.push(Frame::Arr(vs.push(v))), w);
                    lemma_need_held(s, m, up, Frame::Arr(vs.push(v)), w);
                }
            },
            Frame::Obj(ms, n) => {
                let x = Member { name: n, value: v };
                let all = ms.push(x);
                lemma_members_depth_push(ms, x);
                if exists|m: int| j < m <= s.len() && #[trigger] at(p_end_object(), s, j, m) && done(s, m, up, Value::Object(all), w) {
                    let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_end_object(), s, j, m) && done(s, m, up, Value::Object(all), w);
                    lemma_done_deep(s, m, up, Value::Object(all), w);
                } else {
                    let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_value_separator(), s, j, m) && need_member(s, m, up, all, w);
                    lemma_member_held(s, m, up, all, w);
                }
            },
        }
    }
}

/// What the innermost frame already holds counts too.
proof fn lemma_need_held(s: Seq<u32>, k: int, st: Seq<Frame>, f: Frame, w: Value)
    requires
        need(s, k, st.push(f), w),
    ensures
        depth(w) >= st.len() + 1 + held(f),
    decreases s.len() - k, 1int,
{
    let st2 = st.push(f);
    assert(st2.drop_last() =~= st);
    let (v, j) = choose|v: Value, j: int| k < j <= s.len() && #[trigger] at(text_of(v), s, k, j) && done(s, j, st2, v, w);
    match f {
        Frame::Arr(vs) => {
            lemma_values_depth_push(vs, v);
            let a = Value::Array(vs.push(v));
            if exists|m: int| j < m <= s.len() && #[trigger] at(p_end_array(), s, j, m) && done(s, m, st, a, w) {
                let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_end_array(), s, j, m) && done(s, m, st, a, w);
                lemma_done_deep(s, m, st, a, w);
            } else {
                let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_value_separator(), s, j, m) && need(s, m, st.push(Frame::Arr(vs.push(v))), w);
                lemma_need_held(s, m, st, Frame::Arr(vs.push(v)), w);
            }
        },
        Frame::Obj(ms, n) => {
            let x = Member { name: n, value: v };
            let all = ms.push(x);
            lemma_members_depth_push(ms, x);
            if exists|m: int| j < m <= s.len() && #[trigger] at(p_end_object(), s, j, m) && done(s, m, st, Value::Object(all), w) {
                let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_end_object(), s, j, m) && done(s, m, st, Value::Object(all), w);
                lemma_done_deep(s, m, st, Value::Object(all), w);
            } else {
                let m = choose|m: int| j < m <= s.len() && #[trigger] at(p_value_separator(), s, j, m) && need_member(s, m, st, all, w);
                lemma_member_held(s, m, st, all, w);
            }
        },
    }
}

/// The same before a member.
proof fn lemma_member_held(s: Seq<u32>, k: int, st: Seq<Frame>, ms: Seq<Member>, w: Value)
    requires
        need_member(s, k, st, ms, w),
    ensures
        depth(w) >= st.len() + 1 + members_depth(ms),
    decreases s.len() - k, 1int,
{
    let (c, j, m) = choose|c: Seq<u32>, j: int, m: int|
        k < j < m <= s.len() && #[trigger] at(string_text(c), s, k, j) && #[trigger] at(p_name_separator(), s, j, m) && need(
            s,
            m,
            st.push(Frame::Obj(ms, c)),
            w,
        );
    lemma_need_held(s, m, st, Frame::Obj(ms, c), w);
}

/// An array or object that starts inside `st` makes the whole value nest deeper than `st`.
pub proof fn lemma_open_deep(s: Seq<u32>, k: int, st: Seq<Frame>, w: Value)
    requires
        need(s, k, st, w),
        s[k] == 0x5B || s[k] == 0x7B,
    ensures
        depth(w) > st.len(),
{
    let (v, j) = choose|v: Value, j: int| k < j <= s.len() && #[trigger] at(text_of(v), s, k, j) && done(s, j, st, v, w);
    lemma_first(v, s, k, j);
    lemma_done_deep(s, j, st, v, w);
}

} // verus!
