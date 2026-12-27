//! No text stands for two values (`theorems::value_unique`): from any state, what is left to read
//! leads to at most one value.

#[cfg(verus_only)]
use crate::cont::*;
#[cfg(verus_only)]
use crate::number::lemma_number_same;
#[cfg(verus_only)]
use crate::pos::*;
#[cfg(verus_only)]
use crate::state::*;
#[cfg(verus_only)]
use crate::string::lemma_string_same;
#[cfg(verus_only)]
use crate::theorems::value_unique;
#[cfg(verus_only)]
use pruvo_json_spec::syntax::*;
#[cfg(verus_only)]
use pruvo_json_spec::value::*;
use vstd::prelude::*;

verus! {

/// Where the white space from `p` ends.
proof fn skip_to(s: Seq<u32>, p: int) -> (q: int)
    requires
        0 <= p <= s.len(),
    ensures
        skipped(s, p, q),
    decreases s.len() - p,
{
    if p < s.len() && is_ws(s[p]) {
        skip_to(s, p + 1)
    } else {
        p
    }
}

/// Two values that are neither arrays nor objects, read at the same place, are the same.
proof fn lemma_scalar_same(s: Seq<u32>, k: int, v: Value, j: int, v2: Value, j2: int)
    requires
        at(text_of(v), s, k, j),
        at(text_of(v2), s, k, j2),
        follows(s, j),
        follows(s, j2),
        !is_ws(s[k]),
        s[k] != 0x5B,
        s[k] != 0x7B,
    ensures
        v == v2,
        j == j2,
{
    lemma_first(v, s, k, j);
    lemma_first(v2, s, k, j2);
    match (v, v2) {
        (Value::Number(_), Value::Number(_)) => lemma_number_same(s, k, j, j2),
        (Value::String(c), Value::String(c2)) => lemma_string_same(s, k, c, j, c2, j2),
        _ => {
            assert(s.subrange(k, j).len() == s.subrange(k, j2).len());
        },
    }
}

/// Before a member, its name and `:` are the only ones there can be.
proof fn lemma_member_step(s: Seq<u32>, k: int, st: Seq<Frame>, ms: Seq<Member>, w: Value) -> (r: (Seq<u32>, int))
    requires
        0 <= k,
        need_member(s, k, st, ms, w),
    ensures
        k < r.1 <= s.len(),
        forall|w2: Value| #[trigger] need_member(s, k, st, ms, w2) == need(s, r.1, st.push(Frame::Obj(ms, r.0)), w2),
{
    let (c, j, m) = choose|c: Seq<u32>, j: int, m: int|
        k < j < m <= s.len() && #[trigger] at(string_text(c), s, k, j) && #[trigger] at(p_name_separator(), s, j, m) && need(
            s,
            m,
            st.push(Frame::Obj(ms, c)),
            w,
        );
    let q = skip_to(s, j);
    lemma_tok_skip(0x3A, s, j, q, m);
    lemma_tok_here(0x3A, s, q, m);
    let q2 = skip_to(s, q + 1);
    assert forall|c2: Seq<u32>, j2: int| #[trigger] at(string_text(c2), s, k, j2) implies c2 == c && j2 == j by {
        lemma_string_same(s, k, c, j, c2, j2);
    }
    assert forall|w2: Value| #[trigger] need_member(s, k, st, ms, w2) == need(s, q2, st.push(Frame::Obj(ms, c)), w2) by {
        lemma_name(s, k, j, c, q, q2, st, ms, w2);
    }
    (c, q2)
}

/// Any state leads to at most one value.
proof fn lemma_state_unique(s: Seq<u32>, p: int, st: Seq<Frame>, g: Option<Value>, w: Value, w2: Value)
    requires
        0 <= p <= s.len(),
        state(s, p, st, g, w),
        state(s, p, st, g, w2),
    ensures
        w == w2,
    decreases s.len() - p,
{
    let q = skip_to(s, p);
    match g {
        None => {
            lemma_need_skip(s, p, q, st, w);
            lemma_need_skip(s, p, q, st, w2);
            if s[q] == 0x5B {
                let r = skip_to(s, q + 1);
                if r < s.len() && s[r] == 0x5D {
                    lemma_arr_empty(s, q, r, st, w);
                    lemma_arr_empty(s, q, r, st, w2);
                    lemma_state_unique(s, r + 1, st, Some(Value::Array(Seq::empty())), w, w2);
                } else {
                    lemma_arr_open(s, q, r, st, w);
                    lemma_arr_open(s, q, r, st, w2);
                    lemma_state_unique(s, r, st.push(Frame::Arr(Seq::empty())), None, w, w2);
                }
            } else if s[q] == 0x7B {
                let r = skip_to(s, q + 1);
                if r < s.len() && s[r] == 0x7D {
                    lemma_obj_empty(s, q, r, st, w);
                    lemma_obj_empty(s, q, r, st, w2);
                    lemma_state_unique(s, r + 1, st, Some(Value::Object(Seq::empty())), w, w2);
                } else {
                    lemma_obj_open(s, q, r, st, w);
                    lemma_obj_open(s, q, r, st, w2);
                    let (c, m) = lemma_member_step(s, r, st, Seq::empty(), w);
                    lemma_state_unique(s, m, st.push(Frame::Obj(Seq::empty(), c)), None, w, w2);
                }
            } else {
                let (v, j) = choose|v: Value, j: int| q < j <= s.len() && #[trigger] at(text_of(v), s, q, j) && done(s, j, st, v, w);
                let (v2, j2) = choose|v: Value, j: int| q < j <= s.len() && #[trigger] at(text_of(v), s, q, j) && done(s, j, st, v, w2);
                lemma_done_follows(s, j, st, v, w);
                lemma_done_follows(s, j2, st, v2, w2);
                lemma_scalar_same(s, q, v, j, v2, j2);
                lemma_state_unique(s, j, st, Some(v), w, w2);
            }
        },
        Some(v) => {
            lemma_done_skip(s, p, q, st, v, w);
            lemma_done_skip(s, p, q, st, v, w2);
            if st.len() == 0 {
                assert(st =~= Seq::empty());
                lemma_done_end(s, q, v, w);
                lemma_done_end(s, q, v, w2);
            } else {
                let up = st.drop_last();
                assert(st =~= up.push(st.last()));
                match st.last() {
                    Frame::Arr(vs) => {
                        if q < s.len() && s[q] == 0x5D {
                            lemma_arr_close(s, q, up, vs, v, w);
                            lemma_arr_close(s, q, up, vs, v, w2);
                            lemma_state_unique(s, q + 1, up, Some(Value::Array(vs.push(v))), w, w2);
                        } else if q < s.len() && s[q] == 0x2C {
                            let r = skip_to(s, q + 1);
                            lemma_arr_comma(s, q, r, up, vs, v, w);
                            lemma_arr_comma(s, q, r, up, vs, v, w2);
                            lemma_state_unique(s, r, up.push(Frame::Arr(vs.push(v))), None, w, w2);
                        } else {
                            lemma_arr_bad(s, q, up, vs, v, w);
                        }
                    },
                    Frame::Obj(ms, n) => {
                        let all = ms.push(Member { name: n, value: v });
                        if q < s.len() && s[q] == 0x7D {
                            lemma_obj_close(s, q, up, ms, n, v, w);
                            lemma_obj_close(s, q, up, ms, n, v, w2);
                            lemma_state_unique(s, q + 1, up, Some(Value::Object(all)), w, w2);
                        } else if q < s.len() && s[q] == 0x2C {
                            let r = skip_to(s, q + 1);
                            lemma_obj_comma(s, q, r, up, ms, n, v, w);
                            lemma_obj_comma(s, q, r, up, ms, n, v, w2);
                            let (c, m) = lemma_member_step(s, r, up, all, w);
                            lemma_state_unique(s, m, up.push(Frame::Obj(all, c)), None, w, w2);
                        } else {
                            lemma_obj_bad(s, q, up, ms, n, v, w);
                        }
                    },
                }
            }
        },
    }
}

/// **One value per text**, `theorems::value_unique`.
pub proof fn lemma_value_unique()
    ensures
        value_unique(),
{
    assert forall|s: Seq<u32>, v: Value, w: Value| #[trigger] json_text_of(v)(s) && #[trigger] json_text_of(w)(s) implies v == w by {
        let q = skip_to(s, 0);
        lemma_start(s, q, v);
        lemma_start(s, q, w);
        lemma_state_unique(s, q, Seq::empty(), None, v, w);
    }
}

} // verus!
