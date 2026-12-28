//! The parser: bytes to a value, or the rule or limit that stops it.
//!
//! One loop reads the characters from left to right, with the open arrays and objects on a stack of
//! its own, so nesting never uses Rust's call stack. Before and after each step, `state::exact` holds:
//! the values that the rest of the text can complete are exactly those the whole text stands for.
//!
//! A text that nests past the limit still has to be read to its end, because text that is not JSON is
//! reported as that first. From there on nothing more is stored, so no value deeper than the limit is
//! ever built.

#[cfg(verus_only)]
use crate::cont::*;
use crate::number::{false_at, four_at, read_number};
#[cfg(verus_only)]
use crate::pos::*;
use crate::result::{MemberX, OutcomeX, ValueX};
#[cfg(verus_only)]
use crate::result::{member_views, outcome_view, view, views};
#[cfg(verus_only)]
use crate::state::*;
use crate::string::read_string;
#[cfg(verus_only)]
use crate::theorems::parse_contract;
use pruvo_core::interp::decode::decode;
#[cfg(verus_only)]
use pruvo_json_spec::interp::value::lemma_json_text_has_value;
#[cfg(verus_only)]
use pruvo_json_spec::outcome::value_of;
use pruvo_json_spec::rules::{Limit, Rule};
#[cfg(verus_only)]
use pruvo_json_spec::syntax::*;
#[cfg(verus_only)]
use pruvo_json_spec::value::*;
use vstd::prelude::*;

verus! {

/// An open array with its values so far, or an open object with its members so far and the name whose
/// value comes next.
enum FrameX {
    Arr(Vec<ValueX>),
    Obj(Vec<MemberX>, Vec<u32>),
}

/// `x` stands for `f`. Past the depth limit only its kind counts.
spec fn frame_ok(x: FrameX, f: Frame, deep: bool) -> bool {
    match (x, f) {
        (FrameX::Arr(xs), Frame::Arr(vs)) => deep || views(xs@) == vs,
        (FrameX::Obj(xs, c), Frame::Obj(ms, n)) => deep || (member_views(xs@) == ms && c@ == n),
        _ => false,
    }
}

/// `xs` stands for `st`.
spec fn frames_ok(xs: Seq<FrameX>, st: Seq<Frame>, deep: bool) -> bool {
    xs.len() == st.len() && forall|i: int| 0 <= i < st.len() ==> frame_ok(#[trigger] xs[i], st[i], deep)
}

/// `cur` stands for the value `g` just read, inside `n` open frames.
spec fn cur_ok(cur: Option<ValueX>, g: Option<Value>, n: nat, max: nat, deep: bool) -> bool {
    match (cur, g) {
        (None, None) => true,
        (Some(x), Some(v)) => deep || (view(x) == v && depth(v) + n <= max),
        _ => false,
    }
}

/// `views` of one more value.
proof fn lemma_views_push(xs: Seq<ValueX>, x: ValueX)
    ensures
        views(xs.push(x)) == views(xs).push(view(x)),
    decreases xs.len(),
{
    let all = xs.push(x);
    if xs.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(views(all.drop_first()) =~= Seq::empty());
        assert(views(all) =~= views(xs).push(view(x)));
    } else {
        assert(all.drop_first() =~= xs.drop_first().push(x));
        lemma_views_push(xs.drop_first(), x);
        assert(views(all) =~= views(xs).push(view(x)));
    }
}

/// `member_views` of one more member.
proof fn lemma_member_views_push(xs: Seq<MemberX>, x: MemberX)
    ensures
        member_views(xs.push(x)) == member_views(xs).push(Member { name: x.name@, value: view(x.value) }),
    decreases xs.len(),
{
    let all = xs.push(x);
    let y = Member { name: x.name@, value: view(x.value) };
    if xs.len() == 0 {
        assert(all.drop_first() =~= Seq::empty());
        assert(member_views(all.drop_first()) =~= Seq::empty());
        assert(member_views(all) =~= member_views(xs).push(y));
    } else {
        assert(all.drop_first() =~= xs.drop_first().push(x));
        lemma_member_views_push(xs.drop_first(), x);
        assert(member_views(all) =~= member_views(xs).push(y));
    }
}

/// Where the white space from `p` ends. The cost is a step for each character.
fn skip_ws(s: &[u32], p: usize) -> (r: (usize, Ghost<nat>))
    requires
        p <= s@.len(),
    ensures
        skipped(s@, p as int, r.0 as int),
        r.1@ == r.0 - p,
{
    let mut q = p;
    while q < s.len() && (s[q] == 0x20 || s[q] == 0x09 || s[q] == 0x0A || s[q] == 0x0D)
        invariant
            p <= q <= s@.len(),
            blank(s@, p as int, q as int),
        decreases s@.len() - q,
    {
        q += 1;
    }
    (q, Ghost((q - p) as nat))
}

/// The characters from `a` to `b`. The cost is two steps for each.
fn copy(s: &[u32], a: usize, b: usize) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        a <= b <= s@.len(),
    ensures
        r.0@ == s@.subrange(a as int, b as int),
        r.1@ == 2 * (b - a),
{
    let mut out: Vec<u32> = Vec::new();
    let mut i = a;
    while i < b
        invariant
            a <= i <= b <= s@.len(),
            out@ =~= s@.subrange(a as int, i as int),
        decreases b - i,
    {
        out.push(s[i]);
        i += 1;
    }
    (out, Ghost((2 * (b - a)) as nat))
}

/// `v` from `k` to `e` is the only value there that ends where one can.
spec fn only(s: Seq<u32>, k: int, v: Value, e: int) -> bool {
    &&& at(text_of(v), s, k, e)
    &&& forall|v2: Value, j: int| #[trigger] at(text_of(v2), s, k, j) && follows(s, j) ==> v2 == v && j == e
}

/// No value at `k` ends where one can.
spec fn nothing(s: Seq<u32>, k: int) -> bool {
    forall|v2: Value, j: int| #[trigger] at(text_of(v2), s, k, j) ==> !follows(s, j)
}

/// The literal, number or string at `k`, and the position after it, or `None` if there is none.
fn read_scalar(s: &[u32], k: usize) -> (r: (Option<(ValueX, usize)>, Ghost<nat>))
    requires
        k < s@.len(),
        !is_ws(s@[k as int]),
        s@[k as int] != 0x5B,
        s@[k as int] != 0x7B,
    ensures
        match r.0 {
            Some((x, e)) => k < e <= s@.len() && only(s@, k as int, view(x), e as int) && depth(view(x)) == 0 && r.1@ <= 3 * (e - k),
            None => nothing(s@, k as int) && r.1@ <= 3 * (s@.len() - k),
        },
{
    let ghost t = s@;
    let ghost k0 = k as int;
    let c = s[k];
    proof {
        assert forall|v2: Value, j: int| #[trigger] at(text_of(v2), t, k0, j) implies k0 < j && starts_as(v2, t, k0) by {
            lemma_first(v2, t, k0, j);
        }
    }
    if c == 0x22 {
        let (r, Ghost(n)) = read_string(s, k);
        return match r {
            Some((o, e)) => {
                assert(at(text_of(Value::String(o@)), t, k0, e as int));
                (Some((ValueX::String(o), e)), Ghost(n))
            },
            None => {
                proof {
                    assert forall|v2: Value, j: int| #[trigger] at(text_of(v2), t, k0, j) implies !follows(t, j) by {
                        assert(at(string_text(v2->String_0), t, k0, j));
                    }
                }
                (None, Ghost(n))
            },
        };
    }
    if c == 0x2D || (0x30 <= c && c <= 0x39) {
        let (r, Ghost(n)) = read_number(s, k);
        return match r {
            Some(e) => {
                let (o, Ghost(n2)) = copy(s, k, e);
                proof {
                    assert(at(text_of(Value::Number(o@)), t, k0, e as int));
                    assert forall|v2: Value, j: int| #[trigger] at(text_of(v2), t, k0, j) && follows(t, j) implies v2 == Value::Number(o@)
                        && j == e by {
                        assert(at(p_number(), t, k0, j));
                    }
                }
                (Some((ValueX::Number(o), e)), Ghost(n + n2))
            },
            None => {
                proof {
                    assert forall|v2: Value, j: int| #[trigger] at(text_of(v2), t, k0, j) implies !follows(t, j) by {
                        assert(at(p_number(), t, k0, j));
                    }
                }
                (None, Ghost(n))
            },
        };
    }
    if c == 0x6E && four_at(s, k, 0x6E, 0x75, 0x6C, 0x6C) {
        proof {
            assert(at(text_of(Value::Null), t, k0, k0 + 4));
            assert forall|v2: Value, j: int| #[trigger] at(text_of(v2), t, k0, j) implies v2 == Value::Null && j == k0 + 4 by {
                assert(t.subrange(k0, j).len() == 4);
            }
        }
        return (Some((ValueX::Null, k + 4)), Ghost(1));
    }
    if c == 0x74 && four_at(s, k, 0x74, 0x72, 0x75, 0x65) {
        proof {
            assert(at(text_of(Value::Bool(true)), t, k0, k0 + 4));
            assert forall|v2: Value, j: int| #[trigger] at(text_of(v2), t, k0, j) implies v2 == Value::Bool(true) && j == k0 + 4 by {
                assert(t.subrange(k0, j).len() == 4);
            }
        }
        return (Some((ValueX::Bool(true), k + 4)), Ghost(1));
    }
    if c == 0x66 && false_at(s, k) {
        proof {
            assert(at(text_of(Value::Bool(false)), t, k0, k0 + 5));
            assert forall|v2: Value, j: int| #[trigger] at(text_of(v2), t, k0, j) implies v2 == Value::Bool(false) && j == k0 + 5 by {
                assert(t.subrange(k0, j).len() == 5);
            }
        }
        return (Some((ValueX::Bool(false), k + 5)), Ghost(1));
    }
    proof {
        assert forall|v2: Value, j: int| ! #[trigger] at(text_of(v2), t, k0, j) by {
            if at(text_of(v2), t, k0, j) {
                let n = t.subrange(k0, j).len();
                assert(n == j - k0);
            }
        }
    }
    (None, Ghost(1))
}

/// The name at `k` and its `:`, and the position after the white space that follows them.
fn read_name(s: &[u32], k: usize) -> (r: (Option<(Vec<u32>, usize)>, Ghost<nat>))
    requires
        k <= s@.len(),
    ensures
        match r.0 {
            Some((c, e)) => {
                &&& k < e <= s@.len()
                &&& e < s@.len() ==> !is_ws(s@[e as int])
                &&& forall|st: Seq<Frame>, ms: Seq<Member>, w: Value| #[trigger]
                    need_member(s@, k as int, st, ms, w) == need(s@, e as int, st.push(Frame::Obj(ms, c@)), w)
                &&& r.1@ <= 2 * (e - k)
            },
            None => {
                &&& forall|st: Seq<Frame>, ms: Seq<Member>, w: Value| ! #[trigger] need_member(s@, k as int, st, ms, w)
                &&& r.1@ <= 2 * (s@.len() - k) + 1
            },
        },
{
    let ghost t = s@;
    let ghost k0 = k as int;
    let (r, Ghost(n)) = read_string(s, k);
    match r {
        None => {
            proof {
                assert forall|st: Seq<Frame>, ms: Seq<Member>, w: Value| ! #[trigger] need_member(t, k0, st, ms, w) by {
                    lemma_name_bad(t, k0, k0, k0, st, ms, w);
                }
            }
            (None, Ghost(n))
        },
        Some((c, j)) => {
            let (q, Ghost(n1)) = skip_ws(s, j);
            if q >= s.len() || s[q] != 0x3A {
                proof {
                    assert forall|st: Seq<Frame>, ms: Seq<Member>, w: Value| ! #[trigger] need_member(t, k0, st, ms, w) by {
                        lemma_name_bad(t, k0, j as int, q as int, st, ms, w);
                    }
                }
                return (None, Ghost(n + n1));
            }
            let (e, Ghost(n2)) = skip_ws(s, q + 1);
            proof {
                assert forall|st: Seq<Frame>, ms: Seq<Member>, w: Value| #[trigger]
                    need_member(t, k0, st, ms, w) == need(t, e as int, st.push(Frame::Obj(ms, c@)), w) by {
                    lemma_name(t, k0, j as int, c@, q as int, e as int, st, ms, w);
                }
            }
            (Some((c, e)), Ghost(n + n1 + n2))
        },
    }
}

/// What the characters of a text give.
enum Read {
    Value(ValueX),
    TooDeep,
    NotJson,
}

/// Every value of `s` nests deeper than `max`.
spec fn too_deep(s: Seq<u32>, max: nat) -> bool {
    forall|w: Value| #[trigger] is_text(s, w) ==> depth(w) > max
}

/// Reads a whole `JSON-text`.
fn read_text(s: &[u32], max_depth: usize) -> (r: (Read, Ghost<nat>))
    ensures
        match r.0 {
            Read::Value(x) => depth(view(x)) <= max_depth && forall|w: Value| #[trigger] is_text(s@, w) <==> w == view(x),
            Read::TooDeep => too_deep(s@, max_depth as nat) && exists|w: Value| #[trigger] is_text(s@, w),
            Read::NotJson => no_text(s@),
        },
        r.1@ <= 8 * s@.len() + 4,
{
    let ghost t = s@;
    let ghost max = max_depth as nat;
    let mut frames: Vec<FrameX> = Vec::new();
    let mut deep = false;
    let mut cur: Option<ValueX> = None;
    let ghost mut st: Seq<Frame> = Seq::empty();
    let ghost mut g: Option<Value> = None;
    let (mut k, Ghost(n0)) = skip_ws(s, 0);
    let ghost mut cost: nat = n0;
    proof {
        assert forall|w: Value| #[trigger] is_text(t, w) == state(t, k as int, st, g, w) by {
            lemma_start(t, k as int, w);
        }
    }
    loop
        invariant
            t == s@,
            max == max_depth,
            k <= t.len(),
            cost <= 8 * k,
            exact(t, k as int, st, g),
            frames_ok(frames@, st, deep),
            cur_ok(cur, g, st.len(), max, deep),
            !deep ==> fits(st, max),
            deep ==> too_deep(t, max),
            g is None && k < t.len() ==> !is_ws(t[k as int]),
        decreases t.len() - k,
    {
        let ghost k0 = k as int;
        let ghost st0 = st;
        let ghost g0 = g;
        match cur {
            None => {
                if k >= s.len() {
                    proof {
                        assert forall|w: Value| ! #[trigger] is_text(t, w) by {
                            assert(is_text(t, w) == state(t, k0, st0, g0, w));
                        }
                    }
                    return (Read::NotJson, Ghost(cost + 1));
                }
                let c = s[k];
                if c == 0x5B || c == 0x7B {
                    // An array or object starts.
                    if frames.len() >= max_depth {
                        deep = true;
                        proof {
                            assert forall|w: Value| #[trigger] is_text(t, w) implies depth(w) > max by {
                                assert(is_text(t, w) == state(t, k0, st0, g0, w));
                                lemma_open_deep(t, k0, st0, w);
                            }
                        }
                    }
                    let (q, Ghost(n)) = skip_ws(s, k + 1);
                    if c == 0x5B {
                        if q < s.len() && s[q] == 0x5D {
                            let xs: Vec<ValueX> = Vec::new();
                            proof {
                                let v = Value::Array(Seq::empty());
                                assert forall|w: Value| #[trigger] is_text(t, w) == state(t, q + 1, st0, Some(v), w) by {
                                    assert(is_text(t, w) == state(t, k0, st0, g0, w));
                                    lemma_arr_empty(t, k0, q as int, st0, w);
                                }
                                g = Some(v);
                                cost = cost + n + 1;
                            }
                            cur = Some(ValueX::Array(xs));
                            k = q + 1;
                        } else {
                            let xs: Vec<ValueX> = Vec::new();
                            frames.push(FrameX::Arr(xs));
                            proof {
                                let f = Frame::Arr(Seq::empty());
                                assert forall|w: Value| #[trigger] is_text(t, w) == state(t, q as int, st0.push(f), None, w) by {
                                    assert(is_text(t, w) == state(t, k0, st0, g0, w));
                                    lemma_arr_open(t, k0, q as int, st0, w);
                                }
                                st = st0.push(f);
                                cost = cost + n + 2;
                            }
                            cur = None;
                            k = q;
                        }
                    } else {
                        if q < s.len() && s[q] == 0x7D {
                            let xs: Vec<MemberX> = Vec::new();
                            proof {
                                let v = Value::Object(Seq::empty());
                                assert forall|w: Value| #[trigger] is_text(t, w) == state(t, q + 1, st0, Some(v), w) by {
                                    assert(is_text(t, w) == state(t, k0, st0, g0, w));
                                    lemma_obj_empty(t, k0, q as int, st0, w);
                                }
                                g = Some(v);
                                cost = cost + n + 1;
                            }
                            cur = Some(ValueX::Object(xs));
                            k = q + 1;
                        } else {
                            let (r, Ghost(n2)) = read_name(s, q);
                            match r {
                                None => {
                                    proof {
                                        assert forall|w: Value| ! #[trigger] is_text(t, w) by {
                                            assert(is_text(t, w) == state(t, k0, st0, g0, w));
                                            lemma_obj_open(t, k0, q as int, st0, w);
                                        }
                                    }
                                    return (Read::NotJson, Ghost(cost + n + n2 + 1));
                                },
                                Some((name, e)) => {
                                    proof {
                                        let f = Frame::Obj(Seq::empty(), name@);
                                        assert forall|w: Value| #[trigger] is_text(t, w) == state(t, e as int, st0.push(f), None, w) by {
                                            assert(is_text(t, w) == state(t, k0, st0, g0, w));
                                            lemma_obj_open(t, k0, q as int, st0, w);
                                        }
                                        st = st0.push(f);
                                        cost = cost + n + n2 + 2;
                                    }
                                    let xs: Vec<MemberX> = Vec::new();
                                    frames.push(FrameX::Obj(xs, name));
                                    cur = None;
                                    k = e;
                                },
                            }
                        }
                    }
                } else {
                    let (r, Ghost(n)) = read_scalar(s, k);
                    match r {
                        None => {
                            proof {
                                assert forall|w: Value| ! #[trigger] is_text(t, w) by {
                                    assert(is_text(t, w) == state(t, k0, st0, g0, w));
                                    lemma_need_none(t, k0, st0, w);
                                }
                            }
                            return (Read::NotJson, Ghost(cost + n + 1));
                        },
                        Some((x, e)) => {
                            proof {
                                let v = view(x);
                                assert forall|w: Value| #[trigger] is_text(t, w) == state(t, e as int, st0, Some(v), w) by {
                                    assert(is_text(t, w) == state(t, k0, st0, g0, w));
                                    lemma_need_scalar(t, k0, e as int, st0, v, w);
                                }
                                g = Some(v);
                                cost = cost + n + 1;
                                if !deep && st0.len() > 0 {
                                    assert(held(st0[st0.len() - 1]) + st0.len() <= max);
                                }
                            }
                            cur = Some(x);
                            k = e;
                        },
                    }
                }
            },
            Some(x) => {
                let ghost v = g0->Some_0;
                let (q, Ghost(n)) = skip_ws(s, k);
                proof {
                    assert forall|w: Value| #[trigger] is_text(t, w) == done(t, q as int, st0, v, w) by {
                        assert(is_text(t, w) == state(t, k0, st0, g0, w));
                        lemma_done_skip(t, k0, q as int, st0, v, w);
                    }
                }
                let ghost up = st0.drop_last();
                match frames.pop() {
                    None => {
                        proof {
                            assert(st0 =~= Seq::empty());
                            assert forall|w: Value| #[trigger] is_text(t, w) == (q == t.len() && w == v) by {
                                assert(is_text(t, w) == done(t, q as int, st0, v, w));
                                lemma_done_end(t, q as int, v, w);
                            }
                        }
                        if q < s.len() {
                            return (Read::NotJson, Ghost(cost + n + 1));
                        }
                        if deep {
                            assert(is_text(t, v));
                            return (Read::TooDeep, Ghost(cost + n + 1));
                        }
                        return (Read::Value(x), Ghost(cost + n + 1));
                    },
                    Some(FrameX::Arr(mut xs)) => {
                        let ghost vs = st0.last()->Arr_0;
                        proof {
                            assert(st0 =~= up.push(Frame::Arr(vs)));
                            lemma_values_depth_push(vs, v);
                            lemma_views_push(xs@, x);
                            if !deep {
                                assert(held(st0[st0.len() - 1]) + st0.len() <= max);
                                assert forall|i: int| 0 <= i < up.len() implies #[trigger] held(up[i]) + i + 1 <= max by {
                                    assert(held(st0[i]) + i + 1 <= max);
                                }
                            }
                        }
                        if q >= s.len() || (s[q] != 0x5D && s[q] != 0x2C) {
                            proof {
                                assert forall|w: Value| ! #[trigger] is_text(t, w) by {
                                    assert(is_text(t, w) == done(t, q as int, st0, v, w));
                                    lemma_arr_bad(t, q as int, up, vs, v, w);
                                }
                            }
                            return (Read::NotJson, Ghost(cost + n + 1));
                        }
                        if !deep {
                            xs.push(x);
                        }
                        if s[q] == 0x5D {
                            proof {
                                let a = Value::Array(vs.push(v));
                                assert forall|w: Value| #[trigger] is_text(t, w) == state(t, q + 1, up, Some(a), w) by {
                                    assert(is_text(t, w) == done(t, q as int, st0, v, w));
                                    lemma_arr_close(t, q as int, up, vs, v, w);
                                }
                                st = up;
                                g = Some(a);
                                cost = cost + n + 2;
                            }
                            cur = Some(ValueX::Array(xs));
                            k = q + 1;
                        } else {
                            let (e, Ghost(n2)) = skip_ws(s, q + 1);
                            proof {
                                let f = Frame::Arr(vs.push(v));
                                assert forall|w: Value| #[trigger] is_text(t, w) == state(t, e as int, up.push(f), None, w) by {
                                    assert(is_text(t, w) == done(t, q as int, st0, v, w));
                                    lemma_arr_comma(t, q as int, e as int, up, vs, v, w);
                                }
                                st = up.push(f);
                                g = None;
                                cost = cost + n + n2 + 3;
                            }
                            frames.push(FrameX::Arr(xs));
                            cur = None;
                            k = e;
                        }
                    },
                    Some(FrameX::Obj(mut xs, name)) => {
                        let ghost ms = st0.last()->Obj_0;
                        let ghost c = st0.last()->Obj_1;
                        let ghost m = Member { name: c, value: v };
                        proof {
                            assert(st0 =~= up.push(Frame::Obj(ms, c)));
                            lemma_members_depth_push(ms, m);
                            lemma_member_views_push(xs@, MemberX { name, value: x });
                            if !deep {
                                assert(held(st0[st0.len() - 1]) + st0.len() <= max);
                                assert forall|i: int| 0 <= i < up.len() implies #[trigger] held(up[i]) + i + 1 <= max by {
                                    assert(held(st0[i]) + i + 1 <= max);
                                }
                            }
                        }
                        if q >= s.len() || (s[q] != 0x7D && s[q] != 0x2C) {
                            proof {
                                assert forall|w: Value| ! #[trigger] is_text(t, w) by {
                                    assert(is_text(t, w) == done(t, q as int, st0, v, w));
                                    lemma_obj_bad(t, q as int, up, ms, c, v, w);
                                }
                            }
                            return (Read::NotJson, Ghost(cost + n + 1));
                        }
                        if !deep {
                            xs.push(MemberX { name, value: x });
                        }
                        if s[q] == 0x7D {
                            proof {
                                let a = Value::Object(ms.push(m));
                                assert forall|w: Value| #[trigger] is_text(t, w) == state(t, q + 1, up, Some(a), w) by {
                                    assert(is_text(t, w) == done(t, q as int, st0, v, w));
                                    lemma_obj_close(t, q as int, up, ms, c, v, w);
                                }
                                st = up;
                                g = Some(a);
                                cost = cost + n + 2;
                            }
                            cur = Some(ValueX::Object(xs));
                            k = q + 1;
                        } else {
                            let (p, Ghost(n2)) = skip_ws(s, q + 1);
                            let (r, Ghost(n3)) = read_name(s, p);
                            match r {
                                None => {
                                    proof {
                                        assert forall|w: Value| ! #[trigger] is_text(t, w) by {
                                            assert(is_text(t, w) == done(t, q as int, st0, v, w));
                                            lemma_obj_comma(t, q as int, p as int, up, ms, c, v, w);
                                        }
                                    }
                                    return (Read::NotJson, Ghost(cost + n + n2 + n3 + 2));
                                },
                                Some((name2, e)) => {
                                    proof {
                                        let f = Frame::Obj(ms.push(m), name2@);
                                        assert forall|w: Value| #[trigger] is_text(t, w) == state(t, e as int, up.push(f), None, w) by {
                                            assert(is_text(t, w) == done(t, q as int, st0, v, w));
                                            lemma_obj_comma(t, q as int, p as int, up, ms, c, v, w);
                                        }
                                        st = up.push(f);
                                        g = None;
                                        cost = cost + n + n2 + n3 + 3;
                                    }
                                    frames.push(FrameX::Obj(xs, name2));
                                    cur = None;
                                    k = e;
                                },
                            }
                        }
                    },
                }
            },
        }
    }
}

/// Parses `x` as JSON (RFC 8259), with arrays and objects nested at most `max_depth` deep. The outcome
/// is the spec's (T5, T6 and T7), within a number of steps linear in the length of `x` (T4b).
pub fn parse(x: &[u8], max_depth: usize) -> (r: (OutcomeX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
    ensures
        parse_contract(x@, max_depth as nat, r.0, r.1@),
{
    let (d, Ghost(n)) = decode(x);
    let s = match d {
        None => {
            return (OutcomeX::NotJson(Rule::IllegalByteSequence), Ghost(n));
        },
        Some(s) => s,
    };
    if !s.is_empty() && s[0] == 0xFEFF {
        return (OutcomeX::NotJson(Rule::ByteOrderMark), Ghost(n));
    }
    let (r, Ghost(n2)) = read_text(&s, max_depth);
    proof {
        lemma_json_text_has_value(s@);
    }
    let o = match r {
        Read::NotJson => {
            assert forall|w: Value| ! #[trigger] json_text_of(w)(s@) by {
                assert(!is_text(s@, w));
            }
            OutcomeX::NotJson(Rule::Text)
        },
        Read::TooDeep => {
            proof {
                let w = choose|w: Value| #[trigger] is_text(s@, w);
                assert(json_text_of(w)(s@));
                assert(is_text(s@, value_of(s@)));
            }
            OutcomeX::ResourceLimit(Limit::NestingDepth)
        },
        Read::Value(v) => {
            proof {
                assert(is_text(s@, view(v)));
                assert(json_text_of(view(v))(s@));
                assert(is_text(s@, value_of(s@)));
            }
            OutcomeX::Accepted(v)
        },
    };
    (o, Ghost(n + n2))
}

} // verus!
