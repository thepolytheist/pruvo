//! The grammar and the values agree: a text is a `value` exactly when some `Value` has it, with the
//! same nesting (`lemma_value_has_text`).

#[cfg(verus_only)]
use crate::syntax::*;
#[cfg(verus_only)]
use crate::value::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
use vstd::prelude::*;

verus! {

// --- Concatenation and separated lists ------------------------------------------------------------

/// Two parts, joined.
pub proof fn lemma_join(a: Lang, b: Lang, x: Seq<u32>, y: Seq<u32>)
    requires
        a(x),
        b(y),
    ensures
        cat(a, b)(x + y),
{
    let s = x + y;
    assert(s.subrange(0, x.len() as int) =~= x);
    assert(s.subrange(x.len() as int, s.len() as int) =~= y);
}

/// The two parts of a string of `A B`.
pub proof fn lemma_split(a: Lang, b: Lang, s: Seq<u32>) -> (r: (Seq<u32>, Seq<u32>))
    requires
        cat(a, b)(s),
    ensures
        a(r.0),
        b(r.1),
        s == r.0 + r.1,
{
    let i = choose|i: int| 0 <= i <= s.len() && a(s.subrange(0, i)) && b(s.subrange(i, s.len() as int));
    assert(s =~= s.subrange(0, i) + s.subrange(i, s.len() as int));
    (s.subrange(0, i), s.subrange(i, s.len() as int))
}

/// `a *( sep a )`.
pub open spec fn list(a: Lang, sep: Lang) -> Lang {
    cat(a, star(cat(sep, a)))
}

/// One item is a list.
pub proof fn lemma_list_one(a: Lang, sep: Lang, x: Seq<u32>)
    requires
        a(x),
    ensures
        list(a, sep)(x),
{
    lemma_join(a, star(cat(sep, a)), x, Seq::empty());
    assert(x + Seq::<u32>::empty() =~= x);
}

/// An item and a separator in front of a list make a list.
pub proof fn lemma_list_cons(a: Lang, sep: Lang, x: Seq<u32>, y: Seq<u32>, z: Seq<u32>)
    requires
        a(x),
        sep(y),
        y.len() > 0,
        list(a, sep)(z),
    ensures
        list(a, sep)(x + (y + z)),
{
    let p = cat(sep, a);
    let (z1, z2) = lemma_split(a, star(p), z);
    lemma_join(sep, a, y, z1);
    let w = y + z;
    let n = (y + z1).len() as int;
    assert(w.subrange(0, n) =~= y + z1);
    assert(w.subrange(n, w.len() as int) =~= z2);
    assert(in_star(p, w));
    lemma_join(a, star(p), x, w);
}

/// A list is one item, or an item and a separator in front of a shorter list.
pub proof fn lemma_list_split(a: Lang, sep: Lang, s: Seq<u32>) -> (r: (Seq<u32>, Seq<u32>, Seq<u32>))
    requires
        list(a, sep)(s),
        forall|t: Seq<u32>| #[trigger] sep(t) ==> t.len() > 0,
    ensures
        a(r.0),
        r.0 == s || (sep(r.1) && list(a, sep)(r.2) && s == r.0 + (r.1 + r.2) && r.2.len() < s.len()),
{
    let p = cat(sep, a);
    let (x, w) = lemma_split(a, star(p), s);
    if w.len() == 0 {
        assert(x =~= s);
        (x, w, w)
    } else {
        let i = choose|i: int| 1 <= i <= w.len() && #[trigger] p(w.subrange(0, i)) && in_star(p, w.subrange(i, w.len() as int));
        let (y, z1) = lemma_split(sep, a, w.subrange(0, i));
        let z2 = w.subrange(i, w.len() as int);
        lemma_join(a, star(p), z1, z2);
        assert(w =~= w.subrange(0, i) + z2);
        assert(w =~= y + (z1 + z2));
        (x, y, z1 + z2)
    }
}

/// A `value-separator` holds its comma.
proof fn lemma_separator_nonempty()
    ensures
        forall|t: Seq<u32>| #[trigger] p_value_separator()(t) ==> t.len() > 0,
{
    assert forall|t: Seq<u32>| #[trigger] p_value_separator()(t) implies t.len() > 0 by {
        let (x, y) = lemma_split(p_ws(), cat(ch(0x2C), p_ws()), t);
        let (y1, y2) = lemma_split(ch(0x2C), p_ws(), y);
        assert(y1.len() == 1);
    }
}

// --- Every value of the grammar has a `Value` -----------------------------------------------------

/// Nested at most `k` deep, if there is a `k`.
pub open spec fn within(d: nat, k: Option<nat>) -> bool {
    k is Some ==> d <= k->Some_0
}

/// Some `Value`, nested at most `k` deep, has the text `s`.
pub open spec fn reads(s: Seq<u32>, k: Option<nat>) -> bool {
    exists|v: Value| #[trigger] text_of(v)(s) && within(depth(v), k)
}

/// One more than `k`.
pub open spec fn next(k: Option<nat>) -> Option<nat> {
    match k {
        Some(d) => Some(d + 1),
        None => None,
    }
}

/// `string` texts are the texts of the code points they decode to.
proof fn lemma_string_reads(s: Seq<u32>)
    requires
        p_string()(s),
    ensures
        string_text(decoded(s.subrange(1, s.len() - 1)))(s),
{
}

/// A list of values has a sequence of `Value`s.
proof fn lemma_values_read(a: Lang, k: Option<nat>, s: Seq<u32>) -> (vs: Seq<Value>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t, k),
        list(a, p_value_separator())(s),
    ensures
        vs.len() > 0,
        values_text(vs)(s),
        within(values_depth(vs), k),
    decreases s.len(),
{
    let sep = p_value_separator();
    lemma_separator_nonempty();
    let (x, y, z) = lemma_list_split(a, sep, s);
    assert(reads(x, k));
    let v = choose|v: Value| #[trigger] text_of(v)(x) && within(depth(v), k);
    if x == s {
        let vs = seq![v];
        assert(vs.drop_first().len() == 0);
        assert(values_depth(vs.drop_first()) == 0);
        vs
    } else {
        let rest = lemma_values_read(a, k, z);
        let vs = seq![v] + rest;
        assert(vs.drop_first() =~= rest);
        assert(vs[0] == v);
        lemma_join(sep, values_text(rest), y, z);
        lemma_join(text_of(v), cat(sep, values_text(rest)), x, y + z);
        vs
    }
}

/// A `member` has a `Member`.
proof fn lemma_member_reads(a: Lang, k: Option<nat>, s: Seq<u32>) -> (m: Member)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t, k),
        member_with(a)(s),
    ensures
        member_text(m)(s),
        within(depth(m.value), k),
{
    let (x, w) = lemma_split(p_string(), cat(p_name_separator(), a), s);
    let (y, z) = lemma_split(p_name_separator(), a, w);
    assert(reads(z, k));
    let v = choose|v: Value| #[trigger] text_of(v)(z) && within(depth(v), k);
    let m = Member { name: decoded(x.subrange(1, x.len() - 1)), value: v };
    lemma_string_reads(x);
    lemma_join(p_name_separator(), text_of(v), y, z);
    lemma_join(string_text(m.name), cat(p_name_separator(), text_of(v)), x, y + z);
    m
}

/// A list of members has a sequence of `Member`s.
proof fn lemma_members_read(a: Lang, k: Option<nat>, s: Seq<u32>) -> (ms: Seq<Member>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t, k),
        list(member_with(a), p_value_separator())(s),
    ensures
        ms.len() > 0,
        members_text(ms)(s),
        within(members_depth(ms), k),
    decreases s.len(),
{
    let sep = p_value_separator();
    lemma_separator_nonempty();
    let (x, y, z) = lemma_list_split(member_with(a), sep, s);
    let m = lemma_member_reads(a, k, x);
    if x == s {
        let ms = seq![m];
        assert(ms.drop_first().len() == 0);
        assert(members_depth(ms.drop_first()) == 0);
        ms
    } else {
        let rest = lemma_members_read(a, k, z);
        let ms = seq![m] + rest;
        assert(ms.drop_first() =~= rest);
        assert(ms[0] == m);
        lemma_join(sep, members_text(rest), y, z);
        lemma_join(member_text(m), cat(sep, members_text(rest)), x, y + z);
        ms
    }
}

/// An `array` has a `Value`.
proof fn lemma_array_reads(a: Lang, k: Option<nat>, s: Seq<u32>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t, k),
        array_with(a)(s),
    ensures
        reads(s, next(k)),
{
    let l = list(a, p_value_separator());
    let (x, w) = lemma_split(p_begin_array(), cat(opt(l), p_end_array()), s);
    let (y, z) = lemma_split(opt(l), p_end_array(), w);
    if y.len() == 0 {
        assert(w =~= z);
        let v = Value::Array(Seq::empty());
        assert(text_of(v) == cat(p_begin_array(), p_end_array()));
        lemma_join(p_begin_array(), p_end_array(), x, z);
        assert(depth(v) == 1);
        assert(text_of(v)(s) && within(depth(v), next(k)));
    } else {
        let vs = lemma_values_read(a, k, y);
        let v = Value::Array(vs);
        lemma_join(values_text(vs), p_end_array(), y, z);
        lemma_join(p_begin_array(), cat(values_text(vs), p_end_array()), x, w);
        assert(text_of(v)(s) && within(depth(v), next(k)));
    }
}

/// An `object` has a `Value`.
proof fn lemma_object_reads(a: Lang, k: Option<nat>, s: Seq<u32>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t, k),
        object_with(a)(s),
    ensures
        reads(s, next(k)),
{
    let l = list(member_with(a), p_value_separator());
    let (x, w) = lemma_split(p_begin_object(), cat(opt(l), p_end_object()), s);
    let (y, z) = lemma_split(opt(l), p_end_object(), w);
    if y.len() == 0 {
        assert(w =~= z);
        let v = Value::Object(Seq::empty());
        assert(text_of(v) == cat(p_begin_object(), p_end_object()));
        lemma_join(p_begin_object(), p_end_object(), x, z);
        assert(depth(v) == 1);
        assert(text_of(v)(s) && within(depth(v), next(k)));
    } else {
        let ms = lemma_members_read(a, k, y);
        let v = Value::Object(ms);
        lemma_join(members_text(ms), p_end_object(), y, z);
        lemma_join(p_begin_object(), cat(members_text(ms), p_end_object()), x, w);
        assert(text_of(v)(s) && within(depth(v), next(k)));
    }
}

/// If every inner value has a `Value` nested at most `k` deep, a `value` has one nested at most one
/// deeper.
pub proof fn lemma_reads(a: Lang, k: Option<nat>, s: Seq<u32>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t, k),
        value_with(a)(s),
    ensures
        reads(s, next(k)),
{
    if p_false()(s) {
        assert(text_of(Value::Bool(false))(s) && depth(Value::Bool(false)) == 0);
    } else if p_null()(s) {
        assert(text_of(Value::Null)(s) && depth(Value::Null) == 0);
    } else if p_true()(s) {
        assert(text_of(Value::Bool(true))(s) && depth(Value::Bool(true)) == 0);
    } else if object_with(a)(s) {
        lemma_object_reads(a, k, s);
    } else if array_with(a)(s) {
        lemma_array_reads(a, k, s);
    } else if p_number()(s) {
        assert(text_of(Value::Number(s))(s) && depth(Value::Number(s)) == 0);
    } else {
        let v = Value::String(decoded(s.subrange(1, s.len() - 1)));
        lemma_string_reads(s);
        assert(text_of(v)(s) && depth(v) == 0);
    }
}

/// A `value` nested at most `d` deep has a `Value` nested at most `d` deep.
pub proof fn lemma_at_reads(d: nat, s: Seq<u32>)
    requires
        value_at(d)(s),
    ensures
        reads(s, Some(d)),
    decreases d,
{
    let a = value_at((d - 1) as nat);
    assert forall|t: Seq<u32>| #[trigger] a(t) implies reads(t, Some((d - 1) as nat)) by {
        lemma_at_reads((d - 1) as nat, t);
    }
    lemma_reads(a, Some((d - 1) as nat), s);
}

// --- Every text of a `Value` is in the grammar ----------------------------------------------------

/// The text of a sequence of values is a list.
proof fn lemma_values_list(vs: Seq<Value>, a: Lang, s: Seq<u32>)
    requires
        forall|u: Value, t: Seq<u32>| depth(u) <= values_depth(vs) && #[trigger] text_of(u)(t) ==> a(t),
        values_text(vs)(s),
    ensures
        list(a, p_value_separator())(s),
    decreases vs.len(),
{
    let sep = p_value_separator();
    if vs.len() == 1 {
        lemma_list_one(a, sep, s);
    } else {
        let rest = vs.drop_first();
        lemma_separator_nonempty();
        let (x, w) = lemma_split(text_of(vs[0]), cat(sep, values_text(rest)), s);
        let (y, z) = lemma_split(sep, values_text(rest), w);
        lemma_values_list(rest, a, z);
        lemma_list_cons(a, sep, x, y, z);
    }
}

/// The text of a member is a `member`.
proof fn lemma_member_is(m: Member, a: Lang, s: Seq<u32>)
    requires
        forall|t: Seq<u32>| #[trigger] text_of(m.value)(t) ==> a(t),
        member_text(m)(s),
    ensures
        member_with(a)(s),
{
    let (x, w) = lemma_split(string_text(m.name), cat(p_name_separator(), text_of(m.value)), s);
    let (y, z) = lemma_split(p_name_separator(), text_of(m.value), w);
    lemma_join(p_name_separator(), a, y, z);
    lemma_join(p_string(), cat(p_name_separator(), a), x, w);
}

/// The text of a sequence of members is a list.
proof fn lemma_members_list(ms: Seq<Member>, a: Lang, s: Seq<u32>)
    requires
        forall|u: Value, t: Seq<u32>| depth(u) <= members_depth(ms) && #[trigger] text_of(u)(t) ==> a(t),
        members_text(ms)(s),
    ensures
        list(member_with(a), p_value_separator())(s),
    decreases ms.len(),
{
    let sep = p_value_separator();
    let b = member_with(a);
    if ms.len() == 1 {
        lemma_member_is(ms[0], a, s);
        lemma_list_one(b, sep, s);
    } else {
        let rest = ms.drop_first();
        lemma_separator_nonempty();
        let (x, w) = lemma_split(member_text(ms[0]), cat(sep, members_text(rest)), s);
        let (y, z) = lemma_split(sep, members_text(rest), w);
        lemma_member_is(ms[0], a, x);
        lemma_members_list(rest, a, z);
        lemma_list_cons(b, sep, x, y, z);
    }
}

/// The texts of `v` are `value`s, if those of every value nested less deep are inner values.
proof fn lemma_text_with(v: Value, a: Lang, s: Seq<u32>)
    requires
        forall|u: Value, t: Seq<u32>| depth(u) < depth(v) && #[trigger] text_of(u)(t) ==> a(t),
        text_of(v)(s),
    ensures
        value_with(a)(s),
{
    let sep = p_value_separator();
    match v {
        Value::Array(vs) => {
            let l = list(a, sep);
            if vs.len() == 0 {
                let (x, z) = lemma_split(p_begin_array(), p_end_array(), s);
                lemma_join(opt(l), p_end_array(), Seq::empty(), z);
                assert(Seq::<u32>::empty() + z =~= z);
                lemma_join(p_begin_array(), cat(opt(l), p_end_array()), x, z);
            } else {
                let (x, w) = lemma_split(p_begin_array(), cat(values_text(vs), p_end_array()), s);
                let (y, z) = lemma_split(values_text(vs), p_end_array(), w);
                lemma_values_list(vs, a, y);
                lemma_join(opt(l), p_end_array(), y, z);
                lemma_join(p_begin_array(), cat(opt(l), p_end_array()), x, w);
            }
            assert(array_with(a)(s));
        },
        Value::Object(ms) => {
            let l = list(member_with(a), sep);
            if ms.len() == 0 {
                let (x, z) = lemma_split(p_begin_object(), p_end_object(), s);
                lemma_join(opt(l), p_end_object(), Seq::empty(), z);
                assert(Seq::<u32>::empty() + z =~= z);
                lemma_join(p_begin_object(), cat(opt(l), p_end_object()), x, z);
            } else {
                let (x, w) = lemma_split(p_begin_object(), cat(members_text(ms), p_end_object()), s);
                let (y, z) = lemma_split(members_text(ms), p_end_object(), w);
                lemma_members_list(ms, a, y);
                lemma_join(opt(l), p_end_object(), y, z);
                lemma_join(p_begin_object(), cat(opt(l), p_end_object()), x, w);
            }
            assert(object_with(a)(s));
        },
        _ => {},
    }
}

/// The texts of `v` are `value`s nested at most `d` deep, for any `d` above `v`'s depth.
pub proof fn lemma_text_at(v: Value, d: nat, s: Seq<u32>)
    requires
        depth(v) < d,
        text_of(v)(s),
    ensures
        value_at(d)(s),
    decreases d,
{
    let a = value_at((d - 1) as nat);
    assert forall|u: Value, t: Seq<u32>| depth(u) < depth(v) && #[trigger] text_of(u)(t) implies a(t) by {
        lemma_text_at(u, (d - 1) as nat, t);
    }
    lemma_text_with(v, a, s);
}

// --- The two agree --------------------------------------------------------------------------------

/// A text is a `value` exactly when it stands for some `Value`.
pub proof fn lemma_value_has_text(s: Seq<u32>)
    ensures
        p_value()(s) <==> exists|v: Value| #[trigger] text_of(v)(s),
{
    if p_value()(s) {
        let d = choose|d: nat| #[trigger] value_at(d)(s);
        lemma_at_reads(d, s);
    }
    if exists|v: Value| #[trigger] text_of(v)(s) {
        let v = choose|v: Value| #[trigger] text_of(v)(s);
        lemma_text_at(v, depth(v) + 1, s);
    }
}

/// A text is a `JSON-text` exactly when it stands for some `Value`, so `outcome::value_of` chooses
/// among the values of an accepted text and never from none.
pub proof fn lemma_json_text_has_value(s: Seq<u32>)
    ensures
        p_json_text()(s) <==> exists|v: Value| #[trigger] json_text_of(v)(s),
{
    if p_json_text()(s) {
        let (x, w) = lemma_split(p_ws(), cat(p_value(), p_ws()), s);
        let (y, z) = lemma_split(p_value(), p_ws(), w);
        lemma_value_has_text(y);
        let v = choose|v: Value| #[trigger] text_of(v)(y);
        lemma_join(text_of(v), p_ws(), y, z);
        lemma_join(p_ws(), cat(text_of(v), p_ws()), x, w);
        assert(json_text_of(v)(s));
    }
    if exists|v: Value| #[trigger] json_text_of(v)(s) {
        let v = choose|v: Value| #[trigger] json_text_of(v)(s);
        let (x, w) = lemma_split(p_ws(), cat(text_of(v), p_ws()), s);
        let (y, z) = lemma_split(text_of(v), p_ws(), w);
        lemma_value_has_text(y);
        lemma_join(p_value(), p_ws(), y, z);
        lemma_join(p_ws(), cat(p_value(), p_ws()), x, w);
    }
}

/// `p_value` satisfies the rule `value` of RFC 8259 §3 as written: with `p_value` itself for the
/// inner values.
pub proof fn lemma_value_fixpoint(s: Seq<u32>)
    ensures
        p_value()(s) <==> value_with(p_value())(s),
{
    assert forall|t: Seq<u32>| #[trigger] p_value()(t) implies reads(t, None) by {
        lemma_value_has_text(t);
        let v = choose|v: Value| #[trigger] text_of(v)(t);
        assert(within(depth(v), None));
    }
    if value_with(p_value())(s) {
        lemma_reads(p_value(), None, s);
        lemma_value_has_text(s);
    }
    if p_value()(s) {
        lemma_value_has_text(s);
        let v = choose|v: Value| #[trigger] text_of(v)(s);
        assert forall|u: Value, t: Seq<u32>| depth(u) < depth(v) && #[trigger] text_of(u)(t) implies p_value()(t) by {
            lemma_value_has_text(t);
        }
        lemma_text_with(v, p_value(), s);
    }
}

} // verus!
