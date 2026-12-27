//! The grammar and the documents agree: a text matches `toml` exactly when it is the text of some
//! document (`lemma_toml_has_document`).

#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::scalar::*;
#[cfg(verus_only)]
use crate::syntax::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::lists::*;
use vstd::prelude::*;

verus! {

/// Four parts, joined.
pub proof fn lemma_join4(a: Lang, b: Lang, c: Lang, d: Lang, w: Seq<u32>, x: Seq<u32>, y: Seq<u32>, z: Seq<u32>)
    requires
        a(w),
        b(x),
        c(y),
        d(z),
    ensures
        cat(a, cat(b, cat(c, d)))(w + (x + (y + z))),
{
    lemma_join(c, d, y, z);
    lemma_join(b, cat(c, d), x, y + z);
    lemma_join(a, cat(b, cat(c, d)), w, x + (y + z));
}

/// The four parts of a string of `A B C D`.
pub proof fn lemma_split4(a: Lang, b: Lang, c: Lang, d: Lang, s: Seq<u32>) -> (r: (
    Seq<u32>,
    Seq<u32>,
    Seq<u32>,
    Seq<u32>,
))
    requires
        cat(a, cat(b, cat(c, d)))(s),
    ensures
        a(r.0),
        b(r.1),
        c(r.2),
        d(r.3),
        s == r.0 + (r.1 + (r.2 + r.3)),
{
    let (w, s1) = lemma_split(a, cat(b, cat(c, d)), s);
    let (x, s2) = lemma_split(b, cat(c, d), s1);
    let (y, z) = lemma_split(c, d, s2);
    (w, x, y, z)
}

// --- Keys -----------------------------------------------------------------------------------------

/// A `dot-sep` holds its dot.
proof fn lemma_dot_nonempty()
    ensures
        forall|t: Seq<u32>| #[trigger] p_dot_sep()(t) ==> t.len() > 0,
{
    assert forall|t: Seq<u32>| #[trigger] p_dot_sep()(t) implies t.len() > 0 by {
        let (x, y) = lemma_split(p_ws(), cat(ch(0x2E), p_ws()), t);
        let (y1, y2) = lemma_split(ch(0x2E), p_ws(), y);
        assert(y1.len() == 1);
    }
}

/// A `key` is a list of `simple-key`s.
proof fn lemma_key_is_list(s: Seq<u32>)
    ensures
        p_key()(s) <==> list(p_simple_key(), p_dot_sep())(s),
{
    let a = p_simple_key();
    let p = cat(p_dot_sep(), a);
    lemma_dot_nonempty();
    if a(s) {
        lemma_list_one(a, p_dot_sep(), s);
    } else if p_dotted_key()(s) {
        let (x, w) = lemma_split(a, plus(p), s);
        let (y, z) = lemma_split(p, star(p), w);
        let (y1, y2) = lemma_split(p_dot_sep(), a, y);
        assert(w.subrange(0, y.len() as int) =~= y);
        assert(w.subrange(y.len() as int, w.len() as int) =~= z);
        assert(in_star(p, w));
        lemma_join(a, star(p), x, w);
    }
    if list(a, p_dot_sep())(s) {
        let (x, w) = lemma_split(a, star(p), s);
        if w.len() == 0 {
            assert(x =~= s);
        } else {
            let i = choose|i: int|
                1 <= i <= w.len() && #[trigger] p(w.subrange(0, i)) && in_star(p, w.subrange(i, w.len() as int));
            assert(w =~= w.subrange(0, i) + w.subrange(i, w.len() as int));
            lemma_join(p, star(p), w.subrange(0, i), w.subrange(i, w.len() as int));
            lemma_join(a, plus(p), x, w);
        }
    }
}

/// A `simple-key` stands for some name, and what stands for a name is a `simple-key`.
proof fn lemma_simple_key(s: Seq<u32>)
    ensures
        p_simple_key()(s) <==> exists|c: Seq<u32>| #[trigger] simple_key_text(c)(s),
{
    if p_unquoted_key()(s) {
        assert(simple_key_text(s)(s));
    } else if p_quoted_key()(s) {
        assert(simple_key_text(string(s))(s));
    }
}

/// A list of `simple-key`s has a key.
proof fn lemma_key_reads(s: Seq<u32>) -> (k: Key)
    requires
        list(p_simple_key(), p_dot_sep())(s),
    ensures
        k.len() > 0,
        key_text(k)(s),
    decreases s.len(),
{
    lemma_dot_nonempty();
    let (x, y, z) = lemma_list_split(p_simple_key(), p_dot_sep(), s);
    lemma_simple_key(x);
    let c = choose|c: Seq<u32>| #[trigger] simple_key_text(c)(x);
    if x == s {
        seq![c]
    } else {
        let rest = lemma_key_reads(z);
        let k = seq![c] + rest;
        assert(k.drop_first() =~= rest);
        lemma_join(p_dot_sep(), key_text(rest), y, z);
        lemma_join(simple_key_text(c), cat(p_dot_sep(), key_text(rest)), x, y + z);
        k
    }
}

/// The text of a key is a list of `simple-key`s.
proof fn lemma_key_list(k: Key, s: Seq<u32>)
    requires
        key_text(k)(s),
    ensures
        list(p_simple_key(), p_dot_sep())(s),
    decreases k.len(),
{
    if k.len() == 1 {
        lemma_simple_key(s);
        lemma_list_one(p_simple_key(), p_dot_sep(), s);
    } else {
        let rest = k.drop_first();
        lemma_dot_nonempty();
        let (x, w) = lemma_split(simple_key_text(k[0]), cat(p_dot_sep(), key_text(rest)), s);
        let (y, z) = lemma_split(p_dot_sep(), key_text(rest), w);
        lemma_simple_key(x);
        lemma_key_list(rest, z);
        lemma_list_cons(p_simple_key(), p_dot_sep(), x, y, z);
    }
}

/// A text is a `key` exactly when it stands for some `Key`.
pub proof fn lemma_key_has_text(s: Seq<u32>)
    ensures
        p_key()(s) <==> exists|k: Key| #[trigger] key_text(k)(s),
{
    lemma_key_is_list(s);
    if p_key()(s) {
        let k = lemma_key_reads(s);
    }
    if exists|k: Key| #[trigger] key_text(k)(s) {
        lemma_key_list(choose|k: Key| #[trigger] key_text(k)(s), s);
    }
}

// --- Every value of the grammar has a `Val` -------------------------------------------------------

/// Some `Val` has the text `s`.
pub open spec fn reads(s: Seq<u32>) -> bool {
    exists|v: Val| #[trigger] val_text(v)(s)
}

/// An `array-values` has a sequence of `Val`s.
proof fn lemma_vals_read(a: Lang, n: nat, s: Seq<u32>) -> (vs: Seq<Val>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t),
        array_values_at(a, n)(s),
    ensures
        vs.len() > 0,
        vals_text(vs)(s),
    decreases n,
{
    let wcn = p_ws_comment_newline();
    let more = array_values_at(a, (n - 1) as nat);
    if cat(wcn, cat(a, cat(wcn, opt(ch(0x2C)))))(s) {
        let (w, x, y, z) = lemma_split4(wcn, a, wcn, opt(ch(0x2C)), s);
        assert(reads(x));
        let v = choose|v: Val| #[trigger] val_text(v)(x);
        lemma_join4(wcn, val_text(v), wcn, opt(ch(0x2C)), w, x, y, z);
        seq![v]
    } else {
        let (w, x, y, z) = lemma_split4(wcn, a, wcn, cat(ch(0x2C), more), s);
        let (z1, z2) = lemma_split(ch(0x2C), more, z);
        assert(reads(x));
        let v = choose|v: Val| #[trigger] val_text(v)(x);
        let rest = lemma_vals_read(a, (n - 1) as nat, z2);
        let vs = seq![v] + rest;
        assert(vs.drop_first() =~= rest);
        assert(vs[0] == v);
        lemma_join(ch(0x2C), vals_text(rest), z1, z2);
        lemma_join4(wcn, val_text(v), wcn, cat(ch(0x2C), vals_text(rest)), w, x, y, z);
        vs
    }
}

/// A `keyval` has a `KeyVal`.
proof fn lemma_keyval_reads(a: Lang, s: Seq<u32>) -> (kv: KeyVal)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t),
        keyval_with(a)(s),
    ensures
        keyval_text(kv)(s),
{
    let (x, w) = lemma_split(p_key(), cat(p_keyval_sep(), a), s);
    let (y, z) = lemma_split(p_keyval_sep(), a, w);
    lemma_key_has_text(x);
    let key = choose|k: Key| #[trigger] key_text(k)(x);
    assert(reads(z));
    let val = choose|v: Val| #[trigger] val_text(v)(z);
    lemma_join(p_keyval_sep(), val_text(val), y, z);
    lemma_join(key_text(key), cat(p_keyval_sep(), val_text(val)), x, w);
    KeyVal { key, val }
}

/// The parts of one pair, joined.
proof fn lemma_keyvals_one(kv: KeyVal, w: Seq<u32>, x: Seq<u32>, y: Seq<u32>, z: Seq<u32>)
    requires
        p_ws_comment_newline()(w),
        keyval_text(kv)(x),
        p_ws_comment_newline()(y),
        opt(ch(0x2C))(z),
    ensures
        keyvals_text(seq![kv])(w + (x + (y + z))),
{
    let wcn = p_ws_comment_newline();
    lemma_join4(wcn, keyval_text(kv), wcn, opt(ch(0x2C)), w, x, y, z);
}

/// A pair and its comma in front of more pairs.
proof fn lemma_keyvals_cons(
    kv: KeyVal,
    rest: Seq<KeyVal>,
    w: Seq<u32>,
    x: Seq<u32>,
    y: Seq<u32>,
    z1: Seq<u32>,
    z2: Seq<u32>,
)
    requires
        rest.len() > 0,
        p_ws_comment_newline()(w),
        keyval_text(kv)(x),
        p_ws_comment_newline()(y),
        ch(0x2C)(z1),
        keyvals_text(rest)(z2),
    ensures
        keyvals_text(seq![kv] + rest)(w + (x + (y + (z1 + z2)))),
{
    let wcn = p_ws_comment_newline();
    let kvs = seq![kv] + rest;
    assert(kvs.drop_first() =~= rest);
    assert(kvs[0] == kv);
    lemma_join(ch(0x2C), keyvals_text(rest), z1, z2);
    lemma_join4(wcn, keyval_text(kv), wcn, cat(ch(0x2C), keyvals_text(rest)), w, x, y, z1 + z2);
}

/// An `inline-table-keyvals` has a sequence of `KeyVal`s.
proof fn lemma_keyvals_read(a: Lang, n: nat, s: Seq<u32>) -> (kvs: Seq<KeyVal>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t),
        inline_table_keyvals_at(a, n)(s),
    ensures
        kvs.len() > 0,
        keyvals_text(kvs)(s),
    decreases n,
{
    let wcn = p_ws_comment_newline();
    let b = keyval_with(a);
    let more = inline_table_keyvals_at(a, (n - 1) as nat);
    if cat(wcn, cat(b, cat(wcn, opt(ch(0x2C)))))(s) {
        let (w, x, y, z) = lemma_split4(wcn, b, wcn, opt(ch(0x2C)), s);
        let kv = lemma_keyval_reads(a, x);
        lemma_keyvals_one(kv, w, x, y, z);
        seq![kv]
    } else {
        let (w, x, y, z) = lemma_split4(wcn, b, wcn, cat(ch(0x2C), more), s);
        let (z1, z2) = lemma_split(ch(0x2C), more, z);
        let kv = lemma_keyval_reads(a, x);
        let rest = lemma_keyvals_read(a, (n - 1) as nat, z2);
        lemma_keyvals_cons(kv, rest, w, x, y, z1, z2);
        seq![kv] + rest
    }
}

/// An `array` has a `Val`.
proof fn lemma_array_reads(a: Lang, s: Seq<u32>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t),
        array_with(a)(s),
    ensures
        reads(s),
{
    let l = array_values_with(a);
    let end = cat(p_ws_comment_newline(), ch(0x5D));
    let (x, w) = lemma_split(ch(0x5B), cat(opt(l), end), s);
    let (y, z) = lemma_split(opt(l), end, w);
    if y.len() == 0 {
        assert(w =~= z);
        lemma_join(ch(0x5B), end, x, z);
        assert(val_text(Val::Array(Seq::empty()))(s));
    } else {
        let n = choose|n: nat| #[trigger] array_values_at(a, n)(y);
        let vs = lemma_vals_read(a, n, y);
        lemma_join(vals_text(vs), end, y, z);
        lemma_join(ch(0x5B), cat(vals_text(vs), end), x, w);
        assert(val_text(Val::Array(vs))(s));
    }
}

/// An `inline-table` has a `Val`.
proof fn lemma_inline_table_reads(a: Lang, s: Seq<u32>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t),
        inline_table_with(a)(s),
    ensures
        reads(s),
{
    let l = inline_table_keyvals_with(a);
    let end = cat(p_ws_comment_newline(), ch(0x7D));
    let (x, w) = lemma_split(ch(0x7B), cat(opt(l), end), s);
    let (y, z) = lemma_split(opt(l), end, w);
    if y.len() == 0 {
        assert(w =~= z);
        lemma_join(ch(0x7B), end, x, z);
        assert(val_text(Val::InlineTable(Seq::empty()))(s));
    } else {
        let n = choose|n: nat| #[trigger] inline_table_keyvals_at(a, n)(y);
        let kvs = lemma_keyvals_read(a, n, y);
        lemma_join(keyvals_text(kvs), end, y, z);
        lemma_join(ch(0x7B), cat(keyvals_text(kvs), end), x, w);
        assert(val_text(Val::InlineTable(kvs))(s));
    }
}

/// If every inner value has a `Val`, so does a `val`.
proof fn lemma_reads(a: Lang, s: Seq<u32>)
    requires
        forall|t: Seq<u32>| #[trigger] a(t) ==> reads(t),
        val_with(a)(s),
    ensures
        reads(s),
{
    if p_string()(s) {
        assert(val_text(Val::Scalar(Scalar::String(string(s))))(s));
    } else if p_true()(s) {
        assert(val_text(Val::Scalar(Scalar::Boolean(true)))(s));
    } else if p_false()(s) {
        assert(val_text(Val::Scalar(Scalar::Boolean(false)))(s));
    } else if array_with(a)(s) {
        lemma_array_reads(a, s);
    } else if inline_table_with(a)(s) {
        lemma_inline_table_reads(a, s);
    } else if p_date_time()(s) {
        assert(val_text(Val::Scalar(Scalar::DateTime(date_time(s))))(s));
    } else if p_float()(s) {
        assert(val_text(Val::Scalar(Scalar::Float(s)))(s));
    } else {
        assert(val_text(Val::Scalar(Scalar::Integer(s)))(s));
    }
}

/// A `val` nested at most `d` deep has a `Val`.
proof fn lemma_at_reads(d: nat, s: Seq<u32>)
    requires
        val_at(d)(s),
    ensures
        reads(s),
    decreases d,
{
    let a = val_at((d - 1) as nat);
    assert forall|t: Seq<u32>| #[trigger] a(t) implies reads(t) by {
        lemma_at_reads((d - 1) as nat, t);
    }
    lemma_reads(a, s);
}

// --- Every text of a `Val` is in the grammar ------------------------------------------------------

/// How deep arrays and inline tables nest in `v`, as written.
pub open spec fn val_depth(v: Val) -> nat
    decreases v,
{
    match v {
        Val::Scalar(_) => 0,
        Val::Array(vs) => 1 + vals_depth(vs),
        Val::InlineTable(kvs) => 1 + keyvals_depth(kvs),
    }
}

/// The greatest depth of the values.
pub open spec fn vals_depth(vs: Seq<Val>) -> nat
    decreases vs,
{
    if vs.len() == 0 {
        0
    } else {
        let a = val_depth(vs[0]);
        let b = vals_depth(vs.drop_first());
        if a >= b {
            a
        } else {
            b
        }
    }
}

/// The greatest depth of the pairs' values.
pub open spec fn keyvals_depth(kvs: Seq<KeyVal>) -> nat
    decreases kvs,
{
    if kvs.len() == 0 {
        0
    } else {
        let a = val_depth(kvs[0].val);
        let b = keyvals_depth(kvs.drop_first());
        if a >= b {
            a
        } else {
            b
        }
    }
}

/// The text of a sequence of `Val`s is an `array-values`.
proof fn lemma_vals_list(vs: Seq<Val>, a: Lang, s: Seq<u32>)
    requires
        forall|u: Val, t: Seq<u32>| val_depth(u) <= vals_depth(vs) && #[trigger] val_text(u)(t) ==> a(t),
        vals_text(vs)(s),
    ensures
        array_values_at(a, vs.len())(s),
    decreases vs.len(),
{
    let wcn = p_ws_comment_newline();
    if vs.len() == 1 {
        let (w, x, y, z) = lemma_split4(wcn, val_text(vs[0]), wcn, opt(ch(0x2C)), s);
        lemma_join4(wcn, a, wcn, opt(ch(0x2C)), w, x, y, z);
    } else {
        let rest = vs.drop_first();
        let more = array_values_at(a, rest.len());
        let (w, x, y, z) = lemma_split4(wcn, val_text(vs[0]), wcn, cat(ch(0x2C), vals_text(rest)), s);
        let (z1, z2) = lemma_split(ch(0x2C), vals_text(rest), z);
        lemma_vals_list(rest, a, z2);
        lemma_join(ch(0x2C), more, z1, z2);
        lemma_join4(wcn, a, wcn, cat(ch(0x2C), more), w, x, y, z);
        assert(rest.len() == (vs.len() - 1) as nat);
    }
}

/// The text of a `KeyVal` is a `keyval`.
proof fn lemma_keyval_is(kv: KeyVal, a: Lang, s: Seq<u32>)
    requires
        forall|t: Seq<u32>| #[trigger] val_text(kv.val)(t) ==> a(t),
        keyval_text(kv)(s),
    ensures
        keyval_with(a)(s),
{
    let (x, w) = lemma_split(key_text(kv.key), cat(p_keyval_sep(), val_text(kv.val)), s);
    let (y, z) = lemma_split(p_keyval_sep(), val_text(kv.val), w);
    lemma_key_has_text(x);
    lemma_join(p_keyval_sep(), a, y, z);
    lemma_join(p_key(), cat(p_keyval_sep(), a), x, w);
}

/// The text of a sequence of `KeyVal`s is an `inline-table-keyvals`.
proof fn lemma_keyvals_list(kvs: Seq<KeyVal>, a: Lang, s: Seq<u32>)
    requires
        forall|u: Val, t: Seq<u32>| val_depth(u) <= keyvals_depth(kvs) && #[trigger] val_text(u)(t) ==> a(t),
        keyvals_text(kvs)(s),
    ensures
        inline_table_keyvals_at(a, kvs.len())(s),
    decreases kvs.len(),
{
    let wcn = p_ws_comment_newline();
    let b = keyval_with(a);
    if kvs.len() == 1 {
        let (w, x, y, z) = lemma_split4(wcn, keyval_text(kvs[0]), wcn, opt(ch(0x2C)), s);
        lemma_keyval_is(kvs[0], a, x);
        lemma_join4(wcn, b, wcn, opt(ch(0x2C)), w, x, y, z);
    } else {
        let rest = kvs.drop_first();
        let more = inline_table_keyvals_at(a, rest.len());
        let (w, x, y, z) = lemma_split4(wcn, keyval_text(kvs[0]), wcn, cat(ch(0x2C), keyvals_text(rest)), s);
        let (z1, z2) = lemma_split(ch(0x2C), keyvals_text(rest), z);
        lemma_keyval_is(kvs[0], a, x);
        lemma_keyvals_list(rest, a, z2);
        lemma_join(ch(0x2C), more, z1, z2);
        lemma_join4(wcn, b, wcn, cat(ch(0x2C), more), w, x, y, z);
        assert(rest.len() == (kvs.len() - 1) as nat);
    }
}

/// The texts of `v` are `val`s, if those of every value nested less deep are inner values.
proof fn lemma_text_with(v: Val, a: Lang, s: Seq<u32>)
    requires
        forall|u: Val, t: Seq<u32>| val_depth(u) < val_depth(v) && #[trigger] val_text(u)(t) ==> a(t),
        val_text(v)(s),
    ensures
        val_with(a)(s),
{
    match v {
        Val::Array(vs) => {
            let l = array_values_with(a);
            let end = cat(p_ws_comment_newline(), ch(0x5D));
            if vs.len() == 0 {
                let (x, z) = lemma_split(ch(0x5B), end, s);
                lemma_join(opt(l), end, Seq::empty(), z);
                assert(Seq::<u32>::empty() + z =~= z);
                lemma_join(ch(0x5B), cat(opt(l), end), x, z);
            } else {
                let (x, w) = lemma_split(ch(0x5B), cat(vals_text(vs), end), s);
                let (y, z) = lemma_split(vals_text(vs), end, w);
                lemma_vals_list(vs, a, y);
                lemma_join(opt(l), end, y, z);
                lemma_join(ch(0x5B), cat(opt(l), end), x, w);
            }
            assert(array_with(a)(s));
        },
        Val::InlineTable(kvs) => {
            let l = inline_table_keyvals_with(a);
            let end = cat(p_ws_comment_newline(), ch(0x7D));
            if kvs.len() == 0 {
                let (x, z) = lemma_split(ch(0x7B), end, s);
                lemma_join(opt(l), end, Seq::empty(), z);
                assert(Seq::<u32>::empty() + z =~= z);
                lemma_join(ch(0x7B), cat(opt(l), end), x, z);
            } else {
                let (x, w) = lemma_split(ch(0x7B), cat(keyvals_text(kvs), end), s);
                let (y, z) = lemma_split(keyvals_text(kvs), end, w);
                lemma_keyvals_list(kvs, a, y);
                lemma_join(opt(l), end, y, z);
                lemma_join(ch(0x7B), cat(opt(l), end), x, w);
            }
            assert(inline_table_with(a)(s));
        },
        Val::Scalar(x) => {},
    }
}

/// The texts of `v` are `val`s nested at most `d` deep, for any `d` above `v`'s depth.
proof fn lemma_text_at(v: Val, d: nat, s: Seq<u32>)
    requires
        val_depth(v) < d,
        val_text(v)(s),
    ensures
        val_at(d)(s),
    decreases d,
{
    let a = val_at((d - 1) as nat);
    assert forall|u: Val, t: Seq<u32>| val_depth(u) < val_depth(v) && #[trigger] val_text(u)(t) implies a(t) by {
        lemma_text_at(u, (d - 1) as nat, t);
    }
    lemma_text_with(v, a, s);
}

/// A text is a `val` exactly when it stands for some `Val`.
pub proof fn lemma_val_has_text(s: Seq<u32>)
    ensures
        p_val()(s) <==> exists|v: Val| #[trigger] val_text(v)(s),
{
    if p_val()(s) {
        lemma_at_reads(choose|d: nat| #[trigger] val_at(d)(s), s);
    }
    if exists|v: Val| #[trigger] val_text(v)(s) {
        let v = choose|v: Val| #[trigger] val_text(v)(s);
        lemma_text_at(v, val_depth(v) + 1, s);
    }
}

/// `p_val` satisfies the rule `val` as the grammar writes it: with `p_val` itself for the inner values.
pub proof fn lemma_val_fixpoint(s: Seq<u32>)
    ensures
        p_val()(s) <==> val_with(p_val())(s),
{
    assert forall|t: Seq<u32>| #[trigger] p_val()(t) implies reads(t) by {
        lemma_val_has_text(t);
    }
    if val_with(p_val())(s) {
        lemma_reads(p_val(), s);
        lemma_val_has_text(s);
    }
    if p_val()(s) {
        lemma_val_has_text(s);
        let v = choose|v: Val| #[trigger] val_text(v)(s);
        assert forall|u: Val, t: Seq<u32>| val_depth(u) < val_depth(v) && #[trigger] val_text(u)(t) implies p_val()(
            t,
        ) by {
            lemma_val_has_text(t);
        }
        lemma_text_with(v, p_val(), s);
    }
}

/// `array_values_with` satisfies the rule `array-values` as the grammar writes it.
pub proof fn lemma_array_values_fixpoint(val: Lang, s: Seq<u32>)
    ensures
        array_values_with(val)(s) <==> alt(
            cat(
                p_ws_comment_newline(),
                cat(val, cat(p_ws_comment_newline(), cat(ch(0x2C), array_values_with(val)))),
            ),
            cat(p_ws_comment_newline(), cat(val, cat(p_ws_comment_newline(), opt(ch(0x2C))))),
        )(s),
{
    let wcn = p_ws_comment_newline();
    let all = array_values_with(val);
    if all(s) {
        let n = choose|n: nat| #[trigger] array_values_at(val, n)(s);
        let more = array_values_at(val, (n - 1) as nat);
        if !cat(wcn, cat(val, cat(wcn, opt(ch(0x2C)))))(s) {
            let (w, x, y, z) = lemma_split4(wcn, val, wcn, cat(ch(0x2C), more), s);
            let (z1, z2) = lemma_split(ch(0x2C), more, z);
            lemma_join(ch(0x2C), all, z1, z2);
            lemma_join4(wcn, val, wcn, cat(ch(0x2C), all), w, x, y, z);
        }
    }
    if cat(wcn, cat(val, cat(wcn, cat(ch(0x2C), all))))(s) {
        let (w, x, y, z) = lemma_split4(wcn, val, wcn, cat(ch(0x2C), all), s);
        let (z1, z2) = lemma_split(ch(0x2C), all, z);
        let n = choose|n: nat| #[trigger] array_values_at(val, n)(z2);
        lemma_join(ch(0x2C), array_values_at(val, n), z1, z2);
        lemma_join4(wcn, val, wcn, cat(ch(0x2C), array_values_at(val, n)), w, x, y, z);
        assert(array_values_at(val, n + 1)(s));
    }
    if cat(wcn, cat(val, cat(wcn, opt(ch(0x2C)))))(s) {
        assert(array_values_at(val, 1)(s));
    }
}

/// `inline_table_keyvals_with` satisfies the rule `inline-table-keyvals` as the grammar writes it. The
/// rule is `array-values` with a `keyval` for each `val`.
pub proof fn lemma_inline_table_keyvals_fixpoint(val: Lang, s: Seq<u32>)
    ensures
        inline_table_keyvals_with(val)(s) <==> alt(
            cat(
                p_ws_comment_newline(),
                cat(
                    keyval_with(val),
                    cat(p_ws_comment_newline(), cat(ch(0x2C), inline_table_keyvals_with(val))),
                ),
            ),
            cat(p_ws_comment_newline(), cat(keyval_with(val), cat(p_ws_comment_newline(), opt(ch(0x2C))))),
        )(s),
{
    lemma_same_shape(val);
    lemma_array_values_fixpoint(keyval_with(val), s);
}

/// The two rules that contain themselves have the same shape.
proof fn lemma_same_shape(val: Lang)
    ensures
        inline_table_keyvals_with(val) == array_values_with(keyval_with(val)),
{
    assert forall|n: nat| #[trigger] inline_table_keyvals_at(val, n) == array_values_at(keyval_with(val), n) by {
        lemma_same_shape_at(val, n);
    }
    assert forall|s: Seq<u32>| #[trigger] inline_table_keyvals_with(val)(s) == array_values_with(keyval_with(val))(s) by {
        if array_values_with(keyval_with(val))(s) {
            let n = choose|n: nat| #[trigger] array_values_at(keyval_with(val), n)(s);
            assert(inline_table_keyvals_at(val, n)(s));
        }
    }
    assert(inline_table_keyvals_with(val) =~= array_values_with(keyval_with(val)));
}

/// `lemma_same_shape` for `n` items.
proof fn lemma_same_shape_at(val: Lang, n: nat)
    ensures
        inline_table_keyvals_at(val, n) == array_values_at(keyval_with(val), n),
    decreases n,
{
    if n > 0 {
        lemma_same_shape_at(val, (n - 1) as nat);
    } else {
        assert(inline_table_keyvals_at(val, n) =~= array_values_at(keyval_with(val), n));
    }
}

// --- Documents ------------------------------------------------------------------------------------

/// A `newline` is not empty.
proof fn lemma_newline_nonempty()
    ensures
        forall|t: Seq<u32>| #[trigger] p_newline()(t) ==> t.len() > 0,
{
}

/// `ws x ws [ comment ]`, with another rule for `x`.
proof fn lemma_line(a: Lang, b: Lang, s: Seq<u32>)
    requires
        cat(p_ws(), cat(a, cat(p_ws(), opt(p_comment()))))(s),
        forall|t: Seq<u32>| #[trigger] a(t) ==> b(t),
    ensures
        cat(p_ws(), cat(b, cat(p_ws(), opt(p_comment()))))(s),
{
    let (w, x, y, z) = lemma_split4(p_ws(), a, p_ws(), opt(p_comment()), s);
    lemma_join4(p_ws(), b, p_ws(), opt(p_comment()), w, x, y, z);
}

/// The `table` text of a header: its brackets around the text of its key.
pub open spec fn header_text(open: Seq<u32>, k: Key, close: Seq<u32>) -> Lang {
    cat(cat(lit(open), p_ws()), cat(key_text(k), cat(p_ws(), lit(close))))
}

/// A header has a key.
proof fn lemma_header_reads(open: Seq<u32>, close: Seq<u32>, s: Seq<u32>) -> (k: Key)
    requires
        cat(cat(lit(open), p_ws()), cat(p_key(), cat(p_ws(), lit(close))))(s),
    ensures
        header_text(open, k, close)(s),
{
    let (w, x, y, z) = lemma_split4(cat(lit(open), p_ws()), p_key(), p_ws(), lit(close), s);
    lemma_key_has_text(x);
    let k = choose|k: Key| #[trigger] key_text(k)(x);
    lemma_join4(cat(lit(open), p_ws()), key_text(k), p_ws(), lit(close), w, x, y, z);
    k
}

/// The text of a header is a `table`.
proof fn lemma_header_is(open: Seq<u32>, k: Key, close: Seq<u32>, s: Seq<u32>)
    requires
        header_text(open, k, close)(s),
    ensures
        cat(cat(lit(open), p_ws()), cat(p_key(), cat(p_ws(), lit(close))))(s),
{
    let (w, x, y, z) = lemma_split4(cat(lit(open), p_ws()), key_text(k), p_ws(), lit(close), s);
    lemma_key_has_text(x);
    lemma_join4(cat(lit(open), p_ws()), p_key(), p_ws(), lit(close), w, x, y, z);
}

/// An `expression` has an `Expression`.
proof fn lemma_expression_reads(s: Seq<u32>) -> (e: Expression)
    requires
        p_expression()(s),
    ensures
        expression_text(e)(s),
{
    let end = cat(p_ws(), opt(p_comment()));
    if end(s) {
        Expression::Blank
    } else if cat(p_ws(), cat(p_keyval(), end))(s) {
        let (w, x, y, z) = lemma_split4(p_ws(), p_keyval(), p_ws(), opt(p_comment()), s);
        assert forall|t: Seq<u32>| #[trigger] p_val()(t) implies reads(t) by {
            lemma_val_has_text(t);
        }
        let kv = lemma_keyval_reads(p_val(), x);
        lemma_join4(p_ws(), keyval_text(kv), p_ws(), opt(p_comment()), w, x, y, z);
        Expression::KeyVal(kv)
    } else {
        let (w, x, y, z) = lemma_split4(p_ws(), p_table(), p_ws(), opt(p_comment()), s);
        if p_std_table()(x) {
            let k = lemma_header_reads(seq![0x5B], seq![0x5D], x);
            lemma_join4(p_ws(), header_text(seq![0x5B], k, seq![0x5D]), p_ws(), opt(p_comment()), w, x, y, z);
            Expression::Table(k)
        } else {
            let k = lemma_header_reads(seq![0x5B, 0x5B], seq![0x5D, 0x5D], x);
            lemma_join4(
                p_ws(),
                header_text(seq![0x5B, 0x5B], k, seq![0x5D, 0x5D]),
                p_ws(),
                opt(p_comment()),
                w,
                x,
                y,
                z,
            );
            Expression::ArrayTable(k)
        }
    }
}

/// The text of an `Expression` is an `expression`.
proof fn lemma_expression_is(e: Expression, s: Seq<u32>)
    requires
        expression_text(e)(s),
    ensures
        p_expression()(s),
{
    match e {
        Expression::Blank => {},
        Expression::KeyVal(kv) => {
            assert forall|t: Seq<u32>| #[trigger] keyval_text(kv)(t) implies p_keyval()(t) by {
                assert forall|u: Seq<u32>| #[trigger] val_text(kv.val)(u) implies p_val()(u) by {
                    lemma_val_has_text(u);
                }
                lemma_keyval_is(kv, p_val(), t);
            }
            lemma_line(keyval_text(kv), p_keyval(), s);
        },
        Expression::Table(k) => {
            let h = header_text(seq![0x5B], k, seq![0x5D]);
            assert forall|t: Seq<u32>| #[trigger] h(t) implies p_table()(t) by {
                lemma_header_is(seq![0x5B], k, seq![0x5D], t);
            }
            lemma_line(h, p_table(), s);
        },
        Expression::ArrayTable(k) => {
            let h = header_text(seq![0x5B, 0x5B], k, seq![0x5D, 0x5D]);
            assert forall|t: Seq<u32>| #[trigger] h(t) implies p_table()(t) by {
                lemma_header_is(seq![0x5B, 0x5B], k, seq![0x5D, 0x5D], t);
            }
            lemma_line(h, p_table(), s);
        },
    }
}

/// A `toml` text has a document.
proof fn lemma_document_reads(s: Seq<u32>) -> (es: Seq<Expression>)
    requires
        p_toml()(s),
    ensures
        es.len() > 0,
        document_text(es)(s),
    decreases s.len(),
{
    lemma_newline_nonempty();
    assert(list(p_expression(), p_newline())(s));
    let (x, y, z) = lemma_list_split(p_expression(), p_newline(), s);
    let e = lemma_expression_reads(x);
    if x == s {
        seq![e]
    } else {
        let rest = lemma_document_reads(z);
        let es = seq![e] + rest;
        assert(es.drop_first() =~= rest);
        lemma_join(p_newline(), document_text(rest), y, z);
        lemma_join(expression_text(e), cat(p_newline(), document_text(rest)), x, y + z);
        es
    }
}

/// The text of a document is a `toml` text.
proof fn lemma_document_is(es: Seq<Expression>, s: Seq<u32>)
    requires
        document_text(es)(s),
    ensures
        p_toml()(s),
    decreases es.len(),
{
    let l = list(p_expression(), p_newline());
    if es.len() == 1 {
        lemma_expression_is(es[0], s);
        lemma_list_one(p_expression(), p_newline(), s);
    } else {
        let rest = es.drop_first();
        lemma_newline_nonempty();
        let (x, w) = lemma_split(expression_text(es[0]), cat(p_newline(), document_text(rest)), s);
        let (y, z) = lemma_split(p_newline(), document_text(rest), w);
        lemma_expression_is(es[0], x);
        lemma_document_is(rest, z);
        assert(l(z));
        lemma_list_cons(p_expression(), p_newline(), x, y, z);
    }
    assert(l(s));
}

/// A text matches `toml` exactly when it writes some document, so `outcome::document_of` chooses among
/// the documents of a `toml` text and never from none.
pub proof fn lemma_toml_has_document(s: Seq<u32>)
    ensures
        p_toml()(s) <==> exists|es: Seq<Expression>| #[trigger] document_text(es)(s),
{
    if p_toml()(s) {
        let es = lemma_document_reads(s);
    }
    if exists|es: Seq<Expression>| #[trigger] document_text(es)(s) {
        lemma_document_is(choose|es: Seq<Expression>| #[trigger] document_text(es)(s), s);
    }
}

} // verus!
