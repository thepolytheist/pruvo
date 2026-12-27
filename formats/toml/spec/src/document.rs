//! A TOML document as it is written: its lines, the keys and values on them, and which texts stand for
//! each.
//!
//! The grammar says which texts are TOML and this module says what is written in one, before asking
//! what tables it defines (`table`). `interp::document::lemma_toml_has_document` proves that the two
//! agree: a text matches `toml` exactly when it is the text of some document.

#[cfg(verus_only)]
use crate::scalar::*;
#[cfg(verus_only)]
use crate::syntax::*;
#[cfg(verus_only)]
use pruvo_core::grammar::*;
use vstd::prelude::*;

verus! {

/// A key, as the names of its parts: one for a simple key, more for a dotted one. Bare and quoted keys
/// are equivalent ("Keys"), so a part is only its name.
pub type Key = Seq<Seq<u32>>;

/// A `val`, as written.
#[verifier::ext_equal]
pub enum Val {
    Scalar(crate::scalar::Scalar),
    /// The values in order.
    Array(Seq<Val>),
    /// The key/value pairs in order, before the table rule has read them.
    InlineTable(Seq<KeyVal>),
}

/// A `keyval`, as written.
#[verifier::ext_equal]
pub struct KeyVal {
    pub key: Key,
    pub val: Val,
}

/// An `expression`: what one line says. A value may take more than one line.
#[verifier::ext_equal]
pub enum Expression {
    /// White space, or a comment, or nothing.
    Blank,
    KeyVal(KeyVal),
    /// `[key]`.
    Table(Key),
    /// `[[key]]`.
    ArrayTable(Key),
}

/// The `simple-key`s that stand for the name `c`: `c` itself if it is an `unquoted-key`, and strings.
pub open spec fn simple_key_text(c: Seq<u32>) -> Lang {
    |s: Seq<u32>| (p_unquoted_key()(s) && s == c) || (p_quoted_key()(s) && string(s) == c)
}

/// The `key`s that stand for `k`: its parts with a `dot-sep` between each two.
pub open spec fn key_text(k: Key) -> Lang
    decreases k.len(),
{
    if k.len() == 0 {
        |s: Seq<u32>| false
    } else if k.len() == 1 {
        simple_key_text(k[0])
    } else {
        cat(simple_key_text(k[0]), cat(p_dot_sep(), key_text(k.drop_first())))
    }
}

/// The `val`s that stand for `v`.
pub open spec fn val_text(v: Val) -> Lang
    decreases v,
{
    match v {
        Val::Scalar(x) => scalar_text(x),
        Val::Array(vs) => cat(
            ch(0x5B),
            if vs.len() == 0 {
                cat(p_ws_comment_newline(), ch(0x5D))
            } else {
                cat(vals_text(vs), cat(p_ws_comment_newline(), ch(0x5D)))
            },
        ),
        Val::InlineTable(kvs) => cat(
            ch(0x7B),
            if kvs.len() == 0 {
                cat(p_ws_comment_newline(), ch(0x7D))
            } else {
                cat(keyvals_text(kvs), cat(p_ws_comment_newline(), ch(0x7D)))
            },
        ),
    }
}

/// The `array-values` that stand for `vs`: a comma after each value, which the last may leave out.
pub open spec fn vals_text(vs: Seq<Val>) -> Lang
    decreases vs,
{
    let wcn = p_ws_comment_newline();
    if vs.len() == 0 {
        |s: Seq<u32>| false
    } else if vs.len() == 1 {
        cat(wcn, cat(val_text(vs[0]), cat(wcn, opt(ch(0x2C)))))
    } else {
        cat(wcn, cat(val_text(vs[0]), cat(wcn, cat(ch(0x2C), vals_text(vs.drop_first())))))
    }
}

/// The `inline-table-keyvals` that stand for `kvs`: a comma after each pair, which the last may leave
/// out.
pub open spec fn keyvals_text(kvs: Seq<KeyVal>) -> Lang
    decreases kvs,
{
    let wcn = p_ws_comment_newline();
    if kvs.len() == 0 {
        |s: Seq<u32>| false
    } else if kvs.len() == 1 {
        cat(wcn, cat(keyval_text(kvs[0]), cat(wcn, opt(ch(0x2C)))))
    } else {
        cat(wcn, cat(keyval_text(kvs[0]), cat(wcn, cat(ch(0x2C), keyvals_text(kvs.drop_first())))))
    }
}

/// The `keyval`s that stand for `kv`: its key, a `keyval-sep`, its value.
pub open spec fn keyval_text(kv: KeyVal) -> Lang
    decreases kv,
{
    cat(key_text(kv.key), cat(p_keyval_sep(), val_text(kv.val)))
}

/// The `expression`s that stand for `e`. White space and a comment may follow anything.
pub open spec fn expression_text(e: Expression) -> Lang {
    let end = cat(p_ws(), opt(p_comment()));
    match e {
        Expression::Blank => end,
        Expression::KeyVal(kv) => cat(p_ws(), cat(keyval_text(kv), end)),
        Expression::Table(k) => cat(
            p_ws(),
            cat(cat(cat(ch(0x5B), p_ws()), cat(key_text(k), cat(p_ws(), ch(0x5D)))), end),
        ),
        Expression::ArrayTable(k) => cat(
            p_ws(),
            cat(
                cat(
                    cat(lit(seq![0x5B, 0x5B]), p_ws()),
                    cat(key_text(k), cat(p_ws(), lit(seq![0x5D, 0x5D]))),
                ),
                end,
            ),
        ),
    }
}

/// The `toml` texts of the document `es`: its expressions with a `newline` between each two.
pub open spec fn document_text(es: Seq<Expression>) -> Lang
    decreases es.len(),
{
    if es.len() == 0 {
        |s: Seq<u32>| false
    } else if es.len() == 1 {
        expression_text(es[0])
    } else {
        cat(expression_text(es[0]), cat(p_newline(), document_text(es.drop_first())))
    }
}

// --- Every scalar of a document -------------------------------------------------------------------

/// `p` holds of every part of the key, as a string.
pub open spec fn key_all(k: Key, p: spec_fn(Scalar) -> bool) -> bool {
    forall|i: int| 0 <= i < k.len() ==> p(Scalar::String(#[trigger] k[i]))
}

/// `p` holds of every scalar in `v`, and of every part of the keys in it.
pub open spec fn val_all(v: Val, p: spec_fn(Scalar) -> bool) -> bool
    decreases v,
{
    match v {
        Val::Scalar(x) => p(x),
        Val::Array(vs) => vals_all(vs, p),
        Val::InlineTable(kvs) => keyvals_all(kvs, p),
    }
}

/// `val_all` of each value.
pub open spec fn vals_all(vs: Seq<Val>, p: spec_fn(Scalar) -> bool) -> bool
    decreases vs,
{
    vs.len() == 0 || (val_all(vs[0], p) && vals_all(vs.drop_first(), p))
}

/// `keyval_all` of each pair.
pub open spec fn keyvals_all(kvs: Seq<KeyVal>, p: spec_fn(Scalar) -> bool) -> bool
    decreases kvs,
{
    kvs.len() == 0 || (keyval_all(kvs[0], p) && keyvals_all(kvs.drop_first(), p))
}

/// `p` holds of every part of the pair's key, and of every scalar and key part in its value.
pub open spec fn keyval_all(kv: KeyVal, p: spec_fn(Scalar) -> bool) -> bool
    decreases kv,
{
    key_all(kv.key, p) && val_all(kv.val, p)
}

/// `p` holds of every scalar and key part in the expression.
pub open spec fn expression_all(e: Expression, p: spec_fn(Scalar) -> bool) -> bool {
    match e {
        Expression::Blank => true,
        Expression::KeyVal(kv) => keyval_all(kv, p),
        Expression::Table(k) => key_all(k, p),
        Expression::ArrayTable(k) => key_all(k, p),
    }
}

/// `p` holds of every scalar and key part in the document.
pub open spec fn document_all(es: Seq<Expression>, p: spec_fn(Scalar) -> bool) -> bool {
    forall|i: int| 0 <= i < es.len() ==> expression_all(#[trigger] es[i], p)
}

} // verus!
