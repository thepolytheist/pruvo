//! The kind of a general entity's binding declaration (WFC Parsed Entity, No External Entity
//! References, No `<` in Attribute Values): whether its [73] `EntityDef` is unparsed (`ExternalID
//! NDataDecl`, `entities::unparsed_def`), external (`ExternalID NDataDecl?`,
//! `entities::external_def`), or an entity value with a `<` (`entities::entity_value_lt`). The
//! `EntityDef` of a `GEDecl` named `n` is one part of it (`lemma_def_part`), so the declaration
//! has its `EntityDef` in a language exactly when that part is in it.

use crate::charref::char_ref;
use crate::decls::rec_external_id;
use crate::lex::is_name_char;
use crate::lex::{first_of, rec_entity_value, run_end};
#[cfg(verus_only)]
use crate::lex::{lemma_quoted_at, longest_run, one_end, quoted_value};
#[cfg(verus_only)]
use crate::seq::lemma_cat_at;
#[cfg(verus_only)]
use pruvo_xml_spec::chars::p_char;
#[cfg(verus_only)]
use pruvo_xml_spec::common::p_entity_value;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{char_ref_lt, entity_value_lt, external_def, unparsed_def};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{entity_def_and, ge_decl_def, ge_decl_named};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::{p_entity_def, p_external_id, p_ndata_decl};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::common::{starter, value_char, value_piece};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_delimited;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::references::{
    lemma_pe_reference_shape, lemma_reference_shape, ref_shape,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::lemma_firsts_cat;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{anything, firsts, lemma_det2, lemma_starts};
#[cfg(verus_only)]
use pruvo_xml_spec::names::name_char;
#[cfg(verus_only)]
use pruvo_xml_spec::names::{p_name_char, p_name_grammar};
#[cfg(verus_only)]
use pruvo_xml_spec::references::{char_ref_value, p_char_ref, p_pe_reference, p_reference};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- The parts of a `GEDecl` ----------------------------------------------------------------------------

/// `S? '>'`.
pub open spec fn close_gt() -> Lang {
    cat(opt(p_s()), lit(str(">")))
}

/// An [73] `EntityDef` starts with a quote (an [9] `EntityValue`) or with `S` or `P` (an [75]
/// `ExternalID`).
pub proof fn lemma_ed_first(x: Seq<u32>)
    requires
        p_entity_def()(x),
    ensures
        x.len() > 0,
        (x[0] == 0x22 || x[0] == 0x27) == p_entity_value()(x),
        x[0] == 0x22 || x[0] == 0x27 || x[0] == 0x53 || x[0] == 0x50,
        !space()(x[0]),
        !p_entity_value()(x) ==> cat(p_external_id(), opt(p_ndata_decl()))(x),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    let n = x.len() as int;
    assert(x.subrange(0, n) =~= x);
    pruvo_xml_spec::interp::unique::lemma_external_id_det(anything());
    assert(firsts(p_external_id(), |c: u32| c == 0x53 || c == 0x50));
    let q = lit(str("\""));
    let a = lit(str("'"));
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    if cat(p_external_id(), opt(p_ndata_decl()))(x) {
        let k = lemma_mid(p_external_id(), opt(p_ndata_decl()), x, 0, n);
        assert(x.subrange(0, k)[0] == x[0]);
    }
    if p_entity_value()(x) {
        let ev = p_entity_value();
        let rq = cat(star(alt(class(pruvo_xml_spec::common::entity_value_char_dquote()), alt(pruvo_xml_spec::references::p_pe_reference(), pruvo_xml_spec::references::p_reference()))), q);
        let ra = cat(star(alt(class(pruvo_xml_spec::common::entity_value_char_squote()), alt(pruvo_xml_spec::references::p_pe_reference(), pruvo_xml_spec::references::p_reference()))), a);
        if cat(q, rq)(x) {
            let k = lemma_mid(q, rq, x, 0, n);
            assert(x.subrange(0, k)[0] == x[0]);
        } else {
            assert(cat(a, ra)(x));
            let k = lemma_mid(a, ra, x, 0, n);
            assert(x.subrange(0, k)[0] == x[0]);
        }
    }
}

/// The parts of a `GEDecl` named `n` with its `EntityDef` in `def`: `<!ENTITY`, white space to
/// `q.0`, the name to `q.1`, white space to `q.2`, the `EntityDef` to `q.3`, then `S? '>'`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_gdd_split(w: Seq<u32>, n: Seq<u32>, def: Lang) -> (q: (int, int, int, int))
    requires
        p_name_grammar()(n),
        ge_decl_def(n, def)(w),
    ensures
        8 < q.0 <= q.1 < q.2 < q.3 < w.len(),
        q.1 == q.0 + n.len(),
        w.subrange(q.0, q.1) == n,
        forall|y: int| 8 <= y < q.0 ==> space()(#[trigger] w[y]),
        forall|y: int| q.1 <= y < q.2 ==> space()(#[trigger] w[y]),
        entity_def_and(def)(w.subrange(q.2, q.3)),
        close_gt()(w.subrange(q.3, w.len() as int)),
{
    hide(p_entity_def);
    reveal_strlit("<!ENTITY");
    reveal_strlit(">");
    let len = w.len() as int;
    assert(w.subrange(0, len) =~= w);
    let ed = entity_def_and(def);
    let r4 = cat(ed, close_gt());
    let r3 = cat(p_s(), r4);
    let r2 = cat(lit(n), r3);
    let r1 = cat(p_s(), r2);
    let k0 = lemma_mid(lit(str("<!ENTITY")), r1, w, 0, len);
    assert(w.subrange(0, k0).len() == 8);
    let q0 = lemma_mid(p_s(), r2, w, k0, len);
    let q1 = lemma_mid(lit(n), r3, w, q0, len);
    let q2 = lemma_mid(p_s(), r4, w, q1, len);
    let q3 = lemma_mid(ed, close_gt(), w, q2, len);
    lemma_plus_class(space(), w.subrange(k0, q0));
    lemma_plus_class(space(), w.subrange(q1, q2));
    assert forall|y: int| 8 <= y < q0 implies space()(#[trigger] w[y]) by {
        assert(w.subrange(k0, q0)[y - 8] == w[y]);
    }
    assert forall|y: int| q1 <= y < q2 implies space()(#[trigger] w[y]) by {
        assert(w.subrange(q1, q2)[y - q1] == w[y]);
    }
    reveal(p_entity_def);
    lemma_ed_first(w.subrange(q2, q3));
    let m = lemma_mid(opt(p_s()), lit(str(">")), w, q3, len);
    assert(w.subrange(m, len).len() == 1);
    (q0, q1, q2, q3)
}

/// The `EntityDef` of a `GEDecl` named `n` is `w[a..f]`, after the name (`w[r0..r1]`) and white
/// space: the declaration has its `EntityDef` in `def` exactly when that part is in `def`, and no
/// other `EntityDef` from `a` is followed by `S? '>'`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_def_part(w: Seq<u32>, n: Seq<u32>) -> (r: (int, int, int, int))
    requires
        p_name_grammar()(n),
        ge_decl_named(n)(w),
    ensures
        8 < r.0 < r.1 < r.2 < r.3 < w.len(),
        w.subrange(r.0, r.1) == n,
        forall|y: int| 8 <= y < r.0 ==> space()(#[trigger] w[y]),
        !space()(w[r.0]),
        forall|y: int| r.0 <= y < r.1 ==> p_name_char(#[trigger] w[y]),
        !p_name_char(w[r.1]),
        forall|y: int| r.1 <= y < r.2 ==> space()(#[trigger] w[y]),
        !space()(w[r.2]),
        p_entity_def()(w.subrange(r.2, r.3)),
        close_gt()(w.subrange(r.3, w.len() as int)),
        forall|def: Lang| #[trigger] ge_decl_def(n, def)(w) == def(w.subrange(r.2, r.3)),
        forall|f: int| r.2 <= f <= w.len() && #[trigger] p_entity_def()(w.subrange(r.2, f)) && close_gt()(w.subrange(f, w.len() as int)) ==> f == r.3,
{
    hide(p_entity_def);
    hide(ge_decl_named);
    hide(ge_decl_def);
    let len = w.len() as int;
    crate::entnames::lemma_ge_named_markup(n, w);
    let sh = crate::entnames::lemma_ge_shape(w);
    crate::entnames::lemma_ge_named_eq(n, w, sh);
    crate::gebinds::lemma_gdd(n, p_entity_def(), w);
    let q = lemma_gdd_split(w, n, p_entity_def());
    pruvo_xml_spec::interp::names::lemma_name_grammar(n);
    // The name starts where the white space after `<!ENTITY` ends.
    assert(w.subrange(q.0, q.1)[0] == w[q.0]);
    assert(w.subrange(sh.0, sh.1)[0] == w[sh.0]);
    if q.0 < sh.0 {
        assert(space()(w[q.0]));
    } else if q.0 > sh.0 {
        assert(space()(w[sh.0]));
    }
    assert(q.0 == sh.0 && q.1 == sh.1);
    reveal(p_entity_def);
    lemma_ed_first(w.subrange(q.2, q.3));
    assert(w.subrange(q.2, q.3)[0] == w[q.2]);
    // Any other split names the same parts.
    pruvo_xml_spec::interp::unique::lemma_defs_det(anything());
    let fo = cat(close_gt(), anything());
    assert(w.subrange(len, len).len() == 0);
    assert(anything()(w.subrange(len, len)));
    lemma_cat_at(close_gt(), anything(), w, q.3, len, len);
    lemma_starts(fo, w, q.3, len);
    assert forall|f: int| q.2 <= f <= w.len() && #[trigger] p_entity_def()(w.subrange(q.2, f)) && close_gt()(w.subrange(f, w.len() as int)) implies f
        == q.3 by {
        lemma_cat_at(close_gt(), anything(), w, f, len, len);
        lemma_starts(fo, w, f, len);
        lemma_det2(p_entity_def(), p_entity_def(), fo, w, q.2, f, q.3);
    }
    assert forall|def: Lang| #[trigger] ge_decl_def(n, def)(w) == def(w.subrange(q.2, q.3)) by {
        if ge_decl_def(n, def)(w) {
            let q2 = lemma_gdd_split(w, n, def);
            assert(w.subrange(q2.0, q2.1)[0] == w[q2.0]);
            if q2.0 < q.0 {
                assert(space()(w[q2.0]));
            } else if q2.0 > q.0 {
                assert(space()(w[q.0]));
            }
            assert(entity_def_and(def)(w.subrange(q2.2, q2.3)));
            lemma_ed_first(w.subrange(q2.2, q2.3));
            assert(w.subrange(q2.2, q2.3)[0] == w[q2.2]);
            if q2.2 < q.2 {
                assert(space()(w[q2.2]));
            } else if q2.2 > q.2 {
                assert(space()(w[q.2]));
            }
            assert(q2.3 == q.3);
        }
        if def(w.subrange(q.2, q.3)) {
            let ed = entity_def_and(def);
            assert(ed(w.subrange(q.2, q.3)));
            let r4 = cat(ed, close_gt());
            let r3 = cat(p_s(), r4);
            let r2 = cat(lit(n), r3);
            let r1 = cat(p_s(), r2);
            reveal_strlit("<!ENTITY");
            reveal(ge_decl_def);
            lemma_cat_at(ed, close_gt(), w, q.2, q.3, len);
            assert(p_s()(w.subrange(q.1, q.2))) by {
                lemma_plus_class(space(), w.subrange(q.1, q.2));
                assert forall|i: int| 0 <= i < w.subrange(q.1, q.2).len() implies space()(#[trigger] w.subrange(q.1, q.2)[i]) by {
                    assert(w.subrange(q.1, q.2)[i] == w[q.1 + i]);
                }
            }
            lemma_cat_at(p_s(), r4, w, q.1, q.2, len);
            lemma_cat_at(lit(n), r3, w, q.0, q.1, len);
            assert(p_s()(w.subrange(8, q.0))) by {
                lemma_plus_class(space(), w.subrange(8, q.0));
                assert forall|i: int| 0 <= i < w.subrange(8, q.0).len() implies space()(#[trigger] w.subrange(8, q.0)[i]) by {
                    assert(w.subrange(8, q.0)[i] == w[8 + i]);
                }
            }
            lemma_cat_at(p_s(), r2, w, 8, q.0, len);
            assert(w.subrange(0, 8) == str("<!ENTITY"));
            lemma_cat_at(lit(str("<!ENTITY")), r1, w, 0, 8, len);
            assert(w.subrange(0, len) =~= w);
        }
    }
    (q.0, q.1, q.2, q.3)
}


// --- `<` in an entity value -----------------------------------------------------------------------------

/// A `<` or a character reference to it.
pub open spec fn lt_c() -> Lang {
    alt(lit(str("<")), char_ref_lt())
}

/// The piece of an [9] `EntityValue` quoted with `q`.
pub open spec fn pc(q: u32) -> Lang {
    value_piece(true, value_char(true, q))
}

/// A run of pieces with a `<` or a reference to it among them.
pub open spec fn lt_run(q: u32) -> Lang {
    cat(star(pc(q)), cat(lt_c(), star(pc(q))))
}

/// A piece is one ordinary character, or a reference that ends at its first `;`.
proof fn lemma_piece_shape(q: u32, x: Seq<u32>)
    requires
        pc(q)(x),
    ensures
        x.len() >= 1,
        !starter(true, x[0]) ==> x.len() == 1,
        starter(true, x[0]) ==> ref_shape(x, x[0]),
{
    if p_reference()(x) {
        lemma_reference_shape(x);
    } else if p_pe_reference()(x) {
        lemma_pe_reference_shape(x);
    }
}

/// Two pieces at the start of `s` are the same piece.
proof fn lemma_piece_unique(q: u32, s: Seq<u32>, u: int, j: int)
    requires
        1 <= u <= s.len(),
        1 <= j <= s.len(),
        pc(q)(s.subrange(0, u)),
        pc(q)(s.subrange(0, j)),
    ensures
        u == j,
{
    let x = s.subrange(0, u);
    let y = s.subrange(0, j);
    lemma_piece_shape(q, x);
    lemma_piece_shape(q, y);
    assert(x[0] == s[0] && y[0] == s[0]);
    if starter(true, s[0]) {
        if u < j {
            assert(x[u - 1] == s[u - 1] && y[u - 1] == s[u - 1]);
        } else if j < u {
            assert(x[j - 1] == s[j - 1] && y[j - 1] == s[j - 1]);
        }
    }
}

/// What `lt_c` holds of.
proof fn lemma_lt_c(q: u32, x: Seq<u32>)
    requires
        q == 0x22 || q == 0x27,
    ensures
        lt_c()(x) ==> pc(q)(x),
        x.len() == 1 ==> (lt_c()(x) == (x[0] == 0x3C)),
        x.len() >= 1 && x[0] == 0x25 ==> !lt_c()(x),
        x.len() >= 2 ==> (lt_c()(x) == (p_char_ref()(x) && char_ref_value(x) == 0x3C)),
{
    reveal_strlit("<");
    assert(str("<") =~= seq![0x3Cu32]);
    if p_char_ref()(x) {
        assert(p_reference()(x));
        lemma_reference_shape(x);
    }
    if x.len() == 1 && x[0] == 0x3C {
        assert(x =~= seq![0x3Cu32]);
        assert(p_char(0x3C));
        assert(class(value_char(true, q))(x));
    }
}

/// The empty run has no `<`.
proof fn lemma_lt_empty(q: u32, s: Seq<u32>)
    requires
        q == 0x22 || q == 0x27,
        s.len() == 0,
    ensures
        !lt_run(q)(s),
{
    assert(s.subrange(0, 0) =~= s);
    if lt_run(q)(s) {
        let i = lemma_mid(star(pc(q)), cat(lt_c(), star(pc(q))), s, 0, 0);
        let j = lemma_mid(lt_c(), star(pc(q)), s, 0, 0);
        lemma_lt_c(q, s.subrange(0, 0));
        lemma_piece_shape(q, s.subrange(0, 0));
    }
}

/// A run of pieces has a `<` exactly when its first piece is one or the rest has one.
#[verifier::spinoff_prover]
proof fn lemma_lt_step(q: u32, s: Seq<u32>, u: int)
    requires
        q == 0x22 || q == 0x27,
        1 <= u <= s.len(),
        pc(q)(s.subrange(0, u)),
        in_star(pc(q), s.subrange(u, s.len() as int)),
    ensures
        lt_run(q)(s) == (lt_c()(s.subrange(0, u)) || lt_run(q)(s.subrange(u, s.len() as int))),
{
    let p = pc(q);
    let len = s.len() as int;
    let tail = cat(lt_c(), star(p));
    assert(s.subrange(0, len) =~= s);
    if lt_run(q)(s) {
        let i = lemma_mid(star(p), tail, s, 0, len);
        if i == 0 {
            let j = lemma_mid(lt_c(), star(p), s, 0, len);
            lemma_lt_c(q, s.subrange(0, j));
            lemma_piece_shape(q, s.subrange(0, j));
            lemma_piece_unique(q, s, u, j);
        } else {
            let pre = s.subrange(0, i);
            assert(pre.len() > 0);
            assert(in_star(p, pre));
            assert(exists|j: int| 1 <= j <= pre.len() && #[trigger] p(pre.subrange(0, j)) && in_star(p, pre.subrange(j, pre.len() as int)));
            let j = choose|j: int| 1 <= j <= pre.len() && #[trigger] p(pre.subrange(0, j)) && in_star(p, pre.subrange(j, pre.len() as int));
            assert(pre.subrange(0, j) =~= s.subrange(0, j));
            lemma_piece_unique(q, s, u, j);
            assert(pre.subrange(j, pre.len() as int) =~= s.subrange(u, i));
            lemma_cat_at(star(p), tail, s, u, i, len);
        }
    }
    if lt_c()(s.subrange(0, u)) {
        lemma_cat_at(lt_c(), star(p), s, 0, u, len);
        assert(in_star(p, s.subrange(0, 0)));
        lemma_cat_at(star(p), tail, s, 0, 0, len);
    }
    if lt_run(q)(s.subrange(u, len)) {
        let i = lemma_mid(star(p), tail, s, u, len);
        let pre = s.subrange(0, i);
        assert(pre.subrange(0, u) =~= s.subrange(0, u));
        assert(pre.subrange(u, pre.len() as int) =~= s.subrange(u, i));
        assert(p(pre.subrange(0, u)) && in_star(p, pre.subrange(u, pre.len() as int)));
        assert(in_star(p, pre));
        lemma_cat_at(star(p), tail, s, 0, i, len);
    }
}

/// `q a b c q` as a quote, then `a b c` and the same quote.
#[verifier::spinoff_prover]
proof fn lemma_quoted4(a: Lang, b: Lang, c: Lang, q: u32, y: Seq<u32>)
    ensures
        cat(lit(seq![q]), cat(a, cat(b, cat(c, lit(seq![q])))))(y) == (y.len() >= 2 && y[0] == q && y[y.len() - 1] == q
            && cat(a, cat(b, c))(y.subrange(1, y.len() - 1))),
{
    let len = y.len() as int;
    let lq = lit(seq![q]);
    let r3 = cat(c, lq);
    let r2 = cat(b, r3);
    let r1 = cat(a, r2);
    assert(y.subrange(0, len) =~= y);
    if cat(lq, r1)(y) {
        let m1 = lemma_mid(lq, r1, y, 0, len);
        assert(y.subrange(0, m1).len() == 1);
        assert(y.subrange(0, m1)[0] == y[0]);
        let m2 = lemma_mid(a, r2, y, m1, len);
        let m3 = lemma_mid(b, r3, y, m2, len);
        let m4 = lemma_mid(c, lq, y, m3, len);
        assert(y.subrange(m4, len).len() == 1);
        assert(y.subrange(m4, len)[0] == y[len - 1]);
        lemma_cat_at(b, c, y, m2, m3, len - 1);
        lemma_cat_at(a, cat(b, c), y, 1, m2, len - 1);
    }
    if len >= 2 && y[0] == q && y[len - 1] == q && cat(a, cat(b, c))(y.subrange(1, len - 1)) {
        let m2 = lemma_mid(a, cat(b, c), y, 1, len - 1);
        let m3 = lemma_mid(b, c, y, m2, len - 1);
        assert(y.subrange(len - 1, len) =~= seq![q]);
        assert(y.subrange(0, 1) =~= seq![q]);
        lemma_cat_at(c, lq, y, m3, len - 1, len);
        lemma_cat_at(b, r3, y, m2, m3, len);
        lemma_cat_at(a, r2, y, 1, m2, len);
        lemma_cat_at(lq, r1, y, 0, 1, len);
    }
}

/// An [9] `EntityValue` quoted with `q` has a `<` or a reference to it exactly when the run of
/// pieces between its quotes does.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_ev_lt(d: Seq<u32>)
    requires
        p_entity_value()(d),
    ensures
        d.len() >= 2,
        d[0] == 0x22 || d[0] == 0x27,
        in_star(pc(d[0]), d.subrange(1, d.len() - 1)),
        entity_value_lt()(d) == lt_run(d[0])(d.subrange(1, d.len() - 1)),
{
    let len = d.len() as int;
    assert(d.subrange(0, len) =~= d);
    lemma_quoted_at(true, d, 0, len);
    let q = d[0];
    lemma_delimited(seq![q], star(pc(q)), seq![q], d);
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    assert(pruvo_xml_spec::common::entity_value_char_dquote() =~= value_char(true, 0x22));
    assert(pruvo_xml_spec::common::entity_value_char_squote() =~= value_char(true, 0x27));
    lemma_quoted4(star(pc(0x22)), lt_c(), star(pc(0x22)), 0x22, d);
    lemma_quoted4(star(pc(0x27)), lt_c(), star(pc(0x27)), 0x27, d);
}

/// An entity value with a `<` starts with a quote.
proof fn lemma_ev_lt_quoted(d: Seq<u32>)
    requires
        entity_value_lt()(d),
    ensures
        d.len() > 0 && (d[0] == 0x22 || d[0] == 0x27),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    assert(pruvo_xml_spec::common::entity_value_char_dquote() =~= value_char(true, 0x22));
    assert(pruvo_xml_spec::common::entity_value_char_squote() =~= value_char(true, 0x27));
    lemma_quoted4(star(pc(0x22)), lt_c(), star(pc(0x22)), 0x22, d);
    lemma_quoted4(star(pc(0x27)), lt_c(), star(pc(0x27)), 0x27, d);
}

/// Whether the run of pieces `t[b0..b1]` of an entity value quoted with `q` has a `<` or a
/// character reference to it. At most four steps per character, plus one.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn ev_lt(t: &[u32], b0: usize, b1: usize, Ghost(q): Ghost<u32>) -> (r: (bool, Ghost<nat>))
    requires
        b0 <= b1 <= t@.len(),
        q == 0x22 || q == 0x27,
        in_star(pc(q), t@.subrange(b0 as int, b1 as int)),
    ensures
        r.0 == lt_run(q)(t@.subrange(b0 as int, b1 as int)),
        r.1@ <= 4 * (b1 - b0) + 1,
{
    let mut pos: usize = b0;
    let ghost mut cost: nat = 0;
    while pos < b1
        invariant
            b0 <= pos <= b1 <= t@.len(),
            q == 0x22 || q == 0x27,
            in_star(pc(q), t@.subrange(pos as int, b1 as int)),
            lt_run(q)(t@.subrange(b0 as int, b1 as int)) == lt_run(q)(t@.subrange(pos as int, b1 as int)),
            cost <= 4 * (pos - b0),
        decreases b1 - pos,
    {
        let ch = t[pos];
        let ghost s = t@.subrange(pos as int, b1 as int);
        let ghost p = pc(q);
        proof {
            assert(s[0] == ch);
            assert(s.len() > 0);
            assert(in_star(p, s));
            assert(exists|u: int| 1 <= u <= s.len() && #[trigger] p(s.subrange(0, u)) && in_star(p, s.subrange(u, s.len() as int)));
        }
        let ghost u = choose|u: int| 1 <= u <= s.len() && #[trigger] p(s.subrange(0, u)) && in_star(p, s.subrange(u, s.len() as int));
        proof {
            lemma_piece_shape(q, s.subrange(0, u));
            assert(s.subrange(0, u)[0] == ch);
            lemma_lt_step(q, s, u);
            assert(s.subrange(u, s.len() as int) =~= t@.subrange(pos + u, b1 as int));
            lemma_lt_c(q, s.subrange(0, u));
        }
        if ch == 0x26 || ch == 0x25 {
            let (k, Ghost(c1)) = first_of(t, pos + 1, 0x3B);
            proof {
                let x = s.subrange(0, u);
                assert(x[u - 1] == t@[pos + u - 1]);
                assert forall|j: int| pos + 1 <= j < pos + u - 1 implies #[trigger] t@[j] != 0x3B by {
                    assert(x[j - pos] == t@[j]);
                }
                if k < pos + u - 1 {
                    assert(x[k - pos] == t@[k as int]);
                }
                assert(k == pos + u - 1);
                assert(x =~= t@.subrange(pos as int, k + 1));
            }
            let (is_lt, Ghost(c2)) = if ch == 0x26 {
                let (_, v, Ghost(c2)) = char_ref(slice_subrange(t, pos, k + 1));
                proof {
                    assert(p_char(0x3C));
                }
                let l = match v {
                    Some(c) => c == 0x3C,
                    None => false,
                };
                (l, Ghost(c2))
            } else {
                (false, Ghost(0nat))
            };
            if is_lt {
                return (true, Ghost(cost + c1 + c2 + 1));
            }
            proof {
                cost = cost + c1 + c2 + 1;
            }
            pos = k + 1;
        } else {
            proof {
                assert(s.subrange(0, u) =~= seq![ch]);
            }
            if ch == 0x3C {
                return (true, Ghost(cost + 1));
            }
            proof {
                cost = cost + 1;
            }
            pos += 1;
        }
    }
    proof {
        lemma_lt_empty(q, t@.subrange(pos as int, b1 as int));
    }
    (false, Ghost(cost + 1))
}

// --- The kinds of a binding declaration --------------------------------------------------------------

/// A longest run from `i` ends where the characters in `c` stop.
pub proof fn lemma_run_at(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, j: int, e: int)
    requires
        longest_run(c, t, i, j),
        i <= e < t.len(),
        forall|y: int| i <= y < e ==> c(#[trigger] t[y]),
        !c(t[e]),
    ensures
        j == e,
{
    if j < e {
        assert(c(t[j]));
    } else if j > e {
        assert(c(t[e]));
    }
}

/// `x` starts with white space up to `m`, then `c0`: `S? '>'` (`gt`) or an [76] `NDataDecl`.
proof fn lemma_spaces_then(x: Seq<u32>, gt: bool) -> (m: int)
    requires
        if gt { close_gt()(x) } else { p_ndata_decl()(x) },
    ensures
        0 <= m < x.len(),
        !gt ==> m > 0,
        forall|y: int| 0 <= y < m ==> space()(#[trigger] x[y]),
        x[m] == if gt { 0x3Eu32 } else { 0x4Eu32 },
{
    reveal_strlit(">");
    reveal_strlit("NDATA");
    let len = x.len() as int;
    assert(x.subrange(0, len) =~= x);
    assert(str(">") =~= seq![0x3Eu32]);
    assert(str("NDATA") =~= seq![0x4Eu32, 0x44, 0x41, 0x54, 0x41]);
    if gt {
        let m = lemma_mid(opt(p_s()), lit(str(">")), x, 0, len);
        assert(x.subrange(m, len).len() == 1 && x.subrange(m, len)[0] == x[m]);
        lemma_plus_class(space(), x.subrange(0, m));
        assert forall|y: int| 0 <= y < m implies space()(#[trigger] x[y]) by {
            assert(x.subrange(0, m)[y] == x[y]);
        }
        m
    } else {
        let rest = cat(lit(str("NDATA")), cat(p_s(), p_name_grammar()));
        let m = lemma_mid(p_s(), rest, x, 0, len);
        let m2 = lemma_mid(lit(str("NDATA")), cat(p_s(), p_name_grammar()), x, m, len);
        assert(x.subrange(m, m2).len() == 5 && x.subrange(m, m2)[0] == x[m]);
        lemma_plus_class(space(), x.subrange(0, m));
        assert forall|y: int| 0 <= y < m implies space()(#[trigger] x[y]) by {
            assert(x.subrange(0, m)[y] == x[y]);
        }
        m
    }
}

/// What `def_kinds` finds: the three kinds, and where the name is.
pub struct Kinds {
    pub unparsed: bool,
    pub ext: bool,
    pub lt: bool,
    pub name_start: usize,
    pub name_end: usize,
}

/// The kinds of the [73] `EntityDef` of a `GEDecl` `t[a..b]` named `n`: unparsed (`r.0`,
/// WFC Parsed Entity), external (`r.1`, WFC No External Entity References) and an entity value
/// with a `<` or a reference to it (`r.2`, WFC No `<` in Attribute Values). At most
/// `14 * (b - a) + 32` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(unused_variables)]
pub fn def_kinds(t: &[u32], a: usize, b: usize, Ghost(n): Ghost<Seq<u32>>) -> (r: (Kinds, Ghost<nat>))
    requires
        a < b <= t@.len(),
        p_name_grammar()(n),
        ge_decl_named(n)(t@.subrange(a as int, b as int)),
    ensures
        r.0.unparsed == ge_decl_def(n, unparsed_def())(t@.subrange(a as int, b as int)),
        r.0.ext == ge_decl_def(n, external_def())(t@.subrange(a as int, b as int)),
        r.0.lt == ge_decl_def(n, entity_value_lt())(t@.subrange(a as int, b as int)),
        a < r.0.name_start <= r.0.name_end < b,
        t@.subrange(r.0.name_start as int, r.0.name_end as int) == n,
        r.1@ <= 14 * (b - a) + 32,
{
    hide(ge_decl_named);
    hide(ge_decl_def);
    hide(p_entity_def);
    hide(p_entity_value);
    hide(entity_value_lt);
    hide(p_external_id);
    hide(p_ndata_decl);
    hide(close_gt);
    let ghost w = t@.subrange(a as int, b as int);
    let ghost r = lemma_def_part(w, n);
    let ghost d = w.subrange(r.2, r.3);
    let ghost e3 = a + r.3;
    proof {
        assert forall|y: int| 0 <= y < w.len() implies #[trigger] w[y] == t@[a + y] by {}
        assert(d =~= t@.subrange(a + r.2, e3));
        assert(w.subrange(r.3, w.len() as int) =~= t@.subrange(e3, b as int));
        assert(ge_decl_def(n, unparsed_def())(w) == unparsed_def()(d));
        assert(ge_decl_def(n, external_def())(w) == external_def()(d));
        assert(ge_decl_def(n, entity_value_lt())(w) == entity_value_lt()(d));
        lemma_ed_first(d);
        assert(d[0] == w[r.2]);
    }
    let (p0, Ghost(c0)) = run_end(t, a + 8, &is_space, Ghost(space()));
    proof {
        assert forall|y: int| a + 8 <= y < a + r.0 implies space()(#[trigger] t@[y]) by {
            assert(w[y - a] == t@[y]);
        }
        assert(w[r.0] == t@[a + r.0]);
        lemma_run_at(space(), t@, a + 8, p0 as int, a + r.0);
    }
    let (p1, Ghost(c1)) = run_end(t, p0, &is_name_char, Ghost(name_char()));
    proof {
        assert forall|y: int| p0 <= y < a + r.1 implies name_char()(#[trigger] t@[y]) by {
            assert(w[y - a] == t@[y]);
        }
        assert(w[r.1] == t@[a + r.1]);
        lemma_run_at(name_char(), t@, p0 as int, p1 as int, a + r.1);
        assert(t@.subrange(p0 as int, p1 as int) =~= w.subrange(r.0, r.1));
    }
    let (p2, Ghost(c2)) = run_end(t, p1, &is_space, Ghost(space()));
    proof {
        assert forall|y: int| p1 <= y < a + r.2 implies space()(#[trigger] t@[y]) by {
            assert(w[y - a] == t@[y]);
        }
        assert(w[r.2] == t@[a + r.2]);
        lemma_run_at(space(), t@, p1 as int, p2 as int, a + r.2);
        // Neither kind of external declaration is quoted.
        pruvo_xml_spec::interp::unique::lemma_external_id_det(anything());
        lemma_firsts_cat(p_external_id(), opt(p_ndata_decl()), |c: u32| c == 0x53 || c == 0x50);
        lemma_firsts_cat(p_external_id(), p_ndata_decl(), |c: u32| c == 0x53 || c == 0x50);
    }
    let ch = t[p2];
    let c01 = Ghost(c0 + c1 + c2);
    if ch == 0x22 || ch == 0x27 {
        let (ev, Ghost(c3)) = rec_entity_value(t, p2);
        let e = match ev {
            Some(e) => e,
            None => {
                proof {
                    assert(false);
                }
                return (Kinds { unparsed: false, ext: false, lt: false, name_start: p0, name_end: p1 }, Ghost(0));
            },
        };
        proof {
            assert(e == e3);
            lemma_ev_lt(d);
            assert(d.subrange(1, d.len() - 1) =~= t@.subrange(p2 + 1, e - 1));
        }
        let (lt, Ghost(c4)) = ev_lt(t, p2 + 1, e - 1, Ghost(ch));
        (Kinds { unparsed: false, ext: false, lt, name_start: p0, name_end: p1 }, Ghost(c01@ + c3 + c4 + 1))
    } else {
        let (xe, Ghost(c3)) = rec_external_id(t, p2);
        let ghost k = lemma_mid(p_external_id(), opt(p_ndata_decl()), t@, p2 as int, e3);
        proof {
            if entity_value_lt()(d) {
                lemma_ev_lt_quoted(d);
            }
        }
        let qq = match xe {
            Some(qq) => qq,
            None => {
                proof {
                    assert(false);
                }
                return (Kinds { unparsed: false, ext: false, lt: false, name_start: p0, name_end: p1 }, Ghost(0));
            },
        };
        proof {
            assert(qq == k);
        }
        let ghost nd = t@.subrange(k, e3);
        let ghost m = if nd.len() == 0 {
            lemma_spaces_then(t@.subrange(e3, b as int), true)
        } else {
            lemma_spaces_then(nd, false)
        };
        let ghost at = if nd.len() == 0 { e3 } else { k };
        proof {
            let x = t@.subrange(at, if nd.len() == 0 { b as int } else { e3 });
            assert forall|y: int| qq <= y < at + m implies space()(#[trigger] t@[y]) by {
                assert(x[y - at] == t@[y]);
            }
            assert(x[m] == t@[at + m]);
        }
        let (p3, Ghost(c4)) = run_end(t, qq, &is_space, Ghost(space()));
        proof {
            lemma_run_at(space(), t@, qq as int, p3 as int, at + m);
            if nd.len() == 0 {
                if unparsed_def()(d) {
                    let k2 = lemma_mid(p_external_id(), p_ndata_decl(), t@, p2 as int, e3);
                    assert(k2 == k);
                    lemma_spaces_then(t@.subrange(k2, e3), false);
                }
            } else {
                lemma_cat_at(p_external_id(), p_ndata_decl(), t@, p2 as int, k, e3);
            }
        }
        let unparsed = t[p3] == 0x4E;
        (Kinds { unparsed, ext: true, lt: false, name_start: p0, name_end: p1 }, Ghost(c01@ + c3 + c4 + 1))
    }
}

} // verus!
