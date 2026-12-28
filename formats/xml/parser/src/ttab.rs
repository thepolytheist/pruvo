//! The declared types of attributes (decision 0018, step 6: the tree; `normalize::att_type_of`),
//! as far as normalization needs them: whether a type is `CDATA` (§3.3.3). An attribute's type is
//! that of its first binding (§3.3), so the table is the first bindings' groups
//! (`firstdef::bad_groups`), each definition marked when its type is not `CDATA`: an attribute is
//! in a group exactly when its declared type is not `CDATA`. A type begins with `C` only when it is
//! `CDATA`, so one character after the definition's name decides it.

use crate::attdefs::ADef;
#[cfg(verus_only)]
use crate::attdefs::{decl_ok, def_ok, defs_ok, dname, first_named, texts};
use crate::atts::Att;
#[cfg(verus_only)]
use crate::firstdef::{dnm, firstkq, key, mfirst};
#[cfg(verus_only)]
use crate::lex::longest_run;
#[cfg(verus_only)]
use crate::oosbtab::{RootWalk, lemma_firstkq_decl, lemma_tab_names, names_of, p_name_grammar_of};
#[cfg(verus_only)]
use crate::sortnames::spans_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_att_type;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::{att_def_typed, att_type_of, attlist_binds, attlist_declares};
#[cfg(verus_only)]
use pruvo_xml_spec::params::DefaultRoot;
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_roots;
use vstd::prelude::*;

verus! {

/// A string of `cat(lit(w), r)` starts with `w`'s first character.
proof fn lemma_cat_lit_first(w: Seq<u32>, r: Lang, ty: Seq<u32>)
    requires
        cat(lit(w), r)(ty),
        w.len() > 0,
    ensures
        ty.len() > 0,
        ty[0] == w[0],
{
    let i = choose|i: int| 0 <= i <= ty.len() && lit(w)(ty.subrange(0, i)) && r(ty.subrange(i, ty.len() as int));
    assert(ty.subrange(0, i) == w);
    assert(ty.subrange(0, i)[0] == ty[0]);
}

/// **An [54] `AttType` that starts with `C` is `CDATA`**, and none starts with white space: the
/// tokenized types start with `I`, `E` or `N`, `NOTATION` with `N`, an enumeration with `(`.
pub proof fn lemma_type_first(ty: Seq<u32>)
    requires
        p_att_type()(ty),
    ensures
        ty.len() > 0,
        !space()(ty[0]),
        (ty[0] == 0x43) == (ty == str("CDATA")),
{
    reveal_strlit("CDATA");
    reveal_strlit("ID");
    reveal_strlit("IDREF");
    reveal_strlit("IDREFS");
    reveal_strlit("ENTITY");
    reveal_strlit("ENTITIES");
    reveal_strlit("NMTOKEN");
    reveal_strlit("NMTOKENS");
    reveal_strlit("NOTATION");
    reveal_strlit("(");
    if pruvo_xml_spec::attlist::p_string_type()(ty) {
        assert(ty == str("CDATA"));
    } else if pruvo_xml_spec::attlist::p_tokenized_type()(ty) {
        assert(ty == str("ID") || ty == str("IDREF") || ty == str("IDREFS") || ty == str("ENTITY") || ty == str("ENTITIES") || ty == str(
            "NMTOKEN",
        ) || ty == str("NMTOKENS"));
        assert(ty[0] != 0x43);
        assert(ty != str("CDATA")) by {
            if ty == str("CDATA") {
                assert(ty[0] == 0x43);
            }
        }
    } else {
        if pruvo_xml_spec::attlist::p_notation_type()(ty) {
            let rest = choose|r: Lang| pruvo_xml_spec::attlist::p_notation_type() == cat(lit(str("NOTATION")), r);
            lemma_cat_lit_first(str("NOTATION"), rest, ty);
        } else {
            assert(pruvo_xml_spec::attlist::p_enumeration()(ty));
            let rest = choose|r: Lang| pruvo_xml_spec::attlist::p_enumeration() == cat(lit(str("(")), r);
            lemma_cat_lit_first(str("("), rest, ty);
        }
        assert(ty[0] != 0x43);
        assert(ty != str("CDATA")) by {
            if ty == str("CDATA") {
                assert(ty[0] == 0x43);
            }
        }
    }
}

/// Every type the definition `x` is given is `CDATA`.
pub open spec fn cdef(o: Seq<u32>, x: ADef) -> bool {
    forall|ty: Seq<u32>|
        #[trigger] att_def_typed(o.subrange(x.ns as int, x.ne as int), ty)(o.subrange(x.start as int, x.end as int)) && p_att_type()(ty)
            ==> ty == str("CDATA")
}

/// Where a type of the definition `x` starts: after its name, its white space, the longest.
proof fn lemma_type_at(o: Seq<u32>, x: ADef, k: int, ty: Seq<u32>)
    requires
        def_ok(o, x),
        longest_run(space(), o, x.ne as int, k),
        att_def_typed(o.subrange(x.ns as int, x.ne as int), ty)(o.subrange(x.start as int, x.end as int)),
        p_att_type()(ty),
    ensures
        k < x.end,
        o[k] == ty[0],
{
    let a = o.subrange(x.ns as int, x.ne as int);
    let (s1, s3) = pruvo_xml_spec::interp::normalize::lemma_typed_parts(o, a, ty, x.start as int, x.end as int);
    lemma_type_first(ty);
    pruvo_xml_spec::interp::names::lemma_name_grammar(a);
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), o.subrange(x.start as int, s1));
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), o.subrange(s1 + a.len(), s3));
    assert(o.subrange(s1, s1 + a.len())[0] == o[s1]);
    assert(a[0] == o[x.ns as int]);
    // The name starts where the leading white space ends.
    if s1 < x.ns {
        assert(space()(o[s1]));
    } else if s1 > x.ns {
        assert(o.subrange(x.start as int, s1)[x.ns - x.start] == o[x.ns as int]);
    }
    assert(s1 == x.ns);
    assert(s1 + a.len() == x.ne);
    assert(o.subrange(s3, s3 + ty.len())[0] == o[s3]);
    // The type starts where the white space after the name ends.
    if k < s3 {
        assert(o.subrange(x.ne as int, s3)[k - x.ne] == o[k]);
    } else if k > s3 {
        assert(space()(o[s3]));
    }
}

/// **Whether the definition `x`'s type is `CDATA`**: the first character after its name's white
/// space. At most `x.end - x.ne + 2` steps.
pub fn def_cdata(o: &[u32], x: ADef) -> (r: (bool, Ghost<nat>))
    requires
        def_ok(o@, x),
    ensures
        r.0 == cdef(o@, x),
        r.1@ <= x.end - x.ne + 2,
{
    let mut k = x.ne;
    while k < x.end && (o[k] == 0x20 || o[k] == 0x09 || o[k] == 0x0D || o[k] == 0x0A)
        invariant
            def_ok(o@, x),
            x.ne <= k <= x.end,
            forall|q: int| x.ne <= q < k ==> space()(#[trigger] o@[q]),
        decreases x.end - k,
    {
        k += 1;
    }
    let r = k < x.end && o[k] == 0x43;
    proof {
        let a = o@.subrange(x.ns as int, x.ne as int);
        let (k1, k2, _k3) = crate::attdefs::lemma_def_type(o@, x);
        let ty0 = o@.subrange(k1, k2);
        if k < x.end {
            assert(longest_run(space(), o@, x.ne as int, k as int));
        } else {
            lemma_type_at_end(o@, x, k as int, ty0);
        }
        lemma_type_at(o@, x, k as int, ty0);
        lemma_type_first(ty0);
        assert forall|ty: Seq<u32>|
            #[trigger] att_def_typed(a, ty)(o@.subrange(x.start as int, x.end as int)) && p_att_type()(ty) implies (ty == str("CDATA")) == r by {
            lemma_type_at(o@, x, k as int, ty);
            lemma_type_first(ty);
        }
    }
    (r, Ghost((x.end - x.ne + 2) as nat))
}

/// The white space after a definition's name stops before its end.
proof fn lemma_type_at_end(o: Seq<u32>, x: ADef, k: int, ty: Seq<u32>)
    requires
        def_ok(o, x),
        k == x.end,
        forall|q: int| x.ne <= q < k ==> space()(#[trigger] o[q]),
        att_def_typed(o.subrange(x.ns as int, x.ne as int), ty)(o.subrange(x.start as int, x.end as int)),
        p_att_type()(ty),
    ensures
        false,
{
    let a = o.subrange(x.ns as int, x.ne as int);
    let (s1, s3) = pruvo_xml_spec::interp::normalize::lemma_typed_parts(o, a, ty, x.start as int, x.end as int);
    lemma_type_first(ty);
    pruvo_xml_spec::interp::names::lemma_name_grammar(a);
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), o.subrange(x.start as int, s1));
    assert(o.subrange(s1, s1 + a.len())[0] == o[s1]);
    assert(a[0] == o[x.ns as int]);
    if s1 < x.ns {
        assert(space()(o[s1]));
    } else if s1 > x.ns {
        assert(o.subrange(x.start as int, s1)[x.ns - x.start] == o[x.ns as int]);
    }
    assert(o.subrange(s3, s3 + ty.len())[0] == o[s3]);
    assert(x.ne <= s3 < x.end);
    assert(space()(o[s3]));
}

/// **An `AttlistDecl` binds the attribute `a` to the type `t` with its walk's first definition named
/// `a`**, whose text gives it that type.
pub proof fn lemma_binds_def(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, n: Seq<u32>, a: Seq<u32>, ty: Seq<u32>) -> (q: int)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
        attlist_binds(t.subrange(s, e), n, a, ty),
    ensures
        n == t.subrange(en0, en1),
        first_named(t, v, a, q),
        att_def_typed(a, ty)(t.subrange(v[q].start as int, v[q].end as int)),
        p_att_type()(ty),
{
    hide(decl_ok);
    hide(att_def_typed);
    hide(pruvo_xml_spec::attlist::p_att_def);
    hide(pruvo_xml_spec::normalize::att_def_for);
    hide(p_att_type);
    let d = t.subrange(s, e);
    assert(0 <= s <= e <= t.len()) by {
        reveal(decl_ok);
    }
    let len = d.len() as int;
    let mm = minus(pruvo_xml_spec::attlist::p_att_def(), pruvo_xml_spec::normalize::att_def_for(a));
    let tl = pruvo_xml_spec::interp::normalize::tail_l();
    let lt = lit(str("<!ATTLIST"));
    assert(d.subrange(0, len) =~= d);
    let m1 = pruvo_xml_spec::interp::entities::lemma_mid(lt, cat(p_s(), cat(lit(n), cat(star(mm), cat(att_def_typed(a, ty), tl)))), d, 0, len);
    let m2 = pruvo_xml_spec::interp::entities::lemma_mid(p_s(), cat(lit(n), cat(star(mm), cat(att_def_typed(a, ty), tl))), d, m1, len);
    let m3 = pruvo_xml_spec::interp::entities::lemma_mid(lit(n), cat(star(mm), cat(att_def_typed(a, ty), tl)), d, m2, len);
    let m4 = pruvo_xml_spec::interp::entities::lemma_mid(star(mm), cat(att_def_typed(a, ty), tl), d, m3, len);
    let m5 = pruvo_xml_spec::interp::entities::lemma_mid(att_def_typed(a, ty), tl, d, m4, len);
    pruvo_xml_spec::interp::entities::lemma_cat_in(lit(n), star(mm), d, m2, m3, m4);
    pruvo_xml_spec::interp::entities::lemma_cat_in(p_s(), cat(lit(n), star(mm)), d, m1, m2, m4);
    pruvo_xml_spec::interp::entities::lemma_cat_in(lt, cat(p_s(), cat(lit(n), star(mm))), d, 0, m1, m4);
    assert(d.subrange(0, m4) == d.subrange(0, m4));
    pruvo_xml_spec::interp::normalize::lemma_typed_is_def(d, a, ty, m4, m5);
    let q = crate::attdefs::lemma_binding_is(t, s, e, en0, en1, c, v, n, a, m4, m5);
    assert(texts(t, v)[q] == t.subrange(v[q].start as int, v[q].end as int));
    assert(d.subrange(m4, m5) =~= t.subrange(s + m4, s + m5));
    q
}

// --- The table -------------------------------------------------------------------------------------

/// What a definition's mark says: its type is not `CDATA`.
pub open spec fn tmark(o: Seq<u32>, x: ADef) -> bool {
    !cdef(o, x)
}

/// The declaration `o[s..e]`'s row: its element type, its definitions' names, and their marks.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
// The definitions' end `c` is read only by the proof, which normal builds erase.
#[allow(clippy::type_complexity, unused_variables)]
pub fn type_row(o: &[u32], s: usize, e: usize) -> (res: (Att, Vec<Att>, Vec<bool>, Ghost<crate::oosbtab::RootWalk>, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        pruvo_xml_spec::attlist::p_attlist_decl()(o@.subrange(s as int, e as int)),
    ensures
        ({
            let (en0, en1, c, v) = res.3@;
            &&& decl_ok(o@, s as int, e as int, en0, en1, c, v)
            &&& res.0.start == en0 && res.0.name_end == en1
            &&& res.1@ == crate::oosbtab::names_of(v)
            &&& res.2@.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] res.2@[q] == tmark(o@, v[q])
            &&& crate::sortnames::wrange(crate::oosbtab::names_of(v), 0, v.len() as int) + v.len() <= 4 * (e - s)
            &&& crate::oosbtab::spans_ok_names(o@, v)
            &&& en1 - en0 <= e - s
        }),
        res.4@ <= 185 * (e - s) + 205,
{
    hide(cdef);
    hide(def_ok);
    hide(decl_ok);
    hide(defs_ok);
    let (en0, en1, v, c, Ghost(ca)) = crate::attdefs::att_defs(o, s, e);
    proof {
        assert(defs_ok(o@, en1 as int, c as int, v@)) by {
            reveal(decl_ok);
        }
    }
    let mut names: Vec<Att> = Vec::new();
    let mut marks: Vec<bool> = Vec::new();
    let mut q: usize = 0;
    let ghost mut cm: int = 0;
    while q < v.len()
        invariant
            defs_ok(o@, en1 as int, c as int, v@),
            q <= v@.len(),
            names@ == crate::oosbtab::names_of(v@).subrange(0, q as int),
            marks@.len() == q,
            forall|q2: int| 0 <= q2 < q ==> #[trigger] marks@[q2] == tmark(o@, v@[q2]),
            0 <= cm <= if q > 0 { v@[q - 1].end - en1 } else { 0 } + 5 * q,
        decreases v@.len() - q,
    {
        let x = v[q];
        proof {
            assert(def_ok(o@, x)) by {
                reveal(crate::attdefs::defs_ok);
            }
            assert(x.start <= x.ne <= x.end) by {
                reveal(def_ok);
            }
            reveal(crate::attdefs::defs_ok);
            if q > 0 {
                assert(v@[q - 1].end == v@[q as int].start);
            } else {
                assert(v@[0].start == en1);
            }
        }
        let (cd, Ghost(cq)) = def_cdata(o, x);
        names.push(Att { start: x.ns, name_end: x.ne, end: x.ne });
        marks.push(!cd);
        proof {
            assert(names@ =~= crate::oosbtab::names_of(v@).subrange(0, q + 1));
            cm = cm + cq + 3;
        }
        q += 1;
    }
    proof {
        reveal(defs_ok);
        reveal(decl_ok);
        assert(en1 - en0 <= e - s);
        assert(names@ =~= crate::oosbtab::names_of(v@));
        crate::oosbtab::lemma_defs_weight(o@, en1 as int, c as int, v@);
        assert(c <= e && en1 >= s) by {
            reveal(decl_ok);
        }
        if v@.len() > 0 {
            assert(v@[v@.len() - 1].end == c);
        }
        assert(v@.len() <= e - s);
    }
    let ghost w: crate::oosbtab::RootWalk = (en0 as int, en1 as int, c as int, v@);
    (Att { start: en0, name_end: en1, end: en1 }, names, marks, Ghost(w), Ghost((ca + cm + 1) as nat))
}


// --- The table of all declarations -----------------------------------------------------------------

/// The tables `en`, `defs`, `mk` hold, for each root, its element type, its definitions' names,
/// and whether each's type is not `CDATA`.
pub open spec fn tt_ok(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
) -> bool {
    &&& crate::oosbtab::tab_shape(o, ss, es, rs, ws, en, defs)
    &&& mk.len() == ws.len()
    &&& forall|k: int|
        #![trigger ws[k]]
        0 <= k < ws.len() ==> {
            let v = ws[k].3;
            &&& mk[k]@.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] mk[k]@[q] == tmark(o, v[q])
        }
}

/// The white space from `i` runs to some end.
proof fn lemma_some_run(o: Seq<u32>, i: int) -> (k: int)
    requires
        0 <= i <= o.len(),
    ensures
        longest_run(space(), o, i, k),
    decreases o.len() - i,
{
    if i == o.len() || !space()(o[i]) {
        i
    } else {
        let k = lemma_some_run(o, i + 1);
        assert forall|q: int| i <= q < k implies space()(#[trigger] o[q]) by {
            if q > i {
                assert(space()(o[q]));
            }
        }
        k
    }
}

/// **A definition given the type `ty` is `CDATA` exactly when `ty` is.**
pub proof fn lemma_cdef_is(o: Seq<u32>, x: ADef, ty: Seq<u32>)
    requires
        def_ok(o, x),
        att_def_typed(o.subrange(x.ns as int, x.ne as int), ty)(o.subrange(x.start as int, x.end as int)),
        p_att_type()(ty),
    ensures
        cdef(o, x) == (ty == str("CDATA")),
{
    let k = lemma_some_run(o, x.ne as int);
    if k >= x.end {
        lemma_type_at_end(o, x, x.end as int, ty);
    }
    lemma_type_at(o, x, k, ty);
    lemma_type_first(ty);
    let a = o.subrange(x.ns as int, x.ne as int);
    assert forall|t2: Seq<u32>|
        #[trigger] att_def_typed(a, t2)(o.subrange(x.start as int, x.end as int)) && p_att_type()(t2) implies (t2 == str("CDATA")) == (ty
        == str("CDATA")) by {
        lemma_type_at(o, x, k, t2);
        lemma_type_first(t2);
    }
}

/// **The groups of the tables' marked first bindings are the attributes whose declared type is not
/// `CDATA`** (`normalize::att_type_of`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_groups_type(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    sa: bool,
    x0: Seq<u32>,
    gs: Seq<crate::firstdef::BGroup>,
)
    requires
        tt_ok(o, ss, es, rs, ws, en, defs, mk),
        rs == dtd_roots(sa, x0),
        crate::firstdef::groups_ok(o, en, defs, mk, gs),
    ensures
        forall|n: Seq<u32>, a: Seq<u32>, t: Seq<u32>|
            #[trigger] att_type_of(sa, x0, n, a, t) ==> (crate::firstdef::in_groups(o, gs, n, a) == (t != str("CDATA"))),
{
    hide(decl_ok);
    hide(cdef);
    hide(attlist_binds);
    assert forall|n: Seq<u32>, a: Seq<u32>, t: Seq<u32>|
        #[trigger] att_type_of(sa, x0, n, a, t) implies (crate::firstdef::in_groups(o, gs, n, a) == (t != str("CDATA"))) by {
        // A marked first binding of `(n, a)` declares it in its declaration.
        if crate::firstdef::in_groups(o, gs, n, a) {
            let (i, x) = choose|i: int, x: int|
                0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() && crate::firstdef::gname(o, gs[i]) == n && crate::atts::att_name(
                    o,
                    #[trigger] gs[i].atts@[x],
                ) == a;
            assert(crate::firstdef::has_src(o, en, defs, mk, n, a));
            let (k2, q2) = choose|k2: int, q2: int| #[trigger] mfirst(o, en, defs, mk, k2, q2) && key(o, en, k2) == n && dnm(o, defs, k2, q2) == a;
            lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k2);
            lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k2, q2);
            let (b0, b1, bc, bv) = ws[k2];
            assert(decl_ok(o, ss[k2] as int, es[k2] as int, b0, b1, bc, bv) && rs[k2].3 == o.subrange(ss[k2] as int, es[k2] as int));
            crate::attdefs::lemma_declares(o, ss[k2] as int, es[k2] as int, b0, b1, bc, bv, n, a);
            assert(pruvo_xml_spec::names::p_name_grammar()(a)) by {
                assert(p_name_grammar_of(o, bv, q2));
            }
            assert(dname(o, bv, q2) == a);
            assert(attlist_declares(rs[k2].3, n, a));
            assert(mk[k2]@[q2] == tmark(o, bv[q2]));
            if exists|k: int| 0 <= k < rs.len() && #[trigger] attlist_declares(rs[k].3, n, a) {
                let k = choose|k: int|
                    0 <= k < rs.len() && #[trigger] attlist_binds(rs[k].3, n, a, t) && forall|k3: int|
                        0 <= k3 < k ==> !#[trigger] attlist_declares(rs[k3].3, n, a);
                let (en0, en1, c, v) = ws[k];
                assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, c, v) && rs[k].3 == o.subrange(ss[k] as int, es[k] as int));
                let q = lemma_binds_def(o, ss[k] as int, es[k] as int, en0, en1, c, v, n, a, t);
                crate::attdefs::lemma_declares(o, ss[k] as int, es[k] as int, en0, en1, c, v, n, a);
                assert(attlist_declares(rs[k].3, n, a));
                // The two are the same declaration, and the same definition in it.
                assert(k2 == k) by {
                    if k2 < k {
                        assert(!attlist_declares(rs[k2].3, n, a));
                    } else if k < k2 {
                        assert(!attlist_declares(rs[k].3, key(o, en, k2), dnm(o, defs, k2, q2)));
                    }
                }
                assert(q2 == q) by {
                    if q2 < q {
                        assert(dname(o, v, q2) != a);
                    } else if q < q2 {
                        assert(dname(o, v, q) != a);
                    }
                }
                assert(def_ok(o, v[q])) by {
                    reveal(decl_ok);
                    reveal(crate::attdefs::defs_ok);
                }
                lemma_cdef_is(o, v[q], t);
            }
        } else if att_type_of(sa, x0, n, a, t) && t != str("CDATA") {
            // A type other than `CDATA` is declared, by a first binding, which is marked.
            assert(exists|k: int| 0 <= k < rs.len() && #[trigger] attlist_declares(rs[k].3, n, a));
            let k = choose|k: int|
                0 <= k < rs.len() && #[trigger] attlist_binds(rs[k].3, n, a, t) && forall|k3: int|
                    0 <= k3 < k ==> !#[trigger] attlist_declares(rs[k3].3, n, a);
            let (en0, en1, c, v) = ws[k];
            assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, c, v) && rs[k].3 == o.subrange(ss[k] as int, es[k] as int));
            let q = lemma_binds_def(o, ss[k] as int, es[k] as int, en0, en1, c, v, n, a, t);
            lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
            assert(dnm(o, defs, k, q) == a);
            assert(key(o, en, k) == n);
            lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k, q);
            assert forall|k3: int| 0 <= k3 < k implies !#[trigger] attlist_declares(rs[k3].3, key(o, en, k), dnm(o, defs, k, q)) by {}
            assert(firstkq(o, en, defs, k, q));
            assert(def_ok(o, v[q])) by {
                reveal(decl_ok);
                reveal(crate::attdefs::defs_ok);
            }
            lemma_cdef_is(o, v[q], t);
            assert(mk[k]@[q] == tmark(o, v[q]));
            assert(mfirst(o, en, defs, mk, k, q));
        }
    }
}

/// One more root's row extends the tables.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_tt_push(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    j: int,
    w: RootWalk,
    ea: Att,
    names: Seq<Att>,
    marks: Seq<bool>,
)
    requires
        0 <= j < ss.len() == es.len() == rs.len(),
        ws.len() == j,
        tt_ok(o, ss.subrange(0, j), es.subrange(0, j), rs.subrange(0, j), ws, en, defs, mk),
        rs[j].0 == o.subrange(0, ss[j] as int),
        rs[j].3 == o.subrange(ss[j] as int, es[j] as int),
        ({
            let (en0, en1, c, v) = w;
            &&& decl_ok(o, ss[j] as int, es[j] as int, en0, en1, c, v)
            &&& ea.start == en0 && ea.name_end == en1
            &&& names == names_of(v)
            &&& marks.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] marks[q] == tmark(o, v[q])
        }),
    ensures
        forall|nv: Vec<Att>, mv: Vec<bool>|
            nv@ == names && mv@ == marks ==> tt_ok(
                o,
                ss.subrange(0, j + 1),
                es.subrange(0, j + 1),
                rs.subrange(0, j + 1),
                ws.push(w),
                en.push(ea),
                defs.push(nv),
                mk.push(mv),
            ),
{
    hide(decl_ok);
    hide(tmark);
    assert forall|nv: Vec<Att>, mv: Vec<bool>|
        nv@ == names && mv@ == marks implies tt_ok(
            o,
            ss.subrange(0, j + 1),
            es.subrange(0, j + 1),
            rs.subrange(0, j + 1),
            ws.push(w),
            en.push(ea),
            defs.push(nv),
            mk.push(mv),
        ) by {
        let (ss1, es1, rs1, ws1, en1s, defs1, mk1) = (
            ss.subrange(0, j + 1),
            es.subrange(0, j + 1),
            rs.subrange(0, j + 1),
            ws.push(w),
            en.push(ea),
            defs.push(nv),
            mk.push(mv),
        );
        assert forall|k: int| #![trigger ws1[k]] 0 <= k < ws1.len() implies {
            let (a0, a1, ac, av) = ws1[k];
            &&& decl_ok(o, ss1[k] as int, es1[k] as int, a0, a1, ac, av)
            &&& rs1[k].0 == o.subrange(0, ss1[k] as int)
            &&& rs1[k].3 == o.subrange(ss1[k] as int, es1[k] as int)
            &&& en1s[k].start == a0 && en1s[k].name_end == a1
            &&& defs1[k]@.len() == av.len()
            &&& mk1[k]@.len() == av.len()
            &&& forall|q: int| 0 <= q < av.len() ==> (#[trigger] defs1[k]@[q]).start == av[q].ns && defs1[k]@[q].name_end == av[q].ne
            &&& forall|q: int| 0 <= q < av.len() ==> #[trigger] mk1[k]@[q] == tmark(o, av[q])
        } by {
            if k < j {
                assert(ws1[k] == ws[k] && en1s[k] == en[k] && defs1[k] == defs[k] && mk1[k] == mk[k]);
                assert(ss1[k] == ss.subrange(0, j)[k]);
                assert(es1[k] == es.subrange(0, j)[k]);
                assert(rs1[k] == rs.subrange(0, j)[k]);
            } else {
                let (a0, a1, ac, av) = w;
                assert(ss1[k] == ss[j] && es1[k] == es[j] && rs1[k] == rs[j]);
                assert(defs1[k]@ == names_of(av));
                assert forall|q: int| 0 <= q < av.len() implies (#[trigger] defs1[k]@[q]).start == av[q].ns && defs1[k]@[q].name_end == av[q].ne by {
                    assert(defs1[k]@[q] == names_of(av)[q]);
                }
            }
        }
    }
}

/// The cost of `type_table`, with `d` the DTD as read's length and `rn` its roots.
pub open spec fn tt_cost(d: nat, rn: nat) -> int {
    185 * d + 209 * rn + 20 + crate::firstdef::bg_cost(d + 2 * rn, rn, 4 * d) as int
}

/// Root `j`'s declaration is a span of the DTD as read, `o`.
proof fn lemma_root_span(o: Seq<u32>, ss: Seq<usize>, es: Seq<usize>, rs: Seq<DefaultRoot>, j: int)
    requires
        0 <= j < ss.len(),
        forall|j2: int|
            0 <= j2 < ss.len() ==> (#[trigger] ss[j2]) <= es[j2] <= o.len() && rs[j2].0 == o.subrange(0, ss[j2] as int) && rs[j2].3
                == o.subrange(ss[j2] as int, es[j2] as int),
    ensures
        ss[j] <= es[j] <= o.len(),
{
}

/// **The table of declared types**, grouped by element type: a row per default-value root
/// (`type_row`), then the groups of its first bindings whose type is not `CDATA`
/// (`firstdef::bad_groups`).
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub fn type_table(o: &[u32], ss: &[usize], es: &[usize], Ghost(sa): Ghost<bool>, Ghost(lim): Ghost<(nat, nat, nat)>, Ghost(x0): Ghost<Seq<u32>>) -> (res: (
    Vec<crate::firstdef::BGroup>,
    Ghost<nat>,
))
    requires
        pruvo_xml_spec::params::dtd_read_b(sa, lim, x0) matches pruvo_xml_spec::params::ReadB::Ok(o2, _, _) && o2 == o@,
        ss@.len() == es@.len(),
        ss@.len() == dtd_roots(sa, x0).len(),
        forall|j: int|
            0 <= j < ss@.len() ==> (#[trigger] ss@[j]) <= es@[j] <= o@.len() && dtd_roots(sa, x0)[j].0 == o@.subrange(0, ss@[j] as int)
                && dtd_roots(sa, x0)[j].3 == o@.subrange(ss@[j] as int, es@[j] as int),
        forall|j: int, k: int| 0 <= j < k < ss@.len() ==> #[trigger] es@[j] <= #[trigger] ss@[k],
    ensures
        crate::oosbtab::groups_sorted(o@, res.0@),
        forall|n: Seq<u32>, a: Seq<u32>, t: Seq<u32>|
            #[trigger] att_type_of(sa, x0, n, a, t) ==> (crate::firstdef::in_groups(o@, res.0@, n, a) == (t != str("CDATA"))),
        res.0@.len() <= ss@.len(),
        forall|i: int| 0 <= i < res.0@.len() ==> (#[trigger] res.0@[i]).atts@.len() <= 4 * o@.len(),
        crate::dtag::gsize(res.0@, res.0@.len() as int) <= 4 * o@.len(),
        res.1@ <= tt_cost(o@.len(), ss@.len() as nat),
{
    hide(crate::dtag::gsize);
    hide(tt_ok);
    hide(crate::oosbtab::tab_shape);
    hide(tmark);
    hide(dtd_roots);
    hide(pruvo_xml_spec::params::dtd_read_b);
    let ghost rs = dtd_roots(sa, x0);
    proof {
        pruvo_xml_spec::interp::params::lemma_dtd_roots_attlist(sa, x0);
        assert(ss@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(es@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(rs.subrange(0, 0) =~= Seq::<DefaultRoot>::empty());
        assert(tt_ok(o@, ss@.subrange(0, 0), es@.subrange(0, 0), rs.subrange(0, 0), Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty())) by {
            reveal(tt_ok);
            reveal(crate::oosbtab::tab_shape);
        }
    }
    let n = ss.len();
    let mut en: Vec<Att> = Vec::new();
    let mut defs: Vec<Vec<Att>> = Vec::new();
    let mut mk: Vec<Vec<bool>> = Vec::new();
    let ghost mut ws: Seq<RootWalk> = Seq::empty();
    let mut j: usize = 0;
    let ghost mut cost: int = 15;
    let ghost mut sumd: int = 0;
    while j < n
        invariant
            n == ss@.len() == es@.len() == rs.len(),
            j <= n,
            rs == dtd_roots(sa, x0),
            forall|k: int| 0 <= k < rs.len() ==> pruvo_xml_spec::attlist::p_attlist_decl()(#[trigger] rs[k].3),
            forall|j2: int|
                0 <= j2 < ss@.len() ==> (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(0, ss@[j2] as int)
                    && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int),
            forall|j2: int, k: int| 0 <= j2 < k < ss@.len() ==> #[trigger] es@[j2] <= #[trigger] ss@[k],
            ws.len() == j,
            en@.len() == j && defs@.len() == j && mk@.len() == j,
            tt_ok(o@, ss@.subrange(0, j as int), es@.subrange(0, j as int), rs.subrange(0, j as int), ws, en@, defs@, mk@),
            spans_ok(o@, en@, 0, j as int),
            forall|k: int| 0 <= k < j ==> spans_ok(o@, (#[trigger] defs@[k])@, 0, defs@[k]@.len() as int),
            0 <= sumd <= if j > 0 { es@[j - 1] as int } else { 0 },
            crate::sortnames::wrange(en@, 0, j as int) <= sumd + 2 * j,
            crate::firstdef::frange(crate::firstdef::dweights(defs@), j as int) <= 4 * sumd,
            0 <= cost <= 15 + 185 * sumd + 209 * j,
        decreases n - j,
    {
        let s = ss[j];
        let e = es[j];
        proof {
            assert(s <= e <= o@.len() && rs[j as int].0 == o@.subrange(0, s as int) && rs[j as int].3 == o@.subrange(s as int, e as int));
            if j > 0 {
                assert(es@[j - 1] <= ss@[j as int]);
            }
        }
        let (ea, names, marks, Ghost(w), Ghost(c)) = type_row(o, s, e);
        let ghost en0 = en@;
        let ghost defs0 = defs@;
        let ghost mk0 = mk@;
        let ghost ws0 = ws;
        let ghost names_v = names@;
        let ghost marks_v = marks@;
        proof {
            lemma_tt_push(o@, ss@, es@, rs, ws0, en0, defs0, mk0, j as int, w, ea, names_v, marks_v);
        }
        en.push(ea);
        defs.push(names);
        mk.push(marks);
        proof {
            ws = ws.push(w);
            assert(defs@ == defs0.push(defs@[j as int]) && mk@ == mk0.push(mk@[j as int]));
            assert(defs@[j as int]@ == names_v && mk@[j as int]@ == marks_v);
            crate::oosbtab::lemma_row_weights(o@, ss@[j as int] as int, es@[j as int] as int, w, en0, ea, defs0, defs@[j as int], j as int);
            assert(en0.push(ea) == en@);
            // The row, the iteration and the three pushes.
            cost = cost + c + 4;
            sumd = sumd + (e - s);
            assert(sumd <= es@[j as int]);
        }
        j += 1;
    }
    proof {
        assert(ss@.subrange(0, n as int) =~= ss@);
        assert(es@.subrange(0, n as int) =~= es@);
        assert(rs.subrange(0, n as int) =~= rs);
        assert(sumd <= o@.len()) by {
            if n > 0 {
                lemma_root_span(o@, ss@, es@, rs, n - 1);
            }
        }
        assert forall|k2: int| 0 <= k2 < en@.len() implies (#[trigger] mk@[k2])@.len() == defs@[k2]@.len() by {
            reveal(tt_ok);
            reveal(crate::oosbtab::tab_shape);
            assert(ws[k2] == ws[k2]);
        }
    }
    let (groups, Ghost(cg)) = crate::firstdef::bad_groups(o, en.as_slice(), defs.as_slice(), mk.as_slice());
    proof {
        lemma_groups_type(o@, ss@, es@, rs, ws, en@, defs@, mk@, sa, x0, groups@);
        crate::oosbtab::lemma_bg_mono(
            crate::sortnames::wrange(en@, 0, n as int),
            n as nat,
            crate::firstdef::frange(crate::firstdef::dweights(defs@), n as int),
            (o@.len() + 2 * n) as nat,
            (4 * o@.len()) as nat,
        );
        assert forall|i: int| 0 <= i < groups@.len() implies (#[trigger] groups@[i]).atts@.len() <= 4 * o@.len() by {
            assert(groups@[i].atts@.len() <= crate::firstdef::frange(crate::firstdef::dweights(defs@), n as int));
        }
    }
    (groups, Ghost((cost + cg + 1) as nat))
}

} // verus!
