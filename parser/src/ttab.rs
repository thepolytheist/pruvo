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
use crate::lex::longest_run;
#[cfg(verus_only)]
use pruvo_spec::attlist::p_att_type;
#[cfg(verus_only)]
use pruvo_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::normalize::{att_def_typed, attlist_binds};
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
    if pruvo_spec::attlist::p_string_type()(ty) {
        assert(ty == str("CDATA"));
    } else if pruvo_spec::attlist::p_tokenized_type()(ty) {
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
        if pruvo_spec::attlist::p_notation_type()(ty) {
            let rest = choose|r: Lang| pruvo_spec::attlist::p_notation_type() == cat(lit(str("NOTATION")), r);
            lemma_cat_lit_first(str("NOTATION"), rest, ty);
        } else {
            assert(pruvo_spec::attlist::p_enumeration()(ty));
            let rest = choose|r: Lang| pruvo_spec::attlist::p_enumeration() == cat(lit(str("(")), r);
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
    let (s1, s3) = pruvo_spec::interp::normalize::lemma_typed_parts(o, a, ty, x.start as int, x.end as int);
    lemma_type_first(ty);
    pruvo_spec::interp::names::lemma_name_grammar(a);
    pruvo_spec::interp::grammar::lemma_plus_class(space(), o.subrange(x.start as int, s1));
    pruvo_spec::interp::grammar::lemma_plus_class(space(), o.subrange(s1 + a.len(), s3));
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
    let (s1, s3) = pruvo_spec::interp::normalize::lemma_typed_parts(o, a, ty, x.start as int, x.end as int);
    lemma_type_first(ty);
    pruvo_spec::interp::names::lemma_name_grammar(a);
    pruvo_spec::interp::grammar::lemma_plus_class(space(), o.subrange(x.start as int, s1));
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
    hide(pruvo_spec::attlist::p_att_def);
    hide(pruvo_spec::normalize::att_def_for);
    hide(p_att_type);
    let d = t.subrange(s, e);
    assert(0 <= s <= e <= t.len()) by {
        reveal(decl_ok);
    }
    let len = d.len() as int;
    let mm = minus(pruvo_spec::attlist::p_att_def(), pruvo_spec::normalize::att_def_for(a));
    let tl = pruvo_spec::interp::normalize::tail_l();
    let lt = lit(str("<!ATTLIST"));
    assert(d.subrange(0, len) =~= d);
    let m1 = pruvo_spec::interp::entities::lemma_mid(lt, cat(p_s(), cat(lit(n), cat(star(mm), cat(att_def_typed(a, ty), tl)))), d, 0, len);
    let m2 = pruvo_spec::interp::entities::lemma_mid(p_s(), cat(lit(n), cat(star(mm), cat(att_def_typed(a, ty), tl))), d, m1, len);
    let m3 = pruvo_spec::interp::entities::lemma_mid(lit(n), cat(star(mm), cat(att_def_typed(a, ty), tl)), d, m2, len);
    let m4 = pruvo_spec::interp::entities::lemma_mid(star(mm), cat(att_def_typed(a, ty), tl), d, m3, len);
    let m5 = pruvo_spec::interp::entities::lemma_mid(att_def_typed(a, ty), tl, d, m4, len);
    pruvo_spec::interp::entities::lemma_cat_in(lit(n), star(mm), d, m2, m3, m4);
    pruvo_spec::interp::entities::lemma_cat_in(p_s(), cat(lit(n), star(mm)), d, m1, m2, m4);
    pruvo_spec::interp::entities::lemma_cat_in(lt, cat(p_s(), cat(lit(n), star(mm))), d, 0, m1, m4);
    assert(d.subrange(0, m4) == d.subrange(0, m4));
    pruvo_spec::interp::normalize::lemma_typed_is_def(d, a, ty, m4, m5);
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
        pruvo_spec::attlist::p_attlist_decl()(o@.subrange(s as int, e as int)),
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
        res.4@ <= 180 * (e - s) + 205,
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
            0 <= cm <= if q > 0 { v@[q - 1].end - en1 } else { 0 } + 4 * q,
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
            cm = cm + cq + 2;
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

} // verus!
