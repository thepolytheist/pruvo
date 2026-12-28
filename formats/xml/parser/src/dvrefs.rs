//! The references of one default value among those of its declaration (decision 0018, step 7: the
//! budget over the tree).
//!
//! The scanner of `interp::refscan` reads an [52] `AttlistDecl` from a tag
//! (`lemma_attlist_default_refs_scan`), and each [10] `AttValue` from a tag back to one
//! (`lemma_att_value_refs_scan`). Everything in a declaration before its closing `>` other than its
//! default values leaves the scanner in a tag, emitting nothing; the closing `>` emits nothing
//! either, and moves the scanner to content. So the references of a definition's default
//! value are a run of the declaration's (`lemma_value_refs_in`): a default value's references are
//! among the roots of its declaration's search.

#[cfg(verus_only)]
use crate::attdefs::{ADef, decl_ok, def_ok, val_at};
#[cfg(verus_only)]
use crate::lex::longest_run;
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::{p_att_def, p_att_type};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::att_def_valued;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{
    RefT, Sc, lcons, lemma_lcons_att_type, lemma_lcons_attlist_lits, lemma_lcons_cat,
    lemma_lcons_names, lemma_lcons_opt, lemma_lcons_s, lemma_scan_concat, lemma_scan_tag_plain,
    lemma_tagree_att_def, lemma_tcons_att_def, scan, tag_plain,
};
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// Every string of `l` scans from a tag as `v` does.
pub open spec fn as_v(l: Lang, v: Seq<u32>) -> bool {
    forall|s: Seq<u32>| #[trigger] l(s) ==> scan(false, Sc::Tag, s) == scan(false, Sc::Tag, v)
}

/// A part that leaves a tag as it is, emitting nothing, then one that scans as `v`.
proof fn lemma_as_v_cat(a: Lang, b: Lang, v: Seq<u32>)
    requires
        lcons(false, a, Sc::Tag, Sc::Tag),
        as_v(b, v),
    ensures
        as_v(cat(a, b), v),
{
    assert forall|s: Seq<u32>| #[trigger] cat(a, b)(s) implies scan(false, Sc::Tag, s) == scan(false, Sc::Tag, v) by {
        let i = choose|i: int| 0 <= i <= s.len() && a(s.subrange(0, i)) && b(s.subrange(i, s.len() as int));
        let s1 = s.subrange(0, i);
        let s2 = s.subrange(i, s.len() as int);
        assert(s =~= s1 + s2);
        lemma_scan_concat(false, Sc::Tag, s1, s2);
        assert(scan(false, Sc::Tag, s1) == (Sc::Tag, Seq::<RefT>::empty()));
        assert(Seq::<RefT>::empty() + scan(false, Sc::Tag, s2).1 =~= scan(false, Sc::Tag, s2).1);
    }
}

/// A literal of a string of `l`, when `l` leaves a tag as it is.
proof fn lemma_lcons_lit(l: Lang, a: Seq<u32>)
    requires
        lcons(false, l, Sc::Tag, Sc::Tag),
        l(a),
    ensures
        lcons(false, lit(a), Sc::Tag, Sc::Tag),
{
}

/// A definition with a default value `v` scans from a tag as `v` does.
pub proof fn lemma_valued_scan(a: Seq<u32>, ty: Seq<u32>, v: Seq<u32>, s: Seq<u32>)
    requires
        p_name_grammar()(a),
        p_att_type()(ty),
        att_def_valued(a, ty, v)(s),
    ensures
        scan(false, Sc::Tag, s) == scan(false, Sc::Tag, v),
{
    reveal_strlit("#FIXED");
    lemma_lcons_s(false);
    lemma_lcons_names(false);
    lemma_lcons_att_type(false);
    lemma_lcons_attlist_lits(false);
    lemma_lcons_lit(p_name_grammar(), a);
    lemma_lcons_lit(p_att_type(), ty);
    let fx = cat(lit(str("#FIXED")), p_s());
    lemma_lcons_cat(false, lit(str("#FIXED")), p_s(), Sc::Tag, Sc::Tag, Sc::Tag);
    lemma_lcons_opt(false, fx, Sc::Tag);
    assert(as_v(lit(v), v));
    lemma_as_v_cat(opt(fx), lit(v), v);
    lemma_as_v_cat(p_s(), cat(opt(fx), lit(v)), v);
    lemma_as_v_cat(lit(ty), cat(p_s(), cat(opt(fx), lit(v))), v);
    lemma_as_v_cat(p_s(), cat(lit(ty), cat(p_s(), cat(opt(fx), lit(v)))), v);
    lemma_as_v_cat(lit(a), cat(p_s(), cat(lit(ty), cat(p_s(), cat(opt(fx), lit(v))))), v);
    lemma_as_v_cat(p_s(), cat(lit(a), cat(p_s(), cat(lit(ty), cat(p_s(), cat(opt(fx), lit(v)))))), v);
}

/// An [53] `AttDef` leaves a tag as it is.
pub proof fn lemma_def_tag(s: Seq<u32>)
    requires
        p_att_def()(s),
    ensures
        scan(false, Sc::Tag, s).0 == Sc::Tag,
{
    lemma_tcons_att_def(false);
    lemma_tagree_att_def(false);
    let o = choose|o: Seq<RefT>| #[trigger] pruvo_xml_spec::expansion::att_def_t(
        pruvo_xml_spec::interp::refscan::np(),
        pruvo_xml_spec::interp::refscan::cleaf(false),
        pruvo_xml_spec::interp::refscan::eleaf(false, true),
    )(s, o);
}

/// White space leaves a tag as it is.
proof fn lemma_spaces_tag(t: Seq<u32>, i: int, j: int)
    requires
        longest_run(space(), t, i, j),
        0 <= i,
    ensures
        scan(false, Sc::Tag, t.subrange(i, j)) == (Sc::Tag, Seq::<RefT>::empty()),
{
    let s = t.subrange(i, j);
    assert forall|k: int| 0 <= k < s.len() implies tag_plain(#[trigger] s[k]) by {
        assert(space()(t[i + k]));
    }
    lemma_scan_tag_plain(false, s);
}

/// What the walk's declaration says, with each definition opaque.
pub proof fn lemma_decl_facts_pub(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
    ensures
        forall|q: int| 0 <= q < v.len() ==> def_ok(t, #[trigger] v[q]),
        forall|q: int| 0 <= q < v.len() ==> s <= (#[trigger] v[q]).start && v[q].end <= e,
{
    lemma_decl_facts(t, s, e, en0, en1, c, v);
}

/// What the walk's declaration says, with each definition opaque (all of it).
pub proof fn lemma_decl_facts_all(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
    ensures
        0 <= s && s + 9 < en0 < en1 <= c <= e <= t.len(),
        forall|q: int| 0 <= q < v.len() ==> def_ok(t, #[trigger] v[q]),
        forall|q: int| 0 <= q < v.len() ==> en1 <= (#[trigger] v[q]).start && v[q].end <= c,
        v.len() > 0 ==> v[0].start == en1,
        forall|q: int| 0 <= q < v.len() - 1 ==> #[trigger] v[q].end == v[q + 1].start,
{
    lemma_decl_facts(t, s, e, en0, en1, c, v);
}

/// What the walk's declaration says, with each definition opaque.
proof fn lemma_decl_facts(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
    ensures
        0 <= s && s + 9 < en0 < en1 <= c <= e <= t.len(),
        t.subrange(s, s + 9) == str("<!ATTLIST"),
        longest_run(space(), t, s + 9, en0),
        p_name_grammar()(t.subrange(en0, en1)),
        forall|q: int| 0 <= q < v.len() ==> def_ok(t, #[trigger] v[q]),
        forall|q: int| 0 <= q < v.len() ==> en1 <= (#[trigger] v[q]).start && v[q].end <= c,
        v.len() > 0 ==> v[0].start == en1,
        forall|q: int| 0 <= q < v.len() - 1 ==> #[trigger] v[q].end == v[q + 1].start,
{
    hide(def_ok);
}

/// The scan of a declaration from a tag reaches its definitions in a tag, and leaves each in one.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_defs_tag(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, q: int)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
        0 <= q <= v.len(),
    ensures
        scan(false, Sc::Tag, t.subrange(s, if q == 0 { en1 } else { v[q - 1].end as int })).0 == Sc::Tag,
    decreases q,
{
    hide(decl_ok);
    hide(def_ok);
    hide(p_name_grammar);
    lemma_decl_facts(t, s, e, en0, en1, c, v);
    if q == 0 {
        reveal_strlit("<!ATTLIST");
        lemma_lcons_attlist_lits(false);
        lemma_lcons_names(false);
        let a = t.subrange(s, s + 9);
        let b = t.subrange(s + 9, en0);
        let n = t.subrange(en0, en1);
        assert(t.subrange(s, en1) =~= a + b + n);
        assert(lit(str("<!ATTLIST"))(a));
        lemma_spaces_tag(t, s + 9, en0);
        lemma_scan_concat(false, Sc::Tag, a, b);
        lemma_scan_concat(false, Sc::Tag, a + b, n);
    } else {
        lemma_defs_tag(t, s, e, en0, en1, c, v, q - 1);
        let p = if q - 1 == 0 { en1 } else { v[q - 2].end as int };
        let x = v[q - 1];
        assert(def_ok(t, x));
        assert(x.start == p) by {
            if q - 1 > 0 {
                assert(v[q - 2].end == v[q - 1].start);
            }
        }
        assert(p_att_def()(t.subrange(x.start as int, x.end as int)) && x.end <= t.len()) by {
            reveal(def_ok);
        }
        assert(p >= en1) by {
            if q - 1 > 0 {
                assert(def_ok(t, v[q - 2]));
                reveal(def_ok);
            }
        }
        assert(x.start < x.end <= t.len()) by {
            reveal(def_ok);
        }
        let a = t.subrange(s, p);
        let d = t.subrange(p, x.end as int);
        assert(t.subrange(s, x.end as int) =~= a + d);
        lemma_def_tag(d);
        lemma_scan_concat(false, Sc::Tag, a, d);
    }
}

/// A definition with a default value scans from a tag as its value does.
pub proof fn lemma_def_value_scan(t: Seq<u32>, x: ADef, vs: int)
    requires
        def_ok(t, x),
        val_at(t, x, vs),
    ensures
        scan(false, Sc::Tag, t.subrange(x.start as int, x.end as int)) == scan(false, Sc::Tag, t.subrange(vs, x.end as int)),
{
    let (vs2, ty) = crate::attdefs::lemma_val_exists(t, x);
    assert(x.ns < x.ne <= x.end <= t.len() && p_name_grammar()(t.subrange(x.ns as int, x.ne as int))) by {
        reveal(def_ok);
    }
    crate::attdefs::lemma_val_unique(t, x, vs, vs2);
    lemma_valued_scan(t.subrange(x.ns as int, x.ne as int), ty, t.subrange(vs, x.end as int), t.subrange(x.start as int, x.end as int));
}

/// **The references of a definition's default value are a run of its declaration's.**
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_value_refs_in(t: Seq<u32>, s: int, e: int, en0: int, en1: int, c: int, v: Seq<ADef>, q: int, vs: int)
    requires
        decl_ok(t, s, e, en0, en1, c, v),
        0 <= q < v.len(),
        val_at(t, v[q], vs),
    ensures
        exists|a: Seq<RefT>, b: Seq<RefT>|
            scan(false, Sc::Tag, t.subrange(s, e)).1 == a + scan(false, Sc::Tag, t.subrange(vs, v[q].end as int)).1 + b,
{
    hide(decl_ok);
    hide(def_ok);
    hide(p_name_grammar);
    hide(p_att_type);
    hide(att_def_valued);
    hide(scan);
    lemma_decl_facts(t, s, e, en0, en1, c, v);
    let x = v[q];
    lemma_defs_tag(t, s, e, en0, en1, c, v, q);
    let p = if q == 0 { en1 } else { v[q - 1].end as int };
    assert(x.start == p) by {
        if q > 0 {
            assert(v[q - 1].end == v[q].start);
        }
    }
    assert(def_ok(t, x));
    let (vs2, ty) = crate::attdefs::lemma_val_exists(t, x);
    assert(x.ns < x.ne <= x.end <= t.len() && p_name_grammar()(t.subrange(x.ns as int, x.ne as int))) by {
        reveal(def_ok);
    }
    crate::attdefs::lemma_val_unique(t, x, vs, vs2);
    let val = t.subrange(vs, x.end as int);
    let dd = t.subrange(p, x.end as int);
    lemma_valued_scan(t.subrange(x.ns as int, x.ne as int), ty, val, dd);
    let pre = t.subrange(s, p);
    let post = t.subrange(x.end as int, e);
    assert(x.end <= c <= e) by {
        assert(v[q].end <= c);
    }
    assert(t.subrange(s, e) =~= pre + dd + post);
    lemma_scan_concat(false, Sc::Tag, pre, dd);
    lemma_scan_concat(false, Sc::Tag, pre + dd, post);
    let a = scan(false, Sc::Tag, pre).1;
    let b = scan(false, scan(false, Sc::Tag, pre + dd).0, post).1;
    assert(scan(false, Sc::Tag, t.subrange(s, e)).1 == a + scan(false, Sc::Tag, val).1 + b);
}

} // verus!
