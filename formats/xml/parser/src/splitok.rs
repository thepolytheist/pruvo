//! The spec's constraints at the document's one split, in the parser's terms (decision 0018, step
//! 5): the references reached from a list of roots (`interp::refgraph::from_roots`) are the
//! parser's (`docroots::root_reach`), and the constraint at each of them (`node_ok`) is the
//! parser's predicate for it.

#[cfg(verus_only)]
use crate::declchecks::declared_all;
#[cfg(verus_only)]
use crate::dfltall::{root_ok, roots_ok};
#[cfg(verus_only)]
use crate::dfltdecl::{atts_ok, decl_ok};
#[cfg(verus_only)]
use crate::docroots::root_reach;
#[cfg(verus_only)]
use crate::namechecks::none_bound;
#[cfg(verus_only)]
use crate::norec::norec_all;
#[cfg(verus_only)]
use crate::rtchecks::{all_ok, text_ok};
#[cfg(verus_only)]
use crate::toproots::tops;
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{declared_names, external_def, prolog_declaring, unparsed_def};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    attlist_default_refs, doc_split_raw, element_char_refs, element_refs, int_subset_legal_chars,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::{
    constraint, gdef, gtext, lemma_constraint_x, x_dflt_ok, x_elem_legal, x_legal_values, x_ok,
    x_refs_ok,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::cs_legal;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::{from_roots, node_ok, split_ok, split_ok_where};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{DefaultRoot, doc_standalone, dtd_roots, dtd_text};
use vstd::prelude::*;

verus! {

/// The parser's form of the constraint `w` on the references reached from `ns` over the DTD as
/// read `o`: No Recursion (0), the four checks on replacement texts (1 to 4, `all_ok`), Parsed
/// Entity (6) and No External Entity References (7). Entity Declared (5) is read over the
/// subset's own declarations instead. Defined for `w` in 0 to 4, 6 and 7; 5 is not an input.
pub open spec fn parser_ok(w: int, o: Seq<u32>, ns: Seq<RefT>) -> bool {
    if w == 0 {
        norec_all(o, ns)
    } else if 1 <= w <= 4 {
        all_ok(w - 1, o, ns)
    } else if w == 6 {
        none_bound(o, ns, unparsed_def(), false)
    } else {
        none_bound(o, ns, external_def(), true)
    }
}

/// The references reached from the roots are the same in both.
pub proof fn lemma_from_roots(o: Seq<u32>, ns: Seq<RefT>)
    ensures
        forall|a: bool, n: Seq<u32>| #[trigger] from_roots(o, ns, a, n) == root_reach(o, ns, a, n),
{
    assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(o, ns, a, n) == root_reach(o, ns, a, n) by {
        if from_roots(o, ns, a, n) {
            let k = choose|k: int| 0 <= k < ns.len() && (ns[k] == (a, n) || exists|kk: nat| #[trigger] pruvo_xml_spec::expansion::ref_path(o, ns[k].0, ns[k].1, a, n, kk));
            assert(ns[k] == (a, n) || exists|kk: nat| pruvo_xml_spec::expansion::ref_path(o, ns[k].0, ns[k].1, a, n, kk));
        }
        if root_reach(o, ns, a, n) {
            let k = choose|k: int| 0 <= k < ns.len() && (#[trigger] ns[k] == (a, n) || exists|kk: nat| pruvo_xml_spec::expansion::ref_path(o, ns[k].0, ns[k].1, a, n, kk));
            if ns[k] != (a, n) {
                let kk = choose|kk: nat| pruvo_xml_spec::expansion::ref_path(o, ns[k].0, ns[k].1, a, n, kk);
                assert(pruvo_xml_spec::expansion::ref_path(o, ns[k].0, ns[k].1, a, n, kk));
            }
        }
    }
}

/// **The spec's constraint `w` at the split is the parser's**, for every constraint but Entity
/// Declared: `split_ok(w, o, y, ns)` (`y`, the declarations' source, matters only to Entity
/// Declared) is `parser_ok(w, o, ns)`.
pub proof fn lemma_split_ok(w: int, o: Seq<u32>, y: Seq<u32>, ns: Seq<RefT>)
    requires
        0 <= w < 8,
        w != 5,
    ensures
        split_ok(w, o, y, ns) == parser_ok(w, o, ns),
{
    lemma_from_roots(o, ns);
    if w == 0 {
        assert(split_ok(w, o, y, ns) == norec_all(o, ns)) by {
            if split_ok(w, o, y, ns) {
                assert forall|a: bool, n: Seq<u32>, b: bool, k: nat| #[trigger] root_reach(o, ns, a, n) implies !#[trigger] pruvo_xml_spec::expansion::ref_path(o, a, n, b, n, k) by {
                    assert(from_roots(o, ns, a, n));
                    assert(node_ok(w, o, y, a, n));
                }
            }
            if norec_all(o, ns) {
                assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(o, ns, a, n) implies node_ok(w, o, y, a, n) by {
                    assert(root_reach(o, ns, a, n));
                }
            }
        }
    } else if 1 <= w <= 4 {
        let c = w - 1;
        assert(split_ok(w, o, y, ns) == all_ok(c, o, ns)) by {
            assert forall|a: bool, n: Seq<u32>| node_ok(w, o, y, a, n) == #[trigger] text_ok(c, o, a, n) by {
            }
            if split_ok(w, o, y, ns) {
                assert forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) implies text_ok(c, o, a, n) by {
                    assert(from_roots(o, ns, a, n));
                }
            }
            if all_ok(c, o, ns) {
                assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(o, ns, a, n) implies node_ok(w, o, y, a, n) by {
                    assert(root_reach(o, ns, a, n));
                    assert(text_ok(c, o, a, n));
                }
            }
        }
    } else {
        let def = if w == 6 { unparsed_def() } else { external_def() };
        let ao = w == 7;
        assert(split_ok(w, o, y, ns) == none_bound(o, ns, def, ao)) by {
            if split_ok(w, o, y, ns) {
                assert forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) && (a || !ao) implies !pruvo_xml_spec::entities::ge_binds(o, n, def) by {
                    assert(from_roots(o, ns, a, n));
                    assert(node_ok(w, o, y, a, n));
                }
            }
            if none_bound(o, ns, def, ao) {
                assert forall|a: bool, n: Seq<u32>| #[trigger] from_roots(o, ns, a, n) implies node_ok(w, o, y, a, n) by {
                    assert(root_reach(o, ns, a, n));
                }
            }
        }
    }
}


/// `dfltall`'s number for the spec's constraint `w`: the four text checks keep their order, then
/// Parsed Entity (4), No External Entity References (5) and No Recursion (6). Defined for `w` in 0
/// to 4, 6 and 7; 5 is not an input.
pub open spec fn dflt_c(w: int) -> int {
    if w == 0 {
        6
    } else if 1 <= w <= 4 {
        w - 1
    } else if w == 6 {
        4
    } else {
        5
    }
}

/// `root_ok` is `parser_ok` under that numbering.
pub proof fn lemma_root_ok(w: int, y: Seq<u32>, ns: Seq<RefT>)
    requires
        0 <= w < 8,
        w != 5,
    ensures
        root_ok(dflt_c(w), y, ns) == parser_ok(w, y, ns),
{
}

/// Every root among the first `m` passes `c` exactly when each one's references do.
proof fn lemma_roots_ok_iff(c: int, rs: Seq<DefaultRoot>, m: int)
    requires
        0 <= m <= rs.len(),
    ensures
        roots_ok(c, rs, m) == forall|k: int, ns: Seq<RefT>| 0 <= k < m && #[trigger] attlist_default_refs()(rs[k].3, ns) ==> root_ok(c, rs[k].0, ns),
    decreases m,
{
    if m > 0 {
        lemma_roots_ok_iff(c, rs, m - 1);
    }
}

/// **The spec's constraint `w` on the default values, at the document's one split, is
/// `dfltall`'s** (`roots_ok` over every root of the DTD as read), for every constraint but Entity
/// Declared.
pub proof fn lemma_dflt_x(w: int, s: Seq<u32>, x: Seq<u32>, i: int, j: int)
    requires
        0 <= w < 8,
        w != 5,
        doc_split_raw(s, x, i, j),
        p_element()(s.subrange(i, j)),
    ensures
        x_dflt_ok(w, s, x) == roots_ok(dflt_c(w), dtd_roots(doc_standalone(s), x), dtd_roots(doc_standalone(s), x).len() as int),
{
    reveal(x_dflt_ok);
    let rs = dtd_roots(doc_standalone(s), x);
    let c = dflt_c(w);
    lemma_roots_ok_iff(c, rs, rs.len() as int);
    assert forall|k: int, ns: Seq<RefT>| 0 <= k < rs.len() && #[trigger] attlist_default_refs()(rs[k].3, ns) implies (split_ok_where(
        w,
        gdef(w, rs[k]),
        gdef(w, rs[k]),
        ns,
        false,
    ) == root_ok(c, rs[k].0, ns)) by {
        lemma_split_ok(w, rs[k].0, rs[k].0, ns);
        lemma_root_ok(w, rs[k].0, ns);
    }
    if x_dflt_ok(w, s, x) {
        assert forall|k: int, ns: Seq<RefT>| 0 <= k < rs.len() && #[trigger] attlist_default_refs()(rs[k].3, ns) implies root_ok(c, rs[k].0, ns) by {
            lemma_split_ok(w, rs[k].0, rs[k].0, ns);
            lemma_root_ok(w, rs[k].0, ns);
            assert(split_ok_where(w, gdef(w, rs[k]), gdef(w, rs[k]), ns, pruvo_xml_spec::entities::prolog_declaring(x)(s.subrange(0, i)) && rs[k].2));
        }
    }
    if roots_ok(c, rs, rs.len() as int) {
        assert forall|i2: int, j2: int, k: int, ns: Seq<RefT>|
            #[trigger] doc_split_raw(s, x, i2, j2) && p_element()(s.subrange(i2, j2)) && 0 <= k < rs.len() && #[trigger] attlist_default_refs()(rs[k].3, ns)
            implies split_ok_where(w, gdef(w, rs[k]), gdef(w, rs[k]), ns, pruvo_xml_spec::entities::prolog_declaring(x)(s.subrange(0, i2)) && rs[k].2) by {
            lemma_split_ok(w, rs[k].0, rs[k].0, ns);
            lemma_root_ok(w, rs[k].0, ns);
        }
    }
}


/// **The spec's constraint `w` on the document element's references, at the document's one
/// split, is the parser's** over the DTD as read, for every constraint but Entity Declared.
#[verifier::spinoff_prover]
pub proof fn lemma_refs_x(w: int, s: Seq<u32>, x: Seq<u32>, i: int, j: int, ns: Seq<RefT>)
    requires
        0 <= w < 8,
        w != 5,
        doc_split_raw(s, x, i, j),
        element_refs()(s.subrange(i, j), ns),
    ensures
        x_refs_ok(w, s, x) == parser_ok(w, dtd_text(s, x), ns),
{
    hide(dtd_text);
    hide(split_ok);
    reveal(x_refs_ok);
    let o = dtd_text(s, x);
    assert(gtext(w, s, x) == o);
    pruvo_xml_spec::interp::refscan::lemma_element_refs_iff(s.subrange(i, j));
    lemma_split_ok(w, o, x, ns);
    if x_refs_ok(w, s, x) {
        assert(split_ok_where(w, gtext(w, s, x), x, ns, pruvo_xml_spec::entities::prolog_declaring(x)(s.subrange(0, i))));
    }
    if parser_ok(w, o, ns) {
        assert forall|i2: int, j2: int, ns2: Seq<RefT>|
            #[trigger] doc_split_raw(s, x, i2, j2) && #[trigger] element_refs()(s.subrange(i2, j2), ns2) implies split_ok_where(
            w,
            gtext(w, s, x),
            x,
            ns2,
            pruvo_xml_spec::entities::prolog_declaring(x)(s.subrange(0, i2)),
        ) by {
            pruvo_xml_spec::interp::refscan::lemma_element_refs_iff(s.subrange(i2, j2));
            pruvo_xml_spec::interp::split::lemma_doc_split_unique(s, x, i, j, x, i2, j2);
            crate::docroots::lemma_element_refs_unique(s.subrange(i, j), ns, ns2);
        }
    }
}


/// Entity Declared (5) at the references reached from `ns` over `y` is `declchecks`'
/// `declared_all`.
pub proof fn lemma_split_ok5(y: Seq<u32>, ns: Seq<RefT>)
    ensures
        split_ok(5, y, y, ns) == declared_all(y, ns),
{
    lemma_from_roots(y, ns);
    if split_ok(5, y, y, ns) {
        assert forall|a: bool, m: Seq<u32>| #[trigger] root_reach(y, ns, a, m) implies declared_names(y)(m) by {
            assert(from_roots(y, ns, a, m));
            assert(node_ok(5, y, y, a, m));
        }
    }
    if declared_all(y, ns) {
        assert forall|a: bool, m: Seq<u32>| #[trigger] from_roots(y, ns, a, m) implies node_ok(5, y, y, a, m) by {
            assert(root_reach(y, ns, a, m));
        }
    }
}

/// **Entity Declared on the document element's references, at the document's one split**: where
/// it applies (`prolog_declaring`), every reference reached over the subset's own declarations is
/// declared there (`declared_all`).
#[verifier::spinoff_prover]
pub proof fn lemma_refs_x5(s: Seq<u32>, x: Seq<u32>, i: int, j: int, ns: Seq<RefT>)
    requires
        doc_split_raw(s, x, i, j),
        element_refs()(s.subrange(i, j), ns),
    ensures
        x_refs_ok(5, s, x) == (prolog_declaring(x)(s.subrange(0, i)) ==> declared_all(x, ns)),
{
    hide(split_ok);
    reveal(x_refs_ok);
    assert(gtext(5, s, x) == x);
    pruvo_xml_spec::interp::refscan::lemma_element_refs_iff(s.subrange(i, j));
    lemma_split_ok5(x, ns);
    if x_refs_ok(5, s, x) {
        assert(split_ok_where(5, gtext(5, s, x), x, ns, prolog_declaring(x)(s.subrange(0, i))));
    }
    if prolog_declaring(x)(s.subrange(0, i)) ==> declared_all(x, ns) {
        assert forall|i2: int, j2: int, ns2: Seq<RefT>|
            #[trigger] doc_split_raw(s, x, i2, j2) && #[trigger] element_refs()(s.subrange(i2, j2), ns2) implies split_ok_where(
            5,
            gtext(5, s, x),
            x,
            ns2,
            prolog_declaring(x)(s.subrange(0, i2)),
        ) by {
            pruvo_xml_spec::interp::refscan::lemma_element_refs_iff(s.subrange(i2, j2));
            pruvo_xml_spec::interp::split::lemma_doc_split_unique(s, x, i, j, x, i2, j2);
            crate::docroots::lemma_element_refs_unique(s.subrange(i, j), ns, ns2);
        }
    }
}

/// The roots of `rs` in the subset itself all pass Entity Declared exactly when every root
/// does where it applies.
proof fn lemma_tops_ok(rs: Seq<DefaultRoot>)
    ensures
        atts_ok(tops(rs)) == forall|k: int, ns: Seq<RefT>|
            0 <= k < rs.len() && rs[k].2 && #[trigger] attlist_default_refs()(rs[k].3, ns) ==> split_ok(5, rs[k].1, rs[k].1, ns),
    decreases rs.len(),
{
    let rest = rs.subrange(1, rs.len() as int);
    if rs.len() > 0 {
        lemma_tops_ok(rest);
        let r = rs[0];
        let hd: Seq<(Seq<u32>, Seq<u32>)> = if r.2 { seq![(r.1, r.3)] } else { Seq::empty() };
        assert(tops(rs) == hd + tops(rest));
        assert forall|ns: Seq<RefT>| attlist_default_refs()(r.3, ns) implies (split_ok(5, r.1, r.1, ns) == declared_all(r.1, ns)) by {
            lemma_split_ok5(r.1, ns);
        }
        let all = forall|k: int, ns: Seq<RefT>|
            0 <= k < rs.len() && rs[k].2 && #[trigger] attlist_default_refs()(rs[k].3, ns) ==> split_ok(5, rs[k].1, rs[k].1, ns);
        if atts_ok(tops(rs)) {
            assert forall|k: int, ns: Seq<RefT>| 0 <= k < rs.len() && rs[k].2 && #[trigger] attlist_default_refs()(rs[k].3, ns) implies split_ok(5, rs[k].1, rs[k].1, ns) by {
                lemma_split_ok5(rs[k].1, ns);
                if k == 0 {
                    assert(hd.len() == 1);
                    assert(tops(rs)[0] == (r.1, r.3));
                    assert(decl_ok(tops(rs)[0].0, tops(rs)[0].1));
                    assert(decl_ok(r.1, r.3));
                    assert(declared_all(r.1, ns));
                } else {
                    assert(rest[k - 1] == rs[k]);
                    assert forall|q: int| 0 <= q < tops(rest).len() implies decl_ok(#[trigger] tops(rest)[q].0, tops(rest)[q].1) by {
                        assert(tops(rs)[hd.len() + q] == tops(rest)[q]);
                    }
                }
            }
        }
        if all {
            assert forall|q: int| 0 <= q < tops(rs).len() implies decl_ok(#[trigger] tops(rs)[q].0, tops(rs)[q].1) by {
                if q < hd.len() {
                    assert(tops(rs)[q] == (r.1, r.3));
                    assert forall|ns: Seq<RefT>, a: bool, m: Seq<u32>| attlist_default_refs()(r.3, ns) && #[trigger] root_reach(r.1, ns, a, m) implies declared_names(r.1)(m) by {
                        lemma_split_ok5(r.1, ns);
                    }
                } else {
                    assert(tops(rs)[q] == tops(rest)[q - hd.len()]);
                    assert forall|k: int, ns: Seq<RefT>| 0 <= k < rest.len() && rest[k].2 && #[trigger] attlist_default_refs()(rest[k].3, ns) implies split_ok(5, rest[k].1, rest[k].1, ns) by {
                        assert(rest[k] == rs[k + 1]);
                    }
                }
            }
        }
    } else {
        assert(tops(rs).len() == 0);
    }
}

/// **Entity Declared on the default values, at the document's one split**: where it applies, the
/// roots in the subset itself pass it (`atts_ok` of `tops`).
#[verifier::spinoff_prover]
pub proof fn lemma_dflt_x5(s: Seq<u32>, x: Seq<u32>, i: int, j: int)
    requires
        doc_split_raw(s, x, i, j),
        p_element()(s.subrange(i, j)),
    ensures
        x_dflt_ok(5, s, x) == (prolog_declaring(x)(s.subrange(0, i)) ==> atts_ok(tops(dtd_roots(doc_standalone(s), x)))),
{
    hide(split_ok);
    reveal(x_dflt_ok);
    let rs = dtd_roots(doc_standalone(s), x);
    let wd = prolog_declaring(x)(s.subrange(0, i));
    lemma_tops_ok(rs);
    if x_dflt_ok(5, s, x) && wd {
        assert forall|k: int, ns: Seq<RefT>| 0 <= k < rs.len() && rs[k].2 && #[trigger] attlist_default_refs()(rs[k].3, ns) implies split_ok(5, rs[k].1, rs[k].1, ns) by {
            assert(split_ok_where(5, gdef(5, rs[k]), gdef(5, rs[k]), ns, wd && rs[k].2));
        }
    }
    if wd ==> atts_ok(tops(rs)) {
        assert forall|i2: int, j2: int, k: int, ns: Seq<RefT>|
            #[trigger] doc_split_raw(s, x, i2, j2) && p_element()(s.subrange(i2, j2)) && 0 <= k < rs.len() && #[trigger] attlist_default_refs()(rs[k].3, ns)
            implies split_ok_where(5, gdef(5, rs[k]), gdef(5, rs[k]), ns, prolog_declaring(x)(s.subrange(0, i2)) && rs[k].2) by {
            pruvo_xml_spec::interp::split::lemma_doc_split_unique(s, x, i, j, x, i2, j2);
        }
    }
}


/// **Legal Character's own parts at the document's one split**: the internal subset as written
/// and as read are `int_subset_legal_chars`, and the document element's character references
/// are legal.
pub proof fn lemma_legal_x(s: Seq<u32>, x: Seq<u32>, i: int, j: int)
    requires
        doc_split_raw(s, x, i, j),
        p_element()(s.subrange(i, j)),
    ensures
        x_legal_values(s, x) == (int_subset_legal_chars()(x) && int_subset_legal_chars()(dtd_text(s, x))),
        x_elem_legal(s, x) == forall|cs: Seq<RefT>| #[trigger] element_char_refs()(s.subrange(i, j), cs) ==> cs_legal(cs),
{
    assert forall|i2: int, j2: int| #[trigger] doc_split_raw(s, x, i2, j2) && p_element()(s.subrange(i2, j2)) implies i2 == i && j2 == j by {
        pruvo_xml_spec::interp::split::lemma_doc_split_unique(s, x, i, j, x, i2, j2);
    }
    if forall|cs: Seq<RefT>| #[trigger] element_char_refs()(s.subrange(i, j), cs) ==> cs_legal(cs) {
        assert forall|i2: int, j2: int, cs: Seq<RefT>| #[trigger] doc_split_raw(s, x, i2, j2) && #[trigger] element_char_refs()(s.subrange(i2, j2), cs) implies cs_legal(cs) by {
            pruvo_xml_spec::interp::refscan::lemma_char_refs_scan();
            pruvo_xml_spec::interp::split::lemma_doc_split_unique(s, x, i, j, x, i2, j2);
        }
    }
}

/// **At the document's one split, each constraint is the subset's**: `constraint(w)(s)` is
/// `x_ok(w, s, x)` for the internal subset `x` of that split, since no other subset has a split.
#[verifier::spinoff_prover]
pub proof fn lemma_constraint_at(w: int, s: Seq<u32>, x: Seq<u32>, i: int, j: int)
    requires
        0 <= w < 10,
        doc_split_raw(s, x, i, j),
        p_element()(s.subrange(i, j)),
    ensures
        constraint(w)(s) == x_ok(w, s, x),
{
    lemma_constraint_x(w, s);
    assert forall|x2: Seq<u32>| #[trigger] x_ok(w, s, x2) || x2 == x by {
        if x2 != x {
            reveal(x_ok);
            reveal(x_refs_ok);
            reveal(x_dflt_ok);
            assert forall|i2: int, j2: int| #![trigger doc_split_raw(s, x2, i2, j2)] !(doc_split_raw(s, x2, i2, j2) && p_element()(s.subrange(i2, j2))) by {
                if doc_split_raw(s, x2, i2, j2) && p_element()(s.subrange(i2, j2)) {
                    pruvo_xml_spec::interp::split::lemma_doc_split_unique(s, x, i, j, x2, i2, j2);
                }
            }
            assert forall|i2: int, j2: int, ns: Seq<RefT>| #![trigger doc_split_raw(s, x2, i2, j2), element_refs()(s.subrange(i2, j2), ns)] !(doc_split_raw(s, x2, i2, j2) && element_refs()(s.subrange(i2, j2), ns)) by {
                if doc_split_raw(s, x2, i2, j2) && element_refs()(s.subrange(i2, j2), ns) {
                    pruvo_xml_spec::interp::refscan::lemma_element_refs_iff(s.subrange(i2, j2));
                    pruvo_xml_spec::interp::split::lemma_doc_split_unique(s, x, i, j, x2, i2, j2);
                }
            }
            assert forall|i2: int, j2: int, cs: Seq<RefT>| #![trigger doc_split_raw(s, x2, i2, j2), element_char_refs()(s.subrange(i2, j2), cs)] !(doc_split_raw(s, x2, i2, j2) && element_char_refs()(s.subrange(i2, j2), cs)) by {
                if doc_split_raw(s, x2, i2, j2) && element_char_refs()(s.subrange(i2, j2), cs) {
                    pruvo_xml_spec::interp::refscan::lemma_char_refs_scan();
                    pruvo_xml_spec::interp::split::lemma_doc_split_unique(s, x, i, j, x2, i2, j2);
                }
            }
        }
    }
}


/// **The constraint `w` at the document's one split, in the parser's terms**: for the internal
/// subset `x` of the split, the document element `s[i..j]` with references `ns`, and the DTD as
/// read `dtd_text(s, x)` with its default roots. Defined for `w` in 0 to 7 (the DTD-reading
/// failures, 8 and 9, are decided elsewhere), and equal to `constraint(w)` only under the split
/// and reference preconditions of `lemma_parts_ok`.
pub open spec fn parts_ok(w: int, s: Seq<u32>, x: Seq<u32>, i: int, j: int, ns: Seq<RefT>) -> bool {
    let o = dtd_text(s, x);
    let rs = dtd_roots(doc_standalone(s), x);
    let wd = prolog_declaring(x)(s.subrange(0, i));
    if w == 5 {
        (wd ==> declared_all(x, ns)) && (wd ==> atts_ok(tops(rs)))
    } else if w == 1 {
        &&& int_subset_legal_chars()(x)
        &&& int_subset_legal_chars()(o)
        &&& forall|cs: Seq<RefT>| #[trigger] element_char_refs()(s.subrange(i, j), cs) ==> cs_legal(cs)
        &&& parser_ok(1, o, ns)
        &&& roots_ok(dflt_c(1), rs, rs.len() as int)
    } else {
        parser_ok(w, o, ns) && roots_ok(dflt_c(w), rs, rs.len() as int)
    }
}

/// **Each of the eight constraints, at the document's one split, is `parts_ok`.**
#[verifier::spinoff_prover]
pub proof fn lemma_parts_ok(w: int, s: Seq<u32>, x: Seq<u32>, i: int, j: int, ns: Seq<RefT>)
    requires
        0 <= w < 8,
        doc_split_raw(s, x, i, j),
        element_refs()(s.subrange(i, j), ns),
    ensures
        constraint(w)(s) == parts_ok(w, s, x, i, j, ns),
{
    hide(x_legal_values);
    hide(x_elem_legal);
    hide(parser_ok);
    hide(roots_ok);
    pruvo_xml_spec::interp::refscan::lemma_element_refs_iff(s.subrange(i, j));
    lemma_constraint_at(w, s, x, i, j);
    reveal(x_ok);
    if w == 5 {
        lemma_refs_x5(s, x, i, j, ns);
        lemma_dflt_x5(s, x, i, j);
    } else {
        lemma_refs_x(w, s, x, i, j, ns);
        lemma_dflt_x(w, s, x, i, j);
        if w == 1 {
            lemma_legal_x(s, x, i, j);
        }
    }
}

} // verus!
