//! Proofs toward theorem T4a (`expansion::t4a_statement`, decision 0006): the parts that follow
//! from `spec_expansion_result` itself, the length bound of every expansion, and the existence
//! of an expansion.

#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::document::p_document;
#[cfg(verus_only)]
use crate::dtd::{p_doctypedecl, p_int_subset};
#[cfg(verus_only)]
use crate::element::p_element;
#[cfg(verus_only)]
use crate::entities::{
    doctypedecl_with, empty_when_empty, entity_def_and, exactly, ge_decl_def, ge_declared_in,
    int_subset_without_ge, predefined_entity, prolog_with, subset_part,
};
#[cfg(verus_only)]
use crate::expansion::*;
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::entities::{all_ok, doc_event, lemma_no_event};
#[cfg(verus_only)]
use crate::interp::grammar::lemma_cat_lit_left;
#[cfg(verus_only)]
use crate::interp::params::{
    lemma_dtd_read_b_budget, lemma_dtd_read_b_within, lemma_dtd_roots_attlist,
};
#[cfg(verus_only)]
use crate::interp::refscan::{
    Sc, lemma_attlist_default_refs_scan, lemma_content_refs_iff, lemma_element_refs_iff, scan,
};
#[cfg(verus_only)]
use crate::interp::simtrace::*;
#[cfg(verus_only)]
use crate::model::Limit;
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::params::{ReadB, doc_standalone, dtd_read_b, dtd_roots, dtd_text};
#[cfg(verus_only)]
use crate::prolog::{p_misc, p_prolog, p_xml_decl};
#[cfg(verus_only)]
use crate::references::{p_char_ref, p_entity_ref};
#[cfg(verus_only)]
use crate::rules::Rule;
#[cfg(verus_only)]
use crate::traced::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

verus! {

/// The outcome is within budget only when every reading of the DTD succeeds and no limit is
/// exceeded.
pub proof fn lemma_within_not_exceeds(s: Seq<u32>, b: Budget)
    requires
        spec_expansion_result(s, b) == ExpansionResult::WithinBudget,
    ensures
        p_doc_ok(s),
        all_ok(s, b),
        !exceeds(s, b, Limit::EntityExpansionDepth),
        !exceeds(s, b, Limit::EntityExpansionCount),
        !exceeds(s, b, Limit::EntityExpansionSize),
{
    hide(dtd_fails);
    hide(dtd_limit);
    hide(exceeds);
    hide(wfc_no_recursion);
    hide(entities_legal_characters);
    hide(entities_content);
    hide(entities_att_no_lt);
    hide(entities_att_text);
    hide(entities_declared);
    hide(entities_parsed);
    hide(entities_att_no_external);
    hide(p_document);
    assert(!doc_event(s, b, 0) && !doc_event(s, b, 1) && !doc_event(s, b, 2));
    assert(!doc_event(s, b, 3) && !doc_event(s, b, 4) && !doc_event(s, b, 5));
    assert(forall|k: int| 0 <= k < 6 ==> !#[trigger] doc_event(s, b, k));
    lemma_no_event(s, b);
}

/// The five constraints and [1] `document`, as `spec_expansion_result` checks them first.
pub open spec fn p_doc_ok(s: Seq<u32>) -> bool {
    &&& crate::document::p_document()(s)
    &&& wfc_no_recursion()(s)
    &&& entities_legal_characters()(s)
    &&& entities_content()(s)
    &&& entities_att_no_lt()(s)
    &&& entities_att_text()(s)
}

/// **T4a, part 1 (measures)**: within budget, every measure of the document is within it.
pub proof fn lemma_t4a_measures(s: Seq<u32>, b: Budget, m: (nat, nat, nat))
    requires
        spec_expansion_result(s, b) == ExpansionResult::WithinBudget,
        doc_measures(s, m),
    ensures
        m.0 <= b.max_depth as nat && m.1 <= b.max_count as nat && m.2 <= b.max_size as nat,
{
    // The outcome and the measures are not unfolded here: only `lemma_within_not_exceeds` needs
    // them.
    hide(spec_expansion_result);
    hide(doc_measures);
    lemma_within_not_exceeds(s, b);
    assert(!over(Limit::EntityExpansionDepth, m, b));
    assert(!over(Limit::EntityExpansionCount, m, b));
    assert(!over(Limit::EntityExpansionSize, m, b));
}

/// **T4a, part 2 (without the expansion)**: over a limit only when the reading of the DTD
/// exceeded it first, or when the document is well-formed by every constraint and its measure
/// for that limit exceeds the budget.
pub proof fn lemma_t4a_limit(s: Seq<u32>, b: Budget, l: Limit)
    requires
        spec_expansion_result(s, b) == ExpansionResult::ResourceLimit(l),
    ensures
        dtd_limit(s, b, l) || (p_doc_ok(s) && exceeds(s, b, l)),
{
    hide(dtd_fails);
    hide(dtd_limit);
    hide(exceeds);
    hide(wfc_no_recursion);
    hide(entities_legal_characters);
    hide(entities_content);
    hide(entities_att_no_lt);
    hide(entities_att_text);
    hide(entities_declared);
    hide(entities_parsed);
    hide(entities_att_no_external);
    hide(p_document);
}

/// **T4a, part 3**: a larger budget keeps a document within budget.
pub proof fn lemma_t4a_monotone(s: Seq<u32>, b: Budget, b2: Budget)
    requires
        spec_expansion_result(s, b) == ExpansionResult::WithinBudget,
        b.max_depth <= b2.max_depth,
        b.max_count <= b2.max_count,
        b.max_size <= b2.max_size,
    ensures
        spec_expansion_result(s, b2) == ExpansionResult::WithinBudget,
{
    hide(wfc_no_recursion);
    hide(entities_legal_characters);
    hide(entities_content);
    hide(entities_att_no_lt);
    hide(entities_att_text);
    hide(entities_declared);
    hide(entities_parsed);
    hide(entities_att_no_external);
    hide(dtd_roots);
    hide(dtd_text);
    hide(crate::params::dtd_read);
    lemma_within_not_exceeds(s, b);
    reveal(all_ok);
    let sa = doc_standalone(s);
    // Every reading succeeds within `b`, so it reads the same within `b2`.
    assert forall|x: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(s, x, i, j) && p_element()(s.subrange(i, j)) implies dtd_read_b(
        sa,
        budget_lim(b2),
        x,
    ) == dtd_read_b(sa, budget_lim(b), x) by {
        lemma_dtd_read_b_within(sa, budget_lim(b), x);
        lemma_dtd_read_b_budget(sa, budget_lim(b), budget_lim(b2), x);
    }
    assert forall|r: Rule| !#[trigger] dtd_fails(s, b2, r) by {
        if dtd_fails(s, b2, r) {
            let (x, i, j) = choose|x0: Seq<u32>, i: int, j: int|
                #[trigger] doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && dtd_read_b(sa, budget_lim(b2), x0) == ReadB::Fail(r);
            assert(dtd_read_b(sa, budget_lim(b), x) is Ok);
        }
    }
    assert forall|l: Limit| !#[trigger] dtd_limit(s, b2, l) by {
        if dtd_limit(s, b2, l) {
            let (x, i, j) = choose|x0: Seq<u32>, i: int, j: int|
                #[trigger] doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && dtd_read_b(sa, budget_lim(b2), x0) == ReadB::Limit(l);
            assert(dtd_read_b(sa, budget_lim(b), x) is Ok);
        }
    }
    assert forall|l: Limit| !#[trigger] exceeds(s, b2, l) by {
        if exceeds(s, b2, l) {
            let m = choose|m: (nat, nat, nat)| #[trigger] doc_measures(s, m) && over(l, m, b2);
            assert(over(l, m, b));
            assert(exceeds(s, b, l));
        }
    }
}

// --- The length bound -------------------------------------------------------------------------
//
// An expansion `t` of a string `s` gives the references `ns` of `s` (the same parse, other
// emitters), each with a measure, and `t` is at most `s` plus the measures' size: a character
// reference becomes one character, and a reference `&n;` becomes at most `|&n;|` plus its size.

/// The measures of single references, as in `measure_at`.
pub type MFn = spec_fn(bool, Seq<u32>, (nat, nat, nat)) -> bool;

/// Every trace.
pub open spec fn g_all<A>() -> spec_fn(Seq<A>) -> bool {
    |o: Seq<A>| true
}

/// The expansion `t` of `s` is at most `|s|` plus the size of the measures `mi` gives the
/// references `ns` of `s`.
pub open spec fn bound_rel(mi: MFn) -> Rel<u32, (bool, Seq<u32>)> {
    |s: Seq<u32>, t: Seq<u32>, ns: Seq<(bool, Seq<u32>)>|
        exists|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ns.len() && (forall|k: int| 0 <= k < ns.len() ==> mi(ns[k].0, ns[k].1, #[trigger] ms[k])) && t.len()
                <= s.len() + combine_measures(ms).2
}

/// The size of combined measures is the sum of the sizes.
pub proof fn lemma_combine_size(ms1: Seq<(nat, nat, nat)>, ms2: Seq<(nat, nat, nat)>)
    ensures
        combine_measures(ms1 + ms2).2 == combine_measures(ms1).2 + combine_measures(ms2).2,
    decreases ms1.len(),
{
    if ms1.len() == 0 {
        assert(ms1 + ms2 =~= ms2);
    } else {
        lemma_combine_size(ms1.subrange(1, ms1.len() as int), ms2);
        assert((ms1 + ms2).subrange(1, (ms1 + ms2).len() as int) =~= ms1.subrange(1, ms1.len() as int) + ms2);
        assert((ms1 + ms2)[0] == ms1[0]);
    }
}

pub proof fn lemma_bound_rel_ok(mi: MFn)
    ensures
        rel_ok(bound_rel(mi), g_all()),
{
    reveal(rel_ok);
    let r = bound_rel(mi);
    let e = Seq::<(nat, nat, nat)>::empty();
    assert(combine_measures(e).2 == 0);
    assert(r(Seq::empty(), Seq::empty(), Seq::empty()));
    assert forall|s1: Seq<u32>, o1: Seq<u32>, p1: Seq<(bool, Seq<u32>)>, s2: Seq<u32>, o2: Seq<u32>, p2: Seq<(bool, Seq<u32>)>|
        #![trigger r(s1 + s2, o1 + o2, p1 + p2)]
        r(s1, o1, p1) && r(s2, o2, p2) implies r(s1 + s2, o1 + o2, p1 + p2) by {
        let ms1 = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == p1.len() && (forall|k: int| 0 <= k < p1.len() ==> mi(p1[k].0, p1[k].1, #[trigger] ms[k])) && o1.len()
                <= s1.len() + combine_measures(ms).2;
        let ms2 = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == p2.len() && (forall|k: int| 0 <= k < p2.len() ==> mi(p2[k].0, p2[k].1, #[trigger] ms[k])) && o2.len()
                <= s2.len() + combine_measures(ms).2;
        let ms = ms1 + ms2;
        let p = p1 + p2;
        lemma_combine_size(ms1, ms2);
        assert forall|k: int| 0 <= k < p.len() implies mi(p[k].0, p[k].1, #[trigger] ms[k]) by {
            if k < p1.len() {
                assert(ms[k] == ms1[k]);
                assert(p[k] == p1[k]);
            } else {
                assert(ms[k] == ms2[k - p1.len()]);
                assert(p[k] == p2[k - p1.len()]);
            }
        }
    }
}

/// A [66] `CharRef` and a [68] `EntityRef` are not empty; an `EntityRef` is `&`, its name, `;`.
pub proof fn lemma_ref_lens(s: Seq<u32>)
    ensures
        p_char_ref()(s) ==> s.len() >= 1,
        p_entity_ref()(s) ==> s.len() >= 2,
{
    reveal_strlit("&#");
    reveal_strlit("&#x");
    reveal_strlit("&");
    reveal_strlit(";");
    let dg = cat(plus(class(crate::prolog::digit())), lit(str(";")));
    let hx = cat(plus(class(crate::references::hex_digit())), lit(str(";")));
    lemma_cat_lit_left(str("&#"), dg, s);
    lemma_cat_lit_left(str("&#x"), hx, s);
    let nm = cat(crate::names::p_name_grammar(), lit(str(";")));
    lemma_cat_lit_left(str("&"), nm, s);
    if p_entity_ref()(s) {
        let rest = s.subrange(1, s.len() as int);
        let j = choose|j: int| 0 <= j <= rest.len() && crate::names::p_name_grammar()(rest.subrange(0, j)) && lit(str(";"))(rest.subrange(j, rest.len() as int));
        assert(rest.subrange(j, rest.len() as int).len() == 1);
    }
}

proof fn lemma_bound_emit(mi: MFn)
    ensures
        emit_ok(copy(), char_of_ref(), nothing(), nothing(), bound_rel(mi)),
{
    let r = bound_rel(mi);
    let e = Seq::<(nat, nat, nat)>::empty();
    assert forall|s: Seq<u32>| #[trigger] r(s, copy()(s), nothing()(s)) by {
        assert(combine_measures(e).2 == 0);
    }
    assert forall|s: Seq<u32>| p_char_ref()(s) implies #[trigger] r(s, char_of_ref()(s), nothing()(s)) by {
        lemma_ref_lens(s);
        assert(combine_measures(e).2 == 0);
    }
}

/// Every expansion of a reference at fuel `f` has a measure at fuel `f`, and is at most the
/// reference plus that measure's size.
pub open spec fn exp_bounded(x: Seq<u32>, f: nat) -> bool {
    forall|a: bool, n: Seq<u32>, t: Seq<u32>|
        #[trigger] exp_at(x, f)(a, n, t) ==> exists|m: (nat, nat, nat)| #[trigger] measure_at(x, f)(a, n, m) && t.len() <= n.len() + 2 + m.2
}

proof fn lemma_bound_leaf(x: Seq<u32>, f: nat, a: bool)
    requires
        exp_bounded(x, f),
    ensures
        sim(exp_leaf(exp_at(x, f), a), name_leaf(a), bound_rel(measure_at(x, f)), g_all()),
{
    let r = bound_rel(measure_at(x, f));
    assert forall|s: Seq<u32>, t: Seq<u32>| #[trigger] exp_leaf(exp_at(x, f), a)(s, t) && g_all()(t) implies exists|o2: Seq<(bool, Seq<u32>)>|
        #[trigger] name_leaf(a)(s, o2) && r(s, t, o2) by {
        let n = ref_name(s);
        assert(exp_at(x, f)(a, n, t));
        let m = choose|m: (nat, nat, nat)| #[trigger] measure_at(x, f)(a, n, m) && t.len() <= n.len() + 2 + m.2;
        lemma_ref_lens(s);
        let ns = seq![(a, n)];
        let ms = seq![m];
        assert(ms.subrange(1, 1) =~= Seq::<(nat, nat, nat)>::empty());
        assert(combine_measures(ms.subrange(1, 1)).2 == 0);
        assert(combine_measures(ms).2 == m.2);
        assert(name_leaf(a)(s, ns));
        assert(r(s, t, ns));
    }
}

/// One step of `lemma_exp_bounded`: a reference expanded at fuel `fm + 1`.
proof fn lemma_exp_step_bound(x: Seq<u32>, fm: nat, a: bool, n: Seq<u32>, t: Seq<u32>)
    requires
        exp_bounded(x, fm),
        exp_with(x, exp_at(x, fm))(a, n, t),
    ensures
        exists|m: (nat, nat, nat)| #[trigger] measure_with(x, measure_at(x, fm))(a, n, m) && t.len() <= n.len() + 2 + m.2,
{
    hide(rt_of);
    hide(predefined_entity);
    hide(ge_declared_in);
    hide(p_entity_ref);
    hide(p_char_ref);
    let inner = exp_at(x, fm);
    let mi = measure_at(x, fm);
    let r = bound_rel(mi);
    if exists|rr: Seq<u32>| rt_of(x, n, rr) {
        lemma_bound_rel_ok(mi);
        lemma_bound_emit(mi);
        lemma_bound_leaf(x, fm, false);
        lemma_bound_leaf(x, fm, true);
        let rr = choose|rr: Seq<u32>|
            rt_of(x, n, rr) && if a {
                att_text_t(copy(), char_of_ref(), exp_leaf(inner, true))(rr, t)
            } else {
                content_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true))(rr, t)
            };
        let ns = if a {
            lemma_sim_att_text(copy(), char_of_ref(), exp_leaf(inner, true), nothing(), nothing(), name_leaf(true), r, g_all());
            assert(att_text_t(copy(), char_of_ref(), exp_leaf(inner, true))(rr, t) && g_all()(t));
            choose|ns: Seq<(bool, Seq<u32>)>| #[trigger] att_text_t(nothing(), nothing(), name_leaf(true))(rr, ns) && r(rr, t, ns)
        } else {
            lemma_sim_content(
                copy(),
                char_of_ref(),
                exp_leaf(inner, false),
                exp_leaf(inner, true),
                nothing(),
                nothing(),
                name_leaf(false),
                name_leaf(true),
                r,
                g_all(),
            );
            assert(content_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true))(rr, t) && g_all()(t));
            choose|ns: Seq<(bool, Seq<u32>)>| #[trigger] content_t(nothing(), nothing(), name_leaf(false), name_leaf(true))(rr, ns) && r(rr, t, ns)
        };
        assert(rt_refs(a, rr, ns));
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ns.len() && (forall|k: int| 0 <= k < ns.len() ==> mi(ns[k].0, ns[k].1, #[trigger] ms[k])) && t.len()
                <= rr.len() + combine_measures(ms).2;
        let mm = combine_measures(ms);
        assert(measures_of(mi, ns, mm));
        let m = (mm.0 + 1, mm.1 + 1, mm.2 + rr.len());
        assert(rt_of(x, n, rr) && rt_refs(a, rr, ns) && measures_of(mi, ns, mm) && m == (mm.0 + 1, mm.1 + 1, mm.2 + rr.len()));
        assert(measure_with(x, mi)(a, n, m));
    } else {
        reveal_strlit("&");
        reveal_strlit(";");
        let m = (0nat, 0nat, 0nat);
        assert(measure_with(x, mi)(a, n, m));
    }
}

/// Every expansion at fuel `f` is bounded by a measure at fuel `f`.
pub proof fn lemma_exp_bounded(x: Seq<u32>, f: nat)
    ensures
        exp_bounded(x, f),
    decreases f,
{
    if f == 0 {
        assert forall|a: bool, n: Seq<u32>, t: Seq<u32>| #[trigger] exp_at(x, 0)(a, n, t) implies exists|m: (nat, nat, nat)|
            #[trigger] measure_at(x, 0)(a, n, m) && t.len() <= n.len() + 2 + m.2 by {}
    } else {
        let fm = (f - 1) as nat;
        lemma_exp_bounded(x, fm);
        assert(exp_at(x, f) == exp_with(x, exp_at(x, fm)));
        assert(measure_at(x, f) == measure_with(x, measure_at(x, fm)));
        assert forall|a: bool, n: Seq<u32>, t: Seq<u32>| #[trigger] exp_at(x, f)(a, n, t) implies exists|m: (nat, nat, nat)|
            #[trigger] measure_at(x, f)(a, n, m) && t.len() <= n.len() + 2 + m.2 by {
            lemma_exp_step_bound(x, fm, a, n, t);
        }
    }
}

/// **T4a, part 1 (length)**: every expansion of the document is at most the document plus the
/// size of one of its measures.
pub proof fn lemma_doc_expansion_bound(s: Seq<u32>, e: Seq<u32>, b: Budget)
    requires
        all_ok(s, b),
        p_doc_ok(s),
        doc_expansion(s, e),
    ensures
        exists|m: (nat, nat, nat)| #[trigger] doc_measures(s, m) && e.len() <= s.len() + m.2,
{
    let (x, i, j, f, t) = choose|x: Seq<u32>, i: int, j: int, f: nat, t: Seq<u32>|
        #![trigger doc_split(s, x, i, j), exp_at(x, f), t.len()]
        doc_split(s, x, i, j) && element_t(copy(), char_of_ref(), exp_leaf(exp_at(x, f), false), exp_leaf(exp_at(x, f), true))(
            s.subrange(i, j),
            t,
        ) && e == s.subrange(0, i) + t + s.subrange(j, s.len() as int);
    let mi = measure_at(x, f);
    let r = bound_rel(mi);
    lemma_exp_bounded(x, f);
    lemma_bound_rel_ok(mi);
    lemma_bound_emit(mi);
    lemma_bound_leaf(x, f, false);
    lemma_bound_leaf(x, f, true);
    let inner = exp_at(x, f);
    lemma_sim_element(
        copy(),
        char_of_ref(),
        exp_leaf(inner, false),
        exp_leaf(inner, true),
        nothing(),
        nothing(),
        name_leaf(false),
        name_leaf(true),
        r,
        g_all(),
    );
    let u = s.subrange(i, j);
    assert(element_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true))(u, t) && g_all()(t));
    let ns = choose|ns: Seq<(bool, Seq<u32>)>| #[trigger] element_t(nothing(), nothing(), name_leaf(false), name_leaf(true))(u, ns) && r(u, t, ns);
    assert(element_refs()(u, ns));
    let ms = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == ns.len() && (forall|k: int| 0 <= k < ns.len() ==> mi(ns[k].0, ns[k].1, #[trigger] ms[k])) && t.len() <= u.len()
            + combine_measures(ms).2;
    let me = combine_measures(ms);
    assert(measures_of(mi, ns, me));
    // The reading of the internal subset succeeds within `b`, with a measure.
    let x0 = choose|x0: Seq<u32>| #[trigger] doc_split_raw(s, x0, i, j) && x == dtd_text(s, x0);
    lemma_element_refs_iff(u);
    reveal(all_ok);
    let sa = doc_standalone(s);
    let md = match dtd_read_b(sa, budget_lim(b), x0) {
        ReadB::Ok(_, _, w) => w,
        _ => (0nat, 0nat, 0nat),
    };
    assert(dtd_measure(s, x0, md));
    // The default values have a measure too (decision 0009).
    let mdf = lemma_dflt_measures_exist(s, x0, i, j);
    let m = combine_doc(combine_doc(md, mdf), me);
    assert(doc_measures(s, m));
}

/// The references of a default root have a measure (`root_measure`).
proof fn lemma_root_measure_exists(s: Seq<u32>, x0: Seq<u32>, i: int, j: int, k: int) -> (m: (nat, nat, nat))
    requires
        p_doc_ok(s),
        doc_split_raw(s, x0, i, j),
        p_element()(s.subrange(i, j)),
        0 <= k < dtd_roots(doc_standalone(s), x0).len(),
    ensures
        root_measure(dtd_roots(doc_standalone(s), x0)[k], m),
{
    hide(doc_split_raw);
    hide(dtd_roots);
    hide(p_doc_ok);
    let r = dtd_roots(doc_standalone(s), x0)[k];
    let y = r.0;
    lemma_dtd_roots_attlist(doc_standalone(s), x0);
    lemma_attlist_default_refs_scan();
    let ns = scan(false, Sc::Tag, r.3).1;
    assert(attlist_default_refs()(r.3, ns));
    assert forall|kk: int| 0 <= kk < ns.len() implies good(y, #[trigger] ns[kk].0, ns[kk].1) by {
        assert(ns[kk] == ns[kk]);
        assert(default_reachable(s, y, ns[kk].0, ns[kk].1));
        assert(reachable(s, y, ns[kk].0, ns[kk].1));
        lemma_reachable_good(s, y, ns[kk].0, ns[kk].1);
    }
    let f = lemma_common_fuel(y, ns);
    lemma_exp_bounded(y, f);
    let mi = measure_at(y, f);
    assert forall|kk: int| #![trigger ns[kk]] 0 <= kk < ns.len() implies exists|mm: (nat, nat, nat)| #[trigger] mi(ns[kk].0, ns[kk].1, mm) by {
        assert(has_exp(exp_at(y, f), ns[kk]));
        let t = choose|t: Seq<u32>| #[trigger] exp_at(y, f)(ns[kk].0, ns[kk].1, t);
    }
    let ms = Seq::new(ns.len(), |kk: int| choose|mm: (nat, nat, nat)| #[trigger] mi(ns[kk].0, ns[kk].1, mm));
    assert forall|kk: int| 0 <= kk < ns.len() implies mi(ns[kk].0, ns[kk].1, #[trigger] ms[kk]) by {}
    let m = combine_measures(ms);
    assert(measures_of(mi, ns, m));
    m
}

/// The default values have a measure (`dflt_measures`).
pub proof fn lemma_dflt_measures_exist(s: Seq<u32>, x0: Seq<u32>, i: int, j: int) -> (m: (nat, nat, nat))
    requires
        p_doc_ok(s),
        doc_split_raw(s, x0, i, j),
        p_element()(s.subrange(i, j)),
    ensures
        dflt_measures(s, x0, m),
{
    hide(doc_split_raw);
    hide(dtd_roots);
    hide(p_doc_ok);
    hide(root_measure);
    let rs = dtd_roots(doc_standalone(s), x0);
    assert forall|k: int| #![trigger rs[k]] 0 <= k < rs.len() implies exists|mm: (nat, nat, nat)| #[trigger] root_measure(rs[k], mm) by {
        let mm = lemma_root_measure_exists(s, x0, i, j, k);
    }
    let ms = Seq::new(rs.len(), |k: int| choose|mm: (nat, nat, nat)| #[trigger] root_measure(rs[k], mm));
    assert forall|k: int| 0 <= k < ms.len() implies root_measure(rs[k], #[trigger] ms[k]) by {}
    combine_measures(ms)
}

// --- Existence: more fuel keeps every expansion ------------------------------------------------

/// Every expansion of `i1` is one of `i2`.
pub open spec fn sub_exp(i1: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, i2: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool) -> bool {
    forall|a: bool, n: Seq<u32>, t: Seq<u32>| #[trigger] i1(a, n, t) ==> i2(a, n, t)
}

/// The same trace.
pub open spec fn eq_rel() -> Rel<u32, u32> {
    |s: Seq<u32>, o1: Seq<u32>, o2: Seq<u32>| o1 == o2
}

proof fn lemma_eq_rel_ok()
    ensures
        rel_ok(eq_rel(), g_all()),
        emit_ok(copy(), char_of_ref(), copy(), char_of_ref(), eq_rel()),
{
    reveal(rel_ok);
}

proof fn lemma_mono_leaf(i1: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, i2: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, a: bool)
    requires
        sub_exp(i1, i2),
    ensures
        sim(exp_leaf(i1, a), exp_leaf(i2, a), eq_rel(), g_all()),
{
    assert forall|s: Seq<u32>, t: Seq<u32>| #[trigger] exp_leaf(i1, a)(s, t) && g_all()(t) implies exists|o2: Seq<u32>|
        #[trigger] exp_leaf(i2, a)(s, o2) && eq_rel()(s, t, o2) by {
        assert(i1(a, ref_name(s), t));
        assert(exp_leaf(i2, a)(s, t));
    }
}

/// One level of expansion is monotone in the expansions of the inner references.
proof fn lemma_exp_with_mono(x: Seq<u32>, i1: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, i2: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool)
    requires
        sub_exp(i1, i2),
    ensures
        sub_exp(exp_with(x, i1), exp_with(x, i2)),
{
    lemma_eq_rel_ok();
    lemma_mono_leaf(i1, i2, false);
    lemma_mono_leaf(i1, i2, true);
    lemma_sim_att_text(copy(), char_of_ref(), exp_leaf(i1, true), copy(), char_of_ref(), exp_leaf(i2, true), eq_rel(), g_all());
    lemma_sim_content(
        copy(),
        char_of_ref(),
        exp_leaf(i1, false),
        exp_leaf(i1, true),
        copy(),
        char_of_ref(),
        exp_leaf(i2, false),
        exp_leaf(i2, true),
        eq_rel(),
        g_all(),
    );
    assert forall|a: bool, n: Seq<u32>, t: Seq<u32>| #[trigger] exp_with(x, i1)(a, n, t) implies exp_with(x, i2)(a, n, t) by {
        if exists|r: Seq<u32>| rt_of(x, n, r) {
            let r = choose|r: Seq<u32>|
                rt_of(x, n, r) && if a {
                    att_text_t(copy(), char_of_ref(), exp_leaf(i1, true))(r, t)
                } else {
                    content_t(copy(), char_of_ref(), exp_leaf(i1, false), exp_leaf(i1, true))(r, t)
                };
            if a {
                assert(att_text_t(copy(), char_of_ref(), exp_leaf(i1, true))(r, t) && g_all()(t));
                assert(att_text_t(copy(), char_of_ref(), exp_leaf(i2, true))(r, t));
            } else {
                assert(content_t(copy(), char_of_ref(), exp_leaf(i1, false), exp_leaf(i1, true))(r, t) && g_all()(t));
                assert(content_t(copy(), char_of_ref(), exp_leaf(i2, false), exp_leaf(i2, true))(r, t));
            }
        }
    }
}

proof fn lemma_exp_at_succ(x: Seq<u32>, f: nat)
    ensures
        sub_exp(exp_at(x, f), exp_at(x, f + 1)),
    decreases f,
{
    if f == 0 {
        assert forall|a: bool, n: Seq<u32>, t: Seq<u32>| #[trigger] exp_at(x, 0)(a, n, t) implies exp_at(x, 1)(a, n, t) by {}
    } else {
        let fm = (f - 1) as nat;
        lemma_exp_at_succ(x, fm);
        lemma_exp_with_mono(x, exp_at(x, fm), exp_at(x, f));
        assert(exp_at(x, f) == exp_with(x, exp_at(x, fm)));
        assert(exp_at(x, f + 1) == exp_with(x, exp_at(x, f)));
    }
}

/// More fuel keeps every expansion.
pub proof fn lemma_exp_at_mono(x: Seq<u32>, f: nat, g: nat)
    requires
        f <= g,
    ensures
        sub_exp(exp_at(x, f), exp_at(x, g)),
    decreases g - f,
{
    if f < g {
        lemma_exp_at_succ(x, f);
        lemma_exp_at_mono(x, f + 1, g);
    }
}

// --- Existence: from references to an expansion ----------------------------------------------

/// Any traces.
pub open spec fn any_rel() -> Rel<(bool, Seq<u32>), u32> {
    |s: Seq<u32>, o1: Seq<(bool, Seq<u32>)>, o2: Seq<u32>| true
}

/// Every reference in `ns` has an expansion by `inner`.
pub open spec fn all_expand(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool) -> spec_fn(Seq<(bool, Seq<u32>)>) -> bool {
    |ns: Seq<(bool, Seq<u32>)>| all_expand_at(inner, ns)
}

/// Every reference in `ns` has an expansion by `inner`.
pub open spec fn all_expand_at(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, ns: Seq<(bool, Seq<u32>)>) -> bool {
    forall|k: int| 0 <= k < ns.len() ==> #[trigger] has_exp(inner, ns[k])
}

/// The reference `e` has an expansion by `inner`.
pub open spec fn has_exp(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, e: (bool, Seq<u32>)) -> bool {
    exists|t: Seq<u32>| #[trigger] inner(e.0, e.1, t)
}

proof fn lemma_any_rel_ok(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool)
    ensures
        rel_ok(any_rel(), all_expand(inner)),
        emit_ok(nothing(), nothing(), copy(), char_of_ref(), any_rel()),
{
    reveal(rel_ok);
    assert forall|o: Seq<(bool, Seq<u32>)>, i: int, j: int| all_expand(inner)(o) && 0 <= i <= j <= o.len() implies #[trigger] all_expand(inner)(
        o.subrange(i, j),
    ) by {
        assert(all_expand_at(inner, o));
        assert forall|k: int| 0 <= k < o.subrange(i, j).len() implies #[trigger] has_exp(inner, o.subrange(i, j)[k]) by {
            assert(o.subrange(i, j)[k] == o[i + k]);
            assert(has_exp(inner, o[i + k]));
        }
        assert(all_expand_at(inner, o.subrange(i, j)));
    }
}

proof fn lemma_expand_leaf(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool, a: bool)
    ensures
        sim(name_leaf(a), exp_leaf(inner, a), any_rel(), all_expand(inner)),
{
    assert forall|s: Seq<u32>, ns: Seq<(bool, Seq<u32>)>| #[trigger] name_leaf(a)(s, ns) && all_expand(inner)(ns) implies exists|o2: Seq<u32>|
        #[trigger] exp_leaf(inner, a)(s, o2) && any_rel()(s, ns, o2) by {
        assert(ns[0] == (a, ref_name(s)));
        assert(has_exp(inner, ns[0]));
        let t = choose|t: Seq<u32>| #[trigger] inner(ns[0].0, ns[0].1, t);
        assert(exp_leaf(inner, a)(s, t));
    }
}

/// The traced grammars turn references that all expand into an expansion.
proof fn lemma_expand_sims(inner: spec_fn(bool, Seq<u32>, Seq<u32>) -> bool)
    ensures
        sim(
            element_t(nothing(), nothing(), name_leaf(false), name_leaf(true)),
            element_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true)),
            any_rel(),
            all_expand(inner),
        ),
        sim(
            content_t(nothing(), nothing(), name_leaf(false), name_leaf(true)),
            content_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true)),
            any_rel(),
            all_expand(inner),
        ),
        sim(att_text_t(nothing(), nothing(), name_leaf(true)), att_text_t(copy(), char_of_ref(), exp_leaf(inner, true)), any_rel(), all_expand(inner)),
{
    lemma_any_rel_ok(inner);
    lemma_expand_leaf(inner, false);
    lemma_expand_leaf(inner, true);
    lemma_sim_element(
        nothing(),
        nothing(),
        name_leaf(false),
        name_leaf(true),
        copy(),
        char_of_ref(),
        exp_leaf(inner, false),
        exp_leaf(inner, true),
        any_rel(),
        all_expand(inner),
    );
    lemma_sim_content(
        nothing(),
        nothing(),
        name_leaf(false),
        name_leaf(true),
        copy(),
        char_of_ref(),
        exp_leaf(inner, false),
        exp_leaf(inner, true),
        any_rel(),
        all_expand(inner),
    );
    lemma_sim_att_text(nothing(), nothing(), name_leaf(true), copy(), char_of_ref(), exp_leaf(inner, true), any_rel(), all_expand(inner));
}

/// The reference `(a, n)` has an expansion at some fuel.
pub open spec fn good(x: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    exists|f: nat, t: Seq<u32>| #[trigger] exp_at(x, f)(a, n, t)
}

/// References that all expand, each at some fuel, all expand at one fuel.
proof fn lemma_common_fuel(x: Seq<u32>, ns: Seq<(bool, Seq<u32>)>) -> (f: nat)
    requires
        forall|k: int| 0 <= k < ns.len() ==> good(x, #[trigger] ns[k].0, ns[k].1),
    ensures
        all_expand_at(exp_at(x, f), ns),
    decreases ns.len(),
{
    if ns.len() == 0 {
        0
    } else {
        let rest = ns.subrange(1, ns.len() as int);
        assert forall|k: int| 0 <= k < rest.len() implies good(x, #[trigger] rest[k].0, rest[k].1) by {
            assert(rest[k] == ns[k + 1]);
        }
        let f1 = lemma_common_fuel(x, rest);
        assert(good(x, ns[0].0, ns[0].1));
        let (f0, t0) = choose|f: nat, t: Seq<u32>| #[trigger] exp_at(x, f)(ns[0].0, ns[0].1, t);
        let f = if f0 >= f1 { f0 } else { f1 };
        lemma_exp_at_mono(x, f0, f);
        lemma_exp_at_mono(x, f1, f);
        assert(exp_at(x, f)(ns[0].0, ns[0].1, t0));
        assert forall|k: int| 0 <= k < ns.len() implies #[trigger] has_exp(exp_at(x, f), ns[k]) by {
            if k > 0 {
                assert(ns[k] == rest[k - 1]);
                assert(has_exp(exp_at(x, f1), rest[k - 1]));
                let t = choose|t: Seq<u32>| #[trigger] exp_at(x, f1)(rest[k - 1].0, rest[k - 1].1, t);
                assert(exp_at(x, f)(ns[k].0, ns[k].1, t));
            } else {
                assert(exp_at(x, f)(ns[k].0, ns[k].1, t0));
            }
        }
        assert(all_expand_at(exp_at(x, f), ns));
        f
    }
}

/// A reference to an entity without replacement text expands at fuel 1.
proof fn lemma_good_plain(x: Seq<u32>, a: bool, n: Seq<u32>)
    requires
        !exists|r: Seq<u32>| rt_of(x, n, r),
    ensures
        good(x, a, n),
{
    assert(exp_at(x, 1) == exp_with(x, exp_at(x, 0)));
    let t = if predefined_entity(n) && !ge_declared_in(x, n) {
        seq![predefined_char(n)]
    } else {
        ref_text(n)
    };
    assert(exp_at(x, 1)(a, n, t));
}

/// A reference whose replacement text's references all expand expands.
proof fn lemma_good_from_refs(x: Seq<u32>, a: bool, n: Seq<u32>, r: Seq<u32>, ns: Seq<(bool, Seq<u32>)>)
    requires
        rt_of(x, n, r),
        rt_refs(a, r, ns),
        forall|k: int| 0 <= k < ns.len() ==> good(x, #[trigger] ns[k].0, ns[k].1),
    ensures
        good(x, a, n),
{
    let f = lemma_common_fuel(x, ns);
    let inner = exp_at(x, f);
    lemma_expand_sims(inner);
    let t = if a {
        assert(att_text_t(nothing(), nothing(), name_leaf(true))(r, ns) && all_expand(inner)(ns));
        choose|t: Seq<u32>| #[trigger] att_text_t(copy(), char_of_ref(), exp_leaf(inner, true))(r, t) && any_rel()(r, ns, t)
    } else {
        assert(content_t(nothing(), nothing(), name_leaf(false), name_leaf(true))(r, ns) && all_expand(inner)(ns));
        choose|t: Seq<u32>| #[trigger] content_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true))(r, t) && any_rel()(r, ns, t)
    };
    assert(exp_at(x, f + 1) == exp_with(x, inner));
    assert(exp_at(x, f + 1)(a, n, t));
}

// --- Existence: reachable references ---------------------------------------------------------

/// A path followed by an edge.
pub(crate) proof fn lemma_ref_path_snoc(x: Seq<u32>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>, c: bool, o: Seq<u32>, k: nat)
    requires
        ref_path(x, a, n, b, m, k),
        ref_edge(x, b, m, c, o),
    ensures
        ref_path(x, a, n, c, o, k + 1),
    decreases k,
{
    if k <= 1 {
        assert(ref_path(x, b, m, c, o, 1));
        assert(ref_edge(x, a, n, b, m) && ref_path(x, b, m, c, o, 1));
    } else {
        let (a2, n2) = choose|a2: bool, n2: Seq<u32>| ref_edge(x, a, n, a2, n2) && ref_path(x, a2, n2, b, m, (k - 1) as nat);
        lemma_ref_path_snoc(x, a2, n2, b, m, c, o, (k - 1) as nat);
        assert(ref_edge(x, a, n, a2, n2) && ref_path(x, a2, n2, c, o, k));
    }
}

/// A reference in the replacement text of a reachable reference is reachable, by an edge.
pub(crate) proof fn lemma_reach_child(s: Seq<u32>, x: Seq<u32>, a: bool, n: Seq<u32>, r: Seq<u32>, ns: Seq<(bool, Seq<u32>)>, k: int)
    requires
        reachable(s, x, a, n),
        rt_of(x, n, r),
        rt_refs(a, r, ns),
        0 <= k < ns.len(),
    ensures
        ref_edge(x, a, n, ns[k].0, ns[k].1),
        reachable(s, x, ns[k].0, ns[k].1),
{
    hide(default_reachable);
    let (b, m) = ns[k];
    assert(ns[k] == (b, m));
    assert(ref_edge(x, a, n, b, m));
    if default_reachable(s, x, a, n) {
        lemma_default_reach_child(s, x, a, n, b, m);
        return;
    }
    let (i, j, ns0, k0) = choose|i: int, j: int, ns0: Seq<(bool, Seq<u32>)>, k0: int|
        #![trigger doc_split(s, x, i, j), element_refs()(s.subrange(i, j), ns0), ns0[k0]]
        doc_split(s, x, i, j) && element_refs()(s.subrange(i, j), ns0) && 0 <= k0 < ns0.len() && (ns0[k0] == (a, n)
            || exists|kk: nat| ref_path(x, ns0[k0].0, ns0[k0].1, a, n, kk));
    if ns0[k0] == (a, n) {
        assert(ref_path(x, ns0[k0].0, ns0[k0].1, b, m, 1));
    } else {
        let kk = choose|kk: nat| ref_path(x, ns0[k0].0, ns0[k0].1, a, n, kk);
        lemma_ref_path_snoc(x, ns0[k0].0, ns0[k0].1, a, n, b, m, kk);
    }
}

/// A reference one edge from one reachable from a default value is reachable from it too.
proof fn lemma_default_reach_child(s: Seq<u32>, y: Seq<u32>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>)
    requires
        default_reachable(s, y, a, n),
        ref_edge(y, a, n, b, m),
    ensures
        default_reachable(s, y, b, m),
{
    hide(doc_split_raw);
    hide(dtd_roots);
    hide(ref_edge);
    let (x0, i, j, k, ns, kk) = choose|x0: Seq<u32>, i: int, j: int, k: int, ns: Seq<(bool, Seq<u32>)>, kk: int|
        #![trigger doc_split_raw(s, x0, i, j), dtd_roots(doc_standalone(s), x0)[k], attlist_default_refs()(dtd_roots(doc_standalone(s), x0)[k].3, ns), ns[kk]]
        doc_split_raw(s, x0, i, j) && p_element()(s.subrange(i, j)) && 0 <= k < dtd_roots(doc_standalone(s), x0).len() && y == dtd_roots(
            doc_standalone(s),
            x0,
        )[k].0 && attlist_default_refs()(dtd_roots(doc_standalone(s), x0)[k].3, ns) && 0 <= kk < ns.len() && (ns[kk] == (a, n)
            || exists|p: nat| ref_path(y, ns[kk].0, ns[kk].1, a, n, p));
    if ns[kk] == (a, n) {
        reveal_with_fuel(ref_path, 1);
        assert(ref_path(y, ns[kk].0, ns[kk].1, b, m, 1));
    } else {
        let p = choose|p: nat| ref_path(y, ns[kk].0, ns[kk].1, a, n, p);
        lemma_ref_path_snoc(y, ns[kk].0, ns[kk].1, a, n, b, m, p);
    }
}

/// A reachable reference that does not expand has one in its replacement text that does not
/// either.
proof fn lemma_bad_child(s: Seq<u32>, x: Seq<u32>, a: bool, n: Seq<u32>) -> (c: (bool, Seq<u32>))
    requires
        p_doc_ok(s),
        reachable(s, x, a, n),
        !good(x, a, n),
    ensures
        reachable(s, x, c.0, c.1),
        !good(x, c.0, c.1),
        ref_edge(x, a, n, c.0, c.1),
{
    if !exists|r: Seq<u32>| rt_of(x, n, r) {
        lemma_good_plain(x, a, n);
    }
    let r = choose|r: Seq<u32>| rt_of(x, n, r);
    let ns = if a {
        assert(entities_att_text()(s));
        choose|ns: Seq<(bool, Seq<u32>)>| rt_refs(true, r, ns)
    } else {
        assert(entities_content()(s));
        assert(crate::element::p_content()(r));
        lemma_content_refs_iff(r);
        choose|ns: Seq<(bool, Seq<u32>)>| #[trigger] rt_refs(false, r, ns)
    };
    assert(rt_refs(a, r, ns));
    if forall|k: int| 0 <= k < ns.len() ==> good(x, #[trigger] ns[k].0, ns[k].1) {
        lemma_good_from_refs(x, a, n, r, ns);
    }
    let k = choose|k: int| 0 <= k < ns.len() && !good(x, #[trigger] ns[k].0, ns[k].1);
    lemma_reach_child(s, x, a, n, r, ns, k);
    ns[k]
}

/// `p` is a path of reachable references that do not expand, with distinct names.
pub open spec fn chain_ok(s: Seq<u32>, x: Seq<u32>, p: Seq<(bool, Seq<u32>)>) -> bool {
    &&& forall|i: int| #![trigger p[i]] 0 <= i < p.len() ==> reachable(s, x, p[i].0, p[i].1) && !good(x, p[i].0, p[i].1)
    &&& forall|i: int, j: int|
        #![trigger p[i], p[j]]
        0 <= i < j < p.len() ==> ref_path(x, p[i].0, p[i].1, p[j].0, p[j].1, (j - i) as nat) && p[i].1 != p[j].1
}

/// The path from `p[i]` to the next reference `c`, and its distinct name.
proof fn lemma_chain_to(s: Seq<u32>, x: Seq<u32>, p: Seq<(bool, Seq<u32>)>, c: (bool, Seq<u32>), i: int)
    requires
        p_doc_ok(s),
        chain_ok(s, x, p),
        p.len() >= 1,
        ref_edge(x, p[p.len() - 1].0, p[p.len() - 1].1, c.0, c.1),
        0 <= i < p.len(),
    ensures
        ref_path(x, p[i].0, p[i].1, c.0, c.1, (p.len() - i) as nat),
        p[i].1 != c.1,
{
    hide(good);
    hide(ref_edge);
    hide(p_document);
    hide(entities_legal_characters);
    hide(entities_content);
    hide(entities_att_no_lt);
    hide(entities_att_text);
    hide(doc_split);
    hide(dtd_text);
    let k = p.len() as int;
    let last = p[k - 1];
    if i == k - 1 {
        assert(ref_path(x, p[i].0, p[i].1, c.0, c.1, 1));
    } else {
        assert(ref_path(x, p[i].0, p[i].1, last.0, last.1, (k - 1 - i) as nat));
        lemma_ref_path_snoc(x, p[i].0, p[i].1, last.0, last.1, c.0, c.1, (k - 1 - i) as nat);
    }
    assert(reachable(s, x, p[i].0, p[i].1));
    if p[i].1 == c.1 {
        assert(wfc_no_recursion()(s));
        assert(!ref_path(x, p[i].0, p[i].1, c.0, p[i].1, (k - i) as nat));
    }
}

/// A chain extended by a reachable reference that does not expand, by an edge from its last.
proof fn lemma_chain_step(s: Seq<u32>, x: Seq<u32>, p: Seq<(bool, Seq<u32>)>, c: (bool, Seq<u32>), k: nat)
    requires
        p_doc_ok(s),
        chain_ok(s, x, p),
        p.len() == k,
        k >= 1,
        reachable(s, x, c.0, c.1),
        !good(x, c.0, c.1),
        ref_edge(x, p[k - 1].0, p[k - 1].1, c.0, c.1),
    ensures
        chain_ok(s, x, p.push(c)),
{
    hide(reachable);
    hide(good);
    hide(ref_path);
    hide(p_doc_ok);
    let q = p.push(c);
    assert forall|i: int| #![trigger q[i]] 0 <= i < q.len() implies reachable(s, x, q[i].0, q[i].1) && !good(x, q[i].0, q[i].1) by {
        if i < p.len() {
            assert(q[i] == p[i]);
        }
    }
    assert forall|i: int, j: int|
        #![trigger q[i], q[j]]
        0 <= i < j < q.len() implies ref_path(x, q[i].0, q[i].1, q[j].0, q[j].1, (j - i) as nat) && q[i].1 != q[j].1 by {
        assert(q[i] == p[i]);
        if j < p.len() {
            assert(q[j] == p[j]);
        } else {
            assert(q[j] == c);
            lemma_chain_to(s, x, p, c, i);
        }
    }
}

/// A reachable reference that does not expand starts a chain of any length.
#[verifier::spinoff_prover]
proof fn lemma_chain(s: Seq<u32>, x: Seq<u32>, a: bool, n: Seq<u32>, k: nat) -> (p: Seq<(bool, Seq<u32>)>)
    requires
        p_doc_ok(s),
        reachable(s, x, a, n),
        !good(x, a, n),
    ensures
        p.len() == k + 1,
        chain_ok(s, x, p),
    decreases k,
{
    hide(p_doc_ok);
    hide(reachable);
    if k == 0 {
        let p = seq![(a, n)];
        assert(p[0] == (a, n));
        p
    } else {
        let p = lemma_chain(s, x, a, n, (k - 1) as nat);
        let last = p[k - 1];
        assert(reachable(s, x, last.0, last.1) && !good(x, last.0, last.1));
        let c = lemma_bad_child(s, x, last.0, last.1);
        let q = p.push(c);
        lemma_chain_step(s, x, p, c, k);
        q
    }
}

/// The part of `u` from `off` is in `a b`: `a` ends at `off2`.
proof fn lemma_tail(a: Lang, b: Lang, u: Seq<u32>, off: int) -> (off2: int)
    requires
        0 <= off <= u.len(),
        cat(a, b)(u.subrange(off, u.len() as int)),
    ensures
        off <= off2 <= u.len(),
        a(u.subrange(off, off2)),
        b(u.subrange(off2, u.len() as int)),
{
    let y = u.subrange(off, u.len() as int);
    let i = choose|i: int| 0 <= i <= y.len() && a(y.subrange(0, i)) && b(y.subrange(i, y.len() as int));
    assert(y.subrange(i, y.len() as int) =~= u.subrange(off + i, u.len() as int));
    assert(y.subrange(0, i) =~= u.subrange(off, off + i));
    off + i
}

/// The converse of `lemma_tail`.
proof fn lemma_untail(a: Lang, b: Lang, u: Seq<u32>, off: int, off2: int)
    requires
        0 <= off <= off2 <= u.len(),
        a(u.subrange(off, off2)),
        b(u.subrange(off2, u.len() as int)),
    ensures
        cat(a, b)(u.subrange(off, u.len() as int)),
{
    let y = u.subrange(off, u.len() as int);
    let i = off2 - off;
    assert(y.subrange(0, i) =~= u.subrange(off, off2));
    assert(y.subrange(i, y.len() as int) =~= u.subrange(off2, u.len() as int));
}

/// The name of an entity with replacement text is in the internal subset.
#[verifier::spinoff_prover]
proof fn lemma_name_in_subset(x: Seq<u32>, n: Seq<u32>, r: Seq<u32>)
    requires
        rt_of(x, n, r),
    ensures
        exists|i: int| 0 <= i && i + n.len() <= x.len() && #[trigger] x.subrange(i, i + n.len()) == n,
{
    hide(p_s);
    hide(entity_def_and);
    hide(int_subset_without_ge);
    hide(p_int_subset);
    hide(replacement_text);
    hide(p_name_grammar);
    let def = |t: Seq<u32>| replacement_text(t, r);
    let tail = cat(p_s(), cat(entity_def_and(def), cat(opt(p_s()), lit(str(">")))));
    assert(x.subrange(0, x.len() as int) =~= x);
    let a1 = lemma_tail(int_subset_without_ge(n), cat(ge_decl_def(n, def), p_int_subset()), x, 0);
    let a2 = lemma_tail(ge_decl_def(n, def), p_int_subset(), x, a1);
    let d = x.subrange(a1, a2);
    assert(d.subrange(0, d.len() as int) =~= d);
    let b1 = lemma_tail(lit(str("<!ENTITY")), cat(p_s(), cat(lit(n), tail)), d, 0);
    let b2 = lemma_tail(p_s(), cat(lit(n), tail), d, b1);
    let b3 = lemma_tail(lit(n), tail, d, b2);
    assert(d.subrange(b2, b3) == n);
    assert(x.subrange(a1 + b2, a1 + b2 + n.len()) =~= d.subrange(b2, b3));
}

/// Where the name `n` is in `x` (when it is).
pub open spec fn name_pos(x: Seq<u32>, n: Seq<u32>) -> int {
    choose|i: int| 0 <= i && i + n.len() <= x.len() && #[trigger] x.subrange(i, i + n.len()) == n
}

/// A number for the place of `n` in `x`: distinct names in `x` get distinct numbers, below
/// `(|x| + 1)^2`.
pub open spec fn name_code(x: Seq<u32>, n: Seq<u32>) -> int {
    name_pos(x, n) * (x.len() + 1) + name_pos(x, n) + n.len()
}

proof fn lemma_name_code(x: Seq<u32>, n1: Seq<u32>, r1: Seq<u32>, n2: Seq<u32>, r2: Seq<u32>)
    requires
        rt_of(x, n1, r1),
        rt_of(x, n2, r2),
    ensures
        0 <= name_code(x, n1) < (x.len() + 1) * (x.len() + 1),
        name_code(x, n1) == name_code(x, n2) ==> n1 == n2,
{
    lemma_name_in_subset(x, n1, r1);
    lemma_name_in_subset(x, n2, r2);
    let l = x.len() + 1;
    let s1 = name_pos(x, n1);
    let s2 = name_pos(x, n2);
    let e1 = s1 + n1.len();
    let e2 = s2 + n2.len();
    assert(0 <= s1 && e1 <= x.len());
    assert(0 <= s2 && e2 <= x.len());
    assert(0 <= s1 * l + e1 < l * l) by (nonlinear_arith)
        requires
            0 <= s1 <= e1 < l,
    ;
    if name_code(x, n1) == name_code(x, n2) {
        assert(s1 * l + e1 == s2 * l + e2);
        if s1 < s2 {
            assert(s1 * l + e1 < s2 * l + e2) by (nonlinear_arith)
                requires
                    s1 + 1 <= s2,
                    0 <= e1 < l,
                    0 <= e2,
            ;
        } else if s2 < s1 {
            assert(s2 * l + e2 < s1 * l + e1) by (nonlinear_arith)
                requires
                    s2 + 1 <= s1,
                    0 <= e2 < l,
                    0 <= e1,
            ;
        } else {
            assert(e1 == e2);
            assert(x.subrange(s1, e1) == n1);
            assert(x.subrange(s2, e2) == n2);
        }
    }
}

/// Distinct numbers below `n` are at most `n`.
proof fn lemma_pigeonhole(cs: Seq<int>, n: int)
    requires
        0 <= n,
        cs.no_duplicates(),
        forall|i: int| 0 <= i < cs.len() ==> 0 <= #[trigger] cs[i] < n,
    ensures
        cs.len() <= n,
{
    cs.unique_seq_to_set();
    lemma_int_range(0, n);
    assert forall|v: int| cs.to_set().contains(v) implies set_int_range(0, n).contains(v) by {
        assert(cs.contains(v));
        let i = choose|i: int| 0 <= i < cs.len() && cs[i] == v;
        assert(0 <= cs[i] < n);
    }
    assert(cs.to_set().subset_of(set_int_range(0, n)));
    lemma_len_subset(cs.to_set(), set_int_range(0, n));
}

/// Every reachable reference expands, at some fuel (WFC No Recursion: a path of references
/// that do not expand would repeat a name).
pub proof fn lemma_reachable_good(s: Seq<u32>, x: Seq<u32>, a: bool, n: Seq<u32>)
    requires
        p_doc_ok(s),
        reachable(s, x, a, n),
    ensures
        good(x, a, n),
{
    hide(reachable);
    hide(p_doc_ok);
    hide(crate::expansion::doc_split);
    if !good(x, a, n) {
        let l: int = x.len() as int + 1;
        let k: int = l * l;
        assert(k >= 0) by (nonlinear_arith)
            requires
                l >= 0,
                k == l * l,
        ;
        let p = lemma_chain(s, x, a, n, k as nat);
        assert forall|i: int| #![trigger p[i]] 0 <= i < p.len() implies exists|r: Seq<u32>| rt_of(x, p[i].1, r) by {
            assert(!good(x, p[i].0, p[i].1));
            if !exists|r: Seq<u32>| rt_of(x, p[i].1, r) {
                lemma_good_plain(x, p[i].0, p[i].1);
            }
        }
        let cs = Seq::new(p.len(), |i: int| name_code(x, p[i].1));
        assert forall|i: int| 0 <= i < cs.len() implies 0 <= #[trigger] cs[i] < k by {
            let r = choose|r: Seq<u32>| rt_of(x, p[i].1, r);
            lemma_name_code(x, p[i].1, r, p[i].1, r);
        }
        assert forall|i: int, j: int| 0 <= i < cs.len() && 0 <= j < cs.len() && i != j implies cs[i] != cs[j] by {
            let r1 = choose|r: Seq<u32>| rt_of(x, p[i].1, r);
            let r2 = choose|r: Seq<u32>| rt_of(x, p[j].1, r);
            lemma_name_code(x, p[i].1, r1, p[j].1, r2);
            if i < j {
                assert(p[i].1 != p[j].1);
            } else {
                assert(p[j].1 != p[i].1);
            }
        }
        assert(cs.no_duplicates());
        lemma_pigeonhole(cs, k);
    }
}

// --- Existence: the document's internal subset -------------------------------------------------

/// The part `('[' intSubset ']' S?)?` of [28] `doctypedecl` is a `subset_part` of its
/// internal subset.
proof fn lemma_subset_x(z: Seq<u32>) -> (x: Seq<u32>)
    requires
        opt(cat(lit(str("[")), cat(p_int_subset(), cat(lit(str("]")), opt(p_s())))))(z),
    ensures
        subset_part(x, p_int_subset())(z),
{
    hide(p_int_subset);
    hide(p_s);
    if z.len() == 0 {
        let x = Seq::<u32>::empty();
        assert(empty_when_empty(x)(z));
        x
    } else {
        assert(z.subrange(0, z.len() as int) =~= z);
        let b1 = lemma_tail(lit(str("[")), cat(p_int_subset(), cat(lit(str("]")), opt(p_s()))), z, 0);
        let b2 = lemma_tail(p_int_subset(), cat(lit(str("]")), opt(p_s())), z, b1);
        let x = z.subrange(b1, b2);
        assert(exactly(x, p_int_subset())(z.subrange(b1, b2)));
        lemma_untail(exactly(x, p_int_subset()), cat(lit(str("]")), opt(p_s())), z, b1, b2);
        lemma_untail(lit(str("[")), cat(exactly(x, p_int_subset()), cat(lit(str("]")), opt(p_s()))), z, 0, b1);
        x
    }
}

/// Every [28] `doctypedecl` is a `doctypedecl_with` its internal subset.
proof fn lemma_doctype_x(d: Seq<u32>) -> (x: Seq<u32>)
    requires
        p_doctypedecl()(d),
    ensures
        doctypedecl_with(x)(d),
{
    hide(p_int_subset);
    hide(p_name_grammar);
    hide(p_s);
    hide(crate::entity_decl::p_external_id);
    let ld = lit(str("<!DOCTYPE"));
    let nm = p_name_grammar();
    let ext = opt(cat(p_s(), crate::entity_decl::p_external_id()));
    let os = opt(p_s());
    let gt = lit(str(">"));
    let inner = cat(lit(str("[")), cat(p_int_subset(), cat(lit(str("]")), opt(p_s()))));
    let sub = opt(inner);
    assert(d.subrange(0, d.len() as int) =~= d);
    let a1 = lemma_tail(ld, cat(p_s(), cat(nm, cat(ext, cat(os, cat(sub, gt))))), d, 0);
    let a2 = lemma_tail(p_s(), cat(nm, cat(ext, cat(os, cat(sub, gt)))), d, a1);
    let a3 = lemma_tail(nm, cat(ext, cat(os, cat(sub, gt))), d, a2);
    let a4 = lemma_tail(ext, cat(os, cat(sub, gt)), d, a3);
    let a5 = lemma_tail(os, cat(sub, gt), d, a4);
    let a6 = lemma_tail(sub, gt, d, a5);
    let z = d.subrange(a5, a6);
    let x = lemma_subset_x(z);
    let sp = subset_part(x, p_int_subset());
    assert(sp(z));
    lemma_untail(sp, gt, d, a5, a6);
    lemma_untail(os, cat(sp, gt), d, a4, a5);
    lemma_untail(ext, cat(os, cat(sp, gt)), d, a3, a4);
    lemma_untail(nm, cat(ext, cat(os, cat(sp, gt))), d, a2, a3);
    lemma_untail(p_s(), cat(nm, cat(ext, cat(os, cat(sp, gt)))), d, a1, a2);
    lemma_untail(ld, cat(p_s(), cat(nm, cat(ext, cat(os, cat(sp, gt))))), d, 0, a1);
    x
}

/// The part `(doctypedecl Misc*)?` of [22] `prolog` with its internal subset.
proof fn lemma_od_x(w: Seq<u32>) -> (x: Seq<u32>)
    requires
        opt(cat(p_doctypedecl(), star(p_misc())))(w),
    ensures
        alt(cat(doctypedecl_with(x), star(p_misc())), empty_when_empty(x))(w),
{
    hide(p_doctypedecl);
    hide(doctypedecl_with);
    hide(p_misc);
    let ms = star(p_misc());
    if w.len() == 0 {
        let x = Seq::<u32>::empty();
        assert(empty_when_empty(x)(w));
        x
    } else {
        assert(w.subrange(0, w.len() as int) =~= w);
        let c3 = lemma_tail(p_doctypedecl(), ms, w, 0);
        let x = lemma_doctype_x(w.subrange(0, c3));
        lemma_untail(doctypedecl_with(x), ms, w, 0, c3);
        x
    }
}

/// Every [22] `prolog` is a `prolog_with` its internal subset.
proof fn lemma_prolog_x(u: Seq<u32>) -> (x: Seq<u32>)
    requires
        p_prolog()(u),
    ensures
        prolog_with(x)(u),
{
    hide(p_doctypedecl);
    hide(doctypedecl_with);
    hide(p_xml_decl);
    hide(p_misc);
    let xd = opt(p_xml_decl());
    let ms = star(p_misc());
    let od = opt(cat(p_doctypedecl(), ms));
    assert(u.subrange(0, u.len() as int) =~= u);
    let c1 = lemma_tail(xd, cat(ms, od), u, 0);
    let c2 = lemma_tail(ms, od, u, c1);
    let w = u.subrange(c2, u.len() as int);
    let x = lemma_od_x(w);
    let al = alt(cat(doctypedecl_with(x), ms), empty_when_empty(x));
    assert(al(w));
    lemma_untail(ms, al, u, c1, c2);
    lemma_untail(xd, cat(ms, al), u, 0, c1);
    x
}

/// A [1] `document` splits into a prolog with an internal subset, its element and `Misc*`.
pub(crate) proof fn lemma_doc_split_exists(s: Seq<u32>) -> (r: (Seq<u32>, int, int))
    requires
        p_document()(s),
    ensures
        doc_split(s, r.0, r.1, r.2),
        p_element()(s.subrange(r.1, r.2)),
{
    assert(s.subrange(0, s.len() as int) =~= s);
    let i = lemma_tail(p_prolog(), cat(p_element(), star(p_misc())), s, 0);
    let j = lemma_tail(p_element(), star(p_misc()), s, i);
    let x = lemma_prolog_x(s.subrange(0, i));
    assert(doc_split_raw(s, x, i, j));
    (dtd_text(s, x), i, j)
}

/// **T4a, part 1 (existence)**: a document that satisfies [1] and the five constraints has an
/// expansion.
pub proof fn lemma_doc_expansion_exists(s: Seq<u32>)
    requires
        p_doc_ok(s),
    ensures
        exists|e: Seq<u32>| doc_expansion(s, e),
{
    let (x, i, j) = lemma_doc_split_exists(s);
    let u = s.subrange(i, j);
    lemma_element_refs_iff(u);
    let ns = choose|ns: Seq<(bool, Seq<u32>)>| #[trigger] element_refs()(u, ns);
    assert forall|k: int| 0 <= k < ns.len() implies good(x, #[trigger] ns[k].0, ns[k].1) by {
        assert(reachable(s, x, ns[k].0, ns[k].1));
        lemma_reachable_good(s, x, ns[k].0, ns[k].1);
    }
    let f = lemma_common_fuel(x, ns);
    let inner = exp_at(x, f);
    lemma_expand_sims(inner);
    assert(element_t(nothing(), nothing(), name_leaf(false), name_leaf(true))(u, ns) && all_expand(inner)(ns));
    let t = choose|t: Seq<u32>| #[trigger] element_t(copy(), char_of_ref(), exp_leaf(inner, false), exp_leaf(inner, true))(u, t) && any_rel()(u, ns, t);
    let e = s.subrange(0, i) + t + s.subrange(j, s.len() as int);
    assert(doc_split(s, x, i, j) && element_t(copy(), char_of_ref(), exp_leaf(exp_at(x, f), false), exp_leaf(exp_at(x, f), true))(
        s.subrange(i, j),
        t,
    ) && e == s.subrange(0, i) + t + s.subrange(j, s.len() as int));
    assert(doc_expansion(s, e));
}

// --- T4a ----------------------------------------------------------------------------------------

/// T4a for one document and budget.
proof fn lemma_t4a_at(s: Seq<u32>, b: Budget)
    ensures
        spec_expansion_result(s, b) == ExpansionResult::WithinBudget ==> {
            &&& exists|e: Seq<u32>| doc_expansion(s, e)
            &&& forall|e: Seq<u32>| #[trigger] doc_expansion(s, e) ==> e.len() <= s.len() + b.max_size as nat
            &&& forall|m: (nat, nat, nat)|
                #[trigger] doc_measures(s, m) ==> m.0 <= b.max_depth as nat && m.1 <= b.max_count as nat && m.2
                    <= b.max_size as nat
        },
        forall|l: Limit|
            #[trigger] spec_expansion_result(s, b) == ExpansionResult::ResourceLimit(l) ==> dtd_limit(s, b, l) || ((exists|e: Seq<u32>|
                doc_expansion(s, e)) && wfc_no_recursion()(s) && entities_content()(s) && entities_att_text()(s) && exceeds(s, b, l)),
        forall|b2: Budget|
            spec_expansion_result(s, b) == ExpansionResult::WithinBudget && b.max_depth <= b2.max_depth && b.max_count
                <= b2.max_count && b.max_size <= b2.max_size ==> #[trigger] spec_expansion_result(s, b2)
                == ExpansionResult::WithinBudget,
{
    hide(doc_expansion);
    hide(doc_measures);
    hide(exceeds);
    hide(dtd_fails);
    hide(dtd_limit);
    hide(dtd_text);
    hide(p_document);
    hide(wfc_no_recursion);
    hide(entities_legal_characters);
    hide(entities_content);
    hide(entities_att_no_lt);
    hide(entities_att_text);
    if spec_expansion_result(s, b) == ExpansionResult::WithinBudget {
        lemma_within_not_exceeds(s, b);
        lemma_doc_expansion_exists(s);
        assert forall|e: Seq<u32>| #[trigger] doc_expansion(s, e) implies e.len() <= s.len() + b.max_size as nat by {
            assert(p_doc_ok(s));
            lemma_doc_expansion_bound(s, e, b);
            let m = choose|m: (nat, nat, nat)| #[trigger] doc_measures(s, m) && e.len() <= s.len() + m.2;
            lemma_t4a_measures(s, b, m);
        }
        assert forall|m: (nat, nat, nat)| #[trigger] doc_measures(s, m) implies m.0 <= b.max_depth as nat && m.1 <= b.max_count as nat && m.2
            <= b.max_size as nat by {
            lemma_t4a_measures(s, b, m);
        }
    }
    assert forall|l: Limit| #[trigger] spec_expansion_result(s, b) == ExpansionResult::ResourceLimit(l) implies dtd_limit(s, b, l) || ((exists|e: Seq<u32>|
        doc_expansion(s, e)) && wfc_no_recursion()(s) && entities_content()(s) && entities_att_text()(s) && exceeds(s, b, l)) by {
        lemma_t4a_limit(s, b, l);
        if !dtd_limit(s, b, l) {
            lemma_doc_expansion_exists(s);
            assert(p_doc_ok(s));
            assert(wfc_no_recursion()(s));
            assert(entities_content()(s) && entities_att_text()(s));
        }
    }
    assert forall|b2: Budget|
        spec_expansion_result(s, b) == ExpansionResult::WithinBudget && b.max_depth <= b2.max_depth && b.max_count <= b2.max_count
            && b.max_size <= b2.max_size implies #[trigger] spec_expansion_result(s, b2) == ExpansionResult::WithinBudget by {
        lemma_t4a_monotone(s, b, b2);
    }
}

/// **Theorem T4a** (`expansion::t4a_statement`, decision 0006), proven.
pub proof fn lemma_t4a()
    ensures
        t4a_statement(),
{
    hide(doc_expansion);
    hide(doc_measures);
    hide(exceeds);
    hide(dtd_fails);
    hide(dtd_limit);
    hide(dtd_text);
    hide(p_document);
    hide(wfc_no_recursion);
    hide(entities_legal_characters);
    hide(entities_content);
    hide(entities_att_no_lt);
    hide(entities_att_text);
    assert forall|s: Seq<u32>, b: Budget|
        {
            &&& spec_expansion_result(s, b) == ExpansionResult::WithinBudget ==> {
                &&& exists|e: Seq<u32>| doc_expansion(s, e)
                &&& forall|e: Seq<u32>| #[trigger] doc_expansion(s, e) ==> e.len() <= s.len() + b.max_size as nat
                &&& forall|m: (nat, nat, nat)|
                    #[trigger] doc_measures(s, m) ==> m.0 <= b.max_depth as nat && m.1 <= b.max_count as nat && m.2
                        <= b.max_size as nat
            }
            &&& forall|l: Limit|
                #[trigger] spec_expansion_result(s, b) == ExpansionResult::ResourceLimit(l) ==> dtd_limit(s, b, l) || ((exists|e: Seq<u32>|
                    doc_expansion(s, e)) && wfc_no_recursion()(s) && entities_content()(s) && entities_att_text()(s) && exceeds(s, b, l))
            &&& forall|b2: Budget|
                spec_expansion_result(s, b) == ExpansionResult::WithinBudget && b.max_depth <= b2.max_depth && b.max_count
                    <= b2.max_count && b.max_size <= b2.max_size ==> #[trigger] spec_expansion_result(s, b2)
                    == ExpansionResult::WithinBudget
        } by {
        lemma_t4a_at(s, b);
    }
}

} // verus!
