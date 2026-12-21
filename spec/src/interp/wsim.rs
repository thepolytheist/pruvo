//! The weight of the raw tree against its references (decision 0022, fact 3): the events of a
//! tree, each counted once with its specified attributes' names and values, weigh at most three
//! times the text they are read from plus three times the size of the measures of the references
//! that text holds (`expansion::measure_at`). The defaulted attributes are charged by the budget
//! separately (`interp::dweight`).
//!
//! The proof follows `interp::notree`: a simulation from a trace of the tree to a trace of its
//! references, here with a relation that bounds the weight (`brel`). A start tag weighs its
//! specified attributes, each at most its name and its value as written plus its references'
//! size (`interp::treeweight::lemma_value_bound`); a reference in content weighs what its
//! replacement text does, by induction on the depth of references (`lemma_nodes_bounded`).

#[cfg(verus_only)]
use crate::common::p_att_value;
#[cfg(verus_only)]
use crate::common::p_s;
#[cfg(verus_only)]
use crate::element::{p_empty_elem_tag, p_stag};
#[cfg(verus_only)]
use crate::expansion::{
    att_value_t, combine_measures, empty_elem_tag_t, name_leaf, nothing, stag_t,
};
#[cfg(verus_only)]
use crate::grammar::*;
#[cfg(verus_only)]
use crate::interp::content::{Event, ser_node};
#[cfg(verus_only)]
use crate::interp::notree::{gv, tag_refs_t};
#[cfg(verus_only)]
use crate::interp::refscan::RefT;
#[cfg(verus_only)]
use crate::interp::simtrace::{
    Rel, lemma_sim_alt, lemma_sim_cat, lemma_sim_lang, lemma_sim_opt, lemma_sim_star, rel_ok, sim,
};
#[cfg(verus_only)]
use crate::interp::t4a::lemma_combine_size;
#[cfg(verus_only)]
use crate::interp::treetags::{lemma_ser_one, lemma_ser_seq_app, ser_seq};
#[cfg(verus_only)]
use crate::interp::treeweight::{lemma_collapse_len, lemma_value_bound, ma};
#[cfg(verus_only)]
use crate::names::p_name_grammar;
#[cfg(verus_only)]
use crate::normalize::{att_collapse, att_norm, att_type_of, att_value_norm};
#[cfg(verus_only)]
use crate::prolog::p_eq;
#[cfg(verus_only)]
use crate::traced::*;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;

verus! {

// --- Weights ------------------------------------------------------------------------------------------

/// The specified attributes among `a[..k]`, each its name, its value and one.
pub open spec fn spw(a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        spw(a, k - 1) + if a[k - 1].specified {
            a[k - 1].name.len() + a[k - 1].value.len() + 1
        } else {
            0nat
        }
    }
}

/// The defaulted attributes among `a[..k]`, each its name, its value and one.
pub open spec fn dfw(a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        dfw(a, k - 1) + if a[k - 1].specified {
            0nat
        } else {
            a[k - 1].name.len() + a[k - 1].value.len() + 1
        }
    }
}

/// An event's weight without its defaulted attributes: one, and a start event's specified
/// attributes and its element type after the first character, `nl`.
pub open spec fn wa(e: Event) -> nat {
    1 + match e {
        Event::Start(n, a) => nl(n) + spw(a, a.len() as int),
        _ => 0nat,
    }
}

/// A name's length after its first character.
pub open spec fn nl(n: Seq<u32>) -> nat {
    if n.len() > 0 {
        (n.len() - 1) as nat
    } else {
        0
    }
}

/// An event's defaulted attributes.
pub open spec fn wd(e: Event) -> nat {
    match e {
        Event::Start(_, a) => dfw(a, a.len() as int),
        _ => 0nat,
    }
}

/// The events' weights `w`, summed.
pub open spec fn esum(w: spec_fn(Event) -> nat, e: Seq<Event>) -> nat
    decreases e.len(),
{
    if e.len() == 0 {
        0
    } else {
        w(e[0]) + esum(w, e.subrange(1, e.len() as int))
    }
}

pub open spec fn waf() -> spec_fn(Event) -> nat {
    |e: Event| wa(e)
}

pub open spec fn wdf() -> spec_fn(Event) -> nat {
    |e: Event| wd(e)
}

pub proof fn lemma_esum_cat(w: spec_fn(Event) -> nat, a: Seq<Event>, b: Seq<Event>)
    ensures
        esum(w, a + b) == esum(w, a) + esum(w, b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        let a1 = a.subrange(1, a.len() as int);
        lemma_esum_cat(w, a1, b);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a1 + b);
        assert((a + b)[0] == a[0]);
    }
}

/// One event's weight.
pub proof fn lemma_esum_one(w: spec_fn(Event) -> nat, e: Event)
    ensures
        esum(w, seq![e]) == w(e),
{
    reveal_with_fuel(esum, 2);
    assert(seq![e].subrange(1, 1) =~= Seq::<Event>::empty());
}

/// A node of a trace, before text is merged: an empty text weighs nothing, any other text one.
pub open spec fn nw(n: RawNode) -> nat {
    match n {
        RawNode::Text(t) => if t.len() == 0 {
            0nat
        } else {
            1nat
        },
        _ => esum(waf(), ser_node(n)),
    }
}

/// A trace's nodes, before text is merged.
pub open spec fn tw(ns: Seq<RawNode>) -> nat
    decreases ns.len(),
{
    if ns.len() == 0 {
        0
    } else {
        nw(ns[0]) + tw(ns.subrange(1, ns.len() as int))
    }
}

pub proof fn lemma_tw_cat(a: Seq<RawNode>, b: Seq<RawNode>)
    ensures
        tw(a + b) == tw(a) + tw(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        let a1 = a.subrange(1, a.len() as int);
        lemma_tw_cat(a1, b);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a1 + b);
        assert((a + b)[0] == a[0]);
    }
}

pub proof fn lemma_tw_one(x: RawNode)
    ensures
        tw(seq![x]) == nw(x),
{
    reveal_with_fuel(tw, 2);
    assert(seq![x].subrange(1, 1) =~= Seq::<RawNode>::empty());
}

/// The events of a node in front of others.
proof fn lemma_ser_cons(x: RawNode, ys: Seq<RawNode>)
    ensures
        ser_seq(seq![x] + ys) == ser_node(x) + ser_seq(ys),
{
    lemma_ser_seq_app(seq![x], ys);
    lemma_ser_one(x);
}

/// **Merging text never adds weight.**
pub proof fn lemma_merge_w(ns: Seq<RawNode>)
    ensures
        esum(waf(), ser_seq(merge_text(ns))) <= tw(ns),
    decreases ns.len(),
{
    if ns.len() == 0 {
        assert(merge_text(ns) == Seq::<RawNode>::empty());
        assert(ser_seq(Seq::<RawNode>::empty()) == Seq::<Event>::empty());
    } else {
        let rest = ns.subrange(1, ns.len() as int);
        lemma_merge_w(rest);
        let mr = merge_text(rest);
        let w = waf();
        match ns[0] {
            RawNode::Text(t) => {
                if t.len() == 0 {
                    assert(merge_text(ns) == mr);
                } else if mr.len() > 0 && mr[0] is Text {
                    let mr1 = mr.subrange(1, mr.len() as int);
                    let y = RawNode::Text(t + mr[0]->Text_0);
                    assert(merge_text(ns) == seq![y] + mr1);
                    lemma_ser_cons(y, mr1);
                    assert(mr =~= seq![mr[0]] + mr1);
                    lemma_ser_cons(mr[0], mr1);
                    lemma_esum_cat(w, ser_node(y), ser_seq(mr1));
                    lemma_esum_cat(w, ser_node(mr[0]), ser_seq(mr1));
                    lemma_esum_one(w, Event::Text(t + mr[0]->Text_0));
                    lemma_esum_one(w, Event::Text(mr[0]->Text_0));
                } else {
                    let y = RawNode::Text(t);
                    assert(merge_text(ns) == seq![y] + mr);
                    lemma_ser_cons(y, mr);
                    lemma_esum_cat(w, ser_node(y), ser_seq(mr));
                    lemma_esum_one(w, Event::Text(t));
                }
            },
            _ => {
                assert(merge_text(ns) == seq![ns[0]] + mr);
                lemma_ser_cons(ns[0], mr);
                lemma_esum_cat(w, ser_node(ns[0]), ser_seq(mr));
            },
        }
    }
}

/// An element weighs its start and end events, its specified attributes and its children.
pub proof fn lemma_elem_w(w: spec_fn(Event) -> nat, e: RawElement)
    ensures
        esum(w, ser_node(RawNode::Element(e))) == w(Event::Start(e.name, e.attributes)) + esum(w, ser_seq(e.children)) + w(Event::End),
{
    let x = RawNode::Element(e);
    crate::interp::treetags::lemma_ser_children(e, e.children.len());
    assert(e.children.subrange(0, e.children.len() as int) =~= e.children);
    let st = seq![Event::Start(e.name, e.attributes)];
    let en = seq![Event::End];
    let cs = ser_seq(e.children);
    assert(ser_node(x) == st + cs + en);
    lemma_esum_cat(w, st + cs, en);
    lemma_esum_cat(w, st, cs);
    lemma_esum_one(w, Event::Start(e.name, e.attributes));
    lemma_esum_one(w, Event::End);
}

// --- Relations that bound a weight ---------------------------------------------------------------------

/// `w` adds up over concatenation.
pub open spec fn additive<A>(w: spec_fn(Seq<A>) -> nat) -> bool {
    &&& w(Seq::empty()) == 0
    &&& forall|a: Seq<A>, b: Seq<A>| #[trigger] w(a + b) == w(a) + w(b)
}

/// `g` holds of every part of a trace it holds of.
pub open spec fn subclosed<A>(g: spec_fn(Seq<A>) -> bool) -> bool {
    forall|o: Seq<A>, i: int, j: int| g(o) && 0 <= i <= j <= o.len() ==> #[trigger] g(o.subrange(i, j))
}

/// The trace `o` of `s` weighs, by `w`, at most `c` times `s` and the size of measures over `x` of
/// the references `ns`.
pub open spec fn brel<A>(x: Seq<u32>, c: nat, w: spec_fn(Seq<A>) -> nat) -> Rel<A, RefT> {
    |s: Seq<u32>, o: Seq<A>, ns: Seq<RefT>|
        exists|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ns.len() && (forall|k: int| 0 <= k < ns.len() ==> ma(x)(ns[k].0, ns[k].1, #[trigger] ms[k])) && w(o) <= c * s.len()
                + c * combine_measures(ms).2
}

/// The measures `ms` bound the weight `v` of a trace of `s`.
pub proof fn lemma_brel_intro<A>(x: Seq<u32>, c: nat, w: spec_fn(Seq<A>) -> nat, s: Seq<u32>, o: Seq<A>, ns: Seq<RefT>, ms: Seq<(nat, nat, nat)>)
    requires
        ms.len() == ns.len(),
        forall|k: int| 0 <= k < ns.len() ==> ma(x)(ns[k].0, ns[k].1, #[trigger] ms[k]),
        w(o) <= c * s.len() + c * combine_measures(ms).2,
    ensures
        brel(x, c, w)(s, o, ns),
{
}

pub proof fn lemma_brel_ok<A>(x: Seq<u32>, c: nat, w: spec_fn(Seq<A>) -> nat, g: spec_fn(Seq<A>) -> bool)
    requires
        additive(w),
        subclosed(g),
    ensures
        rel_ok(brel(x, c, w), g),
{
    reveal(rel_ok);
    let r = brel(x, c, w);
    let e = Seq::<(nat, nat, nat)>::empty();
    assert(combine_measures(e).2 == 0);
    assert(r(Seq::empty(), Seq::empty(), Seq::empty()));
    assert forall|s1: Seq<u32>, o1: Seq<A>, p1: Seq<RefT>, s2: Seq<u32>, o2: Seq<A>, p2: Seq<RefT>|
        #![trigger r(s1 + s2, o1 + o2, p1 + p2)]
        r(s1, o1, p1) && r(s2, o2, p2) implies r(s1 + s2, o1 + o2, p1 + p2) by {
        let ms1 = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == p1.len() && (forall|k: int| 0 <= k < p1.len() ==> ma(x)(p1[k].0, p1[k].1, #[trigger] ms[k])) && w(o1) <= c
                * s1.len() + c * combine_measures(ms).2;
        let ms2 = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == p2.len() && (forall|k: int| 0 <= k < p2.len() ==> ma(x)(p2[k].0, p2[k].1, #[trigger] ms[k])) && w(o2) <= c
                * s2.len() + c * combine_measures(ms).2;
        let ms = ms1 + ms2;
        let p = p1 + p2;
        lemma_combine_size(ms1, ms2);
        assert forall|k: int| 0 <= k < p.len() implies ma(x)(p[k].0, p[k].1, #[trigger] ms[k]) by {
            if k < p1.len() {
                assert(ms[k] == ms1[k]);
                assert(p[k] == p1[k]);
            } else {
                assert(ms[k] == ms2[k - p1.len()]);
                assert(p[k] == p2[k - p1.len()]);
            }
        }
        let a = s1.len();
        let b = s2.len();
        let ca = combine_measures(ms1).2;
        let cb = combine_measures(ms2).2;
        assert(c * (a + b) + c * (ca + cb) == (c * a + c * ca) + (c * b + c * cb)) by (nonlinear_arith);
        assert(w(o1 + o2) == w(o1) + w(o2));
        assert((s1 + s2).len() == a + b);
        lemma_brel_intro(x, c, w, s1 + s2, o1 + o2, p, ms);
    }
}

/// The weight of trace nodes.
pub open spec fn twf() -> spec_fn(Seq<RawNode>) -> nat {
    |o: Seq<RawNode>| tw(o)
}

pub proof fn lemma_twf_additive()
    ensures
        additive(twf()),
{
    assert(tw(Seq::<RawNode>::empty()) == 0);
    assert forall|a: Seq<RawNode>, b: Seq<RawNode>| #[trigger] twf()(a + b) == twf()(a) + twf()(b) by {
        lemma_tw_cat(a, b);
    }
}

// --- The parts of a tag --------------------------------------------------------------------------------

/// The length of the normalized value of the [10] `AttValue` `v` over `x`.
pub open spec fn nvl(x: Seq<u32>, v: Seq<u32>) -> nat {
    (choose|u: Seq<u32>| att_value_norm(x, v, u)).len()
}

/// A part of a tag: a value weighs its normalized value and one, a name its length.
pub open spec fn pwt(x: Seq<u32>, p: Seq<u32>) -> nat {
    if p_att_value()(p) {
        nvl(x, p) + 1
    } else {
        p.len()
    }
}

/// The parts `ps`, weighed.
pub open spec fn pw(x: Seq<u32>, ps: Seq<Seq<u32>>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        pwt(x, ps[0]) + pw(x, ps.subrange(1, ps.len() as int))
    }
}

pub proof fn lemma_pw_cat(x: Seq<u32>, a: Seq<Seq<u32>>, b: Seq<Seq<u32>>)
    ensures
        pw(x, a + b) == pw(x, a) + pw(x, b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        let a1 = a.subrange(1, a.len() as int);
        lemma_pw_cat(x, a1, b);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a1 + b);
        assert((a + b)[0] == a[0]);
    }
}

pub proof fn lemma_pw_one(x: Seq<u32>, p: Seq<u32>)
    ensures
        pw(x, seq![p]) == pwt(x, p),
{
    reveal_with_fuel(pw, 2);
    assert(seq![p].subrange(1, 1) =~= Seq::<Seq<u32>>::empty());
}

pub open spec fn pwf(x: Seq<u32>) -> spec_fn(Seq<Seq<u32>>) -> nat {
    |ps: Seq<Seq<u32>>| pw(x, ps)
}

pub proof fn lemma_pwf_additive(x: Seq<u32>)
    ensures
        additive(pwf(x)),
{
    assert(pw(x, Seq::<Seq<u32>>::empty()) == 0);
    assert forall|a: Seq<Seq<u32>>, b: Seq<Seq<u32>>| #[trigger] pwf(x)(a + b) == pwf(x)(a) + pwf(x)(b) by {
        lemma_pw_cat(x, a, b);
    }
}

proof fn lemma_gv_subclosed(x: Seq<u32>)
    ensures
        subclosed(gv(x)),
{
    assert forall|o: Seq<Seq<u32>>, i: int, j: int| gv(x)(o) && 0 <= i <= j <= o.len() implies #[trigger] gv(x)(o.subrange(i, j)) by {
        assert forall|k: int| 0 <= k < o.subrange(i, j).len() && #[trigger] p_att_value()(o.subrange(i, j)[k]) implies exists|u: Seq<u32>|
            att_value_norm(x, o.subrange(i, j)[k], u) by {
            assert(o.subrange(i, j)[k] == o[i + k]);
        }
    }
}

/// **The parts of a tag weigh at most twice the tag and its references' size.**
proof fn lemma_sim_parts(x: Seq<u32>)
    ensures
        sim(tag_parts_t(), tag_refs_t(), brel(x, 2, pwf(x)), gv(x)),
{
    let np = nothing::<RefT>();
    let r = brel(x, 2, pwf(x));
    let g = gv(x);
    lemma_pwf_additive(x);
    lemma_gv_subclosed(x);
    lemma_brel_ok(x, 2, pwf(x), g);
    let one = |s: Seq<u32>| seq![s];
    let nq = nothing::<Seq<u32>>();
    let e = Seq::<(nat, nat, nat)>::empty();
    let en = Seq::<RefT>::empty();
    assert(combine_measures(e).2 == 0);
    assert forall|s: Seq<u32>| #[trigger] r(s, nq(s), np(s)) by {
        assert(pw(x, Seq::<Seq<u32>>::empty()) == 0);
        lemma_brel_intro(x, 2, pwf(x), s, nq(s), np(s), e);
    }
    assert forall|s: Seq<u32>| p_name_grammar()(s) implies #[trigger] r(s, one(s), np(s)) by {
        crate::interp::notree::lemma_name_not_value(s);
        lemma_pw_one(x, s);
        lemma_brel_intro(x, 2, pwf(x), s, one(s), np(s), e);
    }
    lemma_sim_lang(lit(str("<")), nq, np, r, g);
    lemma_sim_lang(p_name_grammar(), one, np, r, g);
    lemma_sim_lang(p_s(), nq, np, r, g);
    lemma_sim_lang(p_eq(), nq, np, r, g);
    lemma_sim_lang(lit(str(">")), nq, np, r, g);
    lemma_sim_lang(lit(str("/>")), nq, np, r, g);
    let av = t_lang(p_att_value(), one);
    let avr = att_value_t(np, np, name_leaf(true));
    assert(sim(av, avr, r, g)) by {
        assert forall|s: Seq<u32>, o: Seq<Seq<u32>>| #[trigger] av(s, o) && g(o) implies exists|o2: Seq<RefT>| #[trigger] avr(s, o2) && r(s, o, o2) by {
            assert(o[0] == s);
            assert(o =~= seq![s]);
            let u = choose|u: Seq<u32>| att_value_norm(x, s, u);
            crate::interp::refscan::lemma_att_value_refs_scan();
            assert(np == crate::interp::refscan::np());
            let ns = crate::interp::refscan::scan(false, crate::interp::refscan::Sc::Tag, s).1;
            assert(avr(s, ns));
            let (f, ms) = lemma_value_bound(x, s, u, ns);
            assert forall|k: int| 0 <= k < ns.len() implies ma(x)(ns[k].0, ns[k].1, #[trigger] ms[k]) by {
                assert(crate::expansion::measure_at(x, f)(ns[k].0, ns[k].1, ms[k]));
            }
            lemma_pw_one(x, s);
            assert(nvl(x, s) == u.len());
            lemma_brel_intro(x, 2, pwf(x), s, o, ns, ms);
        }
    }
    let eqv = t_cat(t_lang(p_eq(), nq), av);
    let eqr = t_cat(t_lang(p_eq(), np), avr);
    lemma_sim_cat(t_lang(p_eq(), nq), av, t_lang(p_eq(), np), avr, r, g);
    let nv = t_cat(t_lang(p_name_grammar(), one), eqv);
    let nr = t_cat(t_lang(p_name_grammar(), np), eqr);
    lemma_sim_cat(t_lang(p_name_grammar(), one), eqv, t_lang(p_name_grammar(), np), eqr, r, g);
    assert(crate::expansion::attribute_t(np, np, name_leaf(true)) == nr);
    let piece = t_cat(t_lang(p_s(), nq), nv);
    let piecer = t_cat(t_lang(p_s(), np), nr);
    lemma_sim_cat(t_lang(p_s(), nq), nv, t_lang(p_s(), np), nr, r, g);
    lemma_sim_star(piece, piecer, r, g);
    let os = t_opt(t_lang(p_s(), nq));
    let osr = t_opt(t_lang(p_s(), np));
    lemma_sim_opt(t_lang(p_s(), nq), t_lang(p_s(), np), r, g);
    let gts = t_alt(t_lang(lit(str(">")), nq), t_lang(lit(str("/>")), nq));
    let gtr = t_alt(t_lang(lit(str(">")), np), t_lang(lit(str("/>")), np));
    lemma_sim_alt(t_lang(lit(str(">")), nq), t_lang(lit(str("/>")), nq), t_lang(lit(str(">")), np), t_lang(lit(str("/>")), np), r, g);
    lemma_sim_cat(os, gts, osr, gtr, r, g);
    lemma_sim_cat(t_star(piece), t_cat(os, gts), t_star(piecer), t_cat(osr, gtr), r, g);
    lemma_sim_cat(t_lang(p_name_grammar(), one), t_cat(t_star(piece), t_cat(os, gts)), t_lang(p_name_grammar(), np), t_cat(t_star(piecer), t_cat(osr, gtr)), r, g);
    lemma_sim_cat(
        t_lang(lit(str("<")), nq),
        t_cat(t_lang(p_name_grammar(), one), t_cat(t_star(piece), t_cat(os, gts))),
        t_lang(lit(str("<")), np),
        t_cat(t_lang(p_name_grammar(), np), t_cat(t_star(piecer), t_cat(osr, gtr))),
        r,
        g,
    );
}

/// The specified attributes of a tag weigh at most its parts, less its element type.
proof fn lemma_spw_parts(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>)
    requires
        crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
    ensures
        ps[0].len() + spw(ats, ats.len() as int) <= pw(ctx.x, ps),
{
    let x = ctx.x;
    let m = ((ps.len() - 1) / 2) as int;
    crate::interp::notree::lemma_parts_layout(tag, ps);
    crate::interp::notree::lemma_name_not_value(ps[0]);
    // The parts up to the `i`-th attribute weigh the element type and those attributes.
    assert forall|i: int| 0 <= i <= m implies ps[0].len() + spw(ats, i) <= #[trigger] pw(x, ps.subrange(0, 1 + 2 * i)) by {
        lemma_spw_prefix(ctx, tag, n, ats, ps, ks, pos, i);
    }
    // The rest of the attributes are not specified.
    assert forall|j: int| m <= j <= ats.len() implies #[trigger] spw(ats, j) == spw(ats, m) by {
        lemma_spw_rest(ctx, tag, n, ats, ps, ks, pos, j);
    }
    assert(ps.subrange(0, 1 + 2 * m) =~= ps);
}

proof fn lemma_spw_prefix(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>, i: int)
    requires
        crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
        0 <= i <= (ps.len() - 1) / 2,
    ensures
        ps[0].len() + spw(ats, i) <= pw(ctx.x, ps.subrange(0, 1 + 2 * i)),
    decreases i,
{
    let x = ctx.x;
    crate::interp::notree::lemma_parts_layout(tag, ps);
    if i == 0 {
        assert(ps.subrange(0, 1) =~= seq![ps[0]]);
        crate::interp::notree::lemma_name_not_value(ps[0]);
        lemma_pw_one(x, ps[0]);
    } else {
        let j = i - 1;
        lemma_spw_prefix(ctx, tag, n, ats, ps, ks, pos, j);
        let a = ps[1 + 2 * j];
        let v = ps[2 + 2 * j];
        assert(ps.subrange(0, 1 + 2 * i) =~= ps.subrange(0, 1 + 2 * j) + seq![a] + seq![v]);
        lemma_pw_cat(x, ps.subrange(0, 1 + 2 * j) + seq![a], seq![v]);
        lemma_pw_cat(x, ps.subrange(0, 1 + 2 * j), seq![a]);
        lemma_pw_one(x, a);
        lemma_pw_one(x, v);
        assert(1 + 2 * j < ps.len() && (1 + 2 * j) % 2 == 1);
        assert(p_name_grammar()(ps[1 + 2 * j]));
        crate::interp::notree::lemma_name_not_value(a);
        assert(0 < 2 + 2 * j < ps.len() && (2 + 2 * j) % 2 == 0);
        assert(p_att_value()(ps[2 + 2 * j]));
        // The `j`-th attribute is specified, named `a`, with `v` normalized.
        assert(specified_att(ctx, n, a, v, ats[j]));
        let t = choose|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, a, t) && att_norm(x, t, v, ats[j].value);
        let u = choose|u: Seq<u32>| #[trigger] att_value_norm(x, v, u) && ats[j].value == if t == str("CDATA") {
            u
        } else {
            att_collapse(u)
        };
        let u0 = choose|u: Seq<u32>| att_value_norm(x, v, u);
        crate::interp::normalize::lemma_att_value_norm_unique(x, v, u, u0);
        lemma_collapse_len(u);
        assert(ats[j].value.len() <= nvl(x, v));
    }
}

proof fn lemma_spw_rest(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, ps: Seq<Seq<u32>>, ks: Seq<int>, pos: Seq<int>, j: int)
    requires
        crate::interp::attrs::ta_body(ctx, tag, n, ats, ps, ks, pos),
        (ps.len() - 1) / 2 <= j <= ats.len(),
    ensures
        spw(ats, j) == spw(ats, (ps.len() - 1) / 2),
    decreases j,
{
    let m = ((ps.len() - 1) / 2) as int;
    if j > m {
        lemma_spw_rest(ctx, tag, n, ats, ps, ks, pos, j - 1);
        let i = j - 1 - m;
        assert(defaulted_att(ctx, n, ats[m + i].name, ks[i], ats[m + i]));
        assert(m + i == j - 1);
    }
}

/// **A start tag's specified attributes weigh**, with its start and end events, at most three times
/// the tag and its references' size.
pub proof fn lemma_tag_w(ctx: TreeCtx, tag: Seq<u32>, n: Seq<u32>, ats: Seq<RawAttribute>, tn: Seq<RefT>) -> (ms: Seq<(nat, nat, nat)>)
    requires
        tag_attributes(ctx, tag, n, ats),
        stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, tn) || empty_elem_tag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, tn),
    ensures
        ms.len() == tn.len(),
        forall|k: int| 0 <= k < tn.len() ==> ma(ctx.x)(tn[k].0, tn[k].1, #[trigger] ms[k]),
        2 + nl(n) + spw(ats, ats.len() as int) <= 3 * tag.len() + 3 * combine_measures(ms).2,
{
    let x = ctx.x;
    let (ps, ks, pos) = crate::interp::attrs::lemma_ta_witness(ctx, tag, n, ats);
    lemma_spw_parts(ctx, tag, n, ats, ps, ks, pos);
    let m = ((ps.len() - 1) / 2) as int;
    assert forall|i: int| 0 <= i < (ps.len() - 1) / 2 implies #[trigger] crate::interp::notree::has_norm(x, ps[2 + 2 * i]) by {
        assert(specified_att(ctx, n, ps[1 + 2 * i], ps[2 + 2 * i], ats[i]));
        let t = choose|t: Seq<u32>| #[trigger] att_type_of(ctx.sa, ctx.x0, n, ps[1 + 2 * i], t) && att_norm(x, t, ps[2 + 2 * i], ats[i].value);
        let u = choose|u: Seq<u32>| #[trigger] att_value_norm(x, ps[2 + 2 * i], u) && ats[i].value == if t == str("CDATA") {
            u
        } else {
            att_collapse(u)
        };
    }
    crate::interp::notree::lemma_gv(x, tag, ps);
    lemma_sim_parts(x);
    let r = brel(x, 2, pwf(x));
    let ns2 = choose|ns2: Seq<RefT>| #[trigger] tag_refs_t()(tag, ns2) && r(tag, ps, ns2);
    crate::interp::notree::lemma_tcons_tag_refs();
    crate::interp::refscan::lemma_tcons_tags(false);
    assert(nothing::<RefT>() == crate::interp::refscan::np());
    assert(crate::interp::refscan::cleaf(false) == nothing::<RefT>());
    assert(crate::interp::refscan::eleaf(false, true) == name_leaf(true));
    assert(ns2 == tn);
    let ms = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == tn.len() && (forall|k: int| 0 <= k < tn.len() ==> ma(x)(tn[k].0, tn[k].1, #[trigger] ms[k])) && pw(x, ps) <= 2
            * tag.len() + 2 * combine_measures(ms).2;
    crate::interp::notree::lemma_parts_layout(tag, ps);
    crate::interp::names::lemma_name_grammar(ps[0]);
    assert(ps[0].len() >= 1);
    assert(ps[0] == n);
    ms
}


// --- The tree against its references ------------------------------------------------------------------

/// The relation of the tree simulation over the DTD as read `x`.
pub open spec fn wr(x: Seq<u32>) -> Rel<RawNode, RefT> {
    brel(x, 3, twf())
}

/// Any trace of nodes.
pub open spec fn gw() -> spec_fn(Seq<RawNode>) -> bool {
    |o: Seq<RawNode>| true
}

proof fn lemma_wr_ok(x: Seq<u32>)
    ensures
        rel_ok(wr(x), gw()),
{
    lemma_twf_additive();
    lemma_brel_ok(x, 3, twf(), gw());
}

/// A leaf that makes no references and weighs at most three times its text.
proof fn lemma_sim_quiet_w(x: Seq<u32>, a: Traced<RawNode>, l: Lang)
    requires
        forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) ==> l(s) && tw(o) <= 3 * s.len(),
    ensures
        sim(a, t_lang(l, nothing::<RefT>()), wr(x), gw()),
{
    let e = Seq::<(nat, nat, nat)>::empty();
    assert(combine_measures(e).2 == 0);
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] a(s, o) && gw()(o) implies exists|o2: Seq<RefT>|
        #[trigger] t_lang(l, nothing::<RefT>())(s, o2) && wr(x)(s, o, o2) by {
        assert(t_lang(l, nothing::<RefT>())(s, Seq::<RefT>::empty()));
        lemma_brel_intro(x, 3, twf(), s, o, Seq::<RefT>::empty(), e);
    }
}

/// A string that starts with the literal `t` is at least as long.
proof fn lemma_lit_len(t: Seq<u32>, b: Lang, s: Seq<u32>)
    requires
        cat(lit(t), b)(s),
    ensures
        s.len() >= t.len(),
{
    crate::interp::grammar::lemma_cat_lit_left(t, b, s);
}

/// One node that is not an element weighs at most one.
proof fn lemma_leaf_tw(x: RawNode)
    requires
        !(x is Element),
    ensures
        tw(seq![x]) <= 1,
{
    lemma_tw_one(x);
    match x {
        RawNode::Comment(c) => lemma_esum_one(waf(), Event::Comment(c)),
        RawNode::Pi(t, c) => lemma_esum_one(waf(), Event::Pi(t, c)),
        _ => {},
    }
}

/// The leaves of content weigh at most three times their text.
proof fn lemma_leaves_w(x: Seq<u32>)
    ensures
        sim(t_lang(crate::expansion::legal_char_ref(), char_leaf()), t_lang(crate::references::p_char_ref(), nothing::<RefT>()), wr(x), gw()),
        sim(t_lang(crate::cdata::p_cd_sect(), cdata_leaf()), t_lang(crate::cdata::p_cd_sect(), nothing::<RefT>()), wr(x), gw()),
        sim(pi_leaf(), t_lang(crate::pi::p_pi(), nothing::<RefT>()), wr(x), gw()),
        sim(t_lang(crate::comment::p_comment(), comment_leaf()), t_lang(crate::comment::p_comment(), nothing::<RefT>()), wr(x), gw()),
        sim(t_lang(crate::chardata::p_char_data(), text_leaf()), t_lang(crate::chardata::p_char_data(), nothing::<RefT>()), wr(x), gw()),
        sim(t_lang(crate::element::p_etag(), nothing::<RawNode>()), t_lang(crate::element::p_etag(), nothing::<RefT>()), wr(x), gw()),
{
    let crt = t_lang(crate::expansion::legal_char_ref(), char_leaf());
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] crt(s, o) implies crate::references::p_char_ref()(s) && tw(o) <= 3 * s.len() by {
        crate::interp::t4a::lemma_ref_lens(s);
        lemma_leaf_tw(o[0]);
        assert(o =~= seq![o[0]]);
    }
    lemma_sim_quiet_w(x, crt, crate::references::p_char_ref());
    let cdt = t_lang(crate::cdata::p_cd_sect(), cdata_leaf());
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] cdt(s, o) implies crate::cdata::p_cd_sect()(s) && tw(o) <= 3 * s.len() by {
        reveal_strlit("<![CDATA[");
        lemma_lit_len(str("<![CDATA["), cat(crate::cdata::p_cdata(), crate::cdata::p_cd_end()), s);
        lemma_leaf_tw(o[0]);
        assert(o =~= seq![o[0]]);
    }
    lemma_sim_quiet_w(x, cdt, crate::cdata::p_cd_sect());
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] pi_leaf()(s, o) implies crate::pi::p_pi()(s) && tw(o) <= 3 * s.len() by {
        reveal_strlit("<?");
        lemma_lit_len(
            str("<?"),
            cat(cat(crate::pi::p_pi_target(), opt(cat(p_s(), crate::pi::pi_content()))), lit(str("?>"))),
            s,
        );
        lemma_leaf_tw(o[0]);
        assert(o =~= seq![o[0]]);
    }
    lemma_sim_quiet_w(x, pi_leaf(), crate::pi::p_pi());
    let cmt = t_lang(crate::comment::p_comment(), comment_leaf());
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] cmt(s, o) implies crate::comment::p_comment()(s) && tw(o) <= 3 * s.len() by {
        reveal_strlit("<!--");
        lemma_lit_len(str("<!--"), cat(star(crate::comment::comment_piece()), lit(str("-->"))), s);
        lemma_leaf_tw(o[0]);
        assert(o =~= seq![o[0]]);
    }
    lemma_sim_quiet_w(x, cmt, crate::comment::p_comment());
    let cd = t_lang(crate::chardata::p_char_data(), text_leaf());
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] cd(s, o) implies crate::chardata::p_char_data()(s) && tw(o) <= 3 * s.len() by {
        lemma_tw_one(RawNode::Text(s));
        assert(o =~= seq![RawNode::Text(s)]);
    }
    lemma_sim_quiet_w(x, cd, crate::chardata::p_char_data());
    let et = t_lang(crate::element::p_etag(), nothing::<RawNode>());
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] et(s, o) implies crate::element::p_etag()(s) && tw(o) <= 3 * s.len() by {
        assert(o =~= Seq::<RawNode>::empty());
    }
    lemma_sim_quiet_w(x, et, crate::element::p_etag());
}

/// Every node list a reference reads at fuel `f` has a measure, and weighs at most three times the
/// reference and that measure's size.
pub open spec fn nodes_bounded(ctx: TreeCtx, f: nat) -> bool {
    forall|n: Seq<u32>, o: Seq<RawNode>|
        #[trigger] nodes_at(ctx, f)(n, o) ==> exists|m: (nat, nat, nat)| #[trigger] ma(ctx.x)(false, n, m) && tw(o) <= 3 * (n.len() + 2) + 3 * m.2
}

/// A [68] `EntityRef` in content.
proof fn lemma_sim_ref_w(ctx: TreeCtx, f: nat)
    requires
        nodes_bounded(ctx, f),
    ensures
        sim(ref_nodes(nodes_at(ctx, f)), name_leaf(false), wr(ctx.x), gw()),
{
    let x = ctx.x;
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] ref_nodes(nodes_at(ctx, f))(s, o) && gw()(o) implies exists|o2: Seq<RefT>|
        #[trigger] name_leaf(false)(s, o2) && wr(x)(s, o, o2) by {
        let n = crate::expansion::ref_name(s);
        assert(nodes_at(ctx, f)(n, o));
        let m = choose|m: (nat, nat, nat)| #[trigger] ma(x)(false, n, m) && tw(o) <= 3 * (n.len() + 2) + 3 * m.2;
        crate::interp::t4a::lemma_ref_lens(s);
        let o2 = seq![(false, n)];
        let ms = seq![m];
        assert(ms.subrange(1, 1) =~= Seq::<(nat, nat, nat)>::empty());
        assert(combine_measures(ms.subrange(1, 1)).2 == 0);
        assert(combine_measures(ms).2 == m.2);
        assert(name_leaf(false)(s, o2));
        assert forall|k: int| 0 <= k < o2.len() implies ma(x)(o2[k].0, o2[k].1, #[trigger] ms[k]) by {}
        lemma_brel_intro(x, 3, twf(), s, o, o2, ms);
    }
}

/// [43] `content`.
proof fn lemma_sim_content_w(ctx: TreeCtx, ec1: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RefT>)
    requires
        sim(ec1, name_leaf(false), wr(ctx.x), gw()),
        sim(el1, el2, wr(ctx.x), gw()),
    ensures
        sim(tree_content_with(ec1, el1), crate::expansion::content_t_with(nothing(), nothing(), name_leaf(false), el2), wr(ctx.x), gw()),
{
    let (r, g) = (wr(ctx.x), gw());
    let np = nothing::<RefT>();
    let ec2 = name_leaf(false);
    let crt = t_lang(crate::expansion::legal_char_ref(), char_leaf());
    let cdt = t_lang(crate::cdata::p_cd_sect(), cdata_leaf());
    let cmt = t_lang(crate::comment::p_comment(), comment_leaf());
    let crt2 = t_lang(crate::references::p_char_ref(), np);
    let cdt2 = t_lang(crate::cdata::p_cd_sect(), np);
    let pit2 = t_lang(crate::pi::p_pi(), np);
    let cmt2 = t_lang(crate::comment::p_comment(), np);
    let cd = t_lang(crate::chardata::p_char_data(), text_leaf());
    let cd2 = t_lang(crate::chardata::p_char_data(), np);
    lemma_wr_ok(ctx.x);
    lemma_leaves_w(ctx.x);
    lemma_sim_opt(cd, cd2, r, g);
    lemma_sim_alt(ec1, crt, ec2, crt2, r, g);
    lemma_sim_alt(pi_leaf(), cmt, pit2, cmt2, r, g);
    lemma_sim_alt(cdt, t_alt(pi_leaf(), cmt), cdt2, t_alt(pit2, cmt2), r, g);
    lemma_sim_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt)), t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2)), r, g);
    let it1 = t_alt(el1, t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))));
    let it2 = t_alt(el2, t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))));
    lemma_sim_alt(el1, t_alt(t_alt(ec1, crt), t_alt(cdt, t_alt(pi_leaf(), cmt))), el2, t_alt(t_alt(ec2, crt2), t_alt(cdt2, t_alt(pit2, cmt2))), r, g);
    lemma_sim_cat(it1, t_opt(cd), it2, t_opt(cd2), r, g);
    lemma_sim_star(t_cat(it1, t_opt(cd)), t_cat(it2, t_opt(cd2)), r, g);
    lemma_sim_cat(t_opt(cd), t_star(t_cat(it1, t_opt(cd))), t_opt(cd2), t_star(t_cat(it2, t_opt(cd2))), r, g);
    assert(crate::expansion::reference_t(np, ec2) == t_alt(ec2, crt2));
    assert(crate::expansion::content_t_with(np, np, ec2, el2) == t_cat(t_opt(cd2), t_star(t_cat(it2, t_opt(cd2)))));
}

/// An element node weighs its tag's share and its content's trace.
proof fn lemma_node_w(ctx: TreeCtx, tag: Seq<u32>, inner: Seq<RawNode>, x: RawNode, tn: Seq<RefT>) -> (ms: Seq<(nat, nat, nat)>)
    requires
        element_node(ctx, tag, inner, x),
        stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, tn) || empty_elem_tag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true))(tag, tn),
    ensures
        ms.len() == tn.len(),
        forall|k: int| 0 <= k < tn.len() ==> ma(ctx.x)(tn[k].0, tn[k].1, #[trigger] ms[k]),
        tw(seq![x]) <= 3 * tag.len() + 3 * combine_measures(ms).2 + tw(inner),
{
    let e = choose|e: RawElement| #![trigger tag_attributes(ctx, tag, e.name, e.attributes)] x == RawNode::Element(e) && tag_attributes(ctx, tag, e.name, e.attributes) && e.children == merge_text(inner);
    let ms = lemma_tag_w(ctx, tag, e.name, e.attributes, tn);
    lemma_tw_one(x);
    lemma_elem_w(waf(), e);
    lemma_merge_w(inner);
    ms
}

/// The tag's share and the rest's, joined.
proof fn lemma_stag_join(
    xx: Seq<u32>,
    s: Seq<u32>,
    m: int,
    o: Seq<RawNode>,
    x: RawNode,
    inn: Seq<RawNode>,
    tn: Seq<RefT>,
    rest: Seq<RefT>,
    mt: Seq<(nat, nat, nat)>,
)
    requires
        0 <= m <= s.len(),
        o == seq![x],
        mt.len() == tn.len(),
        forall|k: int| 0 <= k < tn.len() ==> ma(xx)(tn[k].0, tn[k].1, #[trigger] mt[k]),
        tw(seq![x]) <= 3 * m + 3 * combine_measures(mt).2 + tw(inn),
        wr(xx)(s.subrange(m, s.len() as int), inn, rest),
    ensures
        wr(xx)(s, o, tn + rest),
{
    let len = s.len() as int;
    let mr = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == rest.len() && (forall|k: int| 0 <= k < rest.len() ==> ma(xx)(rest[k].0, rest[k].1, #[trigger] ms[k])) && tw(inn) <= 3
            * s.subrange(m, len).len() + 3 * combine_measures(ms).2;
    let o2 = tn + rest;
    let ms = mt + mr;
    lemma_combine_size(mt, mr);
    assert forall|k: int| 0 <= k < o2.len() implies ma(xx)(o2[k].0, o2[k].1, #[trigger] ms[k]) by {
        if k < tn.len() {
            assert(ms[k] == mt[k] && o2[k] == tn[k]);
        } else {
            assert(ms[k] == mr[k - tn.len()] && o2[k] == rest[k - tn.len()]);
        }
    }
    lemma_brel_intro(xx, 3, twf(), s, o, o2, ms);
}

/// One instance of `lemma_sim_stag_w`.
#[verifier::spinoff_prover]
proof fn lemma_sim_stag_w_at(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<RefT>, s: Seq<u32>, o: Seq<RawNode>)
    requires
        sim(cn, cg, wr(ctx.x), gw()),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        )(s, o),
    ensures
        exists|o2: Seq<RefT>| #[trigger] t_cat(stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)), cg)(s, o2) && wr(ctx.x)(s, o, o2),
{
    hide(tag_attributes);
    hide(element_node);
    let xx = ctx.x;
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let st = t_lang(p_stag(), nothing::<RawNode>());
    let st2 = stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true));
    let inner2 = t_cat(st, cn);
    let tg2 = t_cat(st2, cg);
    let len = s.len() as int;
    let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] inner2(s, inn) && #[trigger] w2(s, inn, x) && o == seq![x];
    assert(s.subrange(0, len) =~= s);
    let (m, q) = crate::interp::tags::lemma_t_mid(st, cn, s, 0, len, inn);
    assert(inn.subrange(0, q) == nothing::<RawNode>()(s.subrange(0, m)));
    assert(inn.subrange(0, q).len() == 0);
    assert(inn =~= inn.subrange(q, inn.len() as int));
    assert(cn(s.subrange(m, len), inn));
    let rest = choose|o2: Seq<RefT>| #[trigger] cg(s.subrange(m, len), o2) && wr(xx)(s.subrange(m, len), inn, o2);
    let tag = s.subrange(0, m);
    let a = choose|a: int| 0 <= a <= s.len() && #[trigger] p_stag()(s.subrange(0, a)) && element_node(ctx, s.subrange(0, a), inn, x);
    crate::interp::content::lemma_tags_det(crate::interp::unique::anything());
    crate::interp::unique::lemma_starts(crate::interp::unique::anything(), s, a, a);
    crate::interp::unique::lemma_starts(crate::interp::unique::anything(), s, m, m);
    crate::interp::unique::lemma_det2(p_stag(), p_stag(), crate::interp::unique::anything(), s, 0, a, m);
    let tn = crate::interp::notree::lemma_tag_trace(tag, false);
    let mt = lemma_node_w(ctx, tag, inn, x, tn);
    let o2 = tn + rest;
    lemma_stag_join(xx, s, m, o, x, inn, tn, rest, mt);
    assert(o2.subrange(0, tn.len() as int) =~= tn);
    assert(o2.subrange(tn.len() as int, o2.len() as int) =~= rest);
    assert(tg2(s, o2));
}

/// The start tag, content and end tag of one element node.
proof fn lemma_sim_stag_w(ctx: TreeCtx, cn: Traced<RawNode>, cg: Traced<RefT>)
    requires
        sim(cn, cg, wr(ctx.x), gw()),
    ensures
        sim(
            t_wrap(
                t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn),
                |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                    exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
            ),
            t_cat(stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)), cg),
            wr(ctx.x),
            gw(),
        ),
{
    let w2 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
        exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x);
    let inner2 = t_cat(t_lang(p_stag(), nothing::<RawNode>()), cn);
    let tg2 = t_cat(stag_t(nothing::<RefT>(), nothing::<RefT>(), name_leaf(true)), cg);
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(inner2, w2)(s, o) && gw()(o) implies exists|o2: Seq<RefT>|
        #[trigger] tg2(s, o2) && wr(ctx.x)(s, o, o2) by {
        lemma_sim_stag_w_at(ctx, cn, cg, s, o);
    }
}

/// [39] at one level.
#[verifier::spinoff_prover]
proof fn lemma_sim_element_with_w(ctx: TreeCtx, ec1: Traced<RawNode>, el1: Traced<RawNode>, el2: Traced<RefT>)
    requires
        sim(ec1, name_leaf(false), wr(ctx.x), gw()),
        sim(el1, el2, wr(ctx.x), gw()),
    ensures
        sim(
            tree_element_with(ctx, ec1, el1),
            crate::expansion::element_t_with(nothing(), nothing(), name_leaf(false), name_leaf(true), el2),
            wr(ctx.x),
            gw(),
        ),
{
    let np = nothing::<RefT>();
    let xx = ctx.x;
    let w1 = |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode| element_node(ctx, s, inner, x);
    let a1 = t_lang(p_empty_elem_tag(), nothing::<RawNode>());
    let b1 = empty_elem_tag_t(np, np, name_leaf(true));
    let et = t_lang(crate::element::p_etag(), nothing::<RawNode>());
    let et2 = t_lang(crate::element::p_etag(), np);
    let ct = tree_content_with(ec1, el1);
    let ct2 = crate::expansion::content_t_with(np, np, name_leaf(false), el2);
    lemma_wr_ok(xx);
    lemma_leaves_w(xx);
    lemma_sim_content_w(ctx, ec1, el1, el2);
    lemma_sim_cat(ct, et, ct2, et2, wr(xx), gw());
    lemma_sim_stag_w(ctx, t_cat(ct, et), t_cat(ct2, et2));
    assert forall|s: Seq<u32>, o: Seq<RawNode>| #[trigger] t_wrap(a1, w1)(s, o) && gw()(o) implies exists|o2: Seq<RefT>|
        #[trigger] b1(s, o2) && wr(xx)(s, o, o2) by {
        let (inn, x) = choose|inn: Seq<RawNode>, x: RawNode| #[trigger] a1(s, inn) && #[trigger] w1(s, inn, x) && o == seq![x];
        let tn = crate::interp::notree::lemma_tag_trace(s, true);
        let ms = lemma_node_w(ctx, s, inn, x, tn);
        assert(inn =~= Seq::<RawNode>::empty());
        assert(tw(inn) == 0);
        lemma_brel_intro(xx, 3, twf(), s, o, tn, ms);
    }
    lemma_sim_alt(
        t_wrap(a1, w1),
        t_wrap(
            t_cat(t_lang(p_stag(), nothing::<RawNode>()), t_cat(ct, et)),
            |s: Seq<u32>, inner: Seq<RawNode>, x: RawNode|
                exists|i: int| 0 <= i <= s.len() && #[trigger] p_stag()(s.subrange(0, i)) && element_node(ctx, s.subrange(0, i), inner, x),
        ),
        b1,
        t_cat(stag_t(np, np, name_leaf(true)), t_cat(ct2, et2)),
        wr(xx),
        gw(),
    );
}

/// [39], nested at most `d` deep.
proof fn lemma_sim_element_at_w(ctx: TreeCtx, ec1: Traced<RawNode>, d: nat)
    requires
        sim(ec1, name_leaf(false), wr(ctx.x), gw()),
    ensures
        sim(tree_element_at(ctx, ec1, d), crate::expansion::element_t_at(nothing(), nothing(), name_leaf(false), name_leaf(true), d), wr(ctx.x), gw()),
    decreases d,
{
    if d > 0 {
        let np = nothing::<RefT>();
        lemma_sim_element_at_w(ctx, ec1, (d - 1) as nat);
        lemma_sim_element_with_w(
            ctx,
            ec1,
            tree_element_at(ctx, ec1, (d - 1) as nat),
            crate::expansion::element_t_at(np, np, name_leaf(false), name_leaf(true), (d - 1) as nat),
        );
        assert(tree_element_at(ctx, ec1, d) == tree_element_with(ctx, ec1, tree_element_at(ctx, ec1, (d - 1) as nat)));
        assert(crate::expansion::element_t_at(np, np, name_leaf(false), name_leaf(true), d) == crate::expansion::element_t_with(
            np,
            np,
            name_leaf(false),
            name_leaf(true),
            crate::expansion::element_t_at(np, np, name_leaf(false), name_leaf(true), (d - 1) as nat),
        ));
    }
}

/// One step of `lemma_nodes_bounded`.
proof fn lemma_nodes_step(ctx: TreeCtx, fm: nat, n: Seq<u32>, o: Seq<RawNode>)
    requires
        nodes_bounded(ctx, fm),
        nodes_with(ctx, nodes_at(ctx, fm))(n, o),
    ensures
        exists|m: (nat, nat, nat)| #[trigger] ma(ctx.x)(false, n, m) && tw(o) <= 3 * (n.len() + 2) + 3 * m.2,
{
    let x = ctx.x;
    let np = nothing::<RefT>();
    if exists|r: Seq<u32>| crate::expansion::rt_of(x, n, r) {
        let ec = ref_nodes(nodes_at(ctx, fm));
        let r = choose|r: Seq<u32>| crate::expansion::rt_of(x, n, r) && tree_content_t(ctx, ec)(r, o);
        let d = choose|d: nat| #[trigger] tree_content_with(ec, tree_element_at(ctx, ec, d))(r, o);
        lemma_sim_ref_w(ctx, fm);
        lemma_sim_element_at_w(ctx, ec, d);
        lemma_sim_content_w(ctx, ec, tree_element_at(ctx, ec, d), crate::expansion::element_t_at(np, np, name_leaf(false), name_leaf(true), d));
        assert(tree_content_with(ec, tree_element_at(ctx, ec, d))(r, o) && gw()(o));
        let ns = choose|ns: Seq<RefT>|
            #[trigger] crate::expansion::content_t_with(np, np, name_leaf(false), crate::expansion::element_t_at(np, np, name_leaf(false), name_leaf(true), d))(
                r,
                ns,
            ) && wr(x)(r, o, ns);
        assert(crate::expansion::rt_refs(false, r, ns));
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            ms.len() == ns.len() && (forall|k: int| 0 <= k < ns.len() ==> ma(x)(ns[k].0, ns[k].1, #[trigger] ms[k])) && tw(o) <= 3
                * r.len() + 3 * combine_measures(ms).2;
        let g = crate::interp::treeweight::lemma_ma_lift(x, ns, ms);
        let mm = combine_measures(ms);
        assert(crate::expansion::measures_of(crate::expansion::measure_at(x, g), ns, mm));
        let m = (mm.0 + 1, mm.1 + 1, mm.2 + r.len());
        assert(crate::expansion::measure_with(x, crate::expansion::measure_at(x, g))(false, n, m));
        assert(crate::expansion::measure_at(x, g + 1) == crate::expansion::measure_with(x, crate::expansion::measure_at(x, g)));
        assert(crate::expansion::measure_at(x, g + 1)(false, n, m));
        assert(ma(x)(false, n, m));
    } else {
        let m = (0nat, 0nat, 0nat);
        assert(o == seq![RawNode::Text(seq![crate::expansion::predefined_char(n)])]);
        lemma_leaf_tw(o[0]);
        assert(crate::expansion::measure_at(x, 1) == crate::expansion::measure_with(x, crate::expansion::measure_at(x, 0)));
        assert(crate::expansion::measure_at(x, 1)(false, n, m));
        assert(ma(x)(false, n, m));
    }
}

/// **The nodes a reference reads are bounded by a measure**, at every fuel.
pub proof fn lemma_nodes_bounded(ctx: TreeCtx, f: nat)
    ensures
        nodes_bounded(ctx, f),
    decreases f,
{
    if f > 0 {
        let fm = (f - 1) as nat;
        lemma_nodes_bounded(ctx, fm);
        assert(nodes_at(ctx, f) == nodes_with(ctx, nodes_at(ctx, fm)));
        assert forall|n: Seq<u32>, o: Seq<RawNode>| #[trigger] nodes_at(ctx, f)(n, o) implies exists|m: (nat, nat, nat)|
            #[trigger] ma(ctx.x)(false, n, m) && tw(o) <= 3 * (n.len() + 2) + 3 * m.2 by {
            lemma_nodes_step(ctx, fm, n, o);
        }
    }
}

/// **The tree of an element weighs at most three times its text and its references' measures**:
/// the references `ns` of the element `w` (`expansion::element_refs`), with measures `ms` at one
/// fuel.
pub proof fn lemma_tree_w(ctx: TreeCtx, f: nat, w: Seq<u32>, o: Seq<RawNode>) -> (r: (Seq<RefT>, nat, Seq<(nat, nat, nat)>))
    requires
        tree_element_t(ctx, ref_nodes(nodes_at(ctx, f)))(w, o),
    ensures
        crate::expansion::element_refs()(w, r.0),
        r.2.len() == r.0.len(),
        forall|k: int| 0 <= k < r.0.len() ==> crate::expansion::measure_at(ctx.x, r.1)(r.0[k].0, r.0[k].1, #[trigger] r.2[k]),
        tw(o) <= 3 * w.len() + 3 * combine_measures(r.2).2,
{
    let x = ctx.x;
    let np = nothing::<RefT>();
    let ec = ref_nodes(nodes_at(ctx, f));
    let d = choose|d: nat| #[trigger] tree_element_at(ctx, ec, d)(w, o);
    lemma_nodes_bounded(ctx, f);
    lemma_sim_ref_w(ctx, f);
    lemma_sim_element_at_w(ctx, ec, d);
    assert(tree_element_at(ctx, ec, d)(w, o) && gw()(o));
    let ns = choose|ns: Seq<RefT>| #[trigger] crate::expansion::element_t_at(np, np, name_leaf(false), name_leaf(true), d)(w, ns) && wr(x)(w, o, ns);
    assert(crate::expansion::element_refs()(w, ns));
    let ms = choose|ms: Seq<(nat, nat, nat)>|
        #![trigger combine_measures(ms)]
        ms.len() == ns.len() && (forall|k: int| 0 <= k < ns.len() ==> ma(x)(ns[k].0, ns[k].1, #[trigger] ms[k])) && tw(o) <= 3 * w.len()
            + 3 * combine_measures(ms).2;
    let g = crate::interp::treeweight::lemma_ma_lift(x, ns, ms);
    (ns, g, ms)
}

} // verus!
