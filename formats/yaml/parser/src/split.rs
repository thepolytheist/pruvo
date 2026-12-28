//! [161] `ns-flow-node` is [159] `ns-flow-yaml-node` or [160] `c-flow-json-node`, and the node says which: so a
//! key is read as a node, and what may follow it is decided afterwards.

#[cfg(verus_only)]
use crate::content::run_assoc;
#[cfg(verus_only)]
use crate::folded::lemma_run_or;
#[cfg(verus_only)]
use crate::lines::all;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::flow::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::interp::recursion::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// `o` is one node: with no properties, if `bare`, and one that [159] gives, if `yaml`, or else [160].
pub open spec fn is_node(yaml: bool, bare: bool, o: Seq<Item>) -> bool {
    o.len() == 1 && match o[0] {
        Item::Node(x) => is_yaml(x) == yaml && (bare ==> x == with_props(x, no_props())),
        _ => false,
    }
}

proof fn lemma_plain_emits(n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        p_ns_plain(n, c)(t, i, j, o),
    ensures
        is_node(true, true, o),
{
}

proof fn lemma_json_emits(n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        p_c_flow_json_content()(n, c)(t, i, j, o),
    ensures
        is_node(false, true, o),
{
    lemma_flow_json_content(n, c, t, i, j, o);
    let js = p_c_flow_json_content();
    assert(c_flow_sequence_with(js, n, c)(t, i, j, o) || c_flow_mapping_with(js, n, c)(t, i, j, o)
        || p_c_single_quoted(n, c)(t, i, j, o) || p_c_double_quoted(n, c)(t, i, j, o));
}

/// The last item of a part that ends with a node.
proof fn lemma_last(a: P, b: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>, yaml: bool)
    requires
        g_cat(a, b)(t, i, j, o),
        forall|k: int, p: Seq<Item>| #[trigger] b(t, k, j, p) ==> is_node(yaml, true, p),
    ensures
        o.len() > 0,
        is_node(yaml, true, seq![o.last()]),
{
    let (k, m) = choose|k: int, m: int|
        i <= k <= j && 0 <= m <= o.len() && #[trigger] a(t, i, k, o.take(m)) && b(t, k, j, o.skip(m));
    let p = o.skip(m);
    assert(p.len() == 1 && p[0] == o.last());
    assert(seq![o.last()] =~= p);
}

/// A part whose last item is a node, as one node with its properties.
proof fn lemma_node_emits(a: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>, yaml: bool)
    requires
        node(a)(t, i, j, o),
        forall|p: Seq<Item>| #[trigger] a(t, i, j, p) ==> p.len() > 0 && is_node(
            yaml,
            true,
            seq![p.last()],
        ),
    ensures
        is_node(yaml, false, o),
{
    let w = props_and_node();
    let (p, x) = choose|p: Seq<Item>, x: Item| #[trigger] a(t, i, j, p) && #[trigger] w(p, x) && o == seq![x];
    let (q, z) = choose|q: Props, z: Node|
        #[trigger] gives_props(p.drop_last(), q) && p.len() > 0 && p.last() == Item::Node(z) && x
            == Item::Node(#[trigger] with_props(z, q));
    assert(seq![p.last()][0] == Item::Node(z));
}

pub open spec fn yaml_part(n: int, c: Ctx) -> P {
    p_ns_flow_yaml_node(n, c)
}

pub open spec fn json_part(n: int, c: Ctx) -> P {
    c_flow_json_node_with(p_c_flow_json_content(), n, c)
}

pub proof fn lemma_yaml_emits(n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        yaml_part(n, c)(t, i, j, o),
    ensures
        is_node(true, false, o),
{
    let pl = p_ns_flow_yaml_content(n, c);
    let r = g_alt(g_cat(p_s_separate(n, c), pl), p_e_scalar());
    let a = g_cat(p_c_ns_properties(n, c), r);
    if pl(t, i, j, o) {
        lemma_plain_emits(n, c, t, i, j, o);
    } else if node(a)(t, i, j, o) {
        lemma_rest_emits(p_s_separate(n, c), pl, t, true);
        assert forall|p: Seq<Item>| #[trigger] a(t, i, j, p) implies p.len() > 0 && is_node(
            true,
            true,
            seq![p.last()],
        ) by {
            lemma_last_of(p_c_ns_properties(n, c), r, t, i, j, p, true);
        }
        lemma_node_emits(a, t, i, j, o, true);
    }
}

/// `ends(b)`: whatever `b` matches, its last item is a node.
spec fn last_is(b: P, t: Seq<u32>, yaml: bool) -> bool {
    forall|k: int, j: int, p: Seq<Item>| #[trigger] b(t, k, j, p) ==> p.len() > 0 && is_node(
        yaml,
        true,
        seq![p.last()],
    )
}

proof fn lemma_last_of(a: P, b: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>, yaml: bool)
    requires
        g_cat(a, b)(t, i, j, o),
        last_is(b, t, yaml),
    ensures
        o.len() > 0,
        is_node(yaml, true, seq![o.last()]),
{
    let (k, m) = choose|k: int, m: int|
        i <= k <= j && 0 <= m <= o.len() && #[trigger] a(t, i, k, o.take(m)) && b(t, k, j, o.skip(m));
    assert(o.skip(m).last() == o.last());
}

proof fn lemma_one_last(b: P, t: Seq<u32>, yaml: bool)
    requires
        forall|k: int, j: int, p: Seq<Item>| #[trigger] b(t, k, j, p) ==> is_node(yaml, true, p),
    ensures
        last_is(b, t, yaml),
{
    assert forall|k: int, j: int, p: Seq<Item>| #[trigger] b(t, k, j, p) implies p.len() > 0 && is_node(
        yaml,
        true,
        seq![p.last()],
    ) by {
        assert(seq![p.last()] =~= p);
    }
}

/// `( separation content ) | e-scalar`, for content that is plain.
proof fn lemma_rest_emits(s: P, pl: P, t: Seq<u32>, yaml: bool)
    requires
        yaml,
        forall|k: int, j: int, p: Seq<Item>| #[trigger] pl(t, k, j, p) ==> is_node(true, true, p),
    ensures
        last_is(g_alt(g_cat(s, pl), p_e_scalar()), t, true),
{
    let r = g_alt(g_cat(s, pl), p_e_scalar());
    lemma_one_last(pl, t, true);
    assert forall|k: int, j: int, p: Seq<Item>| #[trigger] r(t, k, j, p) implies p.len() > 0 && is_node(
        true,
        true,
        seq![p.last()],
    ) by {
        if g_cat(s, pl)(t, k, j, p) {
            lemma_last_of(s, pl, t, k, j, p, true);
        } else {
            assert(p_e_scalar()(t, k, j, p));
            assert(seq![p.last()] =~= p);
        }
    }
}

pub proof fn lemma_json_node_emits(n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        json_part(n, c)(t, i, j, o),
    ensures
        is_node(false, false, o),
{
    let js = p_c_flow_json_content()(n, c);
    let b = g_opt(g_cat(p_c_ns_properties(n, c), p_s_separate(n, c)));
    let a = g_cat(b, js);
    assert forall|k: int, m: int, p: Seq<Item>| #[trigger] js(t, k, m, p) implies is_node(false, true, p) by {
        lemma_json_emits(n, c, t, k, m, p);
    }
    lemma_one_last(js, t, false);
    assert forall|p: Seq<Item>| #[trigger] a(t, i, j, p) implies p.len() > 0 && is_node(
        false,
        true,
        seq![p.last()],
    ) by {
        lemma_last_of(b, js, t, i, j, p, false);
    }
    lemma_node_emits(a, t, i, j, o, false);
}

// --- Both together --------------------------------------------------------------------------------

/// What follows a node, by whether it is a yaml node.
pub open spec fn by_kind(y: K, k: K) -> K {
    |j: int, o: Seq<Item>|
        if is_node(true, false, o) {
            y(j, o)
        } else if is_node(false, false, o) {
            k(j, o)
        } else {
            none()
        }
}

/// How `node(g_cat(...))` matches, spelled out.
proof fn lemma_node_intro(a: P, t: Seq<u32>, i: int, j: int, p: Seq<Item>, x: Item)
    requires
        a(t, i, j, p),
        props_and_node()(p, x),
    ensures
        node(a)(t, i, j, seq![x]),
{
}

/// `a` matches from `i` to `j`, emitting `p`, exactly if it can be followed by what follows only that.
pub open spec fn only(j: int, p: Seq<Item>) -> K {
    |v: int, q: Seq<Item>| when(v == j && q == p, all())
}

proof fn lemma_only(a: P, t: Seq<u32>, i: int, j: int, p: Seq<Item>)
    requires
        0 <= i <= j <= t.len(),
    ensures
        run(a, t, i, only(j, p))(e()) == a(t, i, j, p),
{
    reveal(run);
    if a(t, i, j, p) {
        assert(only(j, p)(j, p)(e()));
    }
}

/// `p ( ( s ( a | b ) ) | x )` is `p ( ( s a ) | x )` or `( p s ) b`.
proof fn lemma_bodies(pr: P, s: P, a: P, b: P, x: P, t: Seq<u32>, i: int, j: int, p: Seq<Item>)
    requires
        0 <= i <= j <= t.len(),
    ensures
        g_cat(pr, g_alt(g_cat(s, g_alt(a, b)), x))(t, i, j, p) == (g_cat(pr, g_alt(g_cat(s, a), x))(
            t,
            i,
            j,
            p,
        ) || g_cat(g_cat(pr, s), b)(t, i, j, p)),
{
    let k = only(j, p);
    let r = g_alt(g_cat(s, g_alt(a, b)), x);
    let ra = g_alt(g_cat(s, a), x);
    let rb = g_cat(s, b);
    let l = then(r, t, k);
    let la = then(ra, t, k);
    let lb = then(rb, t, k);
    lemma_only(g_cat(pr, r), t, i, j, p);
    lemma_only(g_cat(pr, ra), t, i, j, p);
    lemma_only(g_cat(g_cat(pr, s), b), t, i, j, p);
    run_assoc(pr, s, b, t, i, k);
    run_cat(pr, r, t, i, k);
    run_cat(pr, ra, t, i, k);
    run_cat(pr, rb, t, i, k);
    assert forall|v: int, o: Seq<Item>| 0 <= v <= t.len() implies #[trigger] l(v, o) == or(
        la(v, o),
        lb(v, o),
    ) by {
        let u = pre(o, k);
        run_alt(g_cat(s, g_alt(a, b)), x, t, v, u);
        run_alt(g_cat(s, a), x, t, v, u);
        run_cat(s, g_alt(a, b), t, v, u);
        run_cat(s, a, t, v, u);
        run_cat(s, b, t, v, u);
        let m = then(g_alt(a, b), t, u);
        let ma = then(a, t, u);
        let mb = then(b, t, u);
        assert forall|q: int, w: Seq<Item>| 0 <= q <= t.len() implies #[trigger] m(q, w) == or(
            ma(q, w),
            mb(q, w),
        ) by {
            run_alt(a, b, t, q, pre(w, u));
        }
        lemma_run_or(s, t, v, m, ma, mb);
        let (y, z, x0) = (run(s, t, v, ma), run(s, t, v, mb), run(x, t, v, u));
        assert(or(or(y, z), x0) =~= or(or(y, x0), z));
    }
    lemma_run_or(pr, t, i, l, la, lb);
}

/// A node of either of two bodies.
proof fn lemma_node_or(ab: P, a: P, b: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        forall|p: Seq<Item>| #[trigger] ab(t, i, j, p) == (a(t, i, j, p) || b(t, i, j, p)),
    ensures
        node(ab)(t, i, j, o) == (node(a)(t, i, j, o) || node(b)(t, i, j, o)),
{
    let w = props_and_node();
    if node(ab)(t, i, j, o) {
        let (p, x) = choose|p: Seq<Item>, x: Item| #[trigger] ab(t, i, j, p) && #[trigger] w(p, x) && o
            == seq![x];
        if a(t, i, j, p) {
            lemma_node_intro(a, t, i, j, p, x);
        } else {
            lemma_node_intro(b, t, i, j, p, x);
        }
    }
    if node(a)(t, i, j, o) {
        let (p, x) = choose|p: Seq<Item>, x: Item| #[trigger] a(t, i, j, p) && #[trigger] w(p, x) && o
            == seq![x];
        assert(ab(t, i, j, p));
        lemma_node_intro(ab, t, i, j, p, x);
    }
    if node(b)(t, i, j, o) {
        let (p, x) = choose|p: Seq<Item>, x: Item| #[trigger] b(t, i, j, p) && #[trigger] w(p, x) && o
            == seq![x];
        assert(ab(t, i, j, p));
        lemma_node_intro(ab, t, i, j, p, x);
    }
}

/// Content alone, as a node with no properties, is itself.
proof fn lemma_bare_node(js: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        forall|p: Seq<Item>| #[trigger] js(t, i, j, p) ==> is_node(false, true, p),
    ensures
        node(js)(t, i, j, o) == js(t, i, j, o),
{
    let w = props_and_node();
    if node(js)(t, i, j, o) {
        let (p, x) = choose|p: Seq<Item>, x: Item| #[trigger] js(t, i, j, p) && #[trigger] w(p, x) && o
            == seq![x];
        let (q, z) = choose|q: Props, z: Node|
            #[trigger] gives_props(p.drop_last(), q) && p.len() > 0 && p.last() == Item::Node(z) && x
                == Item::Node(#[trigger] with_props(z, q));
        assert(p.drop_last().len() == 0);
        assert(q == no_props());
        assert(p[0] == x);
        assert(o =~= p);
    }
    if js(t, i, j, o) {
        let x = o[0];
        let z = x->Node_0;
        assert(o =~= seq![x]);
        assert(o.drop_last() =~= Seq::empty());
        assert(gives_props(o.drop_last(), no_props()));
        assert(x == Item::Node(with_props(z, no_props())));
        assert(w(o, x));
        lemma_node_intro(js, t, i, j, o, x);
    }
}

proof fn lemma_opt_first(a: P, b: P, t: Seq<u32>, i: int, j: int, p: Seq<Item>)
    requires
        0 <= i <= j <= t.len(),
    ensures
        g_cat(g_opt(a), b)(t, i, j, p) == (g_cat(a, b)(t, i, j, p) || b(t, i, j, p)),
{
    let k = only(j, p);
    let l = then(b, t, k);
    lemma_only(g_cat(g_opt(a), b), t, i, j, p);
    lemma_only(g_cat(a, b), t, i, j, p);
    lemma_only(b, t, i, j, p);
    run_cat(g_opt(a), b, t, i, k);
    run_cat(a, b, t, i, k);
    run_opt(a, t, i, l);
    assert(l(i, e()) == run(b, t, i, pre(e(), k)));
}

pub proof fn lemma_flow_node_split(n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        0 <= i <= j <= t.len(),
    ensures
        p_ns_flow_node(n, c)(t, i, j, o) <==> (yaml_part(n, c)(t, i, j, o) || json_part(n, c)(t, i, j, o)),
{
    let js = p_c_flow_json_content()(n, c);
    let pl = p_ns_flow_yaml_content(n, c);
    let s = p_s_separate(n, c);
    let pr = p_c_ns_properties(n, c);
    let both = g_alt(pl, js);
    let ay = g_cat(pr, g_alt(g_cat(s, pl), p_e_scalar()));
    let ab = g_cat(pr, g_alt(g_cat(s, both), p_e_scalar()));
    let ac = g_cat(g_cat(pr, s), js);
    let aj = g_cat(g_opt(g_cat(pr, s)), js);
    assert forall|p: Seq<Item>| #[trigger] ab(t, i, j, p) == (ay(t, i, j, p) || ac(t, i, j, p)) by {
        lemma_bodies(pr, s, pl, js, p_e_scalar(), t, i, j, p);
    }
    lemma_node_or(ab, ay, ac, t, i, j, o);
    assert forall|p: Seq<Item>| #[trigger] aj(t, i, j, p) == (ac(t, i, j, p) || js(t, i, j, p)) by {
        lemma_opt_first(g_cat(pr, s), js, t, i, j, p);
    }
    lemma_node_or(aj, ac, js, t, i, j, o);
    assert forall|p: Seq<Item>| #[trigger] js(t, i, j, p) implies is_node(false, true, p) by {
        lemma_json_emits(n, c, t, i, j, p);
    }
    lemma_bare_node(js, t, i, j, o);
    let al = p_c_ns_alias_node();
    lemma_alts(al, pl, js, node(ab), node(ay), t, i, j, o);
}

proof fn lemma_alts(al: P, pl: P, js: P, x: P, y: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    ensures
        alt3(al, g_alt(pl, js), x)(t, i, j, o) == (al(t, i, j, o) || pl(t, i, j, o) || js(t, i, j, o)
            || x(t, i, j, o)),
        alt3(al, pl, y)(t, i, j, o) == (al(t, i, j, o) || pl(t, i, j, o) || y(t, i, j, o)),
{
}

/// A yaml node and then `y`, or a json node and then `k`.
pub proof fn run_by_kind(n: int, c: Ctx, t: Seq<u32>, i: int, y: K, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_ns_flow_node(n, c), t, i, by_kind(y, k)) == or(
            run(yaml_part(n, c), t, i, y),
            run(json_part(n, c), t, i, k),
        ),
{
    let a = yaml_part(n, c);
    let b = json_part(n, c);
    let m = by_kind(y, k);
    assert forall|j: int, o: Seq<Item>|
        0 <= i <= j <= t.len() implies #[trigger] p_ns_flow_node(n, c)(t, i, j, o) == g_alt(a, b)(
        t,
        i,
        j,
        o,
    ) by {
        lemma_flow_node_split(n, c, t, i, j, o);
    }
    run_same(p_ns_flow_node(n, c), g_alt(a, b), t, i, m, m);
    run_alt(a, b, t, i, m);
    assert forall|j: int, o: Seq<Item>| 0 <= i <= j <= t.len() && #[trigger] a(t, i, j, o) implies m(j, o)
        == y(j, o) by {
        lemma_yaml_emits(n, c, t, i, j, o);
    }
    assert forall|j: int, o: Seq<Item>| 0 <= i <= j <= t.len() && #[trigger] b(t, i, j, o) implies m(j, o)
        == k(j, o) by {
        lemma_json_node_emits(n, c, t, i, j, o);
    }
    run_same(a, a, t, i, m, y);
    run_same(b, b, t, i, m, k);
}

} // verus!
