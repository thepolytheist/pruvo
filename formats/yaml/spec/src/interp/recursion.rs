//! The productions that contain themselves are what the standard writes.
//!
//! `flow` and `block` define such a production by nesting depth, or by a number of entries or lines, and take
//! the union (decision 0004). Here each union is proven to satisfy its production with itself in it, which is
//! the equation that the standard prints: `lemma_flow_json_content`, `lemma_block_node` and
//! `lemma_block_indented`, and for the productions of the second kind `lemma_double_next_line`,
//! `lemma_single_next_line` and `lemma_flow_entries`.
//!
//! The proof is the same for all. An [`Ap`] is a part `u` with approximations `f(0)`, `f(1)`, ... that grow
//! to it (`ok`). Every combinator that the productions use around the inner production keeps that:
//! `cat`, `alt`, `opt` and the others. So the production of the union is the union of the production of each
//! approximation, and that is the next approximation. It would fail if an inner production were under a
//! lookahead `≠` or on the right of a `-`, where more matches of it mean fewer of the whole.

#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::chars::*;
use crate::flow::Nested;
#[cfg(verus_only)]
use crate::flow::*;
#[cfg(verus_only)]
use crate::structures::*;
use crate::tree::P;
#[cfg(verus_only)]
use crate::tree::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
use vstd::prelude::*;

verus! {

/// `f(d)` for growing `d` are approximations of `u`.
pub ghost struct Ap {
    pub f: spec_fn(nat) -> P,
    pub u: P,
}

impl Ap {
    /// Each approximation matches what the ones before it do, and `u` what any of them does.
    #[verifier::opaque]
    pub open spec fn ok(self) -> bool {
        &&& forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
            d <= e && #[trigger] (self.f)(d)(t, i, j, o) ==> #[trigger] (self.f)(e)(t, i, j, o)
        &&& forall|d: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            (self.f)(d)(t, i, j, o) ==> (self.u)(t, i, j, o)
        &&& forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            (self.u)(t, i, j, o) ==> exists|d: nat| #[trigger] (self.f)(d)(t, i, j, o)
    }
}

/// The greater of two depths.
pub open spec fn most(a: nat, b: nat) -> nat {
    if a >= b {
        a
    } else {
        b
    }
}

// --- The combinators ------------------------------------------------------------------------------

/// A part without the inner production.
pub open spec fn same(a: P) -> Ap {
    Ap { f: |d: nat| a, u: a }
}

pub broadcast proof fn lemma_same_ok(a: P)
    ensures
        #[trigger] same(a).ok(),
{
    reveal(Ap::ok);
    let r = same(a);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] (r.u)(t, i, j, o) implies exists|
        d: nat,
    | #[trigger] (r.f)(d)(t, i, j, o) by {
        assert((r.f)(0)(t, i, j, o));
    }
}

/// `g_cat` of each approximation.
pub open spec fn cat(x: Ap, y: Ap) -> Ap {
    Ap { f: |d: nat| g_cat((x.f)(d), (y.f)(d)), u: g_cat(x.u, y.u) }
}

pub broadcast proof fn lemma_cat_ok(x: Ap, y: Ap)
    requires
        x.ok(),
        y.ok(),
    ensures
        #[trigger] cat(x, y).ok(),
{
    reveal(Ap::ok);
    let r = cat(x, y);
    assert forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        d <= e && #[trigger] (r.f)(d)(t, i, j, o) implies #[trigger] (r.f)(e)(t, i, j, o) by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] (x.f)(d)(t, i, k, o.take(n)) && (y.f)(d)(
                t,
                k,
                j,
                o.skip(n),
            );
        assert((x.f)(e)(t, i, k, o.take(n)) && (y.f)(e)(t, k, j, o.skip(n)));
    }
    assert forall|d: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        (r.f)(d)(t, i, j, o) implies (r.u)(t, i, j, o) by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] (x.f)(d)(t, i, k, o.take(n)) && (y.f)(d)(
                t,
                k,
                j,
                o.skip(n),
            );
        assert((x.u)(t, i, k, o.take(n)) && (y.u)(t, k, j, o.skip(n)));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] (r.u)(t, i, j, o) implies exists|
        d: nat,
    | #[trigger] (r.f)(d)(t, i, j, o) by {
        let (k, n) = choose|k: int, n: int|
            i <= k <= j && 0 <= n <= o.len() && #[trigger] (x.u)(t, i, k, o.take(n)) && (y.u)(
                t,
                k,
                j,
                o.skip(n),
            );
        let d = choose|d: nat| #[trigger] (x.f)(d)(t, i, k, o.take(n));
        let e = choose|e: nat| #[trigger] (y.f)(e)(t, k, j, o.skip(n));
        let m = most(d, e);
        assert((x.f)(m)(t, i, k, o.take(n)) && (y.f)(m)(t, k, j, o.skip(n)));
        assert((r.f)(m)(t, i, j, o));
    }
}

/// `g_alt` of each approximation.
pub open spec fn alt(x: Ap, y: Ap) -> Ap {
    Ap { f: |d: nat| g_alt((x.f)(d), (y.f)(d)), u: g_alt(x.u, y.u) }
}

pub broadcast proof fn lemma_alt_ok(x: Ap, y: Ap)
    requires
        x.ok(),
        y.ok(),
    ensures
        #[trigger] alt(x, y).ok(),
{
    reveal(Ap::ok);
    let r = alt(x, y);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] (r.u)(t, i, j, o) implies exists|
        d: nat,
    | #[trigger] (r.f)(d)(t, i, j, o) by {
        if (x.u)(t, i, j, o) {
            let d = choose|d: nat| #[trigger] (x.f)(d)(t, i, j, o);
            assert((r.f)(d)(t, i, j, o));
        } else {
            let d = choose|d: nat| #[trigger] (y.f)(d)(t, i, j, o);
            assert((r.f)(d)(t, i, j, o));
        }
    }
}

/// `g_opt` of each approximation.
pub open spec fn opt(x: Ap) -> Ap {
    alt(same(g_empty()), x)
}

pub broadcast proof fn lemma_opt_ok(x: Ap)
    requires
        x.ok(),
    ensures
        #[trigger] opt(x).ok(),
{
    broadcast use lemma_same_ok, lemma_alt_ok;

}

/// `in_g_star` of a part that matches more.
proof fn lemma_star_grows(a: P, b: P, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    requires
        forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] a(t, i, j, o) ==> b(t, i, j, o),
        in_g_star(a, t, i, j, o),
    ensures
        in_g_star(b, t, i, j, o),
    decreases j - i,
{
    if i < j {
        let (k, n) = choose|k: int, n: int|
            i < k <= j && 0 <= n <= o.len() && #[trigger] a(t, i, k, o.take(n)) && in_g_star(
                a,
                t,
                k,
                j,
                o.skip(n),
            );
        lemma_star_grows(a, b, t, k, j, o.skip(n));
        assert(b(t, i, k, o.take(n)));
    }
}

/// Some approximation has all of the repetitions.
proof fn lemma_star_reached(x: Ap, t: Seq<u32>, i: int, j: int, o: Seq<Item>) -> (d: nat)
    requires
        x.ok(),
        in_g_star(x.u, t, i, j, o),
    ensures
        in_g_star((x.f)(d), t, i, j, o),
    decreases j - i,
{
    reveal(Ap::ok);
    if i < j {
        let (k, n) = choose|k: int, n: int|
            i < k <= j && 0 <= n <= o.len() && #[trigger] (x.u)(t, i, k, o.take(n)) && in_g_star(
                x.u,
                t,
                k,
                j,
                o.skip(n),
            );
        let d = choose|d: nat| #[trigger] (x.f)(d)(t, i, k, o.take(n));
        let e = lemma_star_reached(x, t, k, j, o.skip(n));
        let m = most(d, e);
        lemma_star_grows((x.f)(e), (x.f)(m), t, k, j, o.skip(n));
        assert((x.f)(m)(t, i, k, o.take(n)));
        m
    } else {
        0
    }
}

/// `g_star` of each approximation.
pub open spec fn star(x: Ap) -> Ap {
    Ap { f: |d: nat| g_star((x.f)(d)), u: g_star(x.u) }
}

pub broadcast proof fn lemma_star_ok(x: Ap)
    requires
        x.ok(),
    ensures
        #[trigger] star(x).ok(),
{
    reveal(Ap::ok);
    let r = star(x);
    assert forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        d <= e && #[trigger] (r.f)(d)(t, i, j, o) implies #[trigger] (r.f)(e)(t, i, j, o) by {
        lemma_star_grows((x.f)(d), (x.f)(e), t, i, j, o);
    }
    assert forall|d: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        (r.f)(d)(t, i, j, o) implies (r.u)(t, i, j, o) by {
        lemma_star_grows((x.f)(d), x.u, t, i, j, o);
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] (r.u)(t, i, j, o) implies exists|
        d: nat,
    | #[trigger] (r.f)(d)(t, i, j, o) by {
        let d = lemma_star_reached(x, t, i, j, o);
        assert((r.f)(d)(t, i, j, o));
    }
}

/// `g_plus` of each approximation.
pub open spec fn plus(x: Ap) -> Ap {
    cat(x, star(x))
}

pub broadcast proof fn lemma_plus_ok(x: Ap)
    requires
        x.ok(),
    ensures
        #[trigger] plus(x).ok(),
{
    broadcast use lemma_star_ok, lemma_cat_ok;

}

/// `g_where` of each approximation.
pub open spec fn limited(x: Ap, p: spec_fn(Seq<u32>, int, int) -> bool) -> Ap {
    Ap { f: |d: nat| g_where((x.f)(d), p), u: g_where(x.u, p) }
}

pub broadcast proof fn lemma_limited_ok(x: Ap, p: spec_fn(Seq<u32>, int, int) -> bool)
    requires
        x.ok(),
    ensures
        #[trigger] limited(x, p).ok(),
{
    reveal(Ap::ok);
    let r = limited(x, p);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] (r.u)(t, i, j, o) implies exists|
        d: nat,
    | #[trigger] (r.f)(d)(t, i, j, o) by {
        let d = choose|d: nat| #[trigger] (x.f)(d)(t, i, j, o);
        assert((r.f)(d)(t, i, j, o));
    }
}

/// `g_node` of each approximation.
pub open spec fn item(x: Ap, w: spec_fn(Seq<Item>, Item) -> bool) -> Ap {
    Ap { f: |d: nat| g_node((x.f)(d), w), u: g_node(x.u, w) }
}

pub broadcast proof fn lemma_item_ok(x: Ap, w: spec_fn(Seq<Item>, Item) -> bool)
    requires
        x.ok(),
    ensures
        #[trigger] item(x, w).ok(),
{
    reveal(Ap::ok);
    let r = item(x, w);
    assert forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        d <= e && #[trigger] (r.f)(d)(t, i, j, o) implies #[trigger] (r.f)(e)(t, i, j, o) by {
        let (q, y) = choose|q: Seq<Item>, y: Item| #[trigger]
            (x.f)(d)(t, i, j, q) && #[trigger] w(q, y) && o == seq![y];
        assert((x.f)(e)(t, i, j, q) && w(q, y));
    }
    assert forall|d: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        (r.f)(d)(t, i, j, o) implies (r.u)(t, i, j, o) by {
        let (q, y) = choose|q: Seq<Item>, y: Item| #[trigger]
            (x.f)(d)(t, i, j, q) && #[trigger] w(q, y) && o == seq![y];
        assert((x.u)(t, i, j, q) && w(q, y));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] (r.u)(t, i, j, o) implies exists|
        d: nat,
    | #[trigger] (r.f)(d)(t, i, j, o) by {
        let (q, y) = choose|q: Seq<Item>, y: Item| #[trigger]
            (x.u)(t, i, j, q) && #[trigger] w(q, y) && o == seq![y];
        let d = choose|d: nat| #[trigger] (x.f)(d)(t, i, j, q);
        assert((x.f)(d)(t, i, j, q) && w(q, y));
        assert((r.f)(d)(t, i, j, o));
    }
}

/// `g_some` of a part for each `m`, of which `g(d)(m)` are the approximations.
pub open spec fn some(g: spec_fn(nat) -> spec_fn(nat) -> P, u: spec_fn(nat) -> P) -> Ap {
    Ap { f: |d: nat| g_some(g(d)), u: g_some(u) }
}

pub broadcast proof fn lemma_some_ok(g: spec_fn(nat) -> spec_fn(nat) -> P, u: spec_fn(nat) -> P)
    requires
        forall|m: nat| (Ap { f: |d: nat| g(d)(m), u: #[trigger] u(m) }).ok(),
    ensures
        #[trigger] some(g, u).ok(),
{
    reveal(Ap::ok);
    let r = some(g, u);
    assert forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        d <= e && #[trigger] (r.f)(d)(t, i, j, o) implies #[trigger] (r.f)(e)(t, i, j, o) by {
        let m = choose|m: nat| (#[trigger] g(d)(m))(t, i, j, o);
        let x = Ap { f: |d: nat| g(d)(m), u: u(m) };
        assert(x.ok());
        assert((x.f)(d)(t, i, j, o));
        assert((x.f)(e)(t, i, j, o));
        assert(g(e)(m)(t, i, j, o));
    }
    assert forall|d: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        (r.f)(d)(t, i, j, o) implies (r.u)(t, i, j, o) by {
        let m = choose|m: nat| (#[trigger] g(d)(m))(t, i, j, o);
        let x = Ap { f: |d: nat| g(d)(m), u: u(m) };
        assert(x.ok());
        assert((x.f)(d)(t, i, j, o));
        assert(u(m)(t, i, j, o));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] (r.u)(t, i, j, o) implies exists|
        d: nat,
    | #[trigger] (r.f)(d)(t, i, j, o) by {
        let m = choose|m: nat| (#[trigger] u(m))(t, i, j, o);
        let x = Ap { f: |d: nat| g(d)(m), u: u(m) };
        assert(x.ok());
        assert((x.u)(t, i, j, o));
        let d = choose|d: nat| #[trigger] (x.f)(d)(t, i, j, o);
        assert(g(d)(m)(t, i, j, o));
        assert((r.f)(d)(t, i, j, o));
    }
}

/// The union of parts of which each matches what the ones before it do.
pub open spec fn union(g: spec_fn(nat) -> P) -> Ap {
    Ap { f: g, u: g_some(g) }
}

pub proof fn lemma_union_ok(g: spec_fn(nat) -> P)
    requires
        forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
            d <= e && #[trigger] g(d)(t, i, j, o) ==> #[trigger] g(e)(t, i, j, o),
    ensures
        union(g).ok(),
{
    reveal(Ap::ok);
    let r = union(g);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] (r.u)(t, i, j, o) implies exists|
        d: nat,
    | #[trigger] (r.f)(d)(t, i, j, o) by {
        let d = choose|d: nat| (#[trigger] g(d))(t, i, j, o);
        assert((r.f)(d)(t, i, j, o));
    }
    assert forall|d: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        (r.f)(d)(t, i, j, o) implies (r.u)(t, i, j, o) by {
        assert(g(d)(t, i, j, o));
    }
}

pub broadcast group group_ap {
    lemma_same_ok,
    lemma_cat_ok,
    lemma_alt_ok,
    lemma_opt_ok,
    lemma_star_ok,
    lemma_plus_ok,
    lemma_limited_ok,
    lemma_item_ok,
}

/// If the next approximation is what the production makes of this one, the union satisfies the production.
/// `x` is a production's approximations and their union, and `y` the production of each.
proof fn lemma_fixpoint(x: Ap, y: Ap)
    requires
        x.ok(),
        y.ok(),
        forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| !#[trigger] (x.f)(0)(t, i, j, o),
        forall|d: nat| #[trigger] (x.f)(d + 1) == (y.f)(d),
    ensures
        forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
            #![trigger (x.u)(t, i, j, o)]
            #![trigger (y.u)(t, i, j, o)]
            (x.u)(t, i, j, o) <==> (y.u)(t, i, j, o),
{
    reveal(Ap::ok);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        #![trigger (x.u)(t, i, j, o)]
        #![trigger (y.u)(t, i, j, o)]
        (x.u)(t, i, j, o) <==> (y.u)(t, i, j, o) by {
        if (x.u)(t, i, j, o) {
            let d = choose|d: nat| #[trigger] (x.f)(d)(t, i, j, o);
            assert(d != 0);
            let e = (d - 1) as nat;
            assert((x.f)(e + 1) == (y.f)(e));
            assert((y.f)(e)(t, i, j, o));
        }
        if (y.u)(t, i, j, o) {
            let d = choose|d: nat| #[trigger] (y.f)(d)(t, i, j, o);
            assert((x.f)(d + 1)(t, i, j, o));
        }
    }
}

/// `y` is ok if it is `x` written in another way.
proof fn lemma_is(x: Ap, y: Ap)
    requires
        x.ok(),
        forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            (x.u)(t, i, j, o) == #[trigger] (y.u)(t, i, j, o),
        forall|d: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            (x.f)(d)(t, i, j, o) == #[trigger] (y.f)(d)(t, i, j, o),
    ensures
        y.ok(),
{
    reveal(Ap::ok);
    assert forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        d <= e && #[trigger] (y.f)(d)(t, i, j, o) implies #[trigger] (y.f)(e)(t, i, j, o) by {
        assert((x.f)(d)(t, i, j, o));
        assert((x.f)(e)(t, i, j, o));
    }
    assert forall|d: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        (y.f)(d)(t, i, j, o) implies (y.u)(t, i, j, o) by {
        assert((x.f)(d)(t, i, j, o));
        assert((x.u)(t, i, j, o));
    }
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger] (y.u)(t, i, j, o) implies exists|
        d: nat,
    | #[trigger] (y.f)(d)(t, i, j, o) by {
        assert((x.u)(t, i, j, o));
        let d = choose|d: nat| #[trigger] (x.f)(d)(t, i, j, o);
        assert((y.f)(d)(t, i, j, o));
    }
}

// --- The flow productions -------------------------------------------------------------------------

/// Approximations of a production with parameters.
pub ghost struct Na {
    pub f: spec_fn(nat) -> Nested,
    pub u: Nested,
}

impl Na {
    pub open spec fn at(self, n: int, c: Ctx) -> Ap {
        Ap { f: |d: nat| (self.f)(d)(n, c), u: (self.u)(n, c) }
    }

    pub open spec fn ok(self) -> bool {
        forall|n: int, c: Ctx| (#[trigger] self.at(n, c)).ok()
    }

    /// What the production `g` makes of each approximation.
    pub open spec fn via(self, g: spec_fn(Nested) -> P) -> Ap {
        Ap { f: |d: nat| g((self.f)(d)), u: g(self.u) }
    }
}

spec fn a_ns_flow_node(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_flow_node_with(y, n, c))
}

proof fn l_ns_flow_node(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_flow_node(x, n, c).ok(),
{
    broadcast use group_ap;

    let r = alt(
        same(p_c_ns_alias_node()),
        alt(
            alt(same(p_ns_flow_yaml_content(n, c)), x.at(n, c)),
            item(
                cat(
                    same(p_c_ns_properties(n, c)),
                    alt(
                        cat(
                            same(p_s_separate(n, c)),
                            alt(same(p_ns_flow_yaml_content(n, c)), x.at(n, c)),
                        ),
                        same(p_e_scalar()),
                    ),
                ),
                props_and_node(),
            ),
        ),
    );
    lemma_is(r, a_ns_flow_node(x, n, c));
}

spec fn a_c_flow_json_node(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| c_flow_json_node_with(y, n, c))
}

proof fn l_c_flow_json_node(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_flow_json_node(x, n, c).ok(),
{
    broadcast use group_ap;

    let r = item(
        cat(
            same(g_opt(g_cat(p_c_ns_properties(n, c), p_s_separate(n, c)))),
            x.at(n, c),
        ),
        props_and_node(),
    );
    lemma_is(r, a_c_flow_json_node(x, n, c));
}

spec fn a_c_s_implicit_json_key(x: Na, c: Ctx) -> Ap {
    x.via(|y: Nested| c_s_implicit_json_key_with(y, c))
}

proof fn l_c_s_implicit_json_key(x: Na, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_s_implicit_json_key(x, c).ok(),
{
    broadcast use group_ap;

    l_c_flow_json_node(x, 0, c);
    let r = limited(
        cat(a_c_flow_json_node(x, 0, c), same(g_opt(p_s_separate_in_line()))),
        |t: Seq<u32>, i: int, j: int| j - i <= 1024,
    );
    lemma_is(r, a_c_s_implicit_json_key(x, c));
}

spec fn a_c_ns_flow_map_adjacent_value(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| c_ns_flow_map_adjacent_value_with(y, n, c))
}

proof fn l_c_ns_flow_map_adjacent_value(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_ns_flow_map_adjacent_value(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_node(x, n, c);
    let r = cat(
        same(ch(':')),
        alt(
            cat(same(g_opt(p_s_separate(n, c))), a_ns_flow_node(x, n, c)),
            same(p_e_node()),
        ),
    );
    lemma_is(r, a_c_ns_flow_map_adjacent_value(x, n, c));
}

spec fn a_c_ns_flow_map_separate_value(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| c_ns_flow_map_separate_value_with(y, n, c))
}

proof fn l_c_ns_flow_map_separate_value(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_ns_flow_map_separate_value(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_node(x, n, c);
    let r = cat(
        same(ch(':')),
        cat(
            same(g_not_ahead(skip(|x: u32| is_ns_plain_safe(x, c)))),
            alt(cat(same(p_s_separate(n, c)), a_ns_flow_node(x, n, c)), same(p_e_node())),
        ),
    );
    lemma_is(r, a_c_ns_flow_map_separate_value(x, n, c));
}

spec fn a_c_ns_flow_pair_json_key_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| c_ns_flow_pair_json_key_entry_with(y, n, c))
}

proof fn l_c_ns_flow_pair_json_key_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_ns_flow_pair_json_key_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_c_s_implicit_json_key(x, Ctx::FlowKey);
    l_c_ns_flow_map_adjacent_value(x, n, c);
    let r = cat(a_c_s_implicit_json_key(x, Ctx::FlowKey), a_c_ns_flow_map_adjacent_value(x, n, c));
    lemma_is(r, a_c_ns_flow_pair_json_key_entry(x, n, c));
}

spec fn a_ns_flow_pair_yaml_key_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_flow_pair_yaml_key_entry_with(y, n, c))
}

proof fn l_ns_flow_pair_yaml_key_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_flow_pair_yaml_key_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_c_ns_flow_map_separate_value(x, n, c);
    let r = cat(
        same(p_ns_s_implicit_yaml_key(Ctx::FlowKey)),
        a_c_ns_flow_map_separate_value(x, n, c),
    );
    lemma_is(r, a_ns_flow_pair_yaml_key_entry(x, n, c));
}

spec fn a_c_ns_flow_map_empty_key_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| c_ns_flow_map_empty_key_entry_with(y, n, c))
}

proof fn l_c_ns_flow_map_empty_key_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_ns_flow_map_empty_key_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_c_ns_flow_map_separate_value(x, n, c);
    let r = cat(same(p_e_node()), a_c_ns_flow_map_separate_value(x, n, c));
    lemma_is(r, a_c_ns_flow_map_empty_key_entry(x, n, c));
}

spec fn a_ns_flow_pair_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_flow_pair_entry_with(y, n, c))
}

proof fn l_ns_flow_pair_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_flow_pair_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_pair_yaml_key_entry(x, n, c);
    l_c_ns_flow_map_empty_key_entry(x, n, c);
    l_c_ns_flow_pair_json_key_entry(x, n, c);
    let r = alt(
        a_ns_flow_pair_yaml_key_entry(x, n, c),
        alt(
            a_c_ns_flow_map_empty_key_entry(x, n, c),
            a_c_ns_flow_pair_json_key_entry(x, n, c),
        ),
    );
    lemma_is(r, a_ns_flow_pair_entry(x, n, c));
}

spec fn a_c_ns_flow_map_json_key_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| c_ns_flow_map_json_key_entry_with(y, n, c))
}

proof fn l_c_ns_flow_map_json_key_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_ns_flow_map_json_key_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_c_flow_json_node(x, n, c);
    l_c_ns_flow_map_adjacent_value(x, n, c);
    let r = cat(
        a_c_flow_json_node(x, n, c),
        alt(
            cat(same(g_opt(p_s_separate(n, c))), a_c_ns_flow_map_adjacent_value(x, n, c)),
            same(p_e_node()),
        ),
    );
    lemma_is(r, a_c_ns_flow_map_json_key_entry(x, n, c));
}

spec fn a_ns_flow_map_yaml_key_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_flow_map_yaml_key_entry_with(y, n, c))
}

proof fn l_ns_flow_map_yaml_key_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_flow_map_yaml_key_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_c_ns_flow_map_separate_value(x, n, c);
    let r = cat(
        same(p_ns_flow_yaml_node(n, c)),
        alt(
            cat(same(g_opt(p_s_separate(n, c))), a_c_ns_flow_map_separate_value(x, n, c)),
            same(p_e_node()),
        ),
    );
    lemma_is(r, a_ns_flow_map_yaml_key_entry(x, n, c));
}

spec fn a_ns_flow_map_implicit_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_flow_map_implicit_entry_with(y, n, c))
}

proof fn l_ns_flow_map_implicit_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_flow_map_implicit_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_map_yaml_key_entry(x, n, c);
    l_c_ns_flow_map_empty_key_entry(x, n, c);
    l_c_ns_flow_map_json_key_entry(x, n, c);
    let r = alt(
        a_ns_flow_map_yaml_key_entry(x, n, c),
        alt(a_c_ns_flow_map_empty_key_entry(x, n, c), a_c_ns_flow_map_json_key_entry(x, n, c)),
    );
    lemma_is(r, a_ns_flow_map_implicit_entry(x, n, c));
}

spec fn a_ns_flow_map_explicit_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_flow_map_explicit_entry_with(y, n, c))
}

proof fn l_ns_flow_map_explicit_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_flow_map_explicit_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_map_implicit_entry(x, n, c);
    let r = alt(a_ns_flow_map_implicit_entry(x, n, c), same(g_cat(p_e_node(), p_e_node())));
    lemma_is(r, a_ns_flow_map_explicit_entry(x, n, c));
}

spec fn a_ns_flow_map_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_flow_map_entry_with(y, n, c))
}

proof fn l_ns_flow_map_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_flow_map_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_map_explicit_entry(x, n, c);
    l_ns_flow_map_implicit_entry(x, n, c);
    let r = alt(
        cat(
            same(ch('?')),
            cat(same(p_s_separate(n, c)), a_ns_flow_map_explicit_entry(x, n, c)),
        ),
        a_ns_flow_map_implicit_entry(x, n, c),
    );
    lemma_is(r, a_ns_flow_map_entry(x, n, c));
}

spec fn a_ns_flow_pair(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_flow_pair_with(y, n, c))
}

proof fn l_ns_flow_pair(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_flow_pair(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_map_explicit_entry(x, n, c);
    l_ns_flow_pair_entry(x, n, c);
    let r = item(
        alt(
            cat(
                same(ch('?')),
                cat(same(p_s_separate(n, c)), a_ns_flow_map_explicit_entry(x, n, c)),
            ),
            a_ns_flow_pair_entry(x, n, c),
        ),
        nodes_as_mapping(),
    );
    lemma_is(r, a_ns_flow_pair(x, n, c));
}

spec fn a_ns_flow_seq_entry(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_flow_seq_entry_with(y, n, c))
}

proof fn l_ns_flow_seq_entry(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_flow_seq_entry(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_pair(x, n, c);
    l_ns_flow_node(x, n, c);
    let r = alt(a_ns_flow_pair(x, n, c), a_ns_flow_node(x, n, c));
    lemma_is(r, a_ns_flow_seq_entry(x, n, c));
}

/// At most `k` entries, each in `entry`.
spec fn entries_at(k: nat, entry: Ap, n: int, c: Ctx) -> Ap {
    Ap { f: |d: nat| flow_entries_at(k, (entry.f)(d), n, c), u: flow_entries_at(k, entry.u, n, c) }
}

/// More entries, given `more` of them.
spec fn next_entries(entry: Ap, more: Ap, n: int, c: Ctx) -> Ap {
    cat(
        entry,
        cat(
            same(g_opt(p_s_separate(n, c))),
            opt(cat(same(ch(',')), cat(same(g_opt(p_s_separate(n, c))), opt(more)))),
        ),
    )
}

proof fn lemma_entries_at(k: nat, entry: Ap, n: int, c: Ctx)
    requires
        entry.ok(),
    ensures
        entries_at(k, entry, n, c).ok(),
    decreases k,
{
    broadcast use group_ap;

    if k == 0 {
        lemma_is(same(undefined()), entries_at(k, entry, n, c));
    } else {
        let more = entries_at((k - 1) as nat, entry, n, c);
        lemma_entries_at((k - 1) as nat, entry, n, c);
        lemma_is(next_entries(entry, more, n, c), entries_at(k, entry, n, c));
    }
}

/// Any number of entries, each in `entry`.
spec fn entries(entry: Ap, n: int, c: Ctx) -> Ap {
    some(
        |d: nat| |k: nat| flow_entries_at(k, (entry.f)(d), n, c),
        |k: nat| flow_entries_at(k, entry.u, n, c),
    )
}

proof fn lemma_entries(entry: Ap, n: int, c: Ctx)
    requires
        entry.ok(),
    ensures
        entries(entry, n, c).ok(),
{
    let g = |d: nat| |k: nat| flow_entries_at(k, (entry.f)(d), n, c);
    let u = |k: nat| flow_entries_at(k, entry.u, n, c);
    assert forall|m: nat| (Ap { f: |d: nat| g(d)(m), u: #[trigger] u(m) }).ok() by {
        lemma_entries_at(m, entry, n, c);
        lemma_is(entries_at(m, entry, n, c), Ap { f: |d: nat| g(d)(m), u: u(m) });
    }
    lemma_some_ok(g, u);
}

spec fn a_ns_s_flow_map_entries(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_s_flow_map_entries_with(y, n, c))
}

proof fn l_ns_s_flow_map_entries(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_s_flow_map_entries(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_map_entry(x, n, c);
    lemma_entries(a_ns_flow_map_entry(x, n, c), n, c);
    let r = entries(a_ns_flow_map_entry(x, n, c), n, c);
    lemma_is(r, a_ns_s_flow_map_entries(x, n, c));
}

spec fn a_ns_s_flow_seq_entries(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| ns_s_flow_seq_entries_with(y, n, c))
}

proof fn l_ns_s_flow_seq_entries(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_ns_s_flow_seq_entries(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_flow_seq_entry(x, n, c);
    lemma_entries(a_ns_flow_seq_entry(x, n, c), n, c);
    let r = entries(a_ns_flow_seq_entry(x, n, c), n, c);
    lemma_is(r, a_ns_s_flow_seq_entries(x, n, c));
}

spec fn a_c_flow_mapping(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| c_flow_mapping_with(y, n, c))
}

proof fn l_c_flow_mapping(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_flow_mapping(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_s_flow_map_entries(x, n, in_flow(c));
    let r = item(
        cat(
            same(ch('{')),
            cat(
                same(g_opt(p_s_separate(n, c))),
                cat(opt(a_ns_s_flow_map_entries(x, n, in_flow(c))), same(ch('}'))),
            ),
        ),
        nodes_as_mapping(),
    );
    lemma_is(r, a_c_flow_mapping(x, n, c));
}

spec fn a_c_flow_sequence(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| c_flow_sequence_with(y, n, c))
}

proof fn l_c_flow_sequence(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_flow_sequence(x, n, c).ok(),
{
    broadcast use group_ap;

    l_ns_s_flow_seq_entries(x, n, in_flow(c));
    let r = item(
        cat(
            same(ch('[')),
            cat(
                same(g_opt(p_s_separate(n, c))),
                cat(opt(a_ns_s_flow_seq_entries(x, n, in_flow(c))), same(ch(']'))),
            ),
        ),
        nodes_as_sequence(),
    );
    lemma_is(r, a_c_flow_sequence(x, n, c));
}

spec fn a_c_flow_json_content(x: Na, n: int, c: Ctx) -> Ap {
    x.via(|y: Nested| c_flow_json_content_with(y, n, c))
}

proof fn l_c_flow_json_content(x: Na, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_c_flow_json_content(x, n, c).ok(),
{
    broadcast use group_ap;

    l_c_flow_sequence(x, n, c);
    l_c_flow_mapping(x, n, c);
    let r = alt(
        a_c_flow_sequence(x, n, c),
        alt(
            a_c_flow_mapping(x, n, c),
            alt(same(p_c_single_quoted(n, c)), same(p_c_double_quoted(n, c))),
        ),
    );
    lemma_is(r, a_c_flow_json_content(x, n, c));
}

/// The approximations of [157] `c-flow-json-content`: by nesting depth.
spec fn json_ap() -> Na {
    Na { f: |d: nat| json_content_at(d), u: p_c_flow_json_content() }
}

proof fn lemma_json_ap()
    ensures
        json_ap().ok(),
{
    assert forall|n: int, c: Ctx| (#[trigger] json_ap().at(n, c)).ok() by {
        let g = |d: nat| json_content_at(d)(n, c);
        assert forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
            d <= e && #[trigger] g(d)(t, i, j, o) implies #[trigger] g(e)(t, i, j, o) by {
            lemma_json_grows(d, e, n, c, t, i, j, o);
        }
        lemma_union_ok(g);
        lemma_is(union(g), json_ap().at(n, c));
    }
}

/// `c-flow-json-content` nested at most `d` deep is nested at most `e` deep, if `d <= e`.
proof fn lemma_json_grows(
    d: nat,
    e: nat,
    n: int,
    c: Ctx,
    t: Seq<u32>,
    i: int,
    j: int,
    o: Seq<Item>,
)
    requires
        d <= e,
        json_content_at(d)(n, c)(t, i, j, o),
    ensures
        json_content_at(e)(n, c)(t, i, j, o),
    decreases d,
{
    if d > 0 {
        let a = json_content_at((d - 1) as nat);
        let b = json_content_at((e - 1) as nat);
        // `a` and then `b` are approximations of `b`.
        let x = Na { f: |k: nat| if k == 0 { a } else { b }, u: b };
        assert forall|n: int, c: Ctx| (#[trigger] x.at(n, c)).ok() by {
            reveal(Ap::ok);
            assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
                a(n, c)(t, i, j, o) implies b(n, c)(t, i, j, o) by {
                lemma_json_grows((d - 1) as nat, (e - 1) as nat, n, c, t, i, j, o);
            }
            assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
                b(n, c)(t, i, j, o) implies exists|k: nat| #[trigger] (x.at(n, c).f)(k)(t, i, j, o) by {
                assert((x.at(n, c).f)(1)(t, i, j, o));
            }
        }
        l_c_flow_json_content(x, n, c);
        reveal(Ap::ok);
        let r = a_c_flow_json_content(x, n, c);
        assert((r.f)(0)(t, i, j, o));
        assert((r.f)(1)(t, i, j, o));
    }
}

/// [157] `c-flow-json-content`, nested to any depth, is the production with itself in it.
pub proof fn lemma_flow_json_content(n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    ensures
        p_c_flow_json_content()(n, c)(t, i, j, o) <==> c_flow_json_content_with(
            p_c_flow_json_content(),
            n,
            c,
        )(t, i, j, o),
{
    lemma_json_ap();
    l_c_flow_json_content(json_ap(), n, c);
    let x = json_ap().at(n, c);
    let y = a_c_flow_json_content(json_ap(), n, c);
    lemma_fixpoint(x, y);
    assert((x.u)(t, i, j, o) <==> (y.u)(t, i, j, o));
}

// --- The block productions ------------------------------------------------------------------------

/// Approximations of the two block productions that contain each other.
pub ghost struct Nb {
    pub block: Na,
    pub indented: Na,
}

impl Nb {
    pub open spec fn ok(self) -> bool {
        self.block.ok() && self.indented.ok()
    }

    /// What the production `g` makes of each pair of approximations.
    pub open spec fn via(self, g: spec_fn(Nested, Nested) -> P) -> Ap {
        Ap {
            f: |d: nat| g((self.block.f)(d), (self.indented.f)(d)),
            u: g(self.block.u, self.indented.u),
        }
    }
}

spec fn a_c_l_block_seq_entry(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| c_l_block_seq_entry_with(i, n))
}

proof fn l_c_l_block_seq_entry(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_c_l_block_seq_entry(x, n).ok(),
{
    broadcast use group_ap;

    let r = cat(
        same(ch('-')),
        cat(same(g_not_ahead(skip(|c: u32| is_ns_char(c)))), x.indented.at(n, Ctx::BlockIn)),
    );
    lemma_is(r, a_c_l_block_seq_entry(x, n));
}

spec fn a_l_block_sequence(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| l_block_sequence_with(i, n))
}

proof fn l_l_block_sequence(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_l_block_sequence(x, n).ok(),
{
    broadcast use group_ap;

    let g = |d: nat| |m: nat| g_plus(g_cat(p_s_indent(n + 1 + m), c_l_block_seq_entry_with((x.indented.f)(d), n + 1 + m)));
    let u = |m: nat| g_plus(g_cat(p_s_indent(n + 1 + m), c_l_block_seq_entry_with(x.indented.u, n + 1 + m)));
    assert forall|m: nat| (Ap { f: |d: nat| g(d)(m), u: #[trigger] u(m) }).ok() by {
        l_c_l_block_seq_entry(x, n + 1 + m);
        lemma_is(plus(cat(same(p_s_indent(n + 1 + m)), a_c_l_block_seq_entry(x, n + 1 + m))), Ap { f: |d: nat| g(d)(m), u: u(m) });
    }
    lemma_some_ok(g, u);
    let r = item(some(g, u), nodes_as_sequence());
    lemma_is(r, a_l_block_sequence(x, n));
}

spec fn a_ns_l_compact_sequence(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| ns_l_compact_sequence_with(i, n))
}

proof fn l_ns_l_compact_sequence(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_ns_l_compact_sequence(x, n).ok(),
{
    broadcast use group_ap;

    l_c_l_block_seq_entry(x, n);
    let r = item(
        cat(
            a_c_l_block_seq_entry(x, n),
            star(cat(same(p_s_indent(n)), a_c_l_block_seq_entry(x, n))),
        ),
        nodes_as_sequence(),
    );
    lemma_is(r, a_ns_l_compact_sequence(x, n));
}

spec fn a_c_l_block_map_explicit_key(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| c_l_block_map_explicit_key_with(i, n))
}

proof fn l_c_l_block_map_explicit_key(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_c_l_block_map_explicit_key(x, n).ok(),
{
    broadcast use group_ap;

    let r = cat(
        same(ch('?')),
        cat(same(g_not_ahead(skip(|c: u32| is_ns_char(c)))), x.indented.at(n, Ctx::BlockOut)),
    );
    lemma_is(r, a_c_l_block_map_explicit_key(x, n));
}

spec fn a_l_block_map_explicit_value(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| l_block_map_explicit_value_with(i, n))
}

proof fn l_l_block_map_explicit_value(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_l_block_map_explicit_value(x, n).ok(),
{
    broadcast use group_ap;

    let r = cat(same(explicit_value_mark(n)), x.indented.at(n, Ctx::BlockOut));
    lemma_is(r, a_l_block_map_explicit_value(x, n));
}

spec fn a_c_l_block_map_explicit_entry(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| c_l_block_map_explicit_entry_with(i, n))
}

proof fn l_c_l_block_map_explicit_entry(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_c_l_block_map_explicit_entry(x, n).ok(),
{
    broadcast use group_ap;

    l_c_l_block_map_explicit_key(x, n);
    l_l_block_map_explicit_value(x, n);
    let r = cat(
        a_c_l_block_map_explicit_key(x, n),
        alt(
            a_l_block_map_explicit_value(x, n),
            same(g_cat(g_not_ahead(explicit_value_mark(n)), p_e_node())),
        ),
    );
    lemma_is(r, a_c_l_block_map_explicit_entry(x, n));
}

spec fn a_c_l_block_map_implicit_value(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| c_l_block_map_implicit_value_with(b, n))
}

proof fn l_c_l_block_map_implicit_value(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_c_l_block_map_implicit_value(x, n).ok(),
{
    broadcast use group_ap;

    let r = cat(same(ch(':')), alt(x.block.at(n, Ctx::BlockOut), same(e_node_comments())));
    lemma_is(r, a_c_l_block_map_implicit_value(x, n));
}

spec fn a_ns_l_block_map_implicit_entry(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| ns_l_block_map_implicit_entry_with(b, n))
}

proof fn l_ns_l_block_map_implicit_entry(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_ns_l_block_map_implicit_entry(x, n).ok(),
{
    broadcast use group_ap;

    l_c_l_block_map_implicit_value(x, n);
    let r = cat(
        same(g_alt(p_ns_s_block_map_implicit_key(), p_e_node())),
        a_c_l_block_map_implicit_value(x, n),
    );
    lemma_is(r, a_ns_l_block_map_implicit_entry(x, n));
}

spec fn a_ns_l_block_map_entry(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| ns_l_block_map_entry_with(b, i, n))
}

proof fn l_ns_l_block_map_entry(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_ns_l_block_map_entry(x, n).ok(),
{
    broadcast use group_ap;

    l_c_l_block_map_explicit_entry(x, n);
    l_ns_l_block_map_implicit_entry(x, n);
    let r = alt(a_c_l_block_map_explicit_entry(x, n), a_ns_l_block_map_implicit_entry(x, n));
    lemma_is(r, a_ns_l_block_map_entry(x, n));
}

spec fn a_l_block_mapping(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| l_block_mapping_with(b, i, n))
}

proof fn l_l_block_mapping(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_l_block_mapping(x, n).ok(),
{
    broadcast use group_ap;

    let g = |d: nat| |m: nat| g_plus(
        g_cat(
            p_s_indent(n + 1 + m),
            ns_l_block_map_entry_with((x.block.f)(d), (x.indented.f)(d), n + 1 + m),
        ),
    );
    let u = |m: nat| g_plus(
        g_cat(
            p_s_indent(n + 1 + m),
            ns_l_block_map_entry_with(x.block.u, x.indented.u, n + 1 + m),
        ),
    );
    assert forall|m: nat| (Ap { f: |d: nat| g(d)(m), u: #[trigger] u(m) }).ok() by {
        l_ns_l_block_map_entry(x, n + 1 + m);
        lemma_is(plus(cat(same(p_s_indent(n + 1 + m)), a_ns_l_block_map_entry(x, n + 1 + m))), Ap { f: |d: nat| g(d)(m), u: u(m) });
    }
    lemma_some_ok(g, u);
    let r = item(some(g, u), nodes_as_mapping());
    lemma_is(r, a_l_block_mapping(x, n));
}

spec fn a_ns_l_compact_mapping(x: Nb, n: int) -> Ap {
    x.via(|b: Nested, i: Nested| ns_l_compact_mapping_with(b, i, n))
}

proof fn l_ns_l_compact_mapping(x: Nb, n: int)
    requires
        x.ok(),
    ensures
        a_ns_l_compact_mapping(x, n).ok(),
{
    broadcast use group_ap;

    l_ns_l_block_map_entry(x, n);
    let r = item(
        cat(
            a_ns_l_block_map_entry(x, n),
            star(cat(same(p_s_indent(n)), a_ns_l_block_map_entry(x, n))),
        ),
        nodes_as_mapping(),
    );
    lemma_is(r, a_ns_l_compact_mapping(x, n));
}

spec fn a_seq_space(x: Nb, n: int, c: Ctx) -> Ap {
    x.via(|b: Nested, i: Nested| seq_space_with(i, n, c))
}

proof fn l_seq_space(x: Nb, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_seq_space(x, n, c).ok(),
{
    broadcast use group_ap;

    l_l_block_sequence(x, n);
    l_l_block_sequence(x, n - 1);
    let r = match c {
        Ctx::BlockOut => a_l_block_sequence(x, n - 1),
        Ctx::BlockIn => a_l_block_sequence(x, n),
        _ => same(undefined()),
    };
    lemma_is(r, a_seq_space(x, n, c));
}

spec fn a_s_l_block_collection(x: Nb, n: int, c: Ctx) -> Ap {
    x.via(|b: Nested, i: Nested| s_l_block_collection_with(b, i, n, c))
}

proof fn l_s_l_block_collection(x: Nb, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_s_l_block_collection(x, n, c).ok(),
{
    broadcast use group_ap;

    l_seq_space(x, n, c);
    l_l_block_mapping(x, n);
    let r = item(
        cat(
            same(g_opt(g_cat(p_s_separate(n + 1, c), p_c_ns_properties(n + 1, c)))),
            cat(same(p_s_l_comments()), alt(a_seq_space(x, n, c), a_l_block_mapping(x, n))),
        ),
        props_and_node(),
    );
    lemma_is(r, a_s_l_block_collection(x, n, c));
}

spec fn a_s_l_block_in_block(x: Nb, n: int, c: Ctx) -> Ap {
    x.via(|b: Nested, i: Nested| s_l_block_in_block_with(b, i, n, c))
}

proof fn l_s_l_block_in_block(x: Nb, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_s_l_block_in_block(x, n, c).ok(),
{
    broadcast use group_ap;

    l_s_l_block_collection(x, n, c);
    let r = alt(same(p_s_l_block_scalar(n, c)), a_s_l_block_collection(x, n, c));
    lemma_is(r, a_s_l_block_in_block(x, n, c));
}

spec fn a_s_l_block_node(x: Nb, n: int, c: Ctx) -> Ap {
    x.via(|b: Nested, i: Nested| s_l_block_node_with(b, i, n, c))
}

proof fn l_s_l_block_node(x: Nb, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_s_l_block_node(x, n, c).ok(),
{
    broadcast use group_ap;

    l_s_l_block_in_block(x, n, c);
    let r = alt(a_s_l_block_in_block(x, n, c), same(p_s_l_flow_in_block(n)));
    lemma_is(r, a_s_l_block_node(x, n, c));
}

spec fn a_s_l_block_indented(x: Nb, n: int, c: Ctx) -> Ap {
    x.via(|b: Nested, i: Nested| s_l_block_indented_with(b, i, n, c))
}

proof fn l_s_l_block_indented(x: Nb, n: int, c: Ctx)
    requires
        x.ok(),
    ensures
        a_s_l_block_indented(x, n, c).ok(),
{
    broadcast use group_ap;

    let g = |d: nat| |m: nat| g_cat(
        p_s_indent(m as int),
        g_alt(
            ns_l_compact_sequence_with((x.indented.f)(d), n + 1 + m),
            ns_l_compact_mapping_with((x.block.f)(d), (x.indented.f)(d), n + 1 + m),
        ),
    );
    let u = |m: nat| g_cat(
        p_s_indent(m as int),
        g_alt(
            ns_l_compact_sequence_with(x.indented.u, n + 1 + m),
            ns_l_compact_mapping_with(x.block.u, x.indented.u, n + 1 + m),
        ),
    );
    assert forall|m: nat| (Ap { f: |d: nat| g(d)(m), u: #[trigger] u(m) }).ok() by {
        l_ns_l_compact_sequence(x, n + 1 + m);
        l_ns_l_compact_mapping(x, n + 1 + m);
        lemma_is(cat(
            same(p_s_indent(m as int)),
            alt(a_ns_l_compact_sequence(x, n + 1 + m), a_ns_l_compact_mapping(x, n + 1 + m)),
        ), Ap { f: |d: nat| g(d)(m), u: u(m) });
    }
    lemma_some_ok(g, u);
    let r = alt(some(g, u), alt(x.block.at(n, c), same(e_node_comments())));
    lemma_is(r, a_s_l_block_indented(x, n, c));
}

/// The approximations of [196] `s-l+block-node` and [185] `s-l+block-indented`: by nesting depth.
spec fn block_ap() -> Nb {
    Nb {
        block: Na { f: |d: nat| block_node_at(d), u: p_s_l_block_node() },
        indented: Na { f: |d: nat| block_indented_at(d), u: p_s_l_block_indented() },
    }
}

proof fn lemma_block_ap()
    ensures
        block_ap().ok(),
{
    let x = block_ap();
    assert forall|n: int, c: Ctx| (#[trigger] x.block.at(n, c)).ok() by {
        let g = |d: nat| block_node_at(d)(n, c);
        assert forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
            d <= e && #[trigger] g(d)(t, i, j, o) implies #[trigger] g(e)(t, i, j, o) by {
            lemma_block_grows(d, e, n, c, t, i, j, o);
        }
        lemma_union_ok(g);
        lemma_is(union(g), x.block.at(n, c));
    }
    assert forall|n: int, c: Ctx| (#[trigger] x.indented.at(n, c)).ok() by {
        let g = |d: nat| block_indented_at(d)(n, c);
        assert forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
            d <= e && #[trigger] g(d)(t, i, j, o) implies #[trigger] g(e)(t, i, j, o) by {
            lemma_block_grows(d, e, n, c, t, i, j, o);
        }
        lemma_union_ok(g);
        lemma_is(union(g), x.indented.at(n, c));
    }
}

/// Two approximations, `a` and then `b`, are ok if `b` matches what `a` does.
proof fn lemma_two_ok(a: Nested, b: Nested)
    requires
        forall|n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            a(n, c)(t, i, j, o) ==> b(n, c)(t, i, j, o),
    ensures
        two(a, b).ok(),
{
    let x = two(a, b);
    assert forall|n: int, c: Ctx| (#[trigger] x.at(n, c)).ok() by {
        reveal(Ap::ok);
        assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            b(n, c)(t, i, j, o) implies exists|k: nat| #[trigger] (x.at(n, c).f)(k)(t, i, j, o) by {
            assert((x.at(n, c).f)(1)(t, i, j, o));
        }
    }
}

/// `a`, and then `b` for good.
spec fn two(a: Nested, b: Nested) -> Na {
    Na {
        f: |k: nat|
            if k == 0 {
                a
            } else {
                b
            },
        u: b,
    }
}

/// What is nested at most `d` deep is nested at most `e` deep, if `d <= e`.
proof fn lemma_block_grows(
    d: nat,
    e: nat,
    n: int,
    c: Ctx,
    t: Seq<u32>,
    i: int,
    j: int,
    o: Seq<Item>,
)
    requires
        d <= e,
    ensures
        block_node_at(d)(n, c)(t, i, j, o) ==> block_node_at(e)(n, c)(t, i, j, o),
        block_indented_at(d)(n, c)(t, i, j, o) ==> block_indented_at(e)(n, c)(t, i, j, o),
    decreases d,
{
    if d > 0 {
        let p = (d - 1) as nat;
        let q = (e - 1) as nat;
        assert forall|n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            block_node_at(p)(n, c)(t, i, j, o) implies block_node_at(q)(n, c)(t, i, j, o) by {
            lemma_block_grows(p, q, n, c, t, i, j, o);
        }
        assert forall|n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            block_indented_at(p)(n, c)(t, i, j, o) implies block_indented_at(q)(n, c)(t, i, j, o) by {
            lemma_block_grows(p, q, n, c, t, i, j, o);
        }
        lemma_two_ok(block_node_at(p), block_node_at(q));
        lemma_two_ok(block_indented_at(p), block_indented_at(q));
        let x = Nb {
            block: two(block_node_at(p), block_node_at(q)),
            indented: two(block_indented_at(p), block_indented_at(q)),
        };
        l_s_l_block_node(x, n, c);
        l_s_l_block_indented(x, n, c);
        reveal(Ap::ok);
        let r = a_s_l_block_node(x, n, c);
        assert((r.f)(0)(t, i, j, o) ==> (r.f)(1)(t, i, j, o));
        let s = a_s_l_block_indented(x, n, c);
        assert((s.f)(0)(t, i, j, o) ==> (s.f)(1)(t, i, j, o));
    }
}

/// [196] `s-l+block-node`, nested to any depth, is the production with itself and [185] in it.
pub proof fn lemma_block_node(n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    ensures
        p_s_l_block_node()(n, c)(t, i, j, o) <==> s_l_block_node_with(
            p_s_l_block_node(),
            p_s_l_block_indented(),
            n,
            c,
        )(t, i, j, o),
{
    lemma_block_ap();
    l_s_l_block_node(block_ap(), n, c);
    let x = block_ap().block.at(n, c);
    let y = a_s_l_block_node(block_ap(), n, c);
    lemma_fixpoint(x, y);
    assert((x.u)(t, i, j, o) <==> (y.u)(t, i, j, o));
}

/// [185] `s-l+block-indented`, nested to any depth, is the production with itself and [196] in it.
pub proof fn lemma_block_indented(n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    ensures
        p_s_l_block_indented()(n, c)(t, i, j, o) <==> s_l_block_indented_with(
            p_s_l_block_node(),
            p_s_l_block_indented(),
            n,
            c,
        )(t, i, j, o),
{
    lemma_block_ap();
    l_s_l_block_indented(block_ap(), n, c);
    let x = block_ap().indented.at(n, c);
    let y = a_s_l_block_indented(block_ap(), n, c);
    lemma_fixpoint(x, y);
    assert((x.u)(t, i, j, o) <==> (y.u)(t, i, j, o));
}

// --- The productions with more of themselves at the end -------------------------------------------

/// The parts `f(k)` made by `step` from the one before, starting from nothing, grow, and their union is
/// `step` of itself.
proof fn lemma_repeated(f: spec_fn(nat) -> P, step: spec_fn(P) -> P)
    requires
        f(0) == undefined(),
        forall|k: nat| #[trigger] f(k + 1) == step(f(k)),
        forall|x: Ap| #[trigger] x.ok() ==> (Ap { f: |d: nat| step((x.f)(d)), u: step(x.u) }).ok(),
    ensures
        forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
            g_some(f)(t, i, j, o) <==> step(g_some(f))(t, i, j, o),
{
    assert forall|d: nat, e: nat, t: Seq<u32>, i: int, j: int, o: Seq<Item>|
        d <= e && #[trigger] f(d)(t, i, j, o) implies #[trigger] f(e)(t, i, j, o) by {
        lemma_repeated_grows(f, step, d, e, t, i, j, o);
    }
    lemma_union_ok(f);
    let x = union(f);
    let y = Ap { f: |d: nat| step((x.f)(d)), u: step(x.u) };
    assert forall|d: nat| #[trigger] (x.f)(d + 1) == (y.f)(d) by {
        assert(f(d + 1) == step(f(d)));
    }
    lemma_fixpoint(x, y);
    assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
        g_some(f)(t, i, j, o) <==> step(g_some(f))(t, i, j, o) by {
        assert((x.u)(t, i, j, o) <==> (y.u)(t, i, j, o));
    }
}

proof fn lemma_repeated_grows(
    f: spec_fn(nat) -> P,
    step: spec_fn(P) -> P,
    d: nat,
    e: nat,
    t: Seq<u32>,
    i: int,
    j: int,
    o: Seq<Item>,
)
    requires
        d <= e,
        f(0) == undefined(),
        forall|k: nat| #[trigger] f(k + 1) == step(f(k)),
        forall|x: Ap| #[trigger] x.ok() ==> (Ap { f: |d: nat| step((x.f)(d)), u: step(x.u) }).ok(),
        f(d)(t, i, j, o),
    ensures
        f(e)(t, i, j, o),
    decreases d,
{
    if d > 0 {
        let p = (d - 1) as nat;
        let q = (e - 1) as nat;
        let a = f(p);
        let b = f(q);
        let x = Ap {
            f: |k: nat|
                if k == 0 {
                    a
                } else {
                    b
                },
            u: b,
        };
        assert(x.ok()) by {
            reveal(Ap::ok);
            assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
                a(t, i, j, o) implies b(t, i, j, o) by {
                lemma_repeated_grows(f, step, p, q, t, i, j, o);
            }
            assert forall|t: Seq<u32>, i: int, j: int, o: Seq<Item>| #[trigger]
                (x.u)(t, i, j, o) implies exists|k: nat| #[trigger] (x.f)(k)(t, i, j, o) by {
                assert((x.f)(1)(t, i, j, o));
            }
        }
        reveal(Ap::ok);
        let y = Ap { f: |d: nat| step((x.f)(d)), u: step(x.u) };
        assert(y.ok());
        assert(f(p + 1) == step(f(p)) && f(q + 1) == step(f(q)));
        assert((y.f)(0)(t, i, j, o));
        assert((y.f)(1)(t, i, j, o));
    }
}

/// [138] and [141], entries in a flow collection: any number of them is the production with itself in it.
pub proof fn lemma_flow_entries(entry: P, n: int, c: Ctx, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    ensures
        g_some(|k: nat| flow_entries_at(k, entry, n, c))(t, i, j, o) <==> flow_entries_with(
            entry,
            g_some(|k: nat| flow_entries_at(k, entry, n, c)),
            n,
            c,
        )(t, i, j, o),
{
    broadcast use group_ap;

    let f = |k: nat| flow_entries_at(k, entry, n, c);
    let step = |more: P| flow_entries_with(entry, more, n, c);
    assert forall|x: Ap| #[trigger] x.ok() implies (Ap {
        f: |d: nat| step((x.f)(d)),
        u: step(x.u),
    }).ok() by {
        lemma_is(next_entries(same(entry), x, n, c), Ap { f: |d: nat| step((x.f)(d)), u: step(x.u) });
    }
    lemma_repeated(f, step);
    assert(g_some(f)(t, i, j, o) <==> step(g_some(f))(t, i, j, o));
}

/// [115] `s-double-next-line`, with any number of line breaks, is the production with itself in it.
pub proof fn lemma_double_next_line(n: int, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    ensures
        p_s_double_next_line(n)(t, i, j, o) <==> s_double_next_line_with(p_s_double_next_line(n), n)(t, i, j, o),
{
    broadcast use group_ap;

    let f = |k: nat| s_double_next_line_at(k, n);
    let step = |next: P| s_double_next_line_with(next, n);
    assert forall|x: Ap| #[trigger] x.ok() implies (Ap {
        f: |d: nat| step((x.f)(d)),
        u: step(x.u),
    }).ok() by {
        let r = cat(
            same(p_s_double_break(n)),
            opt(
                cat(
                    same(p_ns_double_char()),
                    cat(same(p_nb_ns_double_in_line()), alt(x, same(g_star(white_content())))),
                ),
            ),
        );
        lemma_is(r, Ap { f: |d: nat| step((x.f)(d)), u: step(x.u) });
    }
    lemma_repeated(f, step);
    assert(g_some(f)(t, i, j, o) <==> step(g_some(f))(t, i, j, o));
}

/// [124] `s-single-next-line`, with any number of line breaks, is the production with itself in it.
pub proof fn lemma_single_next_line(n: int, t: Seq<u32>, i: int, j: int, o: Seq<Item>)
    ensures
        p_s_single_next_line(n)(t, i, j, o) <==> s_single_next_line_with(p_s_single_next_line(n), n)(t, i, j, o),
{
    broadcast use group_ap;

    let f = |k: nat| s_single_next_line_at(k, n);
    let step = |next: P| s_single_next_line_with(next, n);
    assert forall|x: Ap| #[trigger] x.ok() implies (Ap {
        f: |d: nat| step((x.f)(d)),
        u: step(x.u),
    }).ok() by {
        let r = cat(
            same(p_s_flow_folded(n)),
            opt(
                cat(
                    same(p_ns_single_char()),
                    cat(same(p_nb_ns_single_in_line()), alt(x, same(g_star(white_content())))),
                ),
            ),
        );
        lemma_is(r, Ap { f: |d: nat| step((x.f)(d)), u: step(x.u) });
    }
    lemma_repeated(f, step);
    assert(g_some(f)(t, i, j, o) <==> step(g_some(f))(t, i, j, o));
}

} // verus!
