//! The checks of a stream's documents: escapes, directives and aliases (`pruvo_yaml_spec::compose`).

#[cfg(verus_only)]
use crate::folds::*;
use crate::mstream::*;
#[cfg(verus_only)]
use crate::names::{directive_size, version_ok};
use crate::rank::rank;
#[cfg(verus_only)]
use crate::rank::{lemma_lg_mono, lemma_weight_split, ranked, weight};
use crate::result::DirectiveX;
#[cfg(verus_only)]
use crate::result::directive_view;
#[cfg(verus_only)]
use crate::theorems::lg;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::compose::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::encoding::scalar_value;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

// --- Sizes ----------------------------------------------------------------------------------------

pub proof fn lemma_size_take(xs: Seq<Token>, i: int)
    requires
        0 <= i < xs.len(),
    ensures
        size(xs.take(i + 1)) == size(xs.take(i)) + token_size(xs[i]),
        view(xs.take(i + 1)) == view(xs.take(i)) + token_view(xs[i]),
{
    assert(xs.take(i + 1) =~= xs.take(i).push(xs[i]));
    lemma_size_push(xs.take(i), xs[i]);
    lemma_view_push(xs.take(i), xs[i]);
}

pub proof fn lemma_directives_take(ds: Seq<DirectiveX>, i: int)
    requires
        0 <= i < ds.len(),
    ensures
        directives_size(ds.take(i + 1)) == directives_size(ds.take(i)) + directive_size(ds[i]),
{
    assert(ds.take(i + 1).drop_last() =~= ds.take(i));
}

pub proof fn lemma_docs_take(ds: Seq<RawDoc>, i: int)
    requires
        0 <= i < ds.len(),
    ensures
        docs_size(ds.take(i + 1)) == docs_size(ds.take(i)) + doc_size(ds[i]),
{
    assert(ds.take(i + 1).drop_last() =~= ds.take(i));
}

/// The first `i` documents are not more than all of them.
pub proof fn lemma_docs_part(ds: Seq<RawDoc>, i: int)
    requires
        0 <= i <= ds.len(),
    ensures
        docs_size(ds.take(i)) <= docs_size(ds),
    decreases ds.len() - i,
{
    if i < ds.len() {
        lemma_docs_take(ds, i);
        lemma_docs_part(ds, i + 1);
    } else {
        assert(ds.take(i) =~= ds);
    }
}

pub proof fn lemma_weight_push(ns: Seq<Vec<u32>>, x: Vec<u32>)
    ensures
        weight(ns.push(x), 0, ns.len() as int + 1) == weight(ns, 0, ns.len() as int) + x@.len() + 1,
{
    crate::rank::lemma_weight_same(ns.push(x), ns, 0, ns.len() as int);
}

/// A copy of `x`.
#[allow(clippy::ptr_arg)]
pub fn dup(x: &Vec<u32>) -> (r: (Vec<u32>, Ghost<nat>))
    ensures
        r.0@ == x@,
        r.1@ == x@.len(),
{
    let mut out: Vec<u32> = Vec::with_capacity(x.len());
    let mut i: usize = 0;
    while i < x.len()
        invariant
            i <= x@.len(),
            out@ == x@.take(i as int),
        decreases x@.len() - i,
    {
        out.push(x[i]);
        i += 1;
        proof {
            assert(x@.take(i as int) =~= x@.take(i - 1).push(x@[i - 1]));
        }
    }
    proof {
        assert(x@.take(i as int) =~= x@);
    }
    (out, Ghost(i as nat))
}

/// `n` times `false`.
pub fn falses(n: usize) -> (r: (Vec<bool>, Ghost<nat>))
    ensures
        r.0@.len() == n,
        forall|i: int| 0 <= i < n ==> !#[trigger] r.0@[i],
        r.1@ == n,
{
    let mut out: Vec<bool> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> !#[trigger] out@[k],
        decreases n - i,
    {
        out.push(false);
        i += 1;
    }
    (out, Ghost(n as nat))
}

/// The work of numbering names of the weight `w`, within a size `s` where all sizes are within `n`.
pub proof fn lemma_rank_cost(ns: Seq<Vec<u32>>, s: nat, n: nat)
    requires
        weight(ns, 0, ns.len() as int) <= s,
        s <= n,
    ensures
        ns.len() <= s,
        14 * weight(ns, 0, ns.len() as int) * (lg(ns.len()) + 1) <= 14 * (s * (lg(n) + 1)),
        s <= s * (lg(n) + 1),
{
    let w = weight(ns, 0, ns.len() as int);
    lemma_weight_split(ns, 0, 0, ns.len() as int);
    lemma_lg_mono(ns.len(), n);
    let a = lg(ns.len()) + 1;
    let b = lg(n) + 1;
    assert(w * a <= s * b) by (nonlinear_arith)
        requires
            0 <= w <= s,
            0 <= a <= b,
    ;
    assert(14 * w * a == 14 * (w * a)) by (nonlinear_arith);
    assert(s <= s * b) by (nonlinear_arith)
        requires
            0 <= s,
            1 <= b,
    ;
}

// --- Escapes --------------------------------------------------------------------------------------

/// Whether the characters of `text` are Unicode scalar values.
#[allow(clippy::ptr_arg)]
fn scalar_text(text: &Vec<u32>) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == all_scalar(text@),
        r.1@ <= text@.len(),
{
    let mut i: usize = 0;
    while i < text.len()
        invariant
            i <= text@.len(),
            forall|k: int| 0 <= k < i ==> scalar_value(#[trigger] text@[k] as int),
        decreases text@.len() - i,
    {
        let c = text[i];
        if !(c <= 0xD7FF || (0xE000 <= c && c <= 0x10FFFF)) {
            assert(!scalar_value(text@[i as int] as int));
            return (false, Ghost(i as nat));
        }
        i += 1;
    }
    (true, Ghost(i as nat))
}

/// `escapes_ok` of a document's root.
#[allow(unused_variables)]
fn doc_escapes(d: &RawDoc) -> (r: (bool, Ghost<nat>))
    requires
        d.wf(),
    ensures
        r.0 == escapes_ok(d@.root),
        r.1@ <= 2 * size(d.out@),
{
    let mut ok = true;
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    let ghost p = escape_p();
    proof {
        assert(view(d.out@.take(0)) =~= Seq::empty());
        lemma_escapes(d.root@);
    }
    while i < d.out.len()
        invariant
            i <= d.out@.len(),
            p == escape_p(),
            ok == every(p, view(d.out@.take(i as int))),
            cost <= 2 * size(d.out@.take(i as int)),
        decreases d.out@.len() - i,
    {
        proof {
            lemma_size_take(d.out@, i as int);
            lemma_every_add(p, view(d.out@.take(i as int)), token_view(d.out@[i as int]));
        }
        match &d.out[i] {
            Token::Scalar { props, text, plain } => {
                let (b, Ghost(g)) = scalar_text(text);
                ok = ok && b;
                proof {
                    let y = Tok::Scalar { props: props@, text: text@, plain: *plain };
                    lemma_every_one(p, y);
                    assert(token_view(d.out@[i as int]) == seq![y]);
                    assert(b == escape_ok(y));
                    cost = cost + g;
                }
            },
            Token::Alias(a) => {
                proof {
                    lemma_every_one(p, Tok::Alias(a@));
                }
            },
            Token::Open { map, props } => {
                proof {
                    lemma_every_one(p, Tok::Open { map: *map, props: props@ });
                }
            },
            Token::Close => {
                proof {
                    lemma_every_one(p, Tok::Close);
                }
            },
            Token::Skip => {
                assert(token_view(d.out@[i as int]) =~= Seq::empty());
            },
        }
        i += 1;
        proof {
            cost = cost + 1;
        }
    }
    proof {
        assert(d.out@.take(i as int) =~= d.out@);
    }
    (ok, Ghost(cost))
}

#[allow(clippy::ptr_arg)]
pub fn escapes_pass(docs: &Vec<RawDoc>) -> (r: (bool, Ghost<nat>))
    requires
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
    ensures
        r.0 == (forall|i: int| 0 <= i < docs@.len() ==> escapes_ok((#[trigger] doc_views(docs@)[i]).root)),
        r.1@ <= 2 * docs_size(docs@),
{
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    let ghost ds = doc_views(docs@);
    while i < docs.len()
        invariant
            i <= docs@.len(),
            ds == doc_views(docs@),
            forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
            forall|k: int| 0 <= k < i ==> escapes_ok((#[trigger] ds[k]).root),
            cost <= 2 * docs_size(docs@.take(i as int)),
        decreases docs@.len() - i,
    {
        let (ok, Ghost(g)) = doc_escapes(&docs[i]);
        proof {
            lemma_docs_take(docs@, i as int);
            lemma_docs_part(docs@, i + 1);
            cost = cost + g + 1;
            assert(ds[i as int] == docs@[i as int]@);
        }
        if !ok {
            return (false, Ghost(cost));
        }
        i += 1;
    }
    proof {
        lemma_docs_part(docs@, i as int);
    }
    (true, Ghost(cost))
}

// --- Directives -----------------------------------------------------------------------------------

/// Whether digits stand for 1.
#[allow(clippy::ptr_arg)]
fn is_one(c: &Vec<u32>) -> (r: (bool, Ghost<nat>))
    requires
        forall|k: int| 0 <= k < c@.len() ==> 0x30 <= #[trigger] c@[k] <= 0x39,
    ensures
        r.0 == (dec_value(c@) == 1),
        r.1@ == c@.len(),
{
    let mut i: usize = 0;
    // The value, or 2 if it is more.
    let mut v: u32 = 0;
    while i < c.len()
        invariant
            i <= c@.len(),
            forall|k: int| 0 <= k < c@.len() ==> 0x30 <= #[trigger] c@[k] <= 0x39,
            v <= 2,
            v < 2 ==> v == dec_value(c@.take(i as int)),
            v == 2 ==> dec_value(c@.take(i as int)) >= 2,
        decreases c@.len() - i,
    {
        proof {
            let a = c@.take(i + 1);
            assert(a.drop_last() =~= c@.take(i as int));
            assert(a.last() == c@[i as int]);
        }
        let w = v * 10 + (c[i] - 0x30);
        v = if v == 2 || w > 2 {
            2
        } else {
            w
        };
        i += 1;
    }
    proof {
        assert(c@.take(i as int) =~= c@);
    }
    (v == 1, Ghost(i as nat))
}

/// The handle of a `%TAG` directive, or nothing.
pub open spec fn handle_of(d: DirectiveX) -> Seq<u32> {
    match d {
        DirectiveX::Tag { handle, .. } => handle@,
        _ => Seq::empty(),
    }
}

/// The handles of the directives, one for each.
#[allow(clippy::ptr_arg)]
pub fn handles(ds: &Vec<DirectiveX>) -> (r: (Vec<Vec<u32>>, Ghost<nat>))
    ensures
        r.0@.len() == ds@.len(),
        forall|i: int| 0 <= i < ds@.len() ==> (#[trigger] r.0@[i])@ == handle_of(ds@[i]),
        weight(r.0@, 0, ds@.len() as int) <= directives_size(ds@),
        r.1@ <= directives_size(ds@),
{
    let mut out: Vec<Vec<u32>> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    while i < ds.len()
        invariant
            i <= ds@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k])@ == handle_of(ds@[k]),
            weight(out@, 0, i as int) <= directives_size(ds@.take(i as int)),
            cost <= directives_size(ds@.take(i as int)),
        decreases ds@.len() - i,
    {
        let (h, Ghost(g)) = match &ds[i] {
            DirectiveX::Tag { handle, .. } => dup(handle),
            _ => (Vec::new(), Ghost(0nat)),
        };
        proof {
            assert(h@ =~= handle_of(ds@[i as int]));
            lemma_directives_take(ds@, i as int);
            lemma_weight_push(out@, h);
            cost = cost + g + 1;
        }
        out.push(h);
        i += 1;
    }
    proof {
        assert(ds@.take(i as int) =~= ds@);
    }
    (out, Ghost(cost))
}

/// The directive `i` may come after those before it.
pub open spec fn new_ok(ds: Seq<Directive>, i: int) -> bool {
    &&& forall|j: int| 0 <= j < i ==> !directives_clash(#[trigger] ds[j], ds[i])
    &&& match ds[i] {
        Directive::Yaml { major, .. } => dec_value(major) == 1,
        _ => true,
    }
}

proof fn lemma_new_ok(ds: Seq<Directive>)
    ensures
        directives_ok(ds) == (forall|i: int| 0 <= i < ds.len() ==> #[trigger] new_ok(ds, i)),
{
    if directives_ok(ds) {
        assert forall|i: int| 0 <= i < ds.len() implies #[trigger] new_ok(ds, i) by {
            assert(match ds[i] {
                Directive::Yaml { major, minor: _ } => dec_value(major) == 1,
                _ => true,
            });
        }
    }
    if forall|i: int| 0 <= i < ds.len() ==> #[trigger] new_ok(ds, i) {
        assert forall|i: int, j: int| 0 <= i < j < ds.len() implies !directives_clash(
            #[trigger] ds[i],
            #[trigger] ds[j],
        ) by {
            assert(new_ok(ds, j));
        }
        assert forall|i: int| 0 <= i < ds.len() implies match #[trigger] ds[i] {
            Directive::Yaml { major, minor: _ } => dec_value(major) == 1,
            _ => true,
        } by {
            assert(new_ok(ds, i));
        }
    }
}

#[allow(unused_variables)]
fn doc_directives(d: &RawDoc, Ghost(n): Ghost<nat>) -> (r: (bool, Ghost<nat>))
    requires
        d.wf(),
        directives_size(d.directives@) <= n,
    ensures
        r.0 == directives_ok(d@.directives),
        r.1@ <= 18 * (directives_size(d.directives@) * (lg(n) + 1)) + 1,
{
    let ds = &d.directives;
    let ghost dv = d@.directives;
    let ghost s = directives_size(ds@);
    let (names, Ghost(c0)) = handles(ds);
    let (ranks, Ghost(c1)) = rank(&names);
    let (mut seen, Ghost(c2)) = falses(ds.len());
    proof {
        lemma_rank_cost(names@, s, n);
        lemma_new_ok(dv);
        assert(dv.len() == ds@.len());
    }
    let mut yaml = false;
    let mut i: usize = 0;
    let ghost mut cost: nat = c0 + c1 + c2;
    while i < ds.len()
        invariant
            *ds == d.directives,
            d.wf(),
            i <= ds@.len(),
            dv == d@.directives,
            dv.len() == ds@.len(),
            names@.len() == ds@.len(),
            seen@.len() == ds@.len(),
            ranked(names@, ranks@),
            forall|k: int| 0 <= k < ds@.len() ==> (#[trigger] names@[k])@ == handle_of(ds@[k]),
            forall|k: int| 0 <= k < i ==> #[trigger] new_ok(dv, k),
            yaml == (exists|k: int| 0 <= k < i && #[trigger] dv[k] is Yaml),
            forall|v: int|
                0 <= v < ds@.len() ==> (#[trigger] seen@[v] <==> exists|k: int|
                    0 <= k < i && #[trigger] dv[k] is Tag && ranks@[k] == v),
            cost <= c0 + c1 + c2 + directives_size(ds@.take(i as int)),
            c0 + c1 + c2 + s <= 18 * (s * (lg(n) + 1)) + 1,
            s == directives_size(ds@),
        decreases ds@.len() - i,
    {
        let ghost seen0 = seen@;
        proof {
            lemma_directives_take(ds@, i as int);
            lemma_directives_part(ds@, i + 1);
            assert(dv[i as int] == directive_view(ds@[i as int]));
            assert(version_ok(ds@[i as int]));
        }
        match &ds[i] {
            DirectiveX::Yaml { major, minor } => {
                let (ok, Ghost(g)) = is_one(major);
                proof {
                    cost = cost + g + 1;
                }
                if yaml || !ok {
                    proof {
                        assert(!new_ok(dv, i as int)) by {
                            if yaml {
                                let k = choose|k: int| 0 <= k < i && #[trigger] dv[k] is Yaml;
                                assert(directives_clash(dv[k], dv[i as int]));
                            }
                        }
                    }
                    return (false, Ghost(cost));
                }
                yaml = true;
                proof {
                    assert(dv[i as int] is Yaml);
                    assert(new_ok(dv, i as int));
                }
            },
            DirectiveX::Tag { handle, prefix } => {
                let v = ranks[i];
                proof {
                    cost = cost + 1;
                }
                if seen[v] {
                    proof {
                        let k = choose|k: int| 0 <= k < i && #[trigger] dv[k] is Tag && ranks@[k] == v;
                        assert(names@[k]@ == names@[i as int]@);
                        assert(dv[k] == directive_view(ds@[k]));
                        assert(directives_clash(dv[k], dv[i as int]));
                        assert(!new_ok(dv, i as int));
                    }
                    return (false, Ghost(cost));
                }
                seen.set(v, true);
                proof {
                    assert(new_ok(dv, i as int)) by {
                        assert forall|j: int| 0 <= j < i implies !directives_clash(
                            #[trigger] dv[j],
                            dv[i as int],
                        ) by {
                            if dv[j] is Tag {
                                assert(dv[j] == directive_view(ds@[j]));
                                assert(ranks@[j] != v);
                                assert(names@[j]@ != names@[i as int]@);
                            }
                        }
                    }
                    assert(dv[i as int] is Tag);
                }
            },
            DirectiveX::Reserved { .. } => {
                proof {
                    cost = cost + 1;
                    assert(new_ok(dv, i as int));
                }
            },
        }
        i += 1;
        proof {
            assert forall|v: int| 0 <= v < ds@.len() implies (#[trigger] seen@[v] <==> exists|k: int|
                0 <= k < i && #[trigger] dv[k] is Tag && ranks@[k] == v) by {
                if seen0[v] {
                    let k = choose|k: int| 0 <= k < i - 1 && #[trigger] dv[k] is Tag && ranks@[k] == v;
                    assert(dv[k] is Tag);
                }
            }
            assert(yaml == (exists|k: int| 0 <= k < i && #[trigger] dv[k] is Yaml)) by {
                if exists|k: int| 0 <= k < i - 1 && #[trigger] dv[k] is Yaml {
                    let k = choose|k: int| 0 <= k < i - 1 && #[trigger] dv[k] is Yaml;
                    assert(dv[k] is Yaml);
                }
            }
        }
    }
    proof {
        assert(ds@.take(i as int) =~= ds@);
    }
    (true, Ghost(cost))
}

proof fn lemma_directives_part(ds: Seq<DirectiveX>, i: int)
    requires
        0 <= i <= ds.len(),
    ensures
        directives_size(ds.take(i)) <= directives_size(ds),
    decreases ds.len() - i,
{
    if i < ds.len() {
        lemma_directives_take(ds, i);
        lemma_directives_part(ds, i + 1);
    } else {
        assert(ds.take(i) =~= ds);
    }
}

/// What a pass that numbers names in each document takes.
pub open spec fn pass_room(c: nat, s: nat, n: nat) -> nat {
    c * (s * (lg(n) + 1))
}

pub proof fn lemma_pass_add(c: nat, a: nat, b: nat, n: nat)
    ensures
        pass_room(c, a + b, n) == pass_room(c, a, n) + pass_room(c, b, n),
        c * b <= pass_room(c, b, n),
{
    let l = lg(n) + 1;
    assert((a + b) * l == a * l + b * l) by (nonlinear_arith);
    assert(c * (a * l + b * l) == c * (a * l) + c * (b * l)) by (nonlinear_arith);
    assert(c * b <= c * (b * l)) by (nonlinear_arith)
        requires
            0 <= c,
            0 <= b,
            1 <= l,
    ;
}

pub proof fn lemma_pass_mono(c: nat, a: nat, b: nat, n: nat)
    requires
        a <= b,
    ensures
        pass_room(c, a, n) <= pass_room(c, b, n),
{
    lemma_pass_add(c, a, (b - a) as nat, n);
}

#[allow(clippy::ptr_arg)]
pub fn directives_pass(docs: &Vec<RawDoc>) -> (r: (bool, Ghost<nat>))
    requires
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
    ensures
        r.0 == (forall|i: int|
            0 <= i < docs@.len() ==> directives_ok((#[trigger] doc_views(docs@)[i]).directives)),
        r.1@ <= pass_room(18, docs_size(docs@), docs_size(docs@)),
{
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    let ghost ds = doc_views(docs@);
    let ghost n = docs_size(docs@);
    while i < docs.len()
        invariant
            i <= docs@.len(),
            ds == doc_views(docs@),
            n == docs_size(docs@),
            forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
            forall|k: int| 0 <= k < i ==> directives_ok((#[trigger] ds[k]).directives),
            cost <= pass_room(18, docs_size(docs@.take(i as int)), n),
        decreases docs@.len() - i,
    {
        proof {
            lemma_docs_take(docs@, i as int);
            lemma_docs_part(docs@, i + 1);
        }
        let (ok, Ghost(g)) = doc_directives(&docs[i], Ghost(n));
        proof {
            let a = docs_size(docs@.take(i as int));
            let b = directives_size(docs@[i as int].directives@);
            let c = 1 + size(docs@[i as int].out@);
            cost = cost + g + 1;
            lemma_pass_add(18, a, b, n);
            lemma_pass_add(18, a + b, c, n);
            lemma_pass_mono(18, a + b + c, n, n);
            assert(ds[i as int] == docs@[i as int]@);
        }
        if !ok {
            return (false, Ghost(cost));
        }
        i += 1;
    }
    proof {
        lemma_docs_part(docs@, i as int);
        lemma_pass_mono(18, docs_size(docs@.take(i as int)), n, n);
    }
    (true, Ghost(cost))
}

// --- Aliases --------------------------------------------------------------------------------------

/// The anchors seen after the first `m` of the names `ns`, each an alias or an anchor.
pub open spec fn events(alias: Seq<bool>, ns: Seq<Vec<u32>>, m: int) -> Option<Set<Seq<u32>>>
    decreases m,
{
    if m <= 0 {
        Some(Set::empty())
    } else {
        match events(alias, ns, m - 1) {
            None => None,
            Some(s) => if alias[m - 1] {
                if s.contains(ns[m - 1]@) {
                    Some(s)
                } else {
                    None
                }
            } else {
                Some(s.insert(ns[m - 1]@))
            },
        }
    }
}

proof fn lemma_events_same(a: Seq<bool>, x: Seq<Vec<u32>>, b: Seq<bool>, y: Seq<Vec<u32>>, m: int)
    requires
        m <= a.len(),
        m <= b.len(),
        m <= x.len(),
        m <= y.len(),
        forall|i: int| 0 <= i < m ==> #[trigger] a[i] == b[i],
        forall|i: int| 0 <= i < m ==> #[trigger] x[i] == y[i],
    ensures
        events(a, x, m) == events(b, y, m),
    decreases m,
{
    if m > 0 {
        lemma_events_same(a, x, b, y, m - 1);
        assert(a[m - 1] == b[m - 1] && x[m - 1] == y[m - 1]);
    }
}

proof fn lemma_events_none(a: Seq<bool>, x: Seq<Vec<u32>>, m: int, k: int)
    requires
        m <= k,
        events(a, x, m) is None,
    ensures
        events(a, x, k) is None,
    decreases k - m,
{
    if m < k {
        lemma_events_none(a, x, m, k - 1);
    }
}

proof fn lemma_events_push(a: Seq<bool>, x: Seq<Vec<u32>>, b: bool, y: Vec<u32>)
    requires
        a.len() == x.len(),
    ensures
        events(a.push(b), x.push(y), a.len() as int + 1) == match events(a, x, a.len() as int) {
            None => None,
            Some(s) => if b {
                if s.contains(y@) {
                    Some(s)
                } else {
                    None
                }
            } else {
                Some(s.insert(y@))
            },
        },
{
    lemma_events_same(a, x, a.push(b), x.push(y), a.len() as int);
}

/// The aliases and anchors of the tokens, in order.
#[allow(clippy::manual_map, clippy::ptr_arg)]
fn collect(out: &Vec<Token>) -> (r: (Vec<bool>, Vec<Vec<u32>>, Ghost<nat>))
    ensures
        r.0@.len() == r.1@.len(),
        events(r.0@, r.1@, r.0@.len() as int) == anchors(view(out@), Set::empty()),
        weight(r.1@, 0, r.1@.len() as int) <= size(out@),
        r.2@ <= size(out@),
{
    let mut alias: Vec<bool> = Vec::new();
    let mut names: Vec<Vec<u32>> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    let ghost e = Set::<Seq<u32>>::empty();
    while i < out.len()
        invariant
            i <= out@.len(),
            alias@.len() == names@.len(),
            e == Set::<Seq<u32>>::empty(),
            events(alias@, names@, alias@.len() as int) == anchors(view(out@.take(i as int)), e),
            weight(names@, 0, names@.len() as int) <= size(out@.take(i as int)),
            cost <= size(out@.take(i as int)),
        decreases out@.len() - i,
    {
        let ghost v = view(out@.take(i as int));
        let ghost y = token_view(out@[i as int]);
        proof {
            lemma_size_take(out@, i as int);
            lemma_anchors_add(v, y, e);
            cost = cost + 1;
        }
        let name = match &out[i] {
            Token::Alias(a) => Some((true, a)),
            Token::Scalar { props, .. } => match &props.anchor {
                Some(a) => Some((false, a)),
                None => None,
            },
            Token::Open { props, .. } => match &props.anchor {
                Some(a) => Some((false, a)),
                None => None,
            },
            _ => None,
        };
        proof {
            if let Some(s) = anchors(v, e) {
                match out@[i as int] {
                    Token::Skip => {
                        assert(y =~= Seq::empty());
                    },
                    _ => {
                        lemma_anchors_one(y[0], s);
                        assert(y =~= seq![y[0]]);
                    },
                }
            }
        }
        if let Some((b, a)) = name {
            let (a, Ghost(g)) = dup(a);
            proof {
                lemma_events_push(alias@, names@, b, a);
                lemma_weight_push(names@, a);
                cost = cost + g;
            }
            alias.push(b);
            names.push(a);
        }
        i += 1;
    }
    proof {
        assert(out@.take(i as int) =~= out@);
    }
    (alias, names, Ghost(cost))
}

fn doc_aliases(d: &RawDoc, Ghost(n): Ghost<nat>) -> (r: (bool, Ghost<nat>))
    requires
        d.wf(),
        size(d.out@) <= n,
    ensures
        r.0 == aliases_ok(d@.root),
        r.1@ <= pass_room(18, size(d.out@), n) + 1,
{
    let (alias, names, Ghost(c0)) = collect(&d.out);
    let (ranks, Ghost(c1)) = rank(&names);
    let (mut seen, Ghost(c2)) = falses(names.len());
    let ghost s = size(d.out@);
    let ghost m = names@.len() as int;
    proof {
        lemma_rank_cost(names@, s, n);
        lemma_anchors(d.root@, Set::empty());
    }
    let mut i: usize = 0;
    while i < names.len()
        invariant
            i <= names@.len(),
            m == names@.len(),
            alias@.len() == m,
            seen@.len() == m,
            ranked(names@, ranks@),
            aliases_ok(d@.root) == events(alias@, names@, m) is Some,
            events(alias@, names@, i as int) is Some,
            forall|k: int|
                0 <= k < m ==> (seen@[(#[trigger] ranks@[k]) as int] <==> events(alias@, names@, i as int)->0.contains(
                    names@[k]@,
                )),
            s == size(d.out@),
            c0 + c1 + c2 + m <= pass_room(18, s, n) + 1,
        decreases names@.len() - i,
    {
        let v = ranks[i];
        let ghost set = events(alias@, names@, i as int)->0;
        let ghost seen0 = seen@;
        assert(ranks@[i as int] == v);
        if alias[i] {
            if !seen[v] {
                proof {
                    assert(events(alias@, names@, i + 1) is None);
                    lemma_events_none(alias@, names@, i + 1, m);
                }
                return (false, Ghost(c0 + c1 + c2 + i as nat + 1));
            }
        } else {
            seen.set(v, true);
            proof {
                let next = set.insert(names@[i as int]@);
                assert(events(alias@, names@, i + 1) == Some(next));
                assert forall|k: int| 0 <= k < m implies (seen@[(#[trigger] ranks@[k]) as int]
                    <==> next.contains(names@[k]@)) by {
                    assert(ranks@[k] == ranks@[i as int] <==> names@[k]@ == names@[i as int]@);
                }
            }
        }
        i += 1;
    }
    (true, Ghost(c0 + c1 + c2 + i as nat))
}

#[allow(clippy::ptr_arg)]
pub fn aliases_pass(docs: &Vec<RawDoc>) -> (r: (bool, Ghost<nat>))
    requires
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
    ensures
        r.0 == (forall|i: int| 0 <= i < docs@.len() ==> aliases_ok((#[trigger] doc_views(docs@)[i]).root)),
        r.1@ <= pass_room(18, docs_size(docs@), docs_size(docs@)),
{
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    let ghost ds = doc_views(docs@);
    let ghost n = docs_size(docs@);
    while i < docs.len()
        invariant
            i <= docs@.len(),
            ds == doc_views(docs@),
            n == docs_size(docs@),
            forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
            forall|k: int| 0 <= k < i ==> aliases_ok((#[trigger] ds[k]).root),
            cost <= pass_room(18, docs_size(docs@.take(i as int)), n),
        decreases docs@.len() - i,
    {
        proof {
            lemma_docs_take(docs@, i as int);
            lemma_docs_part(docs@, i + 1);
        }
        let (ok, Ghost(g)) = doc_aliases(&docs[i], Ghost(n));
        proof {
            let a = docs_size(docs@.take(i as int));
            let b = size(docs@[i as int].out@);
            let c = 1 + directives_size(docs@[i as int].directives@);
            cost = cost + g + 1;
            lemma_pass_add(18, a, b, n);
            lemma_pass_add(18, a + b, c, n);
            lemma_pass_mono(18, a + b + c, n, n);
            assert(ds[i as int] == docs@[i as int]@);
        }
        if !ok {
            return (false, Ghost(cost));
        }
        i += 1;
    }
    proof {
        lemma_docs_part(docs@, i as int);
        lemma_pass_mono(18, docs_size(docs@.take(i as int)), n, n);
    }
    (true, Ghost(cost))
}

} // verus!
