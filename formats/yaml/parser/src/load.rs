//! The entry point of the loader, [`load`], and the proof that it meets [`crate::load_theorems`].
//!
//! It reads the stream as [`crate::parse::parse`] does, and then checks each rule over all documents before the
//! next: tags, cycles, nesting, what the aliases copy, the digits of integers in keys, and equal keys. Values are
//! made last, so that no alias is copied for an input that is not accepted.

#[cfg(verus_only)]
use crate::bounds::*;
use crate::cells::*;
#[cfg(verus_only)]
use crate::checks::{lemma_pass_add, lemma_pass_mono, pass_room};
#[cfg(verus_only)]
use crate::folds::*;
use crate::graph::*;
#[cfg(verus_only)]
use crate::load_theorems::*;
use crate::loaded::*;
use crate::number::{Link, number};
#[cfg(verus_only)]
use crate::number::{links_size, number_room};
use crate::parse::read;
#[cfg(verus_only)]
use crate::parse::{lemma_lg_times, read_as};
#[cfg(verus_only)]
use crate::rank::lemma_lg_mono;
use crate::resolve::*;
#[cfg(verus_only)]
use crate::result::*;
#[cfg(verus_only)]
use crate::same::*;
#[cfg(verus_only)]
use crate::theorems::*;
#[cfg(verus_only)]
use crate::tok::{Tok, toks};
use crate::types::{collection_kind, scalar_kind};
#[cfg(verus_only)]
use crate::unfold::lemma_value_views_push;
use crate::unfold::{draw, unfold};
#[cfg(verus_only)]
use crate::walk::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::compose::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::load::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::outcome::*;
use pruvo_yaml_spec::rules::{Limit, Rule};
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::*;
use std::rc::Rc;
use vstd::prelude::*;

verus! {

// --- Nesting --------------------------------------------------------------------------------------

/// Whether a document nests at most `max` deep.
fn shallow(d: &TagDoc, max: usize) -> (r: (bool, Ghost<nat>))
    requires
        d.wf(),
    ensures
        r.0 == (depth(d.root@) <= max),
        r.1@ <= d.out@.len(),
{
    let ghost all = viewx(d.out@);
    let mut left: i128 = max as i128;
    let mut i: usize = 0;
    proof {
        lemma_nesting(d.root@, max as int);
        assert(all.skip(0) =~= all);
    }
    while i < d.out.len()
        invariant
            i <= d.out@.len(),
            all == viewx(d.out@),
            0 <= left <= max + i,
            fits_in(all.skip(i as int), left as int) == (depth(d.root@) <= max),
        decreases d.out@.len() - i,
    {
        proof {
            let s = all.skip(i as int);
            assert(s[0] == d.out@[i as int]@);
            assert(s.drop_first() =~= all.skip(i + 1));
        }
        match &d.out[i] {
            TokX::Open { .. } => {
                if left == 0 {
                    return (false, Ghost(i as nat));
                }
                left -= 1;
            },
            TokX::Close => {
                left += 1;
            },
            _ => {},
        }
        i += 1;
    }
    assert(all.skip(i as int) =~= Seq::empty());
    (true, Ghost(i as nat))
}

#[allow(clippy::ptr_arg)]
fn all_shallow(docs: &Vec<TagDoc>, max: usize) -> (r: (bool, Ghost<nat>))
    requires
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
    ensures
        r.0 == (forall|i: int| 0 <= i < docs@.len() ==> depth((#[trigger] docs@[i]).root@) <= max),
        r.1@ <= toks_count(docs@),
{
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    while i < docs.len()
        invariant
            i <= docs@.len(),
            forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
            forall|k: int| 0 <= k < i ==> depth((#[trigger] docs@[k]).root@) <= max,
            cost <= toks_count(docs@.take(i as int)),
        decreases docs@.len() - i,
    {
        let (ok, Ghost(g)) = shallow(&docs[i], max);
        proof {
            assert(docs@.take(i + 1).drop_last() =~= docs@.take(i as int));
            crate::build::lemma_count_part(docs@, i + 1);
            cost = cost + g + 1;
        }
        if !ok {
            assert(depth(docs@[i as int].root@) > max);
            return (false, Ghost(cost));
        }
        i += 1;
    }
    assert(docs@.take(i as int) =~= docs@);
    (true, Ghost(cost))
}

// --- Tags -----------------------------------------------------------------------------------------

/// Whether every tag of a document allows what has it.
fn fitting(d: &TagDoc) -> (r: (bool, Ghost<nat>))
    requires
        d.wf(),
    ensures
        r.0 == tags_fit(d.root@),
        r.1@ <= 2 * toksx_size(d.out@),
{
    let ghost all = viewx(d.out@);
    let ghost mut cost: nat = 0;
    let mut i: usize = 0;
    proof {
        lemma_tags_fit(d.root@);
    }
    while i < d.out.len()
        invariant
            i <= d.out@.len(),
            all == viewx(d.out@),
            all == toks(d.root@),
            tags_fit(d.root@) == every(fits_p(), all),
            forall|k: int| 0 <= k < i ==> fits_p()(#[trigger] all[k]),
            cost <= 2 * toksx_size(d.out@.take(i as int)),
        decreases d.out@.len() - i,
    {
        proof {
            lemma_sizex_take(d.out@, i as int);
            lemma_sizex_part(d.out@, i + 1);
            assert(all[i as int] == d.out@[i as int]@);
        }
        let (ok, Ghost(g)) = match &d.out[i] {
            TokX::Scalar { props, text, plain } => {
                let (k, g) = scalar_kind(&props.tag, text.as_slice(), *plain);
                (k.is_some(), g)
            },
            TokX::Open { map, props } => (collection_kind(&props.tag, *map).is_some(), Ghost(0nat)),
            _ => (true, Ghost(0nat)),
        };
        proof {
            assert(ok == tok_fits(all[i as int]));
            cost = cost + g + 1;
        }
        if !ok {
            assert(!fits_p()(all[i as int]));
            return (false, Ghost(cost));
        }
        i += 1;
    }
    assert(d.out@.take(i as int) =~= d.out@);
    (true, Ghost(cost))
}

pub proof fn lemma_docsx_take(ds: Seq<TagDoc>, i: int)
    requires
        0 <= i < ds.len(),
    ensures
        docsx_size(ds.take(i + 1)) == docsx_size(ds.take(i)) + toksx_size(ds[i].out@) + 1,
{
    assert(ds.take(i + 1).drop_last() =~= ds.take(i));
}

pub proof fn lemma_docsx_part(ds: Seq<TagDoc>, i: int)
    requires
        0 <= i <= ds.len(),
    ensures
        docsx_size(ds.take(i)) <= docsx_size(ds),
    decreases ds.len() - i,
{
    if i < ds.len() {
        lemma_docsx_take(ds, i);
        lemma_docsx_part(ds, i + 1);
    } else {
        assert(ds.take(i) =~= ds);
    }
}

#[allow(clippy::ptr_arg)]
fn all_fitting(docs: &Vec<TagDoc>) -> (r: (bool, Ghost<nat>))
    requires
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
    ensures
        r.0 == (forall|i: int| 0 <= i < docs@.len() ==> tags_fit((#[trigger] docs@[i]).root@)),
        r.1@ <= 2 * docsx_size(docs@),
{
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    while i < docs.len()
        invariant
            i <= docs@.len(),
            forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
            forall|k: int| 0 <= k < i ==> tags_fit((#[trigger] docs@[k]).root@),
            cost <= 2 * docsx_size(docs@.take(i as int)),
        decreases docs@.len() - i,
    {
        let (ok, Ghost(g)) = fitting(&docs[i]);
        proof {
            lemma_docsx_take(docs@, i as int);
            lemma_docsx_part(docs@, i + 1);
            cost = cost + g + 1;
        }
        if !ok {
            assert(!tags_fit(docs@[i as int].root@));
            return (false, Ghost(cost));
        }
        i += 1;
    }
    assert(docs@.take(i as int) =~= docs@);
    (true, Ghost(cost))
}

// --- The cells of the stream ----------------------------------------------------------------------

/// A store with the graph of the prefixes, and where each ends in it.
#[allow(clippy::ptr_arg, unused_variables)]
fn begin_store(ps: &Vec<Rc<Vec<u32>>>, l: LimitsX) -> (r: (Store, Vec<usize>, Ghost<nat>))
    ensures
        r.0.wf(l),
        r.0.cells@.len() == 0,
        heads_ok(r.1@, ps@, &r.0),
        links_size(r.0.chain@) <= 1 + 3 * prefixes_size(ps@),
        r.2@ <= 4 * prefixes_size(ps@) + 1,
{
    let mut chain: Vec<Link> = Vec::new();
    chain.push(Link { label: Vec::new(), map: false, kids: Vec::new() });
    let mut heads: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    proof {
        assert(chain@.drop_last() =~= Seq::empty());
        assert(links_size(chain@.drop_last()) == 0);
        assert(chain_ok(chain@[0], 0));
        assert(chars_at(chain@, 0) =~= Seq::empty());
        assert(ps@.take(0) =~= Seq::empty());
    }
    while i < ps.len()
        invariant
            i <= ps@.len(),
            chained(chain@),
            chain@.len() > 0,
            chars_at(chain@, 0) == Seq::<u32>::empty(),
            heads@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] heads@[k]) < chain@.len() && chars_at(chain@, heads@[k] as int) == ps@[k]@,
            links_size(chain@) <= 1 + 3 * prefixes_size(ps@.take(i as int)),
            cost <= 1 + 4 * prefixes_size(ps@.take(i as int)),
        decreases ps@.len() - i,
    {
        let ghost before = chain@;
        let (h, Ghost(g)) = extend(&mut chain, 0, &ps[i]);
        proof {
            assert(ps@.take(i + 1).drop_last() =~= ps@.take(i as int));
            assert(Seq::<u32>::empty() + ps@[i as int]@ =~= ps@[i as int]@);
            lemma_chain_grows(before, chain@, 0);
            assert forall|k: int| 0 <= k < i implies (#[trigger] heads@[k]) < chain@.len() && chars_at(
                chain@,
                heads@[k] as int,
            ) == ps@[k]@ by {
                lemma_chain_grows(before, chain@, heads@[k] as int);
            }
            cost = cost + g + 1;
        }
        heads.push(h);
        i += 1;
    }
    assert(ps@.take(i as int) =~= ps@);
    (Store { cells: Vec::new(), vals: Ghost(Seq::empty()), chain, digits: true }, heads, Ghost(cost))
}

/// The cells of the documents that are read.
spec fn stored(docs: Seq<TagDoc>, roots: Seq<usize>, st: &Store, copied: Option<usize>, l: LimitsX) -> bool {
    &&& st.wf(l)
    &&& used(st.cells@, roots)
    &&& roots.len() == docs.len()
    &&& forall|k: int| 0 <= k < docs.len() ==> load_document(#[trigger] docs[k]@) is Some
    &&& forall|k: int| 0 <= k < docs.len() ==> #[trigger] root_ok(roots, st, docs, k)
    &&& copied == cap(copied_in(tag_views(docs)))
}

spec fn root_ok(roots: Seq<usize>, st: &Store, docs: Seq<TagDoc>, k: int) -> bool {
    roots[k] < st.vals@.len() && st.vals@[roots[k] as int] == document_value(docs[k]@)
}

/// The cells of every document and the cell of each root, or `None` if an alias is inside what it names.
#[allow(clippy::ptr_arg, clippy::type_complexity)]
fn store_all(docs: Vec<TagDoc>, st: &mut Store, heads: &Vec<usize>, Ghost(ps): Ghost<Seq<Rc<Vec<u32>>>>, l: LimitsX) -> (r: (
    Option<(Vec<usize>, Option<usize>)>,
    Ghost<nat>,
))
    requires
        old(st).wf(l),
        old(st).cells@.len() == 0,
        heads_ok(heads@, ps, old(st)),
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).placed(ps),
        forall|i: int| 0 <= i < docs@.len() ==> doc_ok(#[trigger] docs@[i]),
    ensures
        match r.0 {
            Some((roots, copied)) => {
                &&& stored(docs@, roots@, final(st), copied, l)
                &&& cells_size(final(st).cells@) <= 2 * docsx_size(docs@)
                &&& links_size(final(st).chain@) <= links_size(old(st).chain@) + 3 * docsx_size(docs@)
            },
            None => exists|k: int| 0 <= k < docs@.len() && load_document(#[trigger] docs@[k]@) is None,
        },
        r.1@ <= pass_room(29, docsx_size(docs@), docsx_size(docs@)),
{
    let ghost all = docs@;
    let ghost n = docs@.len();
    let ghost size = docsx_size(all);
    let ghost first = *st;
    let mut rest = docs;
    let mut roots: Vec<usize> = Vec::new();
    let mut copied: Option<usize> = Some(0);
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        assert(all.take(0) =~= Seq::empty());
        assert(tag_views(all.take(0)) =~= Seq::empty());
        assert(cap(0) == Some(0usize));
        lemma_pass_add(29, 0, 0, size);
        assert(used(st.cells@, roots@));
    }
    while i < rest.len()
        invariant
            all == docs@,
            n == all.len(),
            size == docsx_size(all),
            first == *old(st),
            i <= rest@.len(),
            rest@.len() == n,
            forall|k: int| i <= k < n ==> #[trigger] rest@[k] == all[k],
            forall|i: int| 0 <= i < n ==> (#[trigger] all[i]).placed(ps),
            forall|i: int| 0 <= i < n ==> doc_ok(#[trigger] all[i]),
            heads_ok(heads@, ps, st),
            stored(all.take(i as int), roots@, st, copied, l),
            cells_size(st.cells@) <= 2 * docsx_size(all.take(i as int)),
            links_size(st.chain@) <= links_size(first.chain@) + 3 * docsx_size(all.take(i as int)),
            cost <= pass_room(29, docsx_size(all.take(i as int)), size),
        decreases n - i,
    {
        let mut d = TagDoc { directives: Vec::new(), out: Vec::new(), from: Vec::new(), root: Ghost(empty_scalar()) };
        core::mem::swap(&mut rest[i], &mut d);
        let ghost a = all.take(i as int);
        let ghost b = all.take(i + 1);
        let ghost before = *st;
        let ghost e = d;
        let ghost base = copied_in(tag_views(a));
        proof {
            assert(d == all[i as int]);
            lemma_docsx_take(all, i as int);
            lemma_docsx_part(all, i + 1);
        }
        let ghost z = toksx_size(d.out@);
        let (r, Ghost(g)) = store_document(d, st, heads, copied, Ghost(ps), Ghost(base), Ghost(roots@), l);
        proof {
            lemma_pass_wide(z, size);
            lemma_pass_add(29, docsx_size(a), z + 1, size);
            lemma_pass_mono(29, docsx_size(b), size, size);
            cost = cost + g + 1;
        }
        let (root, now) = match r {
            None => {
                assert(load_document(all[i as int]@) is None);
                return (None, Ghost(cost));
            },
            Some(r) => r,
        };
        let ghost old_roots = roots@;
        roots.push(root);
        copied = now;
        proof {
            lemma_heads_grow(heads@, ps, &before, st);
            assert(tag_views(b).drop_last() =~= tag_views(a));
            assert(tag_views(b).last() == e@);
            assert forall|k: int| 0 <= k < b.len() implies load_document(#[trigger] b[k]@) is Some by {
                if k < i {
                    assert(b[k] == a[k]);
                }
            }
            assert forall|k: int| 0 <= k < b.len() implies #[trigger] root_ok(roots@, st, b, k) by {
                if k < i {
                    assert(root_ok(old_roots, &before, a, k));
                    assert(b[k] == a[k]);
                    assert(st.vals@[old_roots[k] as int] == before.vals@[old_roots[k] as int]);
                }
            }
        }
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    (Some((roots, copied)), Ghost(cost))
}

/// A document alone has no more room than as one of a stream of the size `n`.
proof fn lemma_pass_wide(z: nat, n: nat)
    requires
        z + 1 <= n,
    ensures
        pass_room(26, z, z) + 3 <= pass_room(29, z + 1, n),
{
    lemma_lg_mono(z, n);
    let a = lg(z) + 1;
    let b = lg(n) + 1;
    assert(26 * (z * a) + 3 <= 29 * ((z + 1) * b)) by (nonlinear_arith)
        requires
            0 <= z,
            1 <= a <= b,
    ;
}

// --- After the cells ------------------------------------------------------------------------------

/// Whether every root nests within the limit.
#[allow(clippy::ptr_arg, unused_variables)]
fn roots_shallow(st: &Store, roots: &Vec<usize>, Ghost(docs): Ghost<Seq<TagDoc>>, Ghost(copied): Ghost<Option<usize>>, l: LimitsX) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        stored(docs, roots@, st, copied, l),
    ensures
        r.0 == (forall|k: int| 0 <= k < docs.len() ==> nesting(document_value(#[trigger] docs[k]@)) <= l.max_depth),
        r.1@ <= roots@.len(),
{
    let mut i: usize = 0;
    while i < roots.len()
        invariant
            i <= roots@.len(),
            stored(docs, roots@, st, copied, l),
            forall|k: int| 0 <= k < i ==> nesting(document_value(#[trigger] docs[k]@)) <= l.max_depth,
        decreases roots@.len() - i,
    {
        let c = roots[i];
        proof {
            assert(root_ok(roots@, st, docs, i as int));
            assert(cell_ok(st.cells@[c as int], st.vals@[c as int], c as int, st.vals@, st.chain@, l));
        }
        if st.cells[c].depth.is_none() {
            assert(nesting(document_value(docs[i as int]@)) > l.max_depth);
            return (false, Ghost(i as nat));
        }
        i += 1;
    }
    (true, Ghost(i as nat))
}

/// Whether keys are unique in every document, if all are good.
#[allow(unused_variables)]
fn keys_differ(st: &Store, Ghost(roots): Ghost<Seq<usize>>, Ghost(docs): Ghost<Seq<TagDoc>>, Ghost(copied): Ghost<Option<usize>>, l: LimitsX) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        stored(docs, roots, st, copied, l),
        st.digits,
    ensures
        r.0 == (forall|k: int| 0 <= k < docs.len() ==> unique_keys(document_value(#[trigger] docs[k]@))),
        r.1@ <= number_room(links_size(st.chain@)) + (17 + 3 * l.max_key_digits) * cells_size(st.cells@) + number_room(
            7 * cells_size(st.cells@),
        ),
{
    proof {
        assert forall|k: int, i: int| 0 <= k < st.chain@.len() && 0 <= i < st.chain@[k].kids@.len() implies (
        #[trigger] st.chain@[k].kids@[i]) < k by {
            assert(chain_ok(st.chain@[k], k));
        }
        assert forall|k: int| 0 <= k < st.chain@.len() && (#[trigger] st.chain@[k]).map implies st.chain@[k].kids@.len() % 2
            == 0 by {
            assert(chain_ok(st.chain@[k], k));
        }
    }
    let (tags, Ghost(g0)) = number(&st.chain);
    let tags = match tags {
        Some(tags) => tags,
        None => {
            proof {
                let (ids, done, k, i, j) = choose|ids: Seq<usize>, done: spec_fn(int) -> bool, k: int, i: int, j: int|
                    #[trigger] crate::number::repeated(st.chain@, ids, done, k, i, j);
                assert(chain_ok(st.chain@[k], k));
                assert(false);
            }
            return (true, Ghost(0));
        },
    };
    let (ls, Ghost(g1)) = draw(st, &tags, l);
    let (ids, Ghost(g2)) = number(&ls);
    proof {
        lemma_number_room(links_size(ls@), 7 * cells_size(st.cells@));
        assert(st.cells@.len() <= usize::MAX) by {
            assert(st.cells.len() == st.cells@.len());
        }
    }
    let cost = Ghost(g0 + g1 + g2);
    match ids {
        Some(ids) => {
            proof {
                assert forall|k: int| 0 <= k < docs.len() implies unique_keys(document_value(#[trigger] docs[k]@)) by {
                    assert(root_ok(roots, st, docs, k));
                    lemma_unique(st, l, tags@, ls@, ids@, roots[k] as int);
                }
            }
            (true, cost)
        },
        None => {
            proof {
                let k = lemma_repeated(st, l, tags@, ls@, roots);
                assert(root_ok(roots, st, docs, k));
                assert(!unique_keys(document_value(docs[k]@)));
            }
            (false, cost)
        },
    }
}

proof fn lemma_number_room(a: nat, b: nat)
    requires
        a <= b,
    ensures
        number_room(a) <= number_room(b),
{
    lemma_lg_mono(a, b);
    let x = lg(a) + 1;
    let y = lg(b) + 1;
    assert(90 * (a * x) <= 90 * (b * y)) by (nonlinear_arith)
        requires
            0 <= a <= b,
            0 <= x <= y,
    ;
}

/// The value of each document.
#[allow(clippy::ptr_arg)]
fn values(st: &Store, roots: &Vec<usize>, Ghost(docs): Ghost<Seq<TagDoc>>, Ghost(copied): Ghost<Option<usize>>, l: LimitsX) -> (r: (
    Vec<ValueX>,
    Ghost<nat>,
))
    requires
        stored(docs, roots@, st, copied, l),
    ensures
        value_views(r.0@) == tag_views(docs).map_values(|d: Document| document_value(d)),
        r.1@ <= 3 * items_size(value_views(r.0@)),
{
    let mut out: Vec<ValueX> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    let ghost vs = tag_views(docs).map_values(|d: Document| document_value(d));
    assert(vs.take(0) =~= Seq::empty());
    while i < roots.len()
        invariant
            i <= roots@.len(),
            stored(docs, roots@, st, copied, l),
            vs == tag_views(docs).map_values(|d: Document| document_value(d)),
            value_views(out@) == vs.take(i as int),
            cost <= 3 * items_size(vs.take(i as int)),
        decreases roots@.len() - i,
    {
        assert(root_ok(roots@, st, docs, i as int));
        let (v, Ghost(g)) = unfold(st, roots[i], l);
        proof {
            assert(vs.take(i + 1) =~= vs.take(i as int).push(vs[i as int]));
            lemma_items_size_push(vs.take(i as int), vs[i as int]);
            lemma_value_views_push(out@, v);
            crate::unfold::lemma_size_one(vs[i as int]);
            cost = cost + g + 1;
        }
        out.push(v);
        i += 1;
    }
    assert(vs.take(i as int) =~= vs);
    (out, Ghost(cost))
}

// --- Work -----------------------------------------------------------------------------------------

spec fn doubled(a: nat, e: nat) -> nat
    decreases e,
{
    if e == 0 {
        a
    } else {
        2 * doubled(a, (e - 1) as nat)
    }
}

proof fn lemma_doubled(a: nat, e: nat)
    requires
        a >= 1,
    ensures
        lg(doubled(a, e)) == lg(a) + e,
        doubled(a, e) >= 1,
    decreases e,
{
    if e > 0 {
        lemma_doubled(a, (e - 1) as nat);
        lemma_lg_times(doubled(a, (e - 1) as nat));
    }
}

/// `number_room` of a size within `c` times `n + 1`, where `c` is at most two to the power `e`.
proof fn lemma_room(s: nat, c: nat, e: nat, n: nat, k: nat, z: nat)
    requires
        k == c * (e + 2),
        z == (n + 1) * (lg(n) + 1),
        s <= c * (n + 1),
        c * (n + 1) <= doubled(n + 1, e),
    ensures
        s * (lg(s) + 1) <= k * z,
{
    let u = n + 1;
    lemma_doubled(u, e);
    lemma_lg_mono(s, doubled(u, e));
    lemma_lg_times(n);
    let l = lg(n) + 1;
    assert(lg(s) + 1 <= (e + 2) * l) by (nonlinear_arith)
        requires
            lg(s) <= l + e,
            l >= 1,
    ;
    let x = lg(s) + 1;
    let y = (e + 2) * l;
    assert(s * x <= (c * u) * y) by (nonlinear_arith)
        requires
            0 <= s <= c * u,
            0 <= x <= y,
    ;
    assert((c * u) * ((e + 2) * l) == c * (e + 2) * (u * l)) by (nonlinear_arith);
}

/// What everything but making the values takes, for documents of the size `s` and prefixes of the size `p`.
spec fn stage_room(n: nat, s: nat, p: nat, digits: nat) -> nat {
    PARSE_WORK_C as nat * (n + 1) * (lg(n) + 1) + docs_room(s, p, digits)
}

proof fn lemma_stages(n: nat, s: nat, p: nat, digits: nat)
    requires
        s <= 200 * (n + 1),
        p <= 200 * (n + 1) + 22,
    ensures
        stage_room(n, s, p, digits) <= 5_300_000 * ((n + 1) * (lg(n) + 1)) + 1200 * ((n + 1) * digits),
{
    let u = n + 1;
    let l = lg(n) + 1;
    let z = u * l;
    reveal_with_fuel(doubled, 13);
    assert(PARSE_WORK_C as nat * u * l == 140_000 * z) by (nonlinear_arith)
        requires
            PARSE_WORK_C as nat == 140_000,
            z == u * l,
    ;
    assert(u <= z) by (nonlinear_arith)
        requires
            z == u * l,
            0 <= u,
            1 <= l,
    ;
    assert(200 * u <= doubled(u, 8));
    assert(1267 * u <= doubled(u, 11));
    assert(2800 * u <= doubled(u, 12));
    lemma_room(s, 200, 8, n, 2000, z);
    lemma_room(1 + 3 * p + 3 * s, 1267, 11, n, 16_471, z);
    lemma_room(14 * s, 2800, 12, n, 39_200, z);
    assert(pass_room(29, s, s) <= 58_000 * z);
    assert(number_room(1 + 3 * p + 3 * s) <= 1_482_390 * z);
    assert(number_room(14 * s) <= 3_528_000 * z);
    assert((17 + 3 * digits) * (2 * s) == 34 * s + 6 * (digits * s)) by (nonlinear_arith);
    assert(digits * s <= 200 * (u * digits)) by (nonlinear_arith)
        requires
            0 <= s <= 200 * u,
            0 <= digits,
    ;
}

/// The bound of `load_work`, where `m` counts what the aliases copy.
proof fn lemma_within(n: nat, m: nat, digits: nat, steps: nat)
    requires
        n + 1 <= m,
        steps <= 5_300_000 * ((n + 1) * (lg(n) + 1)) + 1200 * ((n + 1) * digits) + 6 * m,
    ensures
        steps <= LOAD_WORK_C as nat * m * ((lg(m) + 1) * (lg(m) + 1) + digits),
{
    lemma_lg_mono(n, m);
    let a = lg(n) + 1;
    let b = lg(m) + 1;
    let q = b * b;
    assert(a <= q && 1 <= q) by (nonlinear_arith)
        requires
            1 <= a <= b,
            q == b * b,
    ;
    assert((n + 1) * a <= m * q) by (nonlinear_arith)
        requires
            0 <= n + 1 <= m,
            0 <= a <= q,
    ;
    assert((n + 1) * digits <= m * digits) by (nonlinear_arith)
        requires
            0 <= n + 1 <= m,
            0 <= digits,
    ;
    assert(m <= m * q) by (nonlinear_arith)
        requires
            0 <= m,
            1 <= q,
    ;
    assert(LOAD_WORK_C as nat * m * (q + digits) == LOAD_WORK_C as nat * (m * q) + LOAD_WORK_C as nat * (m * digits))
        by (nonlinear_arith);
}

// --- The loader -----------------------------------------------------------------------------------

/// The outcome of `load_documents` once the first checks hold.
proof fn lemma_views(docs: Seq<TagDoc>, l: LimitsX)
    ensures
        ({
            let ds = tag_views(docs);
            &&& ds.len() == docs.len()
            &&& forall|k: int| 0 <= k < docs.len() ==> #[trigger] ds[k] == docs[k]@
        }),
{
}

/// The outcome once the documents are in cells, and what it takes: at most `late`, and what the values take if there
/// are any.
#[allow(clippy::ptr_arg)]
fn judge(st: &Store, roots: &Vec<usize>, copied: Option<usize>, Ghost(docs): Ghost<Seq<TagDoc>>, limits: LimitsX) -> (r: (
    LoadedX,
    Ghost<nat>,
))
    requires
        stored(docs, roots@, st, copied, limits),
        limits.max_copied <= usize::MAX / 2,
        forall|i: int| 0 <= i < docs.len() ==> tags_fit((#[trigger] docs[i]).root@),
    ensures
        loaded_view(r.0) == load_documents(tag_views(docs), limits_view(limits)),
        match r.0 {
            LoadedX::Accepted(vs) => r.1@ <= late(st, docs, limits) + 3 * items_size(value_views(vs@)),
            _ => r.1@ <= late(st, docs, limits),
        },
{
    let ghost ds = tag_views(docs);
    let ghost k = limits.max_key_digits as nat;
    proof {
        lemma_views(docs, limits);
        lemma_times(17 + 3 * k, 0, cells_size(st.cells@));
        assert forall|i: int| 0 <= i < ds.len() implies tags_fit((#[trigger] ds[i]).root) by {
            assert(tags_fit(docs[i].root@));
        }
        assert forall|i: int| 0 <= i < ds.len() implies load_document(#[trigger] ds[i]) is Some by {
            assert(load_document(docs[i]@) is Some);
        }
    }
    let (ok, Ghost(c5)) = roots_shallow(st, roots, Ghost(docs), Ghost(copied), limits);
    if !ok {
        proof {
            let i = choose|i: int| 0 <= i < docs.len() && nesting(document_value(#[trigger] docs[i]@)) > limits.max_depth;
            assert(nesting(document_value(ds[i])) > limits.max_depth);
        }
        return (LoadedX::ResourceLimit(Limit::NestingDepth), Ghost(c5));
    }
    proof {
        assert forall|i: int| 0 <= i < ds.len() implies nesting(document_value(#[trigger] ds[i])) <= limits.max_depth by {
            assert(nesting(document_value(docs[i]@)) <= limits.max_depth);
        }
    }
    let within = match copied {
        Some(c) => c <= limits.max_copied,
        None => false,
    };
    assert(within == (copied_in(ds) <= limits.max_copied));
    if !within {
        return (LoadedX::ResourceLimit(Limit::Expansion), Ghost(c5));
    }
    if !st.digits {
        proof {
            assert(st.cells.len() == st.cells@.len());
            let i = lemma_digits_fail(st, limits, roots@);
            assert(root_ok(roots@, st, docs, i));
            assert(!key_digits_ok(document_value(ds[i]), false, k));
        }
        return (LoadedX::ResourceLimit(Limit::IntegerDigits), Ghost(c5));
    }
    proof {
        assert forall|i: int| 0 <= i < ds.len() implies key_digits_ok(document_value(#[trigger] ds[i]), false, k) by {
            assert(root_ok(roots@, st, docs, i));
            lemma_digits_hold(st, limits, roots@[i] as int);
        }
    }
    let (ok, Ghost(c6)) = keys_differ(st, Ghost(roots@), Ghost(docs), Ghost(copied), limits);
    if !ok {
        proof {
            let i = choose|i: int| 0 <= i < docs.len() && !unique_keys(document_value(#[trigger] docs[i]@));
            assert(!unique_keys(document_value(ds[i])));
        }
        return (LoadedX::Rejected(Rule::DuplicateKey), Ghost(c5 + c6));
    }
    proof {
        assert forall|i: int| 0 <= i < ds.len() implies unique_keys(document_value(#[trigger] ds[i])) by {
            assert(unique_keys(document_value(docs[i]@)));
        }
    }
    let (vs, Ghost(c7)) = values(st, roots, Ghost(docs), Ghost(copied), limits);
    (LoadedX::Accepted(vs), Ghost(c5 + c6 + c7))
}

/// What the checks after the cells take.
spec fn late(st: &Store, docs: Seq<TagDoc>, l: LimitsX) -> nat {
    docs.len() + number_room(links_size(st.chain@)) + (17 + 3 * l.max_key_digits as nat) * cells_size(st.cells@) + number_room(
        7 * cells_size(st.cells@),
    )
}

/// `load_documents` of what [`read`] gives, and what it takes.
#[allow(clippy::ptr_arg)]
fn load_docs(docs: Vec<TagDoc>, ps: &Vec<Rc<Vec<u32>>>, limits: LimitsX) -> (r: (LoadedX, Ghost<nat>))
    requires
        limits.max_copied <= usize::MAX / 2,
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).placed(ps@),
        forall|i: int| 0 <= i < docs@.len() ==> anchors(toks((#[trigger] tag_views(docs@)[i]).root), Set::empty()) is Some,
        forall|i: int| 0 <= i < docs@.len() ==> every(short_p(), toks((#[trigger] tag_views(docs@)[i]).root)),
    ensures
        loaded_view(r.0) == load_documents(tag_views(docs@), limits_view(limits)),
        ({
            let room = docs_room(docsx_size(docs@), prefixes_size(ps@), limits.max_key_digits as nat);
            match r.0 {
                LoadedX::Accepted(vs) => r.1@ <= room + 3 * items_size(value_views(vs@)),
                _ => r.1@ <= room,
            }
        }),
{
    let ghost all = docs@;
    let ghost ds = tag_views(all);
    let ghost s = docsx_size(all);
    let ghost p = prefixes_size(ps@);
    let ghost k = limits.max_key_digits as nat;
    proof {
        lemma_views(all, limits);
        lemma_pass_add(29, 0, s, s);
        lemma_digits_room(k, s);
        lemma_docs_len(all);
    }
    let (ok, Ghost(c2)) = all_fitting(&docs);
    if !ok {
        proof {
            let i = choose|i: int| 0 <= i < all.len() && !tags_fit((#[trigger] all[i]).root@);
            assert(!tags_fit(ds[i].root));
        }
        return (LoadedX::Rejected(Rule::TagContent), Ghost(c2));
    }
    proof {
        assert forall|i: int| 0 <= i < ds.len() implies tags_fit((#[trigger] ds[i]).root) by {
            assert(tags_fit(all[i].root@));
        }
        assert forall|i: int| 0 <= i < all.len() implies doc_ok(#[trigger] all[i]) by {
            assert(anchors(toks(ds[i].root), Set::empty()) is Some);
            assert(every(short_p(), toks(ds[i].root)));
        }
    }
    let (mut st, heads, Ghost(c3)) = begin_store(ps, limits);
    let (r, Ghost(c4)) = store_all(docs, &mut st, &heads, Ghost(ps@), limits);
    let (roots, copied) = match r {
        None => {
            proof {
                let i = choose|i: int| 0 <= i < all.len() && load_document(#[trigger] all[i]@) is None;
                assert(load_document(ds[i]) is None);
            }
            return (LoadedX::Rejected(Rule::Cycle), Ghost(c2 + c3 + c4));
        },
        Some(r) => r,
    };
    proof {
        lemma_number_room(links_size(st.chain@), 1 + 3 * p + 3 * s);
        lemma_number_room(7 * cells_size(st.cells@), 14 * s);
        lemma_times(17 + 3 * k, cells_size(st.cells@), 2 * s);
    }
    let (r, Ghost(c5)) = judge(&st, &roots, copied, Ghost(all), limits);
    (r, Ghost(c2 + c3 + c4 + c5))
}

/// What [`load_docs`] takes but for making the values.
spec fn docs_room(s: nat, p: nat, digits: nat) -> nat {
    2 * s + (4 * p + 1) + pass_room(29, s, s) + s + number_room(1 + 3 * p + 3 * s) + (17 + 3 * digits) * (2 * s)
        + number_room(14 * s)
}

/// Loads `x` as a YAML 1.2.2 stream under the Core schema, within the limits `limits`: the value of each document.
/// The outcome is the spec's (T5, T6 and T7), within the bound on work of `load_work` (T4b).
pub fn load(x: &[u8], limits: LimitsX) -> (r: (LoadedX, Ghost<nat>))
    requires
        x@.len() <= usize::MAX / 2,
        limits.max_copied <= usize::MAX / 2,
    ensures
        load_contract(x@, limits, r.0, r.1@),
{
    let ghost n = x@.len();
    let ghost v = limits_view(limits);
    let ghost m = n + 1 + copied_within(x@, v);
    let ghost k = limits.max_key_digits as nat;
    let ghost out = spec_result(x@, v.max_depth);
    let (r, Ghost(c0)) = read(x);
    let (docs, ps) = match r {
        Err(rule) => {
            proof {
                assert(out == Outcome::NotYaml(rule));
                lemma_stages(n, 0, 0, k);
                lemma_within(n, m, k, c0);
            }
            return (LoadedX::Rejected(rule), Ghost(c0));
        },
        Ok(r) => r,
    };
    let ghost ds = tag_views(docs@);
    let ghost s = docsx_size(docs@);
    let ghost p = prefixes_size(ps@);
    proof {
        lemma_stages(n, s, p, k);
        lemma_pass_add(29, 0, s, s);
        lemma_digits_room(k, s);
    }
    let (ok, Ghost(c1)) = all_shallow(&docs, limits.max_depth);
    if !ok {
        proof {
            assert(out == Outcome::ResourceLimit(Limit::NestingDepth));
            lemma_within(n, m, k, c0 + c1);
        }
        return (LoadedX::ResourceLimit(Limit::NestingDepth), Ghost(c0 + c1));
    }
    proof {
        assert(out == Outcome::Accepted(ds));
        lemma_accepted(x@, v.max_depth, ds);
    }
    let (r, Ghost(c2)) = load_docs(docs, &ps, limits);
    proof {
        assert(loaded_view(r) == load_result(x@, v));
        if r is Accepted {
            lemma_accepted_size(ds, v);
            assert(copied_within(x@, v) == copied_in(ds));
            assert(loaded_view(r) == Loaded::Accepted(value_views(r->Accepted_0@)));
        }
        lemma_within(n, m, k, c0 + c1 + c2);
    }
    (r, Ghost(c0 + c1 + c2))
}

proof fn lemma_accepted_size(ds: Seq<Document>, l: Limits)
    requires
        load_documents(ds, l) is Accepted,
    ensures
        items_size(load_documents(ds, l)->Accepted_0) <= owns(ds, true) + copied_in(ds),
        forall|i: int| 0 <= i < ds.len() ==> load_document(#[trigger] ds[i]) is Some,
        copied_in(ds) <= l.max_copied,
{
    lemma_values_size(ds);
}

proof fn lemma_times(a: nat, b: nat, c: nat)
    requires
        b <= c,
    ensures
        a * b <= a * c,
{
    assert(a * b <= a * c) by (nonlinear_arith)
        requires
            0 <= a,
            0 <= b <= c,
    ;
}

proof fn lemma_digits_room(k: nat, s: nat)
    ensures
        0 <= (17 + 3 * k) * (2 * s),
        0 <= number_room(14 * s),
{
    lemma_times(17 + 3 * k, 0, 2 * s);
}

proof fn lemma_docs_len(ds: Seq<TagDoc>)
    ensures
        ds.len() <= docsx_size(ds),
        ds.len() <= toks_count(ds),
    decreases ds.len(),
{
    if ds.len() > 0 {
        lemma_docs_len(ds.drop_last());
    }
}

} // verus!
