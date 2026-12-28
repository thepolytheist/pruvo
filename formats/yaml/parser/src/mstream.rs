//! Reading a stream line by line: documents, their markers and their directives.

#[cfg(verus_only)]
use crate::after::*;
#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::directive::*;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::flow::*;
#[cfg(verus_only)]
use crate::gap::*;
use crate::mblock::*;
use crate::names::directive;
#[cfg(verus_only)]
use crate::names::{directive_size, version_ok};
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::quoted::wrapped_one;
#[cfg(verus_only)]
use crate::rest::*;
use crate::result::DirectiveX;
#[cfg(verus_only)]
use crate::result::directive_view;
use crate::run::K;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::stream::*;
use crate::table::*;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::stream::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::Ctx;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use pruvo_yaml_spec::tree::{Item, Node};
use vstd::prelude::*;

verus! {

broadcast use sets;

/// A document as it was read: its root is the tokens of `root`.
pub struct RawDoc {
    pub directives: Vec<DirectiveX>,
    pub out: Vec<Token>,
    pub root: Ghost<Node>,
}

pub open spec fn directive_views(ds: Seq<DirectiveX>) -> Seq<Directive> {
    ds.map_values(|d: DirectiveX| directive_view(d))
}

impl RawDoc {
    pub open spec fn wf(&self) -> bool {
        &&& view(self.out@) == toks(self.root@)
        &&& forall|i: int| 0 <= i < self.directives@.len() ==> version_ok(#[trigger] self.directives@[i])
    }

    pub open spec fn view(&self) -> Document {
        Document { directives: directive_views(self.directives@), root: self.root@ }
    }
}

pub open spec fn doc_views(ds: Seq<RawDoc>) -> Seq<Document> {
    ds.map_values(|d: RawDoc| d@)
}

// --- Sizes ----------------------------------------------------------------------------------------

pub open spec fn directives_size(ds: Seq<DirectiveX>) -> nat
    decreases ds.len(),
{
    if ds.len() == 0 {
        0
    } else {
        directives_size(ds.drop_last()) + directive_size(ds.last())
    }
}

/// What the checks after the parser take, but for a factor.
pub open spec fn doc_size(d: RawDoc) -> nat {
    1 + directives_size(d.directives@) + size(d.out@)
}

pub open spec fn docs_size(ds: Seq<RawDoc>) -> nat
    decreases ds.len(),
{
    if ds.len() == 0 {
        0
    } else {
        docs_size(ds.drop_last()) + doc_size(ds.last())
    }
}

// --- Items ----------------------------------------------------------------------------------------

pub proof fn lemma_directives_inj(a: Seq<Directive>, b: Seq<Directive>, n: Node, m: Node)
    requires
        directives(a).push(Item::Node(n)) == directives(b).push(Item::Node(m)),
    ensures
        a == b,
        n == m,
{
    let x = directives(a).push(Item::Node(n));
    let y = directives(b).push(Item::Node(m));
    assert(x.len() == a.len() + 1 && y.len() == b.len() + 1);
    assert(x.last() == Item::Node(n) && y.last() == Item::Node(m));
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(x[i] == Item::Directive(a[i]));
        assert(y[i] == Item::Directive(b[i]));
    }
    assert(a =~= b);
}

/// After the root `n` of a document with the directives `ds`.
pub proof fn lemma_doc_end(t: Seq<u32>, docs: Seq<Document>, ds: Seq<Directive>, n: Node, p: int)
    ensures
        pre(directives(ds), doc_k(t, documents(docs)))(p, seq![Item::Node(n)]) == tail_k(t)(
            p,
            documents(docs.push(Document { directives: ds, root: n })),
        ),
{
    let o = directives(ds) + seq![Item::Node(n)];
    let x = Item::Document(Document { directives: ds, root: n });
    let w = directives_and_node();
    assert(o =~= directives(ds).push(Item::Node(n)));
    assert(w(o, x));
    assert forall|y: Item| #[trigger] w(o, y) implies y == x by {
        let (es, m) = choose|es: Seq<Directive>, m: Node|
            o == #[trigger] directives(es).push(Item::Node(m)) && y == Item::Document(
                Document { directives: es, root: m },
            );
        lemma_directives_inj(ds, es, n, m);
    }
    wrapped_one(w, pre(documents(docs), tail_k(t)), p, o, x);
    assert(documents(docs) + seq![x] =~= documents(docs.push(Document { directives: ds, root: n })));
}

// --- The root of a document -----------------------------------------------------------------------

/// Reads the root of the document whose text starts at `j`, before `k`.
fn root(x: &Text, j: usize, opt: bool, Ghost(k): Ghost<K>) -> (r: Root)
    requires
        x.wf(),
        x.hi == x.t@.len(),
        j <= x.s().len(),
        after_doc(x.s(), k),
    ensures
        ({
            let t = x.s();
            let goal = node_goal(
                -1,
                Ctx::BlockIn,
                t.take(limit(t, j as int)),
                j as int,
                e(),
                opt,
                false,
                from(j as int, k),
            );
            match r.end {
                Some(p) => {
                    &&& goal == k(p as int, seq![Item::Node(r.node@)])
                    &&& line_or_end(t, p as int)
                    &&& view(r.out@) == toks(r.node@)
                    &&& j <= p
                    &&& size(r.out@) <= r.cost@
                    &&& r.cost@ <= pace() * (p - j) + 20
                },
                None => goal == none() && r.cost@ <= pace() * (t.len() - j) + 220,
            }
        }),
{
    let ghost t = x.s();
    let hi = x.rows[j].lim;
    let y = Text { t: x.t, rows: x.rows, hi };
    proof {
        assert(x.t@.take(x.hi as int) =~= x.t@);
        assert(row_ok(x.t@, j as int, x.rows@[j as int]));
        lemma_limit(t, j as int);
        lemma_limit_cut(t, j as int);
        lemma_doc_level(t, j as int, k);
    }
    let r = read_root(&y, j, opt, Ghost(from(j as int, k)));
    proof {
        if let Some(p) = r.end {
            lemma_take_starts(t, hi as int, p as int);
        }
    }
    r
}

/// The lines of the directives from `p` on, before a document. Gives them, and where its `---` is.
fn dirs(x: &Text, p: usize, Ghost(o): Ghost<Seq<Item>>) -> (r: (
    Option<(usize, Vec<DirectiveX>)>,
    Ghost<nat>,
))
    requires
        x.wf(),
        p <= x.s().len(),
    ensures
        ({
            let t = x.s();
            let goal = dirs_k(t, o)(p as int, e());
            match r.0 {
                Some((q, ds)) => {
                    &&& p <= q <= t.len()
                    &&& goal == explicit_goal(
                        t,
                        q as int,
                        pre(directives(directive_views(ds@)), doc_k(t, o)),
                    )
                    &&& forall|i: int| 0 <= i < ds@.len() ==> version_ok(#[trigger] ds@[i])
                    &&& directives_size(ds@) <= r.1@
                    &&& r.1@ <= 20 * (q - p)
                },
                None => goal == none() && r.1@ <= 20 * (t.len() - p),
            }
        }),
{
    let ghost t = x.s();
    let mut q = p;
    let mut ds: Vec<DirectiveX> = Vec::new();
    let ghost mut cost: nat = 0;
    let ghost goal = dirs_k(t, o)(p as int, e());
    proof {
        assert(directives(directive_views(ds@)) =~= e());
    }
    while x.is(q, 0x25)
        invariant
            x.wf(),
            t == x.s(),
            p <= q <= t.len(),
            goal == dirs_k(t, o)(q as int, directives(directive_views(ds@))),
            goal == dirs_k(t, o)(p as int, e()),
            forall|i: int| 0 <= i < ds@.len() ==> version_ok(#[trigger] ds@[i]),
            directives_size(ds@) <= cost,
            cost <= 20 * (q - p),
        decreases t.len() - q,
    {
        let ghost ds0 = ds@;
        proof {
            lemma_dirs(t, q as int, directives(directive_views(ds0)), o);
        }
        let (r, Ghost(g)) = directive(x, q + 1);
        let (j, d) = match r {
            Some(r) => r,
            None => {
                return (None, Ghost(cost + g));
            },
        };
        let z = match x.after_comments(j) {
            Some(z) => z,
            None => {
                return (None, Ghost(cost + g));
            },
        };
        proof {
            assert(directives(directive_views(ds0)) + seq![Item::Directive(directive_view(d))]
                =~= directives(directive_views(ds0.push(d))));
            assert(ds0.push(d).drop_last() =~= ds0);
        }
        ds.push(d);
        q = z;
        proof {
            cost = cost + g + 1;
        }
    }
    proof {
        lemma_dirs(t, q as int, directives(directive_views(ds@)), o);
    }
    (Some((q, ds)), Ghost(cost))
}

/// `---` at `p`.
fn dashes_at(x: &Text, p: usize) -> (r: bool)
    requires
        x.wf(),
        p <= x.s().len(),
    ensures
        r == lit_at(x.s(), p as int, dashes()),
{
    let r = x.is(p, 0x2D) && x.is(p + 1, 0x2D) && x.is(p + 2, 0x2D);
    proof {
        let s = dashes();
        let t = x.s();
        assert(s[0] == 0x2D && s[1] == 0x2D && s[2] == 0x2D);
        if lit_at(t, p as int, s) {
            assert(s[0] == t[p + 0] && s[1] == t[p + 1] && s[2] == t[p + 2]);
        }
    }
    r
}

// --- The stream -----------------------------------------------------------------------------------

/// The document at the line `p`, which is not blank and has no `...`.
#[allow(non_shorthand_field_patterns)]
fn one(x: &Text, p: usize, head: bool, docs: &mut Vec<RawDoc>) -> (r: (Option<usize>, Ghost<nat>))
    requires
        x.wf(),
        x.hi == x.t@.len(),
        line_or_end(x.s(), p as int),
        p < x.s().len(),
        !is_c_byte_order_mark(x.s()[p as int]),
        !marker(dots(), x.s(), p as int),
        forall|i: int| 0 <= i < old(docs)@.len() ==> (#[trigger] old(docs)@[i]).wf(),
    ensures
        ({
            let s = x.s();
            let goal = line_next(head, s, p as int, documents(doc_views(old(docs)@)));
            match r.0 {
                Some(q) => {
                    &&& p <= q
                    &&& line_or_end(s, q as int)
                    &&& goal == tail_k(s)(q as int, documents(doc_views(final(docs)@)))
                    &&& forall|i: int| 0 <= i < final(docs)@.len() ==> (#[trigger] final(docs)@[i]).wf()
                    &&& docs_size(final(docs)@) <= docs_size(old(docs)@) + r.1@
                    &&& !head ==> p < q
                    &&& r.1@ <= pace() * (q - p) + (if head {
                        40int
                    } else {
                        0
                    })
                },
                None => goal == none() && r.1@ <= pace() * (s.len() - p) + 300,
            }
        }),
{
    let ghost s = x.s();
    let ghost ds = doc_views(docs@);
    let ghost o = documents(ds);
    let c = x.at(p);
    let ghost goal = line_next(head, s, p as int, o);
    proof {
        assert(x.t@.take(x.hi as int) =~= x.t@);
    }
    let mut directives: Vec<DirectiveX> = Vec::new();
    let mut j = p;
    let mut explicit = true;
    let ghost mut spent: nat = 0;
    proof {
        assert(pruvo_yaml_spec::tree::directives(directive_views(directives@)) =~= e());
    }
    if !three(x.t, p, 0x2D) {
        if !head {
            return (None, Ghost(0));
        }
        if c == 0x25 {
            proof {
                lemma_dirs(s, p as int, e(), o);
                assert forall|d: Directive| #[trigger] (e() + seq![Item::Directive(d)]) == seq![Item::Directive(d)] by {
                    assert(e() + seq![Item::Directive(d)] =~= seq![Item::Directive(d)]);
                }
            }
            let (r, Ghost(g)) = dirs(x, p, Ghost(o));
            match r {
                Some((q, d)) => {
                    directives = d;
                    j = q;
                    proof {
                        spent = g;
                    }
                },
                None => {
                    return (None, Ghost(g));
                },
            }
        } else {
            explicit = false;
        }
    }
    let ghost dv = directive_views(directives@);
    let ghost k = pre(pruvo_yaml_spec::tree::directives(dv), doc_k(s, o));
    proof {
        lemma_doc_k(s, pruvo_yaml_spec::tree::directives(dv), o);
    }
    if explicit {
        if !dashes_at(x, j) {
            return (None, Ghost(spent));
        }
        j += 3;
    }
    let r = root(x, j, explicit, Ghost(k));
    let Root { end, out, node, cost: Ghost(g) } = r;
    match end {
        Some(q) => {
            let doc = RawDoc { directives, out, root: node };
            proof {
                lemma_doc_end(s, ds, dv, node@, q as int);
                assert(doc_views(docs@.push(doc)) =~= ds.push(doc@));
                assert(docs@.push(doc).drop_last() =~= docs@);
            }
            docs.push(doc);
            (Some(q), Ghost(spent + g + 1))
        },
        None => {
            (None, Ghost(spent + g))
        },
    }
}

/// What the stream takes, but for a factor.
pub open spec fn stream_room(n: int) -> int {
    pace() * n + 60
}

/// The documents of a text, or none if it is no stream.
pub fn read_stream(t: &Vec<u32>, rows: &Vec<Row>) -> (r: (Option<Vec<RawDoc>>, Ghost<nat>))
    requires
        t@.len() <= usize::MAX / 2,
        rows_ok(t@, rows@, 0),
    ensures
        match r.0 {
            Some(ds) => {
                &&& forall|out: Seq<Item>| #[trigger]
                    p_l_yaml_stream()(t@, 0, t@.len() as int, out) <==> out == documents(doc_views(ds@))
                &&& forall|i: int| 0 <= i < ds@.len() ==> (#[trigger] ds@[i]).wf()
                &&& docs_size(ds@) <= r.1@
                &&& r.1@ <= stream_room(t@.len() as int)
            },
            None => {
                &&& forall|out: Seq<Item>| ! #[trigger] p_l_yaml_stream()(t@, 0, t@.len() as int, out)
                &&& r.1@ <= stream_room(t@.len() as int) + 300
            },
        },
{
    let x = Text { t, rows, hi: t.len() };
    let ghost s = x.s();
    let mut docs: Vec<RawDoc> = Vec::new();
    let mut p: usize = 0;
    let mut head = true;
    let ghost mut cost: nat = 0;
    let ghost goal = head_k(s)(0, e());
    let n = t.len();
    proof {
        assert(t@.take(n as int) =~= t@);
        assert(documents(doc_views(docs@)) =~= e());
        assert forall|out: Seq<Item>| #[trigger] p_l_yaml_stream()(s, 0, s.len() as int, out) == goal(out) by {
            lemma_stream(s, out);
        }
    }
    while p < n
        invariant
            x.wf(),
            x.t@ == t@,
            x.hi == n,
            n == t@.len(),
            s == x.s(),
            s == t@,
            line_or_end(s, p as int),
            goal == line_goal(head, s, p as int, documents(doc_views(docs@))),
            forall|out: Seq<Item>| #[trigger]
                p_l_yaml_stream()(s, 0, s.len() as int, out) == goal(out),
            forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
            docs_size(docs@) <= cost,
            cost <= pace() * p + (if head {
                0int
            } else {
                40int
            }),
        decreases
                n - p,
                if head {
                    1int
                } else {
                    0
                },
    {
        let ghost ds = doc_views(docs@);
        let ghost o = documents(ds);
        if let Some(q) = x.rest_of_line(p) {
            proof {
                if head {
                    lemma_head_blank(s, p as int, o);
                } else {
                    lemma_tail_blank(s, p as int, o);
                }
                lemma_skip_lines(s, p as int);
                cost = cost + 1;
            }
            p = q;
            continue ;
        }
        proof {
            lemma_line(head, s, p as int, o);
        }
        let c = x.at(p);
        if c == 0xFEFF {
            p += 1;
            proof {
                cost = cost + 1;
            }
            continue ;
        }
        if three(t, p, 0x2E) {
            match x.after_comments(p + 3) {
                Some(q) => {
                    p = q;
                    head = true;
                    proof {
                        cost = cost + 1;
                    }
                },
                None => {
                    return (None, Ghost(cost));
                },
            }
            continue ;
        }
        let (r, Ghost(g)) = one(&x, p, head, &mut docs);
        proof {
            cost = cost + g;
        }
        match r {
            Some(q) => {
                p = q;
                head = false;
            },
            None => {
                return (None, Ghost(cost));
            },
        }
    }
    proof {
        lemma_line(head, s, p as int, documents(doc_views(docs@)));
    }
    (Some(docs), Ghost(cost))
}

} // verus!
