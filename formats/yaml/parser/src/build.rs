//! Building the nodes of a document from its tokens, with a stack in place of recursion, within the limit on
//! nesting.

#[cfg(verus_only)]
use crate::folds::*;
#[cfg(verus_only)]
use crate::mstream::directive_views;
use crate::resolve::*;
use crate::result::*;
#[cfg(verus_only)]
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::compose::*;
use pruvo_yaml_spec::tree::Node;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

// --- Views ----------------------------------------------------------------------------------------

pub proof fn lemma_node_views_push(xs: Seq<NodeX>, x: NodeX)
    ensures
        node_views(xs.push(x)) == node_views(xs).push(node_view(x)),
    decreases xs.len(),
{
    let ys = xs.push(x);
    if xs.len() == 0 {
        assert(ys.drop_first() =~= xs);
        assert(node_views(ys) =~= node_views(xs).push(node_view(x)));
    } else {
        assert(ys.drop_first() =~= xs.drop_first().push(x));
        lemma_node_views_push(xs.drop_first(), x);
        assert(node_views(ys) =~= node_views(xs).push(node_view(x)));
    }
}

pub proof fn lemma_node_views_len(xs: Seq<NodeX>)
    ensures
        node_views(xs).len() == xs.len(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_node_views_len(xs.drop_first());
    }
}

pub open spec fn entry_view(x: EntryX) -> Entry {
    Entry { key: node_view(x.key), value: node_view(x.value) }
}

pub proof fn lemma_entry_views_push(xs: Seq<EntryX>, x: EntryX)
    ensures
        entry_views(xs.push(x)) == entry_views(xs).push(entry_view(x)),
    decreases xs.len(),
{
    let ys = xs.push(x);
    if xs.len() == 0 {
        assert(ys.drop_first() =~= xs);
        assert(entry_views(ys) =~= entry_views(xs).push(entry_view(x)));
    } else {
        assert(ys.drop_first() =~= xs.drop_first().push(x));
        lemma_entry_views_push(xs.drop_first(), x);
        assert(entry_views(ys) =~= entry_views(xs).push(entry_view(x)));
    }
}

// --- The stack ------------------------------------------------------------------------------------

/// A collection that is being built. A sequence has `nodes`, and a mapping `entries` and perhaps the key of the
/// next one.
struct Frame {
    map: bool,
    props: PropsX,
    nodes: Vec<NodeX>,
    entries: Vec<EntryX>,
    key: Option<NodeX>,
}

impl Frame {
    spec fn children(&self) -> Seq<Node> {
        if self.map {
            let a = keys_and_values(entry_views(self.entries@));
            match self.key {
                Some(k) => a.push(node_view(k)),
                None => a,
            }
        } else {
            node_views(self.nodes@)
        }
    }

    spec fn view(&self) -> Part {
        Part { map: self.map, props: props_view(self.props), nodes: self.children() }
    }

    fn new(map: bool, props: PropsX) -> (r: Frame)
        ensures
            r@ == (Part { map, props: props_view(props), nodes: Seq::empty() }),
            r.map == map,
    {
        let r = Frame { map, props, nodes: Vec::new(), entries: Vec::new(), key: None };
        proof {
            assert(r.children() =~= Seq::empty());
        }
        r
    }

    /// One more child.
    fn put(&mut self, n: NodeX)
        ensures
            final(self)@ == old(self)@.put(node_view(n)),
            final(self).map == old(self).map,
    {
        if !self.map {
            proof {
                lemma_node_views_push(self.nodes@, n);
            }
            self.nodes.push(n);
            return;
        }
        let mut k: Option<NodeX> = None;
        core::mem::swap(&mut self.key, &mut k);
        match k {
            None => {
                self.key = Some(n);
            },
            Some(key) => {
                let e = EntryX { key, value: n };
                proof {
                    lemma_entry_views_push(self.entries@, e);
                    lemma_keys_values_add(entry_views(self.entries@), entry_view(e));
                }
                self.entries.push(e);
                proof {
                    assert(self.children() =~= old(self).children().push(node_view(n)));
                }
            },
        }
    }

    #[allow(non_shorthand_field_patterns, unused_variables)]
    fn node(self) -> (r: NodeX)
        requires
            self@.map ==> self@.nodes.len() % 2 == 0,
        ensures
            node_view(r) == self@.node(),
    {
        proof {
            lemma_paired(entry_views(self.entries@));
        }
        let Frame { map, props, nodes, entries, key } = self;
        if map {
            NodeX::Mapping { props, entries }
        } else {
            NodeX::Sequence { props, nodes }
        }
    }
}

spec fn parts(fs: Seq<Frame>) -> Seq<Part> {
    fs.map_values(|f: Frame| f@)
}

/// The root of a document, or `None` if it nests deeper than `max_depth`.
fn doc_root(out: Vec<TokX>, max_depth: usize, Ghost(root): Ghost<Node>) -> (r: (
    Option<NodeX>,
    Ghost<nat>,
))
    requires
        viewx(out@) == toks(root),
    ensures
        match r.0 {
            Some(x) => node_view(x) == root && depth(root) <= max_depth,
            None => depth(root) > max_depth,
        },
        r.1@ <= 3 * out@.len() + 2,
{
    let ghost all = viewx(out@);
    let ghost n = out@.len();
    let ghost src = out@;
    let ghost deep = depth(root) <= max_depth;
    let mut rest = out;
    let mut stack: Vec<Frame> = Vec::new();
    let mut top = Frame::new(false, PropsX { tag: None, anchor: None });
    let mut left = max_depth;
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    proof {
        lemma_built(root);
        lemma_nesting(root, max_depth as int);
        assert(parts(stack@).push(top@) =~= ground());
        assert(all.skip(0) =~= all);
    }
    while i < rest.len()
        invariant
            i <= rest@.len(),
            rest@.len() == n,
            src.len() == n,
            src == out@,
            all == viewx(src),
            forall|k: int| i <= k < n ==> #[trigger] rest@[k] == src[k],
            if stack@.len() == 0 {
                !top.map
            } else {
                !stack@[0].map
            },
            build(all.skip(i as int), parts(stack@).push(top@)) == Some(root),
            fits_in(all.skip(i as int), left as int) == deep,
            deep == (depth(root) <= max_depth),
            left + stack@.len() == max_depth,
            cost <= 3 * i + 1,
        decreases n - i,
    {
        let mut x = TokX::Close;
        core::mem::swap(&mut rest[i], &mut x);
        let ghost s = all.skip(i as int);
        let ghost st = parts(stack@).push(top@);
        proof {
            assert(x == src[i as int]);
            assert(s[0] == x@);
            assert(s.drop_first() =~= all.skip(i + 1));
            assert(st.drop_last() =~= parts(stack@));
            assert(st.last() == top@);
        }
        match x {
            TokX::Alias(a) => {
                top.put(NodeX::Alias(a));
            },
            TokX::Scalar { props, text, plain } => {
                top.put(NodeX::Scalar { props, text, plain });
            },
            TokX::Open { map, props } => {
                if left == 0 {
                    return (None, Ghost(cost));
                }
                left -= 1;
                let mut f = Frame::new(map, props);
                core::mem::swap(&mut f, &mut top);
                let ghost before = stack@;
                stack.push(f);
                proof {
                    assert(parts(stack@) =~= parts(before).push(f@));
                }
            },
            TokX::Close => {
                let ghost before = stack@;
                match stack.pop() {
                    Some(f) => {
                        proof {
                            assert(parts(before) =~= parts(stack@).push(f@));
                            assert(st.drop_last().drop_last() =~= parts(stack@));
                        }
                        let mut f = f;
                        core::mem::swap(&mut f, &mut top);
                        top.put(f.node());
                        left += 1;
                    },
                    None => {
                        assert(false);
                    },
                }
            },
        }
        i += 1;
        proof {
            cost = cost + 3;
        }
    }
    proof {
        assert(all.skip(i as int) =~= Seq::empty());
        assert(parts(stack@).push(top@).len() == 1);
        assert(parts(stack@).push(top@)[0] == top@);
        lemma_node_views_len(top.nodes@);
    }
    match top.nodes.pop() {
        Some(x) => (Some(x), Ghost(cost)),
        None => {
            assert(false);
            (Some(NodeX::Alias(Vec::new())), Ghost(cost))
        },
    }
}

/// Every document, or `None` if one nests deeper than `max_depth`.
#[allow(non_shorthand_field_patterns)]
pub fn documents_of(docs: Vec<TagDoc>, max_depth: usize) -> (r: (Option<Vec<DocumentX>>, Ghost<nat>))
    requires
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
    ensures
        match r.0 {
            Some(xs) => {
                &&& xs@.map_values(|d: DocumentX| document_view(d)) == tag_views(docs@)
                &&& forall|i: int| 0 <= i < docs@.len() ==> depth((#[trigger] docs@[i]).root@) <= max_depth
            },
            None => exists|i: int| 0 <= i < docs@.len() && depth((#[trigger] docs@[i]).root@) > max_depth,
        },
        r.1@ <= 4 * toks_count(docs@),
{
    let ghost all = docs@;
    let ghost n = docs@.len();
    let mut rest = docs;
    let mut out: Vec<DocumentX> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    while i < rest.len()
        invariant
            all == docs@,
            n == all.len(),
            i <= rest@.len(),
            rest@.len() == n,
            out@.len() == i,
            forall|k: int| i <= k < n ==> #[trigger] rest@[k] == all[k],
            forall|k: int| 0 <= k < n ==> (#[trigger] all[k]).wf(),
            forall|k: int| 0 <= k < i ==> document_view(#[trigger] out@[k]) == all[k]@,
            forall|k: int| 0 <= k < i ==> depth((#[trigger] all[k]).root@) <= max_depth,
            cost <= 4 * toks_count(all.take(i as int)),
        decreases n - i,
    {
        let mut d = TagDoc {
            directives: Vec::new(),
            out: Vec::new(),
            from: Vec::new(),
            root: Ghost(empty_scalar()),
        };
        core::mem::swap(&mut rest[i], &mut d);
        assert(d == all[i as int]);
        proof {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            lemma_count_part(all, i + 1);
        }
        let TagDoc { directives, out: toks, from: _, root } = d;
        let (r, Ghost(g)) = doc_root(toks, max_depth, root);
        proof {
            cost = cost + g + 1;
        }
        match r {
            Some(root) => {
                out.push(DocumentX { directives, root });
            },
            None => {
                return (None, Ghost(cost));
            },
        }
        i += 1;
    }
    proof {
        assert(all.take(i as int) =~= all);
        assert(out@.map_values(|d: DocumentX| document_view(d)) =~= tag_views(all));
    }
    (Some(out), Ghost(cost))
}

pub proof fn lemma_count_part(ds: Seq<TagDoc>, i: int)
    requires
        0 <= i <= ds.len(),
    ensures
        toks_count(ds.take(i)) <= toks_count(ds),
    decreases ds.len() - i,
{
    if i < ds.len() {
        assert(ds.take(i + 1).drop_last() =~= ds.take(i));
        lemma_count_part(ds, i + 1);
    } else {
        assert(ds.take(i) =~= ds);
    }
}

} // verus!
