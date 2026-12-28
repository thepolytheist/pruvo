//! Resolving the tags of a stream's documents (`pruvo_yaml_spec::compose::resolve`).
//!
//! The handles are numbered as in [`crate::rank`], so that finding what a handle stands for is one step however
//! many directives there are.

#[cfg(verus_only)]
use crate::blank::{cend, lemma_cend, lemma_cend_is};
use crate::chars::hex;
use crate::checks::*;
#[cfg(verus_only)]
use crate::folds::*;
use crate::mstream::*;
#[cfg(verus_only)]
use crate::names::{directive_size, version_ok};
#[cfg(verus_only)]
use crate::props::{lemma_uri_end, uri_end, uri_len};
use crate::rank::rank;
#[cfg(verus_only)]
use crate::rank::{lemma_weight_split, ranked, weight};
use crate::result::{DirectiveX, PropsX, TagX};
#[cfg(verus_only)]
use crate::result::{directive_view, props_view, tag_view};
#[cfg(verus_only)]
use crate::theorems::lg;
use crate::tok::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
use pruvo_core::interp::decode::decode;
#[cfg(verus_only)]
use pruvo_core::utf8::utf8_decode;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::compose::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use pruvo_yaml_spec::tree::{Directive, Node};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

// --- Tokens with their tags resolved --------------------------------------------------------------

pub enum TokX {
    Alias(Vec<u32>),
    Scalar { props: PropsX, text: Vec<u32>, plain: bool },
    Open { map: bool, props: PropsX },
    Close,
}

impl TokX {
    pub open spec fn view(&self) -> Tok {
        match *self {
            TokX::Alias(a) => Tok::Alias(a@),
            TokX::Scalar { props, text, plain } => Tok::Scalar { props: props_view(props), text: text@, plain },
            TokX::Open { map, props } => Tok::Open { map, props: props_view(props) },
            TokX::Close => Tok::Close,
        }
    }
}

pub open spec fn viewx(xs: Seq<TokX>) -> Seq<Tok> {
    xs.map_values(|x: TokX| x@)
}

/// A document with its tags resolved.
pub struct TagDoc {
    pub directives: Vec<DirectiveX>,
    pub out: Vec<TokX>,
    /// For each token, the number of its tag's prefix in the list of [`tags`].
    pub from: Vec<usize>,
    pub root: Ghost<Node>,
}

impl TagDoc {
    pub open spec fn wf(&self) -> bool {
        viewx(self.out@) == toks(self.root@)
    }

    /// The numbers of the prefixes are right.
    pub open spec fn placed(&self, ps: Seq<Rc<Vec<u32>>>) -> bool {
        &&& self.from@.len() == self.out@.len()
        &&& forall|i: int| 0 <= i < self.out@.len() ==> #[trigger] from_ok(tok_tag(self.out@[i]), self.from@[i], ps)
    }

    pub open spec fn view(&self) -> Document {
        Document { directives: directive_views(self.directives@), root: self.root@ }
    }
}

// --- Where prefixes are ---------------------------------------------------------------------------

/// The tag of a token, if any.
pub open spec fn tok_tag(x: TokX) -> Option<TagX> {
    match x {
        TokX::Scalar { props, .. } => props.tag,
        TokX::Open { props, .. } => props.tag,
        _ => None,
    }
}

/// `ps[i]` is the prefix of `x`, if it has one.
pub open spec fn from_ok(x: Option<TagX>, i: usize, ps: Seq<Rc<Vec<u32>>>) -> bool {
    match x {
        Some(TagX::Full { prefix, .. }) => i < ps.len() && ps[i as int]@ == prefix@,
        _ => true,
    }
}

/// The characters of the prefixes, and one for each.
pub open spec fn prefixes_size(ps: Seq<Rc<Vec<u32>>>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        prefixes_size(ps.drop_last()) + ps.last()@.len() + 1
    }
}

/// `b` starts with `a`.
pub open spec fn grown(a: Seq<Rc<Vec<u32>>>, b: Seq<Rc<Vec<u32>>>) -> bool {
    a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
}

/// The characters of a token but for the prefix of its tag, and one.
pub open spec fn tokx_size(x: TokX) -> nat {
    let props = |p: PropsX|
        (match p.tag {
            Some(TagX::Full { suffix, .. }) => suffix@.len(),
            _ => 0,
        }) + (match p.anchor {
            Some(a) => a@.len(),
            None => 0,
        });
    match x {
        TokX::Alias(a) => 1 + a@.len(),
        TokX::Scalar { props: p, text, .. } => 1 + props(p) + text@.len(),
        TokX::Open { props: p, .. } => 1 + props(p),
        TokX::Close => 1,
    }
}

pub open spec fn toksx_size(xs: Seq<TokX>) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        toksx_size(xs.drop_last()) + tokx_size(xs.last())
    }
}

/// The tokens of the documents, and one for each document.
pub open spec fn docsx_size(ds: Seq<TagDoc>) -> nat
    decreases ds.len(),
{
    if ds.len() == 0 {
        0
    } else {
        docsx_size(ds.drop_last()) + toksx_size(ds.last().out@) + 1
    }
}

// --- The suffix -----------------------------------------------------------------------------------

/// `uri_bytes`.
#[allow(clippy::manual_unwrap_or, clippy::manual_unwrap_or_default, clippy::ptr_arg)]
fn bytes_of(c: &Vec<u32>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        uri_end(true, c@, 0) == c@.len(),
    ensures
        r.0@ == uri_bytes(c@),
        r.0@.len() <= c@.len(),
        r.1@ <= c@.len(),
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    let n = c.len();
    let ghost t = c@;
    proof {
        assert(t.subrange(0, n as int) =~= t);
        assert(out@ + uri_bytes(t) =~= uri_bytes(t));
    }
    while i < n
        invariant
            t == c@,
            n == t.len(),
            i <= n,
            out@.len() <= i,
            uri_end(true, t, i as int) == n,
            out@ + uri_bytes(t.subrange(i as int, n as int)) == uri_bytes(t),
        decreases n - i,
    {
        let ghost d = t.subrange(i as int, n as int);
        let ghost before = out@;
        proof {
            lemma_uri_end(true, t, i as int);
            assert(d[0] == t[i as int]);
        }
        if c[i] == 0x25 {
            proof {
                assert(uri_len(true, t, i as int) == 3);
                assert(d[1] == t[i + 1] && d[2] == t[i + 2]);
                assert(d.subrange(3, d.len() as int) =~= t.subrange(i + 3, n as int));
            }
            let a = match hex(c[i + 1]) {
                Some(a) => a,
                None => 0,
            };
            let b = match hex(c[i + 2]) {
                Some(b) => b,
                None => 0,
            };
            let v = a * 16 + b;
            out.push(v as u8);
            i += 3;
        } else {
            proof {
                assert(uri_len(true, t, i as int) == 1);
                assert(t[i as int] < 0x80);
                assert(d.subrange(1, d.len() as int) =~= t.subrange(i + 1, n as int));
            }
            out.push(c[i] as u8);
            i += 1;
        }
        proof {
            assert(out@ + uri_bytes(t.subrange(i as int, n as int)) =~= before + uri_bytes(d));
        }
    }
    proof {
        assert(t.subrange(i as int, n as int) =~= Seq::empty());
        assert(out@ + uri_bytes(t.subrange(i as int, n as int)) =~= out@);
    }
    (out, Ghost(i as nat))
}

// --- What is a tag --------------------------------------------------------------------------------

/// The characters that a scheme can have.
pub open spec fn scheme() -> spec_fn(u32) -> bool {
    |c: u32| is_ns_word_char(c) || c == '+' as u32 || c == '.' as u32
}

#[allow(clippy::ptr_arg)]
fn scheme_run(c: &Vec<u32>) -> (r: (usize, Ghost<nat>))
    ensures
        r.0 == cend(scheme(), c@, 0),
        r.0 <= c@.len(),
        r.1@ == r.0,
{
    let mut i: usize = 0;
    while i < c.len() && ((0x30 <= c[i] && c[i] <= 0x39) || (0x41 <= c[i] && c[i] <= 0x5A) || (0x61 <= c[i]
        && c[i] <= 0x7A) || c[i] == 0x2D || c[i] == 0x2B || c[i] == 0x2E)
        invariant
            i <= c@.len(),
            cend(scheme(), c@, 0) == cend(scheme(), c@, i as int),
        decreases c@.len() - i,
    {
        i += 1;
    }
    (i, Ghost(i as nat))
}

proof fn lemma_is_tag(c: Seq<u32>)
    ensures
        ({
            let r = cend(scheme(), c, 0);
            is_tag(c) <==> (c.len() >= 2 && c[0] == 0x21) || (0 < r < c.len() && c[r] == 0x3A
                && is_ns_ascii_letter(c[0]))
        }),
{
    let r = cend(scheme(), c, 0);
    lemma_cend(scheme(), c, 0);
    if exists|k: int|
        0 < k < c.len() && #[trigger] c[k] == ':' as u32 && is_ns_ascii_letter(c[0]) && forall|i: int|
            0 < i < k ==> is_ns_word_char(#[trigger] c[i]) || c[i] == '+' as u32 || c[i] == '.' as u32 {
        let k = choose|k: int|
            0 < k < c.len() && #[trigger] c[k] == ':' as u32 && is_ns_ascii_letter(c[0]) && forall|i: int|
                0 < i < k ==> is_ns_word_char(#[trigger] c[i]) || c[i] == '+' as u32 || c[i] == '.' as u32;
        lemma_cend_is(scheme(), c, 0, k);
    }
}

proof fn lemma_scheme_add(a: Seq<u32>, b: Seq<u32>)
    ensures
        cend(scheme(), a + b, 0) == if cend(scheme(), a, 0) < a.len() {
            cend(scheme(), a, 0)
        } else {
            a.len() + cend(scheme(), b, 0)
        },
{
    let c = scheme();
    let s = a + b;
    lemma_cend(c, a, 0);
    lemma_cend(c, b, 0);
    let x = cend(c, a, 0);
    if x < a.len() {
        assert(s[x] == a[x]);
        assert forall|k: int| 0 <= k < x implies c(#[trigger] s[k]) by {
            assert(s[k] == a[k]);
        }
        lemma_cend_is(c, s, 0, x);
    } else {
        let y = cend(c, b, 0);
        assert forall|k: int| 0 <= k < a.len() + y implies c(#[trigger] s[k]) by {
            if k < a.len() {
                assert(s[k] == a[k]);
            } else {
                assert(s[k] == b[k - a.len()]);
            }
        }
        if y < b.len() {
            assert(s[a.len() + y] == b[y]);
        }
        lemma_cend_is(c, s, 0, a.len() + y);
    }
}

/// What a handle stands for, and how much of it can be a scheme.
pub struct Prefix {
    pub text: Rc<Vec<u32>>,
    pub run: usize,
    /// Its place in the list of prefixes.
    pub no: usize,
}

impl Prefix {
    pub open spec fn wf(&self) -> bool {
        self.run == cend(scheme(), self.text@, 0)
    }

    pub open spec fn listed(&self, ps: Seq<Rc<Vec<u32>>>) -> bool {
        self.no < ps.len() && ps[self.no as int]@ == self.text@
    }

    /// Adds `c` to the list.
    fn new(c: Vec<u32>, ps: &mut Vec<Rc<Vec<u32>>>) -> (r: (Prefix, Ghost<nat>))
        ensures
            r.0.wf(),
            r.0.text@ == c@,
            r.0.listed(final(ps)@),
            grown(old(ps)@, final(ps)@),
            prefixes_size(final(ps)@) == prefixes_size(old(ps)@) + c@.len() + 1,
            r.1@ <= c@.len() + 1,
    {
        let (run, Ghost(g)) = scheme_run(&c);
        let text = Rc::new(c);
        let no = ps.len();
        ps.push(text.clone());
        proof {
            assert(ps@.drop_last() =~= old(ps)@);
        }
        (Prefix { text, run, no }, Ghost(g + 1))
    }

    /// Whether the prefix and then `s` is a tag.
    fn tag(&self, s: &Vec<u32>) -> (r: (bool, Ghost<nat>))
        requires
            self.wf(),
        ensures
            r.0 == is_tag(self.text@ + s@),
            r.1@ <= s@.len(),
    {
        let p: &Vec<u32> = &self.text;
        let n = p.len();
        let ghost c = p@ + s@;
        proof {
            lemma_is_tag(c);
            lemma_scheme_add(p@, s@);
            lemma_cend(scheme(), p@, 0);
            assert(n > 0 ==> c[0] == p@[0]);
            assert(n == 0 ==> c =~= s@);
        }
        let m = s.len();
        if n == 0 && m == 0 {
            return (false, Ghost(0));
        }
        let first = if n > 0 {
            p[0]
        } else {
            s[0]
        };
        if first == 0x21 {
            return (n >= 2 || m >= 2 || (n > 0 && m > 0), Ghost(0));
        }
        let letter = (0x41 <= first && first <= 0x5A) || (0x61 <= first && first <= 0x7A);
        if self.run < n {
            proof {
                assert(c[self.run as int] == p@[self.run as int]);
            }
            (letter && self.run > 0 && p[self.run] == 0x3A, Ghost(0))
        } else {
            let (y, g) = scheme_run(s);
            proof {
                assert(y < m ==> c[n + y] == s@[y as int]);
            }
            (letter && y < m && s[y] == 0x3A, g)
        }
    }
}

// --- Handles --------------------------------------------------------------------------------------

/// What the directives `ds` give the handle `h`.
pub open spec fn given_prefix(ds: Seq<Directive>, h: Seq<u32>) -> Option<Seq<u32>>
    decreases ds.len(),
{
    if ds.len() == 0 {
        None
    } else {
        match ds[0] {
            Directive::Tag { handle, prefix } if handle == h => Some(prefix),
            _ => given_prefix(ds.drop_first(), h),
        }
    }
}

proof fn lemma_given_prefix(ds: Seq<Directive>, h: Seq<u32>)
    ensures
        tag_prefix(ds, h) == match given_prefix(ds, h) {
            Some(p) => Some(p),
            None => tag_prefix(Seq::empty(), h),
        },
    decreases ds.len(),
{
    if ds.len() > 0 {
        lemma_given_prefix(ds.drop_first(), h);
    } else {
        assert(ds =~= Seq::empty());
    }
}

/// The handle that a token's tag has, if any.
pub open spec fn token_handle(x: Token) -> Option<Seq<u32>> {
    let props = match x {
        Token::Scalar { props, .. } => Some(props),
        Token::Open { props, .. } => Some(props),
        _ => None,
    };
    match props {
        Some(RawProps { tag: Some(RawTag::Shorthand { handle, .. }), .. }) => Some(handle@),
        _ => None,
    }
}

pub open spec fn token_handles(xs: Seq<Token>) -> Seq<Seq<u32>>
    decreases xs.len(),
{
    if xs.len() == 0 {
        Seq::empty()
    } else {
        let a = token_handles(xs.drop_last());
        match token_handle(xs.last()) {
            Some(h) => a.push(h),
            None => a,
        }
    }
}

proof fn lemma_handles_take(xs: Seq<Token>, i: int)
    requires
        0 <= i < xs.len(),
    ensures
        token_handles(xs.take(i + 1)) == match token_handle(xs[i]) {
            Some(h) => token_handles(xs.take(i)).push(h),
            None => token_handles(xs.take(i)),
        },
{
    assert(xs.take(i + 1).drop_last() =~= xs.take(i));
}

/// Those of the first `i` tokens come first.
proof fn lemma_handles_part(xs: Seq<Token>, i: int)
    requires
        0 <= i <= xs.len(),
    ensures
        token_handles(xs.take(i)).len() <= token_handles(xs).len(),
        forall|k: int|
            0 <= k < token_handles(xs.take(i)).len() ==> #[trigger] token_handles(xs.take(i))[k]
                == token_handles(xs)[k],
    decreases xs.len() - i,
{
    if i < xs.len() {
        lemma_handles_take(xs, i);
        lemma_handles_part(xs, i + 1);
        let a = token_handles(xs.take(i));
        let b = token_handles(xs.take(i + 1));
        assert forall|k: int| 0 <= k < a.len() implies #[trigger] a[k] == token_handles(xs)[k] by {
            assert(b[k] == a[k]);
        }
    } else {
        assert(xs.take(i) =~= xs);
    }
}

fn raw_tag(x: &Token) -> (r: Option<&RawTag>)
    ensures
        token_handle(*x) == match r {
            Some(RawTag::Shorthand { handle, .. }) => Some(handle@),
            _ => None,
        },
        r is Some ==> tag_size(*r->0) < token_size(*x),
{
    match x {
        Token::Scalar { props, .. } => props.tag.as_ref(),
        Token::Open { props, .. } => props.tag.as_ref(),
        _ => None,
    }
}

/// The handles of the directives `ds` and then those of the tokens.
#[allow(clippy::ptr_arg, unused_variables)]
fn all_handles(ds: &Vec<DirectiveX>, out: &Vec<Token>) -> (r: (Vec<Vec<u32>>, Ghost<nat>))
    ensures
        r.0@.len() == ds@.len() + token_handles(out@).len(),
        forall|i: int| 0 <= i < ds@.len() ==> (#[trigger] r.0@[i])@ == handle_of(ds@[i]),
        forall|i: int|
            0 <= i < token_handles(out@).len() ==> r.0@[ds@.len() + i]@ == #[trigger] token_handles(out@)[i],
        weight(r.0@, 0, r.0@.len() as int) <= directives_size(ds@) + size(out@),
        r.1@ <= directives_size(ds@) + size(out@),
{
    let (mut names, Ghost(c0)) = handles(ds);
    let ghost mut cost: nat = c0;
    let ghost d = ds@.len() as int;
    let mut i: usize = 0;
    while i < out.len()
        invariant
            i <= out@.len(),
            d == ds@.len(),
            names@.len() == d + token_handles(out@.take(i as int)).len(),
            forall|i: int| 0 <= i < d ==> (#[trigger] names@[i])@ == handle_of(ds@[i]),
            forall|k: int|
                0 <= k < token_handles(out@.take(i as int)).len() ==> names@[d + k]@
                    == #[trigger] token_handles(out@.take(i as int))[k],
            weight(names@, 0, names@.len() as int) <= directives_size(ds@) + size(out@.take(i as int)),
            cost <= directives_size(ds@) + size(out@.take(i as int)),
        decreases out@.len() - i,
    {
        proof {
            lemma_size_take(out@, i as int);
            lemma_handles_take(out@, i as int);
            cost = cost + 1;
        }
        if let Some(RawTag::Shorthand { handle, suffix }) = raw_tag(&out[i]) {
            let (h, Ghost(g)) = dup(handle);
            proof {
                lemma_weight_push(names@, h);
                cost = cost + g;
            }
            names.push(h);
        }
        i += 1;
    }
    proof {
        assert(out@.take(i as int) =~= out@);
    }
    (names, Ghost(cost))
}

pub open spec fn cell(x: Option<Prefix>) -> Option<Seq<u32>> {
    match x {
        Some(p) => Some(p.text@),
        None => None,
    }
}

/// What the directives give each handle, by its number.
#[allow(clippy::ptr_arg, unused_variables)]
fn table(ds: &Vec<DirectiveX>, Ghost(names): Ghost<Seq<Vec<u32>>>, ranks: &Vec<usize>, ps: &mut Vec<Rc<Vec<u32>>>) -> (r: (
    Vec<Option<Prefix>>,
    Ghost<nat>,
))
    requires
        ranked(names, ranks@),
        ds@.len() <= names.len(),
        forall|i: int| 0 <= i < ds@.len() ==> (#[trigger] names[i])@ == handle_of(ds@[i]),
    ensures
        r.0@.len() == names.len(),
        forall|i: int|
            0 <= i < r.0@.len() && #[trigger] r.0@[i] is Some ==> (r.0@[i]->0).wf() && (r.0@[i]->0).listed(
                final(ps)@,
            ),
        grown(old(ps)@, final(ps)@),
        prefixes_size(final(ps)@) <= prefixes_size(old(ps)@) + directives_size(ds@),
        forall|k: int|
            0 <= k < names.len() ==> cell(r.0@[(#[trigger] ranks@[k]) as int]) == given_prefix(
                directive_views(ds@),
                names[k]@,
            ),
        r.1@ <= names.len() + 3 * directives_size(ds@),
{
    let ghost dv = directive_views(ds@);
    let mut t: Vec<Option<Prefix>> = Vec::new();
    let n = ranks.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            t@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] t@[k]) is None,
        decreases n - i,
    {
        t.push(None);
        i += 1;
    }
    let ghost mut cost: nat = n as nat;
    let mut i: usize = ds.len();
    proof {
        assert(dv.skip(i as int) =~= Seq::empty());
        assert(ds@.take(i as int) =~= ds@);
    }
    while i > 0
        invariant
            i <= ds@.len(),
            n == names.len(),
            ds@.len() <= n,
            dv == directive_views(ds@),
            ranked(names, ranks@),
            t@.len() == n,
            forall|i: int| 0 <= i < ds@.len() ==> (#[trigger] names[i])@ == handle_of(ds@[i]),
            forall|i: int|
                0 <= i < t@.len() && #[trigger] t@[i] is Some ==> (t@[i]->0).wf() && (t@[i]->0).listed(ps@),
            grown(old(ps)@, ps@),
            prefixes_size(ps@) + directives_size(ds@.take(i as int)) <= prefixes_size(old(ps)@) + directives_size(ds@),
            forall|k: int|
                0 <= k < n ==> cell(t@[(#[trigger] ranks@[k]) as int]) == given_prefix(
                    dv.skip(i as int),
                    names[k]@,
                ),
            cost + 3 * directives_size(ds@.take(i as int)) <= n + 3 * directives_size(ds@),
        decreases i,
    {
        i -= 1;
        proof {
            lemma_directives_take(ds@, i as int);
            assert(dv.skip(i as int).drop_first() =~= dv.skip(i + 1));
            assert(dv.skip(i as int)[0] == dv[i as int]);
            assert(dv[i as int] == directive_view(ds@[i as int]));
            cost = cost + 1;
        }
        let ghost t0 = t@;
        let ghost ps0 = ps@;
        if let DirectiveX::Tag { handle, prefix } = &ds[i] {
            let (c, Ghost(g)) = dup(prefix);
            let (p, Ghost(g1)) = Prefix::new(c, ps);
            let v = ranks[i];
            t.set(v, Some(p));
            proof {
                cost = cost + g + g1;
                assert forall|i: int| 0 <= i < t@.len() && #[trigger] t@[i] is Some implies (t@[i]->0).wf() && (
                t@[i]->0).listed(ps@) by {
                    if i != v {
                        assert((t0[i]->0).listed(ps0));
                    }
                }
                assert forall|k: int| 0 <= k < n implies cell(t@[(#[trigger] ranks@[k]) as int])
                    == given_prefix(dv.skip(i as int), names[k]@) by {
                    assert(ranks@[k] == ranks@[i as int] <==> names[k]@ == names[i as int]@);
                    assert(cell(t0[ranks@[k] as int]) == given_prefix(dv.skip(i + 1), names[k]@));
                }
            }
        } else {
            proof {
                assert forall|k: int| 0 <= k < n implies cell(t@[(#[trigger] ranks@[k]) as int])
                    == given_prefix(dv.skip(i as int), names[k]@) by {
                    assert(cell(t0[ranks@[k] as int]) == given_prefix(dv.skip(i + 1), names[k]@));
                }
            }
        }
    }
    proof {
        assert(dv.skip(0) =~= dv);
    }
    (t, Ghost(cost))
}

// --- One tag --------------------------------------------------------------------------------------

/// The prefixes that no directive gives.
struct Known {
    none: Prefix,
    one: Prefix,
    two: Prefix,
}

pub open spec fn core_prefix() -> Seq<u32> {
    seq![
        0x74u32, 0x61, 0x67, 0x3A, 0x79, 0x61, 0x6D, 0x6C, 0x2E, 0x6F, 0x72, 0x67, 0x2C, 0x32, 0x30, 0x30,
        0x32, 0x3A,
    ]
}

impl Known {
    spec fn wf(&self) -> bool {
        &&& self.none.wf() && self.none.text@ == Seq::<u32>::empty()
        &&& self.one.wf() && self.one.text@ == seq![0x21u32]
        &&& self.two.wf() && self.two.text@ == core_prefix()
    }

    spec fn listed(&self, ps: Seq<Rc<Vec<u32>>>) -> bool {
        self.none.listed(ps) && self.one.listed(ps) && self.two.listed(ps)
    }

    fn new(ps: &mut Vec<Rc<Vec<u32>>>) -> (r: (Known, Ghost<nat>))
        ensures
            r.0.wf(),
            r.0.listed(final(ps)@),
            prefixes_size(final(ps)@) == prefixes_size(old(ps)@) + 22,
            r.1@ <= 50,
    {
        let two: Vec<u32> = vec![
            0x74, 0x61, 0x67, 0x3A, 0x79, 0x61, 0x6D, 0x6C, 0x2E, 0x6F, 0x72, 0x67, 0x2C, 0x32, 0x30, 0x30,
            0x32, 0x3A,
        ];
        proof {
            assert(two@ =~= core_prefix());
        }
        let one: Vec<u32> = vec![0x21];
        proof {
            assert(one@ =~= seq![0x21u32]);
        }
        let none: Vec<u32> = Vec::new();
        let (none, Ghost(a)) = Prefix::new(none, ps);
        let (one, Ghost(b)) = Prefix::new(one, ps);
        let (two, Ghost(c)) = Prefix::new(two, ps);
        (Known { none, one, two }, Ghost(a + b + c + 19))
    }

    /// `tag_prefix` with no directives.
    #[allow(clippy::ptr_arg)]
    fn get(&self, h: &Vec<u32>, Ghost(ps): Ghost<Seq<Rc<Vec<u32>>>>) -> (r: Option<&Prefix>)
        requires
            self.wf(),
            self.listed(ps),
        ensures
            match r {
                Some(p) => p.wf() && p.listed(ps) && tag_prefix(Seq::empty(), h@) == Some(p.text@),
                None => tag_prefix(Seq::empty(), h@) is None,
            },
    {
        proof {
            reveal_strlit("tag:yaml.org,2002:");
            assert(str("tag:yaml.org,2002:") =~= core_prefix());
            let a = seq!['!' as u32];
            let b = seq!['!' as u32, '!' as u32];
            assert(h@.len() == 1 && h@[0] == 0x21 ==> h@ =~= a);
            assert(h@.len() == 2 && h@[0] == 0x21 && h@[1] == 0x21 ==> h@ =~= b);
            assert(a.len() == 1 && a[0] == 0x21 && b.len() == 2 && b[0] == 0x21 && b[1] == 0x21);
        }
        if h.len() == 1 && h[0] == 0x21 {
            Some(&self.one)
        } else if h.len() == 2 && h[0] == 0x21 && h[1] == 0x21 {
            Some(&self.two)
        } else {
            None
        }
    }
}

/// `resolve_tag`. `p` is what the directives give its handle, if it has one.
fn one_tag(known: &Known, p: Option<&Prefix>, x: RawTag, Ghost(ds): Ghost<Seq<Directive>>, Ghost(ps): Ghost<Seq<Rc<Vec<u32>>>>) -> (r: (
    Option<(TagX, usize)>,
    Ghost<nat>,
))
    requires
        known.wf(),
        known.listed(ps),
        p is Some ==> p->0.wf() && p->0.listed(ps),
        x is Shorthand ==> given_prefix(ds, x->handle@) == match p {
            Some(p) => Some(p.text@),
            None => None,
        },
    ensures
        match r.0 {
            Some((y, i)) => resolve_tag(ds, x@) == Some(tag_view(y)) && from_ok(Some(y), i, ps) && (y is Full
                ==> y->suffix@.len() <= tag_size(x)),
            None => resolve_tag(ds, x@) is None,
        },
        r.1@ <= 5 * tag_size(x) + 1,
{
    match x {
        RawTag::NonSpecific => (Some((TagX::NonSpecific, 0)), Ghost(0)),
        RawTag::Full(c) => {
            let (ok, g) = known.none.tag(&c);
            proof {
                assert(Seq::<u32>::empty() + c@ =~= c@);
            }
            if ok {
                (Some((TagX::Full { prefix: known.none.text.clone(), suffix: c }, known.none.no)), g)
            } else {
                (None, g)
            }
        },
        RawTag::Shorthand { handle, suffix } => {
            proof {
                lemma_given_prefix(ds, handle@);
            }
            let p = match p {
                Some(p) => p,
                None => match known.get(&handle, Ghost(ps)) {
                    Some(p) => p,
                    None => {
                        return (None, Ghost(0));
                    },
                },
            };
            let (b, Ghost(g)) = bytes_of(suffix.chars());
            let (s, Ghost(g1)) = decode(&b);
            match s {
                Some(s) => {
                    let (ok, Ghost(g2)) = p.tag(&s);
                    if ok {
                        (Some((TagX::Full { prefix: p.text.clone(), suffix: s }, p.no)), Ghost(g + g1 + g2))
                    } else {
                        (None, Ghost(g + g1 + g2))
                    }
                },
                None => (None, Ghost(g + g1)),
            }
        },
    }
}

/// `resolve_props`.
#[allow(non_shorthand_field_patterns)]
fn one_props(known: &Known, p: Option<&Prefix>, x: RawProps, Ghost(ds): Ghost<Seq<Directive>>, Ghost(ps): Ghost<Seq<Rc<Vec<u32>>>>) -> (r: (
    Option<(PropsX, usize)>,
    Ghost<nat>,
))
    requires
        known.wf(),
        known.listed(ps),
        p is Some ==> p->0.wf() && p->0.listed(ps),
        x.tag is Some && x.tag->0 is Shorthand ==> given_prefix(ds, x.tag->0->handle@) == match p {
            Some(p) => Some(p.text@),
            None => None,
        },
    ensures
        match r.0 {
            Some((y, i)) => resolve_props(ds, x@) == Some(props_view(y)) && from_ok(y.tag, i, ps) && tokx_size(
                TokX::Open { map: false, props: y },
            ) <= 1 + props_size(x),
            None => resolve_props(ds, x@) is None,
        },
        r.1@ <= 5 * props_size(x) + 1,
{
    let RawProps { tag, anchor } = x;
    match tag {
        None => (Some((PropsX { tag: None, anchor }, 0)), Ghost(0)),
        Some(t) => {
            let (r, g) = one_tag(known, p, t, Ghost(ds), Ghost(ps));
            match r {
                Some((t, i)) => (Some((PropsX { tag: Some(t), anchor }, i)), g),
                None => (None, g),
            }
        },
    }
}

// --- Documents ------------------------------------------------------------------------------------

/// `resolve_tok` of what a token stands for, if anything.
fn one_token(known: &Known, p: Option<&Prefix>, x: Token, Ghost(ds): Ghost<Seq<Directive>>, Ghost(ps): Ghost<Seq<Rc<Vec<u32>>>>) -> (r: (
    bool,
    Option<(TokX, usize)>,
    Ghost<nat>,
))
    requires
        known.wf(),
        known.listed(ps),
        p is Some ==> p->0.wf() && p->0.listed(ps),
        token_handle(x) is Some ==> given_prefix(ds, token_handle(x)->0) == match p {
            Some(p) => Some(p.text@),
            None => None,
        },
    ensures
        r.0 == every(resolve_p(ds), token_view(x)),
        r.0 ==> resolved_toks(ds, token_view(x)) == match r.1 {
            Some((y, _)) => seq![y@],
            None => Seq::empty(),
        },
        match r.1 {
            Some((y, i)) => from_ok(tok_tag(y), i, ps) && tokx_size(y) <= token_size(x),
            None => true,
        },
        r.2@ <= 5 * token_size(x),
{
    let ghost q = resolve_p(ds);
    match x {
        Token::Skip => {
            assert(resolved_toks(ds, token_view(x)) =~= Seq::empty());
            (true, None, Ghost(0))
        },
        Token::Alias(a) => {
            proof {
                lemma_every_one(q, Tok::Alias(a@));
                assert(resolved_toks(ds, token_view(x)) =~= seq![Tok::Alias(a@)]);
            }
            (true, Some((TokX::Alias(a), 0)), Ghost(0))
        },
        Token::Close => {
            proof {
                lemma_every_one(q, Tok::Close);
                assert(resolved_toks(ds, token_view(x)) =~= seq![Tok::Close]);
            }
            (true, Some((TokX::Close, 0)), Ghost(0))
        },
        Token::Scalar { props, text, plain } => {
            let ghost y = Tok::Scalar { props: props@, text: text@, plain };
            proof {
                lemma_every_one(q, y);
                assert(resolved_toks(ds, seq![y]) =~= seq![resolve_tok(ds, y)->0]);
            }
            let (r, g) = one_props(known, p, props, Ghost(ds), Ghost(ps));
            match r {
                Some((props, i)) => (true, Some((TokX::Scalar { props, text, plain }, i)), g),
                None => (false, None, g),
            }
        },
        Token::Open { map, props } => {
            let ghost y = Tok::Open { map, props: props@ };
            proof {
                lemma_every_one(q, y);
                assert(resolved_toks(ds, seq![y]) =~= seq![resolve_tok(ds, y)->0]);
            }
            let (r, g) = one_props(known, p, props, Ghost(ds), Ghost(ps));
            match r {
                Some((props, i)) => (true, Some((TokX::Open { map, props }, i)), g),
                None => (false, None, g),
            }
        },
    }
}

/// What resolving a document takes, `s` being its size.
pub open spec fn resolve_room(s: nat, n: nat) -> nat {
    pass_room(26, s, n) + 50
}

#[allow(clippy::single_match, non_shorthand_field_patterns, unused_variables)]
fn doc_tags(known: &Known, d: RawDoc, ps: &mut Vec<Rc<Vec<u32>>>, Ghost(n): Ghost<nat>) -> (r: (Option<TagDoc>, Ghost<nat>))
    requires
        known.wf(),
        known.listed(old(ps)@),
        d.wf(),
        doc_size(d) <= n,
    ensures
        match r.0 {
            Some(e) => {
                &&& e.wf()
                &&& e.directives == d.directives
                &&& resolve(d@.directives, d@.root) == Some(e.root@)
                &&& e.out@.len() <= size(d.out@)
                &&& e.placed(final(ps)@)
                &&& toksx_size(e.out@) <= size(d.out@)
            },
            None => resolve(d@.directives, d@.root) is None,
        },
        grown(old(ps)@, final(ps)@),
        prefixes_size(final(ps)@) <= prefixes_size(old(ps)@) + doc_size(d),
        r.1@ <= pass_room(26, doc_size(d), n),
{
    let ghost ds = d@.directives;
    let RawDoc { directives, out: raw, root } = d;
    let ghost all = raw@;
    let ghost s = doc_size(d);
    let ghost d0 = d;
    let ghost p = resolve_p(ds);
    let (names, Ghost(c0)) = all_handles(&directives, &raw);
    let (ranks, Ghost(c1)) = rank(&names);
    let (t, Ghost(c2)) = table(&directives, Ghost(names@), &ranks, ps);
    let mut raw = raw;
    let m = names.len();
    let mut out: Vec<TokX> = Vec::new();
    let mut from: Vec<usize> = Vec::new();
    let mut at = directives.len();
    let mut i: usize = 0;
    let ghost mut cost: nat = c0 + c1 + c2;
    proof {
        lemma_rank_cost(names@, s, n);
        lemma_resolve(ds, root@);
        assert(all.take(0) =~= Seq::empty());
        assert(resolved_toks(ds, view(all.take(0))) =~= Seq::empty());
        assert(viewx(out@) =~= Seq::empty());
    }
    while i < raw.len()
        invariant
            known.wf(),
            known.listed(ps@),
            grown(old(ps)@, ps@),
            prefixes_size(ps@) <= prefixes_size(old(ps)@) + doc_size(d),
            from@.len() == out@.len(),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] from_ok(tok_tag(out@[i]), from@[i], ps@),
            toksx_size(out@) <= size(all.take(i as int)),
            d0 == d,
            ds == d0@.directives,
            root == d0.root,
            s == doc_size(d0),
            m == names@.len(),
            i <= raw@.len(),
            raw@.len() == all.len(),
            forall|k: int| i <= k < all.len() ==> #[trigger] raw@[k] == all[k],
            p == resolve_p(ds),
            ranked(names@, ranks@),
            t@.len() == names@.len(),
            names@.len() == directives@.len() + token_handles(all).len(),
            forall|i: int|
                0 <= i < token_handles(all).len() ==> names@[directives@.len() + i]@
                    == #[trigger] token_handles(all)[i],
            forall|i: int|
                0 <= i < t@.len() && #[trigger] t@[i] is Some ==> (t@[i]->0).wf() && (t@[i]->0).listed(ps@),
            forall|k: int|
                0 <= k < names@.len() ==> cell(t@[(#[trigger] ranks@[k]) as int]) == given_prefix(
                    ds,
                    names@[k]@,
                ),
            at == directives@.len() + token_handles(all.take(i as int)).len(),
            every(p, view(all.take(i as int))),
            viewx(out@) == resolved_toks(ds, view(all.take(i as int))),
            out@.len() <= size(all.take(i as int)),
            resolve(ds, root@) is Some == every(p, view(all)),
            cost <= c0 + c1 + c2 + 6 * size(all.take(i as int)),
            c0 + c1 + c2 + 6 * size(all) <= pass_room(26, s, n),
        decreases raw@.len() - i,
    {
        let mut x = Token::Skip;
        proof {
            lemma_size_take(all, i as int);
            lemma_size_part(all, i + 1);
            lemma_handles_take(all, i as int);
            lemma_handles_part(all, i + 1);
            lemma_every_add(p, view(all.take(i as int)), token_view(all[i as int]));
        }
        core::mem::swap(&mut raw[i], &mut x);
        assert(x == all[i as int]);
        let mut q: Option<&Prefix> = None;
        if let Some(RawTag::Shorthand { .. }) = raw_tag(&x) {
            proof {
                let k = token_handles(all.take(i as int)).len() as int;
                assert(token_handles(all.take(i + 1))[k] == token_handle(x)->0);
                assert(token_handles(all)[k] == token_handle(x)->0);
                assert(names@[at as int]@ == token_handle(x)->0);
            }
            q = t[ranks[at]].as_ref();
            at += 1;
        }
        let (ok, y, Ghost(g)) = one_token(known, q, x, Ghost(ds), Ghost(ps@));
        proof {
            cost = cost + g + 1;
        }
        if !ok {
            proof {
                lemma_view_part(all, i + 1);
                lemma_every_add(p, view(all.take(i + 1)), view(all.skip(i + 1)));
            }
            return (None, Ghost(cost));
        }
        proof {
            let a = view(all.take(i as int));
            let b = token_view(all[i as int]);
            assert(resolved_toks(ds, a + b) =~= resolved_toks(ds, a) + resolved_toks(ds, b));
        }
        match y {
            Some((y, j)) => {
                proof {
                    assert(viewx(out@.push(y)) =~= viewx(out@) + seq![y@]);
                    assert(out@.push(y).drop_last() =~= out@);
                }
                out.push(y);
                from.push(j);
            },
            None => {
                proof {
                    assert(viewx(out@) + Seq::<Tok>::empty() =~= viewx(out@));
                }
            },
        }
        i += 1;
    }
    proof {
        assert(all.take(i as int) =~= all);
    }
    let ghost root = resolve(ds, root@)->0;
    (Some(TagDoc { directives, out, from, root: Ghost(root) }), Ghost(cost))
}

proof fn lemma_view_part(xs: Seq<Token>, i: int)
    requires
        0 <= i <= xs.len(),
    ensures
        view(xs) == view(xs.take(i)) + view(xs.skip(i)),
{
    lemma_view_add(xs.take(i), xs.skip(i));
    assert(xs.take(i) + xs.skip(i) =~= xs);
}

pub proof fn lemma_size_part(xs: Seq<Token>, i: int)
    requires
        0 <= i <= xs.len(),
    ensures
        size(xs.take(i)) <= size(xs),
    decreases xs.len() - i,
{
    if i < xs.len() {
        lemma_size_take(xs, i);
        lemma_size_part(xs, i + 1);
    } else {
        assert(xs.take(i) =~= xs);
    }
}

pub open spec fn tag_views(ds: Seq<TagDoc>) -> Seq<Document> {
    ds.map_values(|d: TagDoc| d@)
}

/// How many tokens there are, and one for each document.
pub open spec fn toks_count(ds: Seq<TagDoc>) -> nat
    decreases ds.len(),
{
    if ds.len() == 0 {
        0
    } else {
        toks_count(ds.drop_last()) + ds.last().out@.len() + 1
    }
}

/// Every document with its tags resolved, and a list of the prefixes of the tags, or none if there is a document
/// whose tags cannot be.
#[allow(clippy::type_complexity)]
pub fn tags(docs: Vec<RawDoc>) -> (r: (Option<(Vec<TagDoc>, Vec<Rc<Vec<u32>>>)>, Ghost<nat>))
    requires
        forall|i: int| 0 <= i < docs@.len() ==> (#[trigger] docs@[i]).wf(),
    ensures
        ({
            let ds = doc_views(docs@);
            match r.0 {
                Some((es, ps)) => {
                    &&& forall|i: int| 0 <= i < es@.len() ==> (#[trigger] es@[i]).placed(ps@)
                    &&& docsx_size(es@) <= docs_size(docs@)
                    &&& prefixes_size(ps@) <= docs_size(docs@) + 22
                    &&& es@.len() == ds.len()
                    &&& forall|i: int| 0 <= i < es@.len() ==> (#[trigger] es@[i]).wf()
                    &&& forall|i: int|
                        0 <= i < ds.len() ==> resolve((#[trigger] ds[i]).directives, ds[i].root) == Some(
                            es@[i].root@,
                        )
                    &&& forall|i: int| 0 <= i < ds.len() ==> (#[trigger] es@[i])@.directives == ds[i].directives
                    &&& toks_count(es@) <= docs_size(docs@)
                },
                None => !forall|i: int|
                    0 <= i < ds.len() ==> resolve((#[trigger] ds[i]).directives, ds[i].root) is Some,
            }
        }),
        r.1@ <= pass_room(27, docs_size(docs@), docs_size(docs@)) + 50,
{
    let ghost all = docs@;
    let ghost ds = doc_views(all);
    let ghost n = docs_size(all);
    let mut ps: Vec<Rc<Vec<u32>>> = Vec::new();
    let (known, Ghost(c0)) = Known::new(&mut ps);
    let ghost mut cost: nat = c0;
    let mut rest = docs;
    let mut out: Vec<TagDoc> = Vec::new();
    let mut i: usize = 0;
    while i < rest.len()
        invariant
            known.wf(),
            known.listed(ps@),
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]).placed(ps@),
            prefixes_size(ps@) <= docs_size(all.take(i as int)) + 22,
            docsx_size(out@) <= docs_size(all.take(i as int)),
            ds == doc_views(all),
            n == docs_size(all),
            all == docs@,
            i <= rest@.len(),
            rest@.len() == all.len(),
            forall|k: int| i <= k < all.len() ==> #[trigger] rest@[k] == all[k],
            forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).wf(),
            out@.len() == i,
            forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i]).wf(),
            forall|k: int|
                0 <= k < i ==> resolve((#[trigger] ds[k]).directives, ds[k].root) == Some(out@[k].root@),
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k])@.directives == ds[k].directives,
            toks_count(out@) <= docs_size(all.take(i as int)),
            cost <= pass_room(27, docs_size(all.take(i as int)), n) + 50,
        decreases rest@.len() - i,
    {
        let mut d = RawDoc { directives: Vec::new(), out: Vec::new(), root: Ghost(empty_scalar()) };
        proof {
            lemma_docs_take(all, i as int);
            lemma_docs_part(all, i + 1);
        }
        core::mem::swap(&mut rest[i], &mut d);
        assert(d == all[i as int]);
        assert(ds[i as int] == d@);
        let ghost ps0 = ps@;
        let (r, Ghost(g)) = doc_tags(&known, d, &mut ps, Ghost(n));
        proof {
            let a = docs_size(all.take(i as int));
            let b = doc_size(d);
            cost = cost + g + 1;
            lemma_pass_add(27, a, b, n);
            let z = b * (lg(n) + 1);
            assert(pass_room(27, b, n) == pass_room(26, b, n) + z) by (nonlinear_arith)
                requires
                    z == b * (lg(n) + 1),
                    pass_room(27, b, n) == 27 * z,
                    pass_room(26, b, n) == 26 * z,
            ;
            lemma_pass_add(1, 0, b, n);
            lemma_pass_mono(27, a + b, n, n);
        }
        match r {
            Some(e) => {
                proof {
                    assert(out@.push(e).drop_last() =~= out@);
                    assert forall|k: int| 0 <= k < i implies (#[trigger] out@[k]).placed(ps@) by {
                        assert(out@[k].placed(ps0));
                        assert forall|j: int| 0 <= j < out@[k].out@.len() implies #[trigger] from_ok(
                            tok_tag(out@[k].out@[j]),
                            out@[k].from@[j],
                            ps@,
                        ) by {
                            assert(from_ok(tok_tag(out@[k].out@[j]), out@[k].from@[j], ps0));
                        }
                    }
                }
                out.push(e);
            },
            None => {
                return (None, Ghost(cost));
            },
        }
        i += 1;
    }
    proof {
        assert(all.take(i as int) =~= all);
    }
    (Some((out, ps)), Ghost(cost))
}

} // verus!
