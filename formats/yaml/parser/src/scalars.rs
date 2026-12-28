//! Block scalars as nodes: [170] and [174], put together.

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::content::*;
#[cfg(verus_only)]
use crate::folded::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::quoted::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::Chomp;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// The scalar with the characters `c`.
pub open spec fn scalar_of(c: Seq<u32>, plain: bool) -> Node {
    Node::Scalar { props: no_props(), text: joined(c), plain }
}

/// Characters become one scalar.
pub proof fn lemma_as_scalar(plain: bool, k: K, j: int, c: Seq<u32>)
    ensures
        wrapped(as_scalar(plain), k)(j, chars(c)) == k(j, seq![Item::Node(scalar_of(c, plain))]),
{
    let w = as_scalar(plain);
    let x = Item::Node(scalar_of(c, plain));
    assert(w(chars(c), x));
    assert forall|y: Item| #[trigger] w(chars(c), y) implies y == x by {
        let d = choose|d: Seq<u32>|
            chars(c) == #[trigger] chars(d) && y == Item::Node(
                Node::Scalar { props: no_props(), text: joined(d), plain },
            );
        lemma_chars_inj(c, d);
    }
    wrapped_one(w, k, j, chars(c), x);
}

pub proof fn lemma_absorbs_wrapped(w: spec_fn(Seq<Item>, Item) -> bool, t: Seq<u32>, k: K)
    requires
        absorbs_all(t, k),
    ensures
        absorbs_all(t, wrapped(w, k)),
{
    let m = wrapped(w, k);
    assert forall|i: int, o: Seq<Item>|
        0 <= i <= t.len() && (starts_line(t, i) || i == t.len()) && rest_of_line(t, i) is Some implies or(
        #[trigger] m(i, o),
        m(rest_of_line(t, i)->0, o),
    ) == m(rest_of_line(t, i)->0, o) by {
        let q = rest_of_line(t, i)->0;
        assert forall|out: Seq<Item>| #[trigger] or(m(i, o), m(q, o))(out) == m(q, o)(out) by {
            if m(i, o)(out) {
                let x = choose|x: Item| #[trigger] w(o, x) && k(i, seq![x])(out);
                assert(or(k(i, seq![x]), k(q, seq![x]))(out));
            }
        }
        assert(or(m(i, o), m(q, o)) =~= m(q, o));
    }
}

/// What the block scalar at `i`, a `|` or a `>`, says in a node at the indentation `n`, and where it ends.
pub open spec fn block_scalar_at(n: int, t: Seq<u32>, i: int) -> Read {
    match scalar_start(n, t, i + 1) {
        Some((c, q, w)) => with_end(
            if t[i] == 0x7C {
                literal_lines(w, t, q)
            } else {
                folded_lines(w, t, q)
            },
            w,
            c,
            t,
            q,
        ),
        None => None,
    }
}

/// `c-l+literal(n) | c-l+folded(n)`.
pub proof fn run_block_scalars(n: int, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        n >= -1,
        absorbs_all(t, k),
    ensures
        run(g_alt(p_c_l_literal(n), p_c_l_folded(n)), t, i, k) == (if i < t.len() && (t[i] == 0x7C || t[i]
            == 0x3E) {
            match block_scalar_at(n, t, i) {
                Some((j, x)) => k(j, seq![Item::Node(scalar_of(x, false))]),
                None => none(),
            }
        } else {
            none()
        }),
{
    let lit = |w: int, c: Chomp| p_l_literal_content(w, c);
    let fol = |w: int, c: Chomp| p_l_folded_content(w, c);
    let a = block_scalar(lit, n);
    let b = block_scalar(fol, n);
    let u = wrapped(as_scalar(false), k);
    run_alt(p_c_l_literal(n), p_c_l_folded(n), t, i, k);
    run_cat(ch('|'), a, t, i, k);
    run_cat(ch('>'), b, t, i, k);
    run_ch('|', t, i, then(a, t, k));
    run_ch('>', t, i, then(b, t, k));
    if i < t.len() && (t[i] == 0x7C || t[i] == 0x3E) {
        assert(then(a, t, k)(i + 1, e()) == run(a, t, i + 1, pre(e(), k)));
        assert(then(b, t, k)(i + 1, e()) == run(b, t, i + 1, pre(e(), k)));
        run_block_scalar(lit, n, t, i + 1, k);
        run_block_scalar(fol, n, t, i + 1, k);
        lemma_absorbs_wrapped(as_scalar(false), t, k);
        if scalar_start(n, t, i + 1) is Some {
            let (c, q, w) = scalar_start(n, t, i + 1)->0;
            run_literal(w, c, t, q, u);
            run_folded_content(w, c, t, q, u);
            if block_scalar_at(n, t, i) is Some {
                let (j, x) = block_scalar_at(n, t, i)->0;
                lemma_as_scalar(false, k, j, x);
            }
        }
    }
}

} // verus!
