//! Directives: [82] to [95].

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::coll::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::node::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::quoted::wrapped_one;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use crate::split::*;
#[cfg(verus_only)]
use crate::tags::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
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

// --- Words ----------------------------------------------------------------------------------------

/// The characters `s` are at `i`.
pub open spec fn lit_at(t: Seq<u32>, i: int, s: Seq<u32>) -> bool {
    0 <= i && i + s.len() <= t.len() && forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == t[i + k]
}

pub proof fn run_lit(s: Seq<u32>, t: Seq<u32>, i: int, k: K)
    ensures
        run(g_lit(s), t, i, k) == when(lit_at(t, i, s), k(i + s.len(), e())),
{
    if lit_at(t, i, s) {
        assert(t.subrange(i, i + s.len()) =~= s);
        assert forall|j: int, o: Seq<Item>|
            0 <= i <= j <= t.len() && #[trigger] g_lit::<Item>(s)(t, i, j, o) implies o == e() by {
            assert(o =~= e());
        }
        run_one(g_lit(s), t, i, k, i + s.len(), e());
    } else {
        assert forall|j: int, o: Seq<Item>| !(0 <= i <= j <= t.len() && #[trigger] g_lit::<Item>(s)(t, i, j, o)) by {
            if g_lit::<Item>(s)(t, i, j, o) {
                assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] == t[i + k] by {
                    assert(t.subrange(i, j)[k] == t[i + k]);
                }
            }
        }
        run_none(g_lit(s), t, i, k);
    }
}

pub open spec fn yaml_name() -> Seq<u32> {
    seq![0x59, 0x41, 0x4D, 0x4C]
}

pub open spec fn tag_name() -> Seq<u32> {
    seq![0x54, 0x41, 0x47]
}

proof fn lemma_names()
    ensures
        str("YAML") == yaml_name(),
        str("TAG") == tag_name(),
{
    reveal_strlit("YAML");
    reveal_strlit("TAG");
    assert(str("YAML") =~= yaml_name());
    assert(str("TAG") =~= tag_name());
}

pub open spec fn ns() -> spec_fn(u32) -> bool {
    |c: u32| is_ns_char(c)
}

pub open spec fn digits() -> spec_fn(u32) -> bool {
    |c: u32| is_ns_dec_digit(c)
}

/// What follows the last word of a line: comments, and then `k`.
pub open spec fn ends_line(t: Seq<u32>, k: K) -> bool {
    forall|j: int, o: Seq<Item>| #![trigger k(j, o)]
        inside(t, j) && (j < t.len() && is_ns_char(t[j]) || solid(t, wend(t, j))) ==> k(j, o) == none()
}

proof fn lemma_ends_line(t: Seq<u32>, k: K)
    ensures
        ends_line(t, comments_k(t, k)),
{
    let m = comments_k(t, k);
    assert forall|j: int, o: Seq<Item>|
        inside(t, j) && (j < t.len() && is_ns_char(t[j]) || solid(t, wend(t, j))) implies #[trigger] m(j, o)
        == none() by {
        lemma_cend(whites(), t, j);
        lemma_line_solid(t, j);
        if j < t.len() && is_ns_char(t[j]) {
            lemma_word_no_break(t, j);
        }
    }
}

/// `text( c+ )`, where the next part cannot start with a `c`.
proof fn run_text_plus(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        forall|j: int, o: Seq<Item>| i < j < cend(c, t, i) ==> #[trigger] k(j, o) == none(),
    ensures
        run(text(g_plus(emit(c))), t, i, k) == when(
            cend(c, t, i) > i,
            k(cend(c, t, i), seq![Item::Text(t.subrange(i, cend(c, t, i)))]),
        ),
{
    let u = wrapped(as_text(), k);
    run_node(g_plus(emit(c)), as_text(), t, i, k);
    assert forall|j: int| i < j < cend(c, t, i) implies #[trigger] u(j, cs(t, i, j)) == none() by {
        lemma_as_text(k, j, t.subrange(i, j));
        assert(k(j, seq![Item::Text(t.subrange(i, j))]) == none());
    }
    run_plus_emit(c, t, i, u);
    lemma_as_text(k, cend(c, t, i), t.subrange(i, cend(c, t, i)));
}

// --- %YAML ----------------------------------------------------------------------------------------

/// The version at `i`: where it ends, and its two numbers.
pub open spec fn version_at(t: Seq<u32>, i: int) -> Option<(int, Directive)> {
    let a = cend(digits(), t, i);
    let b = cend(digits(), t, a + 1);
    if a > i && a < t.len() && t[a] == 0x2E && b > a + 1 {
        Some((b, Directive::Yaml { major: t.subrange(i, a), minor: t.subrange(a + 1, b) }))
    } else {
        None
    }
}

pub open spec fn as_yaml() -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item|
        exists|m: Seq<u32>, n: Seq<u32>|
            o == #[trigger] two_texts(m, n) && x == Item::Directive(
                Directive::Yaml { major: m, minor: n },
            )
}

proof fn lemma_as_yaml(k: K, j: int, m: Seq<u32>, n: Seq<u32>)
    ensures
        wrapped(as_yaml(), k)(j, two_texts(m, n)) == k(
            j,
            seq![Item::Directive(Directive::Yaml { major: m, minor: n })],
        ),
{
    let x = Item::Directive(Directive::Yaml { major: m, minor: n });
    let o = two_texts(m, n);
    assert(as_yaml()(o, x));
    assert forall|y: Item| #[trigger] as_yaml()(o, y) implies y == x by {
        let (a, b) = choose|a: Seq<u32>, b: Seq<u32>|
            o == #[trigger] two_texts(a, b) && y == Item::Directive(
                Directive::Yaml { major: a, minor: b },
            );
        assert(o[0] == two_texts(a, b)[0] && o[1] == two_texts(a, b)[1]);
    }
    wrapped_one(as_yaml(), k, j, o, x);
}

proof fn run_version(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        ends_line(t, k),
    ensures
        run(p_ns_yaml_version(), t, i, wrapped(as_yaml(), k)) == match version_at(t, i) {
            Some((j, d)) => k(j, seq![Item::Directive(d)]),
            None => none(),
        },
{
    let u = wrapped(as_yaml(), k);
    let c = |c: u32| is_ns_dec_digit(c);
    assert(c == digits());
    let d = text(g_plus(emit(c)));
    let r = g_cat(ch('.'), d);
    let l = then(r, t, u);
    let a = cend(c, t, i);
    lemma_cend(c, t, i);
    run_cat(d, r, t, i, u);
    assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] l(j, o) == when(
        j < t.len() && t[j] == 0x2E,
        run(d, t, j + 1, pre(o, u)),
    ) by {
        run_cat(ch('.'), d, t, j, pre(o, u));
        run_ch('.', t, j, then(d, t, pre(o, u)));
    }
    run_text_plus(c, t, i, l);
    if a > i && a < t.len() && t[a] == 0x2E {
        let o = seq![Item::Text(t.subrange(i, a))];
        let m = pre(o, u);
        let b = cend(c, t, a + 1);
        lemma_cend(c, t, a + 1);
        assert forall|j: int, p: Seq<Item>| a + 1 < j < b implies #[trigger] m(j, p) == none() by {
            assert(c(t[j - 1]) && c(t[j]));
            assert forall|x: Item| k(j, seq![x]) == none() by {}
            lemma_none_wrapped_one(as_yaml(), k, j, o + p);
        }
        run_text_plus(c, t, a + 1, m);
        assert(o + seq![Item::Text(t.subrange(a + 1, b))] =~= two_texts(
            t.subrange(i, a),
            t.subrange(a + 1, b),
        ));
        lemma_as_yaml(k, b, t.subrange(i, a), t.subrange(a + 1, b));
    }
}

pub proof fn lemma_none_wrapped_one(w: spec_fn(Seq<Item>, Item) -> bool, k: K, j: int, o: Seq<Item>)
    requires
        forall|x: Item| #[trigger] k(j, seq![x]) == none(),
    ensures
        wrapped(w, k)(j, o) == none(),
{
    assert(wrapped(w, k)(j, o) =~= none());
}

/// A name, blanks, and then `b` right after them.
proof fn run_name(s: Seq<u32>, b: P, t: Seq<u32>, i: int, u: K)
    requires
        0 <= i <= t.len(),
        s.len() > 0,
        is_ns_char(s[s.len() - 1]),
        forall|j: int| 0 <= j < t.len() && is_s_white(t[j]) ==> #[trigger] run(b, t, j, u) == none(),
    ensures
        run(g_cat(g_lit(s), g_cat(p_s_separate_in_line(), b)), t, i, u) == ({
            let m = i + s.len();
            when(lit_at(t, i, s) && wend(t, m) > m, run(b, t, wend(t, m), u))
        }),
{
    let sp = p_s_separate_in_line();
    let r = g_cat(sp, b);
    let m = i + s.len();
    run_cat(g_lit(s), r, t, i, u);
    run_lit(s, t, i, then(r, t, u));
    if lit_at(t, i, s) {
        assert(s[s.len() - 1] == t[i + (s.len() - 1)]);
        assert(then(r, t, u)(m, e()) == run(r, t, m, pre(e(), u)));
        run_cat(sp, b, t, m, u);
        let v = then(b, t, u);
        lemma_cend(whites(), t, m);
        assert forall|j: int| m <= j < wend(t, m) implies #[trigger] v(j, e()) == none() by {
            assert(whites()(t[j]));
        }
        run_separate_in_line(t, m, v);
        assert(!starts_line(t, m));
    }
}


// --- %TAG -----------------------------------------------------------------------------------------

/// The handle and the prefix at `i`, and where they end.
pub open spec fn handle_and_prefix(t: Seq<u32>, i: int) -> Option<(int, Directive)> {
    let h = handle_end(t, i);
    let v = wend(t, h);
    let z = uri_end(false, t, v);
    if 0 <= i < t.len() && t[i] == 0x21 && v > h && v < t.len() && (t[v] == 0x21 || uri_len(true, t, v)
        > 0) {
        Some((z, Directive::Tag { handle: t.subrange(i, h), prefix: t.subrange(v, z) }))
    } else {
        None
    }
}

pub open spec fn as_tag_directive() -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item|
        exists|h: Seq<u32>, p: Seq<u32>|
            o == #[trigger] two_texts(h, p) && x == Item::Directive(
                Directive::Tag { handle: h, prefix: p },
            )
}

proof fn lemma_as_tag_directive(k: K, j: int, m: Seq<u32>, n: Seq<u32>)
    ensures
        wrapped(as_tag_directive(), k)(j, two_texts(m, n)) == k(
            j,
            seq![Item::Directive(Directive::Tag { handle: m, prefix: n })],
        ),
{
    let x = Item::Directive(Directive::Tag { handle: m, prefix: n });
    let o = two_texts(m, n);
    assert(as_tag_directive()(o, x));
    assert forall|y: Item| #[trigger] as_tag_directive()(o, y) implies y == x by {
        let (a, b) = choose|a: Seq<u32>, b: Seq<u32>|
            o == #[trigger] two_texts(a, b) && y == Item::Directive(
                Directive::Tag { handle: a, prefix: b },
            );
        assert(o[0] == two_texts(a, b)[0] && o[1] == two_texts(a, b)[1]);
    }
    wrapped_one(as_tag_directive(), k, j, o, x);
}

proof fn lemma_uri_single(t: Seq<u32>, v: int)
    ensures
        uri_len(true, t, v) > 0 ==> uri_len(false, t, v) == uri_len(true, t, v) && inside(
            t,
            v + uri_len(true, t, v),
        ),
        0 <= v < t.len() && t[v] == 0x21 ==> uri_len(false, t, v) == 1,
{
}

/// [93] `ns-tag-prefix`.
proof fn run_prefix(t: Seq<u32>, v: int, m: Seq<u32>, k: K)
    requires
        0 <= v <= t.len(),
        ends_line(t, k),
    ensures
        run(p_ns_tag_prefix(), t, v, pre(seq![Item::Text(m)], wrapped(as_tag_directive(), k))) == when(
            v < t.len() && (t[v] == 0x21 || uri_len(true, t, v) > 0),
            k(
                uri_end(false, t, v),
                seq![
                    Item::Directive(
                        Directive::Tag { handle: m, prefix: t.subrange(v, uri_end(false, t, v)) },
                    ),
                ],
            ),
        ),
{
    let l = p_c_ns_local_tag_prefix();
    let g = p_ns_global_tag_prefix();
    let st = g_star(p_ns_uri_char());
    let mo = seq![Item::Text(m)];
    let w = pre(mo, wrapped(as_tag_directive(), k));
    let u = wrapped(as_text(), w);
    let z = uri_end(false, t, v);
    run_node(g_alt(l, g), as_text(), t, v, w);
    run_alt(l, g, t, v, u);
    let s = then(st, t, u);
    run_cat(emit_ch('!'), st, t, v, u);
    run_emit_ch('!', t, v, s);
    run_cat(p_ns_tag_char(), st, t, v, u);
    run_uri_char(true, t, v, s);
    lemma_uri_single(t, v);
    if v < t.len() && (t[v] == 0x21 || uri_len(true, t, v) > 0) {
        let q = v + uri_len(false, t, v);
        let o = cs(t, v, q);
        if t[v] == 0x21 {
            lemma_cs_one(t, v);
        }
        let x = pre(o, u);
        assert forall|j: int, p: Seq<Item>| inside(t, j) && uri_len(false, t, j) > 0 implies #[trigger] x(
            j,
            p,
        ) == none() by {
            assert forall|y: Item| #[trigger] w(j, seq![y]) == none() by {
                lemma_none_wrapped_one(as_tag_directive(), k, j, mo + seq![y]);
            }
            lemma_none_wrapped_one(as_text(), w, j, o + p);
        }
        run_star_uri(false, t, q, x);
        lemma_uri_end(false, t, q);
        lemma_cs_add(t, v, q, z);
        lemma_as_text(w, z, t.subrange(v, z));
        assert(mo + seq![Item::Text(t.subrange(v, z))] =~= two_texts(m, t.subrange(v, z)));
        lemma_as_tag_directive(k, z, m, t.subrange(v, z));
    }
}

proof fn run_handle_and_prefix(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        ends_line(t, k),
    ensures
        run(
            cat3(p_c_tag_handle(), p_s_separate_in_line(), p_ns_tag_prefix()),
            t,
            i,
            wrapped(as_tag_directive(), k),
        ) == match handle_and_prefix(t, i) {
            Some((j, d)) => k(j, seq![Item::Directive(d)]),
            None => none(),
        },
{
    let u = wrapped(as_tag_directive(), k);
    let sp = p_s_separate_in_line();
    let pf = p_ns_tag_prefix();
    let r = g_cat(sp, pf);
    let l = then(r, t, u);
    run_cat(p_c_tag_handle(), r, t, i, u);
    run_handle(t, i, l);
    if i < t.len() && t[i] == 0x21 {
        assert forall|h: int, m: Seq<u32>| i < h <= t.len() && t[h - 1] == 0x21 implies #[trigger] l(
            h,
            seq![Item::Text(m)],
        ) == when(
            wend(t, h) > h,
            run(pf, t, wend(t, h), pre(seq![Item::Text(m)], u)),
        ) by {
            let v = pre(seq![Item::Text(m)], u);
            run_cat(sp, pf, t, h, v);
            let x = then(pf, t, v);
            lemma_cend(whites(), t, h);
            assert forall|j: int| h <= j < wend(t, h) implies #[trigger] x(j, e()) == none() by {
                assert(whites()(t[j]));
                run_prefix(t, j, m, k);
            }
            run_separate_in_line(t, h, x);
        }
        let h = handle_end(t, i);
        lemma_cend(words(), t, i + 1);
        if h != i + 1 {
            assert(words()(t[i + 1]) || t[i + 1] == 0x21);
            assert(wend(t, i + 1) == i + 1);
        }
        lemma_cend(whites(), t, h);
        run_prefix(t, wend(t, h), t.subrange(i, h), k);
    }
}

// --- Others ---------------------------------------------------------------------------------------

/// The parameters of a reserved directive after what ends at `i`, and where they end.
pub open spec fn parameters(t: Seq<u32>, i: int) -> (int, Seq<Seq<u32>>)
    decreases t.len() - i,
{
    let v = wend(t, i);
    let z = cend(ns(), t, v);
    if 0 <= i < v < z <= t.len() && t[v] != 0x23 {
        let r = parameters(t, z);
        (r.0, seq![t.subrange(v, z)] + r.1)
    } else {
        (i, Seq::empty())
    }
}

proof fn run_parameters(t: Seq<u32>, i: int, k: K)
    requires
        inside(t, i),
        ends_line(t, k),
    ensures
        run(g_star(g_cat(p_s_separate_in_line(), p_ns_directive_parameter())), t, i, k) == k(
            parameters(t, i).0,
            texts(parameters(t, i).1),
        ),
        inside(t, parameters(t, i).0),
    decreases t.len() - i,
{
    let c = ns();
    let sp = p_s_separate_in_line();
    let tx = g_cat(g_not_ahead(ch('#')), g_plus(emit(c)));
    let pp = p_ns_directive_parameter();
    assert(c == (|c: u32| is_ns_char(c)));
    assert(pp == text(tx));
    let a = g_cat(sp, pp);
    let ag = again(a, t, i, k);
    let v = wend(t, i);
    let z = cend(c, t, v);
    lemma_cend(whites(), t, i);
    lemma_cend(c, t, v);
    run_star(a, t, i, k);
    run_cat(sp, pp, t, i, ag);
    let x = then(pp, t, ag);
    let u = wrapped(as_text(), ag);
    assert forall|j: int| 0 <= j <= t.len() implies #[trigger] x(j, e()) == when(
        !(j < t.len() && t[j] == 0x23),
        run(g_plus(emit(c)), t, j, u),
    ) by {
        run_node(tx, as_text(), t, j, ag);
        run_cat(g_not_ahead(ch('#')), g_plus(emit(c)), t, j, u);
        run_not_ahead_class(|x: u32| x == '#' as u32, t, j, then(g_plus(emit(c)), t, u));
    }
    assert forall|j: int| i <= j < v implies #[trigger] x(j, e()) == none() by {
        assert(whites()(t[j]));
        run_cat(emit(c), g_star(emit(c)), t, j, u);
        run_emits(c, t, j, then(g_star(emit(c)), t, u));
    }
    assert(!starts_line(t, i));
    run_separate_in_line(t, i, x);
    assert(texts(Seq::empty()) =~= e());
    if v > i && z > v && t[v] != 0x23 {
        assert(solid(t, v));
        assert forall|j: int| v < j < z implies #[trigger] u(j, cs(t, v, j)) == none() by {
            assert(c(t[j - 1]) && c(t[j]));
            lemma_no_gap(0, t, j);
            assert forall|y: Item| #[trigger] ag(j, seq![y]) == none() by {
                lemma_parameters_stop(t, j, pre(seq![y], k));
            }
            lemma_none_wrapped_one(as_text(), ag, j, cs(t, v, j));
        }
        run_plus_emit(c, t, v, u);
        lemma_as_text(ag, z, t.subrange(v, z));
        assert(c(t[z - 1]));
        let o = seq![Item::Text(t.subrange(v, z))];
        run_parameters(t, z, pre(o, k));
        let r = parameters(t, z);
        assert(texts(seq![t.subrange(v, z)] + r.1) =~= o + texts(r.1));
    } else if v > i {
        run_cat(emit(c), g_star(emit(c)), t, v, u);
        run_emits(c, t, v, then(g_star(emit(c)), t, u));
    }
}

/// Inside a word there is no end, and no blank before another parameter.
proof fn lemma_parameters_stop(t: Seq<u32>, j: int, k: K)
    requires
        inside(t, j),
        j < t.len(),
        is_ns_char(t[j]),
        ends_line(t, k),
    ensures
        run(g_star(g_cat(p_s_separate_in_line(), p_ns_directive_parameter())), t, j, k) == none(),
{
    let sp = p_s_separate_in_line();
    let pp = p_ns_directive_parameter();
    let a = g_cat(sp, pp);
    run_star(a, t, j, k);
    run_cat(sp, pp, t, j, again(a, t, j, k));
    lemma_no_gap(0, t, j);
    lemma_cend(whites(), t, j);
    run_separate_in_line(t, j, then(pp, t, again(a, t, j, k)));
}


// --- Directives -----------------------------------------------------------------------------------

pub open spec fn as_reserved() -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item|
        exists|n: Seq<u32>, ps: Seq<Seq<u32>>|
            o == #[trigger] texts(seq![n] + ps) && x == Item::Directive(
                Directive::Reserved { name: n, parameters: ps },
            )
}

proof fn lemma_as_reserved(k: K, j: int, m: Seq<u32>, ps: Seq<Seq<u32>>)
    ensures
        wrapped(as_reserved(), k)(j, texts(seq![m] + ps)) == k(
            j,
            seq![Item::Directive(Directive::Reserved { name: m, parameters: ps })],
        ),
{
    let x = Item::Directive(Directive::Reserved { name: m, parameters: ps });
    let o = texts(seq![m] + ps);
    assert(as_reserved()(o, x));
    assert forall|y: Item| #[trigger] as_reserved()(o, y) implies y == x by {
        let (a, bs) = choose|a: Seq<u32>, bs: Seq<Seq<u32>>|
            o == #[trigger] texts(seq![a] + bs) && y == Item::Directive(
                Directive::Reserved { name: a, parameters: bs },
            );
        let p = seq![m] + ps;
        let q = seq![a] + bs;
        assert(texts(p).len() == texts(q).len());
        assert forall|i: int| 0 <= i < p.len() implies p[i] == q[i] by {
            assert(texts(p)[i] == Item::Text(p[i]));
            assert(texts(q)[i] == Item::Text(q[i]));
        }
        assert(p =~= q);
        assert(p[0] == q[0]);
        assert(ps =~= p.drop_first());
        assert(bs =~= q.drop_first());
    }
    wrapped_one(as_reserved(), k, j, o, x);
}

/// The directive whose name starts at `i`, after its `%`, and where it ends.
pub open spec fn directive_at(t: Seq<u32>, i: int) -> Option<(int, Directive)> {
    let a = cend(ns(), t, i);
    let name = t.subrange(i, a);
    let v = wend(t, a);
    if !(0 <= i < a <= t.len()) {
        None
    } else if name == yaml_name() {
        if v > a {
            version_at(t, v)
        } else {
            None
        }
    } else if name == tag_name() {
        if v > a {
            handle_and_prefix(t, v)
        } else {
            None
        }
    } else {
        let r = parameters(t, a);
        Some((r.0, Directive::Reserved { name, parameters: r.1 }))
    }
}

/// `s` as a whole word at `i`.
proof fn lemma_whole_word(t: Seq<u32>, i: int, s: Seq<u32>)
    requires
        0 <= i <= t.len(),
        forall|k: int| 0 <= k < s.len() ==> is_ns_char(#[trigger] s[k]),
    ensures
        ({
            let a = cend(ns(), t, i);
            let m = i + s.len();
            &&& (lit_at(t, i, s) && !(m < t.len() && is_ns_char(t[m]))) <==> t.subrange(i, a) == s
        }),
{
    let a = cend(ns(), t, i);
    let m = i + s.len();
    lemma_cend(ns(), t, i);
    if lit_at(t, i, s) && !(m < t.len() && is_ns_char(t[m])) {
        assert forall|k: int| i <= k < m implies ns()(#[trigger] t[k]) by {
            assert(s[k - i] == t[i + (k - i)]);
        }
        lemma_cend_is(ns(), t, i, m);
        assert(t.subrange(i, a) =~= s);
    }
    if t.subrange(i, a) == s {
        assert(a == m);
        assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] == t[i + k] by {
            assert(t.subrange(i, a)[k] == t[i + k]);
        }
    }
}

proof fn run_yaml_directive(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        ends_line(t, k),
    ensures
        run(p_ns_yaml_directive(), t, i, k) == ({
            let a = cend(ns(), t, i);
            if t.subrange(i, a) == yaml_name() && wend(t, a) > a {
                match version_at(t, wend(t, a)) {
                    Some((j, d)) => k(j, seq![Item::Directive(d)]),
                    None => none(),
                }
            } else {
                none()
            }
        }),
{
    let u = wrapped(as_yaml(), k);
    let b = p_ns_yaml_version();
    let m = i + 4;
    lemma_names();
    lemma_whole_word(t, i, yaml_name());
    run_node(
        g_cat(g_lit(str("YAML")), g_cat(p_s_separate_in_line(), b)),
        as_yaml(),
        t,
        i,
        k,
    );
    assert forall|j: int| 0 <= j < t.len() && is_s_white(t[j]) implies #[trigger] run(b, t, j, u) == none() by {
        run_version(t, j, k);
    }
    run_name(yaml_name(), b, t, i, u);
    if lit_at(t, i, yaml_name()) {
        lemma_cend(whites(), t, m);
        run_version(t, wend(t, m), k);
        if t.subrange(i, cend(ns(), t, i)) == yaml_name() {
            lemma_cend(ns(), t, i);
            assert(cend(ns(), t, i) == m);
        }
    }
}

proof fn run_tag_directive(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        ends_line(t, k),
    ensures
        run(p_ns_tag_directive(), t, i, k) == ({
            let a = cend(ns(), t, i);
            if t.subrange(i, a) == tag_name() && wend(t, a) > a {
                match handle_and_prefix(t, wend(t, a)) {
                    Some((j, d)) => k(j, seq![Item::Directive(d)]),
                    None => none(),
                }
            } else {
                none()
            }
        }),
{
    let u = wrapped(as_tag_directive(), k);
    let b = cat3(p_c_tag_handle(), p_s_separate_in_line(), p_ns_tag_prefix());
    let m = i + 3;
    lemma_names();
    lemma_whole_word(t, i, tag_name());
    run_node(
        g_cat(g_lit(str("TAG")), g_cat(p_s_separate_in_line(), b)),
        as_tag_directive(),
        t,
        i,
        k,
    );
    assert forall|j: int| 0 <= j < t.len() && is_s_white(t[j]) implies #[trigger] run(b, t, j, u) == none() by {
        run_handle_and_prefix(t, j, k);
    }
    run_name(tag_name(), b, t, i, u);
    if lit_at(t, i, tag_name()) {
        lemma_cend(whites(), t, m);
        run_handle_and_prefix(t, wend(t, m), k);
        if t.subrange(i, cend(ns(), t, i)) == tag_name() {
            lemma_cend(ns(), t, i);
            assert(cend(ns(), t, i) == m);
        }
    }
}

/// Whether [the added condition] `yaml_or_tag` holds at `i`.
proof fn lemma_yaml_or_tag(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        matches_from(yaml_or_tag(), t, i) == ({
            let name = t.subrange(i, cend(ns(), t, i));
            name == yaml_name() || name == tag_name()
        }),
{
    let c = |c: u32| is_ns_char(c);
    let na = g_not_ahead::<Item>(skip(c));
    let ls = g_alt(g_lit::<Item>(str("YAML")), g_lit(str("TAG")));
    let all = |j: int, o: Seq<Item>| |out: Seq<Item>| true;
    let l = then(na, t, all);
    lemma_names();
    lemma_whole_word(t, i, yaml_name());
    lemma_whole_word(t, i, tag_name());
    run_cat(ls, na, t, i, all);
    run_alt(g_lit(str("YAML")), g_lit(str("TAG")), t, i, l);
    run_lit(yaml_name(), t, i, l);
    run_lit(tag_name(), t, i, l);
    assert forall|j: int| #[trigger] l(j, e()) == when(
        0 <= j <= t.len() && !(j < t.len() && is_ns_char(t[j])),
        all(j, e()),
    ) by {
        run_not_ahead_class(c, t, j, pre(e(), all));
    }
    assert(l(i + 4, e()) == when(
        0 <= i + 4 <= t.len() && !(i + 4 < t.len() && is_ns_char(t[i + 4])),
        all(i + 4, e()),
    ));
    assert(l(i + 3, e()) == when(
        0 <= i + 3 <= t.len() && !(i + 3 < t.len() && is_ns_char(t[i + 3])),
        all(i + 3, e()),
    ));
    let name = t.subrange(i, cend(ns(), t, i));
    let g = run(yaml_or_tag(), t, i, all);
    assert(g(e()) == (name == yaml_name() || name == tag_name())) by {
        assert(all(i + 4, e())(e()));
        assert(all(i + 3, e())(e()));
        assert(!none()(e()));
    }
    reveal(run);
    if matches_from(yaml_or_tag(), t, i) {
        let (j, o) = choose|j: int, o: Seq<Item>|
            i <= j <= t.len() && #[trigger] yaml_or_tag()(t, i, j, o);
        assert(all(j, o)(e()));
    }
}

proof fn run_reserved_directive(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        ends_line(t, k),
    ensures
        run(p_ns_reserved_directive(), t, i, k) == ({
            let a = cend(ns(), t, i);
            let name = t.subrange(i, a);
            let r = parameters(t, a);
            when(
                a > i && name != yaml_name() && name != tag_name(),
                k(r.0, seq![Item::Directive(Directive::Reserved { name, parameters: r.1 })]),
            )
        }),
{
    let c = ns();
    let u = wrapped(as_reserved(), k);
    let na = g_not_ahead::<Item>(yaml_or_tag());
    let nm = p_ns_directive_name();
    let st = g_star(g_cat(p_s_separate_in_line(), p_ns_directive_parameter()));
    let a = cend(c, t, i);
    let name = t.subrange(i, a);
    lemma_cend(c, t, i);
    lemma_yaml_or_tag(t, i);
    run_node(g_cat(na, g_cat(nm, st)), as_reserved(), t, i, k);
    run_cat(na, g_cat(nm, st), t, i, u);
    run_here(|t: Seq<u32>, i: int| !matches_from(yaml_or_tag(), t, i), t, i, then(g_cat(nm, st), t, u));
    assert(then(g_cat(nm, st), t, u)(i, e()) == run(g_cat(nm, st), t, i, pre(e(), u)));
    run_cat(nm, st, t, i, u);
    let l = then(st, t, u);
    assert(c == (|c: u32| is_ns_char(c)));
    assert forall|o: Seq<Item>| ends_line(t, #[trigger] pre(o, u)) by {
        let m = pre(o, u);
        assert forall|j: int, p: Seq<Item>|
            inside(t, j) && (j < t.len() && is_ns_char(t[j]) || solid(t, wend(t, j))) implies #[trigger] m(
            j,
            p,
        ) == none() by {
            lemma_none_wrapped_one(as_reserved(), k, j, o + p);
        }
    }
    assert forall|j: int, o: Seq<Item>| i < j < a implies #[trigger] l(j, o) == none() by {
        assert(c(t[j - 1]) && c(t[j]));
        lemma_parameters_stop(t, j, pre(o, u));
    }
    run_text_plus(c, t, i, l);
    if a > i {
        assert(c(t[a - 1]));
        let o = seq![Item::Text(name)];
        let r = parameters(t, a);
        run_parameters(t, a, pre(o, u));
        assert(o + texts(r.1) =~= texts(seq![name] + r.1));
        lemma_as_reserved(k, r.0, name, r.1);
    }
}

/// [82] `l-directive`.
pub proof fn run_directive(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        absorbs_all(t, k),
    ensures
        run(p_l_directive(), t, i, k) == (if i < t.len() && t[i] == 0x25 {
            match directive_at(t, i + 1) {
                Some((j, d)) => comments_k(t, k)(j, seq![Item::Directive(d)]),
                None => none(),
            }
        } else {
            none()
        }),
{
    let y = p_ns_yaml_directive();
    let g = p_ns_tag_directive();
    let r = p_ns_reserved_directive();
    let cm = p_s_l_comments();
    let a = g_alt(y, g_alt(g, r));
    let kt = then(cm, t, k);
    let kc = comments_k(t, k);
    let l = then(g_cat(a, cm), t, k);
    run_cat(ch('%'), g_cat(a, cm), t, i, k);
    run_ch('%', t, i, l);
    if i < t.len() && t[i] == 0x25 {
        assert(l(i + 1, e()) == run(g_cat(a, cm), t, i + 1, pre(e(), k)));
        run_cat(a, cm, t, i + 1, k);
        lemma_comments_k(t, k);
        lemma_ends_line(t, k);
        run_same(a, a, t, i + 1, kt, kc);
        run_alt(y, g_alt(g, r), t, i + 1, kc);
        run_alt(g, r, t, i + 1, kc);
        run_yaml_directive(t, i + 1, kc);
        run_tag_directive(t, i + 1, kc);
        run_reserved_directive(t, i + 1, kc);
        lemma_cend(ns(), t, i + 1);
        assert(yaml_name().len() == 4 && tag_name().len() == 3);
        assert(t.subrange(i + 1, i + 1).len() == 0);
    }
}

} // verus!
