//! Tags, whole: [89] to [100].

#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::props::*;
#[cfg(verus_only)]
use crate::quoted::*;
#[cfg(verus_only)]
use crate::run::*;
#[cfg(verus_only)]
use pruvo_core::context::*;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::structures::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::Tag;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

/// `ns-uri-char*` or `ns-tag-char*`, before something that none of them starts.
pub proof fn run_star_uri(tag: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        inside(t, i),
        forall|j: int, o: Seq<Item>|
            inside(t, j) && uri_len(tag, t, j) > 0 ==> #[trigger] k(j, o) == none(),
    ensures
        run(g_star(uri_part(tag)), t, i, k) == k(uri_end(tag, t, i), cs(t, i, uri_end(tag, t, i))),
    decreases t.len() - i,
{
    let a = uri_part(tag);
    let m = i + uri_len(tag, t, i);
    run_star(a, t, i, k);
    run_uri_char(tag, t, i, again(a, t, i, k));
    if uri_len(tag, t, i) > 0 {
        let o = cs(t, i, m);
        lemma_uri_end(tag, t, m);
        run_star_uri(tag, t, m, pre(o, k));
        assert(again(a, t, i, k)(m, o) == run(g_star(a), t, m, pre(o, k)));
        lemma_cs_add(t, i, m, uri_end(tag, t, m));
    } else {
        assert(cs(t, i, i) =~= e());
    }
}

pub proof fn run_plus_uri(tag: bool, t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        inside(t, i),
        forall|j: int, o: Seq<Item>|
            inside(t, j) && uri_len(tag, t, j) > 0 ==> #[trigger] k(j, o) == none(),
    ensures
        run(g_plus(uri_part(tag)), t, i, k) == when(
            uri_end(tag, t, i) > i,
            k(uri_end(tag, t, i), cs(t, i, uri_end(tag, t, i))),
        ),
{
    let a = uri_part(tag);
    let m = i + uri_len(tag, t, i);
    let l = then(g_star(a), t, k);
    run_cat(a, g_star(a), t, i, k);
    run_uri_char(tag, t, i, l);
    lemma_uri_end(tag, t, i);
    if uri_len(tag, t, i) > 0 {
        let o = cs(t, i, m);
        lemma_uri_end(tag, t, m);
        run_star_uri(tag, t, m, pre(o, k));
        lemma_cs_add(t, i, m, uri_end(tag, t, m));
    }
}

/// `[ lookahead ≠ ns-tag-char ]`.
pub proof fn run_not_ahead_uri(tag: bool, t: Seq<u32>, i: int, k: K)
    ensures
        run(g_not_ahead(uri_part(tag)), t, i, k) == when(
            0 <= i <= t.len() && uri_len(tag, t, i) == 0,
            k(i, e()),
        ),
{
    let a = uri_part(tag);
    run_here(|t: Seq<u32>, i: int| !matches_from(a, t, i), t, i, k);
    if 0 <= i <= t.len() {
        let all = |j: int, o: Seq<Item>| |out: Seq<Item>| true;
        run_uri_char(tag, t, i, all);
        reveal(run);
        assert(all(i, e())(e()));
        if matches_from(a, t, i) {
            assert(run(a, t, i, all)(e()));
        }
        if uri_len(tag, t, i) > 0 {
            assert(all(i + uri_len(tag, t, i), cs(t, i, i + uri_len(tag, t, i)))(e()));
            assert(run(a, t, i, all)(e()));
        }
    }
}

// --- A text ---------------------------------------------------------------------------------------

pub open spec fn as_text() -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item| exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Text(c)
}

pub proof fn lemma_as_text(k: K, j: int, c: Seq<u32>)
    ensures
        wrapped(as_text(), k)(j, chars(c)) == k(j, seq![Item::Text(c)]),
{
    lemma_of_chars(as_text(), |c: Seq<u32>| Item::Text(c), k, j, c);
}

// --- Handles --------------------------------------------------------------------------------------

pub open spec fn words() -> spec_fn(u32) -> bool {
    |c: u32| is_ns_word_char(c)
}

/// Where the longest tag handle at `i`, a `!`, ends.
pub open spec fn handle_end(t: Seq<u32>, i: int) -> int {
    let w = cend(words(), t, i + 1);
    if w < t.len() && t[w] == 0x21 {
        w + 1
    } else {
        i + 1
    }
}

/// [89] `c-tag-handle`: the longest one, or `!` alone.
pub proof fn run_handle(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_c_tag_handle(), t, i, k) == when(
            i < t.len() && t[i] == 0x21,
            or(
                k(i + 1, seq![Item::Text(t.subrange(i, i + 1))]),
                k(handle_end(t, i), seq![Item::Text(t.subrange(i, handle_end(t, i)))]),
            ),
        ),
        i < t.len() ==> i < handle_end(t, i) <= t.len(),
{
    let named = p_c_named_tag_handle();
    let second = p_c_secondary_tag_handle();
    let first = p_c_primary_tag_handle();
    let a = g_alt(named, g_alt(second, first));
    let u = wrapped(as_text(), k);
    run_node(a, as_text(), t, i, k);
    run_alt(named, g_alt(second, first), t, i, u);
    run_alt(second, first, t, i, u);
    run_emit_ch('!', t, i, u);
    run_cat(emit_ch('!'), emit_ch('!'), t, i, u);
    run_emit_ch('!', t, i, then(emit_ch('!'), t, u));
    let mid = g_plus(emit(words()));
    let r = g_cat(mid, emit_ch('!'));
    run_cat(emit_ch('!'), r, t, i, u);
    run_emit_ch('!', t, i, then(r, t, u));
    if i < t.len() {
        lemma_cend(words(), t, i + 1);
    }
    if i < t.len() && t[i] == 0x21 {
        let b = seq![Item::Char(0x21u32)];
        let v = pre(b, u);
        let w = cend(words(), t, i + 1);
        assert(b =~= chars(t.subrange(i, i + 1)));
        lemma_as_text(k, i + 1, t.subrange(i, i + 1));
        run_emit_ch('!', t, i + 1, v);
        run_cat(mid, emit_ch('!'), t, i + 1, v);
        let l = then(emit_ch('!'), t, v);
        assert forall|j: int, o: Seq<Item>| 0 <= j <= t.len() implies #[trigger] l(j, o) == when(
            j < t.len() && t[j] == 0x21,
            v(j + 1, o + b),
        ) by {
            run_emit_ch('!', t, j, pre(o, v));
        }
        assert forall|j: int| i + 1 < j < w implies #[trigger] l(j, cs(t, i + 1, j)) == none() by {
            assert(words()(t[j]));
        }
        run_plus_emit(words(), t, i + 1, l);
        if w < t.len() && t[w] == 0x21 {
            let h = t.subrange(i, w + 1);
            assert(b + (cs(t, i + 1, w) + b) =~= chars(h));
            if w == i + 1 {
                assert(b + b =~= chars(h));
            } else {
                assert(words()(t[i + 1]));
            }
            lemma_as_text(k, w + 1, h);
        }
    }
}

// --- Tags -----------------------------------------------------------------------------------------

/// The tag at `i`, a `!`, as it is written, and where it ends.
pub open spec fn tag_at(t: Seq<u32>, i: int) -> Option<(int, Tag)> {
    if i + 1 < t.len() && t[i + 1] == 0x3C {
        let j = uri_end(false, t, i + 2);
        if i + 2 < j < t.len() && t[j] == 0x3E {
            Some((j + 1, Tag::Full(t.subrange(i + 2, j))))
        } else {
            None
        }
    } else {
        let h = handle_end(t, i);
        let j = uri_end(true, t, h);
        if j > h {
            Some((j, Tag::Shorthand { handle: t.subrange(i, h), suffix: t.subrange(h, j) }))
        } else if h == i + 1 {
            Some((h, Tag::NonSpecific))
        } else {
            None
        }
    }
}

proof fn lemma_lit2(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(g_lit(str("!<")), t, i, k) == when(
            i + 1 < t.len() && t[i] == 0x21 && t[i + 1] == 0x3C,
            k(i + 2, e()),
        ),
{
    reveal_strlit("!<");
    let s = str("!<");
    let a = g_lit::<Item>(s);
    assert(s.len() == 2 && s[0] == 0x21 && s[1] == 0x3C);
    if i + 1 < t.len() && t[i] == 0x21 && t[i + 1] == 0x3C {
        assert(t.subrange(i, i + 2) =~= s);
        assert(a(t, i, i + 2, e()));
        assert forall|j: int, o: Seq<Item>| #[trigger] a(t, i, j, o) implies j == i + 2 && o == e() by {
            assert(o =~= e());
        }
        run_one(a, t, i, k, i + 2, e());
    } else {
        assert forall|j: int, o: Seq<Item>| !#[trigger] a(t, i, j, o) by {
            if a(t, i, j, o) {
                assert(t.subrange(i, j)[0] == t[i] && t.subrange(i, j)[1] == t[i + 1]);
            }
        }
        run_none(a, t, i, k);
    }
}

proof fn run_verbatim(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_c_verbatim_tag(), t, i, k) == (if i + 1 < t.len() && t[i] == 0x21 && t[i + 1] == 0x3C {
            let j = uri_end(false, t, i + 2);
            when(
                i + 2 < j < t.len() && t[j] == 0x3E,
                k(j + 1, seq![Item::Tag(Tag::Full(t.subrange(i + 2, j)))]),
            )
        } else {
            none()
        }),
{
    let u8s = g_plus(p_ns_uri_char());
    let r = g_cat(u8s, ch('>'));
    let a = g_cat(g_lit(str("!<")), r);
    let f = |c: Seq<u32>| Item::Tag(Tag::Full(c));
    let w = |o: Seq<Item>, x: Item|
        exists|c: Seq<u32>| o == #[trigger] chars(c) && x == Item::Tag(Tag::Full(c));
    let u = wrapped(w, k);
    run_node(a, w, t, i, k);
    run_cat(g_lit(str("!<")), r, t, i, u);
    lemma_lit2(t, i, then(r, t, u));
    if i + 1 < t.len() && t[i] == 0x21 && t[i + 1] == 0x3C {
        assert(then(r, t, u)(i + 2, e()) == run(r, t, i + 2, pre(e(), u)));
        run_cat(u8s, ch('>'), t, i + 2, u);
        let l = then(ch('>'), t, u);
        assert forall|j: int, o: Seq<Item>| #[trigger] l(j, o) == when(
            0 <= j < t.len() && t[j] == 0x3E,
            u(j + 1, o),
        ) by {
            run_ch('>', t, j, pre(o, u));
            assert(o + e() =~= o);
        }
        run_plus_uri(false, t, i + 2, l);
        let j = uri_end(false, t, i + 2);
        lemma_uri_end(false, t, i + 2);
        assert(cs(t, i + 2, j) =~= chars(t.subrange(i + 2, j)));
        lemma_of_chars(w, f, k, j + 1, t.subrange(i + 2, j));
    }
}

/// `ns-tag-char+`, all there are, after a handle, as the rest of a shorthand.
proof fn run_suffix(t: Seq<u32>, h: Seq<u32>, i: int, w: spec_fn(Seq<Item>, Item) -> bool, k: K)
    requires
        inside(t, i),
        w == shorthand_items(),
    ensures
        run(
            g_cat(pruvo_yaml_spec::tree::text(g_plus(p_ns_tag_char())), g_not_ahead(p_ns_tag_char())),
            t,
            i,
            pre(seq![Item::Text(h)], wrapped(w, k)),
        ) == ({
            let j = uri_end(true, t, i);
            when(
                j > i,
                k(j, seq![Item::Tag(Tag::Shorthand { handle: h, suffix: t.subrange(i, j) })]),
            )
        }),
{
    let a = g_plus(p_ns_tag_char());
    let na = g_not_ahead(p_ns_tag_char());
    let ho = seq![Item::Text(h)];
    let u = wrapped(w, k);
    let v = pre(ho, u);
    let l = then(na, t, v);
    let m = wrapped(as_text(), l);
    let j = uri_end(true, t, i);
    run_cat(pruvo_yaml_spec::tree::text(a), na, t, i, v);
    run_node(a, as_text(), t, i, l);
    assert forall|q: int, o: Seq<Item>| #[trigger] l(q, o) == when(
        0 <= q <= t.len() && uri_len(true, t, q) == 0,
        v(q, o),
    ) by {
        run_not_ahead_uri(true, t, q, pre(o, v));
        assert(o + e() =~= o);
    }
    assert forall|q: int, o: Seq<Item>| uri_len(true, t, q) > 0 implies #[trigger] m(q, o) == none() by {
        assert(m(q, o) =~= none());
    }
    run_plus_uri(true, t, i, m);
    lemma_uri_end(true, t, i);
    if j > i {
        let s = t.subrange(i, j);
        assert(cs(t, i, j) =~= chars(s));
        lemma_as_text(l, j, s);
        let o = two_texts(h, s);
        let x = Item::Tag(Tag::Shorthand { handle: h, suffix: s });
        assert(ho + seq![Item::Text(s)] =~= o);
        assert(w(o, x));
        assert forall|y: Item| #[trigger] w(o, y) implies y == x by {
            let (h2, s2) = choose|h2: Seq<u32>, s2: Seq<u32>|
                o == #[trigger] two_texts(h2, s2) && y == Item::Tag(
                    Tag::Shorthand { handle: h2, suffix: s2 },
                );
            assert(o[0] == Item::Text(h) && o[0] == Item::Text(h2));
            assert(o[1] == Item::Text(s) && o[1] == Item::Text(s2));
        }
        wrapped_one(w, k, j, o, x);
    }
}

pub open spec fn shorthand_items() -> spec_fn(Seq<Item>, Item) -> bool {
    |o: Seq<Item>, x: Item|
        exists|h: Seq<u32>, s: Seq<u32>|
            o == #[trigger] two_texts(h, s) && x == Item::Tag(Tag::Shorthand { handle: h, suffix: s })
}

proof fn run_shorthand(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        i < t.len() && t[i] == 0x21 ==> apart(t, k),
    ensures
        run(p_c_ns_shorthand_tag(), t, i, k) == (if i < t.len() && t[i] == 0x21 {
            let h = handle_end(t, i);
            let j = uri_end(true, t, h);
            when(
                j > h,
                k(j, seq![Item::Tag(Tag::Shorthand { handle: t.subrange(i, h), suffix: t.subrange(h, j) })]),
            )
        } else {
            none()
        }),
{
    let r = g_cat(pruvo_yaml_spec::tree::text(g_plus(p_ns_tag_char())), g_not_ahead(p_ns_tag_char()));
    let a = g_cat(p_c_tag_handle(), r);
    let w = shorthand_items();
    let u = wrapped(w, k);
    run_node(a, w, t, i, k);
    run_cat(p_c_tag_handle(), r, t, i, u);
    run_handle(t, i, then(r, t, u));
    if i < t.len() && t[i] == 0x21 {
        let h = handle_end(t, i);
        lemma_cend(words(), t, i + 1);
        run_suffix(t, t.subrange(i, i + 1), i + 1, w, k);
        run_suffix(t, t.subrange(i, h), h, w, k);
        if h != i + 1 {
            // `!` alone would end before the second `!`, which nothing after a tag starts with.
            let j = uri_end(true, t, i + 1);
            assert forall|q: int| i + 1 <= q < h - 1 implies is_ns_word_char(#[trigger] t[q]) by {
                assert(words()(t[q]));
            }
            lemma_words_are_uri(t, i + 1, h - 1);
            assert(j == h - 1);
        }
    }
}

/// The characters of a handle's name are ones of a tag, up to its last `!`, which is not.
proof fn lemma_words_are_uri(t: Seq<u32>, i: int, w: int)
    requires
        0 <= i <= w < t.len(),
        t[w] == 0x21,
        forall|q: int| i <= q < w ==> is_ns_word_char(#[trigger] t[q]),
    ensures
        uri_end(true, t, i) == w,
    decreases w - i,
{
    if i < w {
        assert(is_ns_word_char(t[i]));
        lemma_words_are_uri(t, i + 1, w);
    }
}

proof fn run_non_specific(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
    ensures
        run(p_c_non_specific_tag(), t, i, k) == when(
            i < t.len() && t[i] == 0x21 && uri_len(true, t, i + 1) == 0,
            k(i + 1, seq![Item::Tag(Tag::NonSpecific)]),
        ),
{
    let na = g_not_ahead(p_ns_tag_char());
    let w = |o: Seq<Item>, x: Item| o.len() == 0 && x == Item::Tag(Tag::NonSpecific);
    let u = wrapped(w, k);
    run_node(g_cat(ch('!'), na), w, t, i, k);
    run_cat(ch('!'), na, t, i, u);
    run_ch('!', t, i, then(na, t, u));
    if i < t.len() && t[i] == 0x21 {
        assert(then(na, t, u)(i + 1, e()) == run(na, t, i + 1, pre(e(), u)));
        run_not_ahead_uri(true, t, i + 1, u);
        assert(w(e(), Item::Tag(Tag::NonSpecific)));
        wrapped_one(w, k, i + 1, e(), Item::Tag(Tag::NonSpecific));
    }
}

/// [97] `c-ns-tag-property`.
pub proof fn run_tag(t: Seq<u32>, i: int, k: K)
    requires
        0 <= i <= t.len(),
        i < t.len() && t[i] == 0x21 ==> apart(t, k),
    ensures
        run(p_c_ns_tag_property(), t, i, k) == (if i < t.len() && t[i] == 0x21 {
            match tag_at(t, i) {
                Some((j, x)) => k(j, seq![Item::Tag(x)]),
                None => none(),
            }
        } else {
            none()
        }),
        i < t.len() && t[i] == 0x21 && tag_at(t, i) is Some ==> i < (tag_at(t, i)->0).0 <= t.len(),
{
    run_alt(p_c_verbatim_tag(), g_alt(p_c_ns_shorthand_tag(), p_c_non_specific_tag()), t, i, k);
    run_alt(p_c_ns_shorthand_tag(), p_c_non_specific_tag(), t, i, k);
    run_verbatim(t, i, k);
    run_shorthand(t, i, k);
    run_non_specific(t, i, k);
    if i < t.len() && t[i] == 0x21 {
        run_handle(t, i, k);
        let h = handle_end(t, i);
        lemma_uri_end(true, t, h);
        lemma_cend(words(), t, i + 1);
        if i + 1 < t.len() && t[i + 1] == 0x3C {
            lemma_uri_end(false, t, i + 2);
        }
    }
}

} // verus!
