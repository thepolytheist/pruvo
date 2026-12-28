//! The windowed matcher of decision 0015 (`interp::wends`) against a brute-force reference: each
//! case in `cases()` (literals, classes, `cat`, `cat3`, `alt`, `opt`, `minus`, `star`, `plus` and
//! the linear forms), from every start position, on every string of up to seven characters over a
//! small alphabet. The reference decides membership by trying every split of a substring, so it
//! shares no code with the matcher. The proofs say the matcher is right; this checks the
//! executable builds and the conversions.

use pruvo_xml_spec::interp::wends::{
    Ends, from_dense, merge_into, w_alt, w_cat, w_cat_opt_class, w_cat_sep, w_cat3, w_class, w_lit,
    w_minus, w_opt, w_plus, w_plus_class, w_star, w_star_class,
};
use vstd::prelude::Ghost;

const ALPHABET: [u32; 4] = ['a' as u32, 'b' as u32, ':' as u32, '>' as u32];

fn strings(max: usize) -> Vec<Vec<u32>> {
    let mut out = vec![vec![]];
    let mut frontier = vec![vec![]];
    for _ in 0..max {
        let mut next = Vec::new();
        for s in &frontier {
            for c in ALPHABET {
                let mut t: Vec<u32> = s.clone();
                t.push(c);
                next.push(t);
            }
        }
        out.extend(next.iter().cloned());
        frontier = next;
    }
    out
}

fn g<T>() -> Ghost<T> {
    Ghost::assume_new()
}

fn is_a(c: u32) -> bool {
    c == 'a' as u32
}

fn is_b(c: u32) -> bool {
    c == 'b' as u32
}

fn not_colon(c: u32) -> bool {
    c != ':' as u32
}

/// A regular language, for the reference matcher.
enum Re {
    Lit(&'static [u32]),
    Class(fn(u32) -> bool),
    Star(Box<Re>),
    Plus(Box<Re>),
    Opt(Box<Re>),
    Cat(Box<Re>, Box<Re>),
    Alt(Box<Re>, Box<Re>),
    Minus(Box<Re>, Box<Re>),
}

use Re::*;

fn b(r: Re) -> Box<Re> {
    Box::new(r)
}

/// Whether `x` is in `r`, by trying every split.
fn member(r: &Re, x: &[u32]) -> bool {
    match r {
        Lit(t) => x == *t,
        Class(c) => x.len() == 1 && c(x[0]),
        Opt(a) => x.is_empty() || member(a, x),
        Star(a) => star(a, x),
        Plus(a) => (0..=x.len()).any(|i| member(a, &x[..i]) && star(a, &x[i..])),
        Cat(a, c) => (0..=x.len()).any(|i| member(a, &x[..i]) && member(c, &x[i..])),
        Alt(a, c) => member(a, x) || member(c, x),
        Minus(a, c) => member(a, x) && !member(c, x),
    }
}

/// Whether `x` is in `a*`: empty, or a non-empty match of `a` followed by `a*`.
fn star(a: &Re, x: &[u32]) -> bool {
    x.is_empty() || (1..=x.len()).any(|i| member(a, &x[..i]) && star(a, &x[i..]))
}

/// The reference ends: `r[j]` holds when `k <= j` and `s[k..j]` is in `re`.
fn reference(re: &Re, s: &[u32], k: usize) -> Vec<bool> {
    (0..=s.len())
        .map(|j| k <= j && member(re, &s[k..j]))
        .collect()
}

type Win = Box<dyn Fn(&[u32], usize) -> Ends>;

fn is_a_class() -> Re {
    Class(is_a)
}

/// Each case is a language and its windowed ends function.
fn cases() -> Vec<(&'static str, Re, Win)> {
    const AB: &[u32] = &['a' as u32, 'b' as u32];
    const COL: &[u32] = &[':' as u32];
    vec![
        ("lit ab", Lit(AB), Box::new(|s, k| w_lit(s, k, AB))),
        (
            "class a",
            is_a_class(),
            Box::new(|s, k| w_class(s, k, &is_a, g())),
        ),
        (
            "a*",
            Star(b(is_a_class())),
            Box::new(|s, k| w_star_class(s, k, &is_a, g())),
        ),
        (
            "a+",
            Plus(b(is_a_class())),
            Box::new(|s, k| w_plus_class(s, k, &is_a, g())),
        ),
        (
            "(ab)*",
            Star(b(Lit(AB))),
            Box::new(|s, k| w_star(s, k, &|s: &[u32], k: usize| w_lit(s, k, AB), g())),
        ),
        (
            "(ab)+",
            Plus(b(Lit(AB))),
            Box::new(|s, k| w_plus(s, k, &|s: &[u32], k: usize| w_lit(s, k, AB), g())),
        ),
        (
            "a* b",
            Cat(b(Star(b(is_a_class()))), b(Class(is_b))),
            Box::new(|s, k| {
                w_cat(
                    s,
                    k,
                    &|s: &[u32], k: usize| w_star_class(s, k, &is_a, g()),
                    &|s: &[u32], k: usize| w_class(s, k, &is_b, g()),
                    g(),
                    g(),
                )
            }),
        ),
        (
            "a* | b+",
            Alt(b(Star(b(is_a_class()))), b(Plus(b(Class(is_b))))),
            Box::new(|s, k| {
                w_alt(
                    s,
                    k,
                    &|s: &[u32], k: usize| w_star_class(s, k, &is_a, g()),
                    &|s: &[u32], k: usize| w_plus_class(s, k, &is_b, g()),
                    g(),
                    g(),
                )
            }),
        ),
        (
            "(ab)?",
            Opt(b(Lit(AB))),
            Box::new(|s, k| w_opt(s, k, &|s: &[u32], k: usize| w_lit(s, k, AB), g())),
        ),
        (
            "a* - a",
            Minus(b(Star(b(is_a_class()))), b(is_a_class())),
            Box::new(|s, k| {
                w_minus(
                    s,
                    k,
                    &|s: &[u32], k: usize| w_star_class(s, k, &is_a, g()),
                    &|s: &[u32], k: usize| w_class(s, k, &is_a, g()),
                    g(),
                    g(),
                )
            }),
        ),
        (
            "a b (ab)*",
            Cat(b(is_a_class()), b(Cat(b(Class(is_b)), b(Star(b(Lit(AB))))))),
            Box::new(|s, k| {
                w_cat3(
                    s,
                    k,
                    &|s: &[u32], k: usize| w_class(s, k, &is_a, g()),
                    &|s: &[u32], k: usize| w_class(s, k, &is_b, g()),
                    &|s: &[u32], k: usize| {
                        w_star(s, k, &|s: &[u32], k: usize| w_lit(s, k, AB), g())
                    },
                    g(),
                    g(),
                    g(),
                )
            }),
        ),
        (
            "a+ b?",
            Cat(b(Plus(b(is_a_class()))), b(Opt(b(Class(is_b))))),
            Box::new(|s, k| {
                w_cat_opt_class(
                    s,
                    k,
                    &|s: &[u32], k: usize| w_plus_class(s, k, &is_a, g()),
                    g(),
                    &is_b,
                    g(),
                )
            }),
        ),
        (
            "[^:]+ ':' a*",
            Cat(
                b(Plus(b(Class(not_colon)))),
                b(Cat(b(Lit(COL)), b(Star(b(is_a_class()))))),
            ),
            Box::new(|s, k| {
                w_cat_sep(
                    s,
                    k,
                    &|s: &[u32], k: usize| w_plus_class(s, k, &not_colon, g()),
                    &|s: &[u32], k: usize| {
                        w_cat(
                            s,
                            k,
                            &|s: &[u32], k: usize| w_lit(s, k, COL),
                            &|s: &[u32], k: usize| w_star_class(s, k, &is_a, g()),
                            g(),
                            g(),
                        )
                    },
                    g(),
                    g(),
                    ':' as u32,
                )
            }),
        ),
    ]
}

#[test]
fn windowed_ends_equal_reference() {
    let cases = cases();
    let mut checked = 0;
    for s in strings(7) {
        for k in 0..=s.len() {
            for (name, re, win) in &cases {
                let w = win(&s, k);
                assert!(
                    w.lo + w.bits.len() <= w.n + 1,
                    "{name}: window out of bounds"
                );
                assert_eq!(
                    w.to_dense(),
                    reference(re, &s, k),
                    "{name} on {s:?} from {k}"
                );
                checked += 1;
            }
        }
    }
    assert!(checked > 100_000);
}

#[test]
fn dense_round_trip() {
    for s in strings(5) {
        let v: Vec<bool> = s.iter().map(|&c| c == 'a' as u32).chain([true]).collect();
        let e = from_dense(&v);
        assert_eq!(e.to_dense(), v);
        let first = v.iter().position(|&b| b).unwrap();
        assert_eq!(e.lo, first, "the window starts at the first end");
    }
}

/// Ends merged right to left, as `w_cat` gets them when the second part's ends move left: the
/// result is right, and the window is widened only logarithmically often (each widening at least
/// doubles it), not once per merge.
#[test]
fn merge_into_leftward_is_amortized() {
    let n = 4096;
    let mut r = Ends::empty(n);
    let mut widenings = 0;
    let mut lo = usize::MAX;
    for j in (0..n).rev().step_by(3) {
        merge_into(&mut r, &Ends::single(n, j));
        if r.lo != lo {
            widenings += 1;
            lo = r.lo;
        }
    }
    let dense = r.to_dense();
    for (j, &b) in dense.iter().enumerate() {
        assert_eq!(b, j < n && (n - 1 - j) % 3 == 0, "end {j}");
    }
    assert!(widenings <= 16, "{widenings} widenings");
}
