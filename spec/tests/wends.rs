//! The windowed ends of decision 0015 (`interp::wends`) against the dense ends of
//! `interp::ends`: every combinator, from every start position, on every string of up to seven
//! characters over a small alphabet. The proofs say they agree; this checks the executable
//! builds and the conversions.

use pruvo_spec::interp::ends::{
    ends_alt, ends_cat, ends_cat_opt_class, ends_cat_sep, ends_cat3, ends_class, ends_lit,
    ends_minus, ends_opt, ends_plus, ends_plus_class, ends_star, ends_star_class,
};
use pruvo_spec::interp::wends::{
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

/// Each pair is a language's dense ends function and its windowed one.
type Dense = Box<dyn Fn(&[u32], usize) -> Vec<bool>>;
type Win = Box<dyn Fn(&[u32], usize) -> Ends>;

fn cases() -> Vec<(&'static str, Dense, Win)> {
    let ab: &'static [u32] = &['a' as u32, 'b' as u32];
    let col: &'static [u32] = &[':' as u32];
    vec![
        (
            "lit ab",
            Box::new(move |s, k| ends_lit(s, k, ab)),
            Box::new(move |s, k| w_lit(s, k, ab)),
        ),
        (
            "class a",
            Box::new(|s, k| ends_class(s, k, &is_a, g())),
            Box::new(|s, k| w_class(s, k, &is_a, g())),
        ),
        (
            "a*",
            Box::new(|s, k| ends_star_class(s, k, &is_a, g())),
            Box::new(|s, k| w_star_class(s, k, &is_a, g())),
        ),
        (
            "a+",
            Box::new(|s, k| ends_plus_class(s, k, &is_a, g())),
            Box::new(|s, k| w_plus_class(s, k, &is_a, g())),
        ),
        (
            "(ab)*",
            Box::new(move |s, k| ends_star(s, k, &|s: &[u32], k: usize| ends_lit(s, k, ab), g())),
            Box::new(move |s, k| w_star(s, k, &|s: &[u32], k: usize| w_lit(s, k, ab), g())),
        ),
        (
            "(ab)+",
            Box::new(move |s, k| ends_plus(s, k, &|s: &[u32], k: usize| ends_lit(s, k, ab), g())),
            Box::new(move |s, k| w_plus(s, k, &|s: &[u32], k: usize| w_lit(s, k, ab), g())),
        ),
        (
            "a* b",
            Box::new(|s, k| {
                ends_cat(
                    s,
                    k,
                    &|s: &[u32], k: usize| ends_star_class(s, k, &is_a, g()),
                    &|s: &[u32], k: usize| ends_class(s, k, &is_b, g()),
                    g(),
                    g(),
                )
            }),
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
            Box::new(|s, k| {
                ends_alt(
                    s,
                    k,
                    &|s: &[u32], k: usize| ends_star_class(s, k, &is_a, g()),
                    &|s: &[u32], k: usize| ends_plus_class(s, k, &is_b, g()),
                    g(),
                    g(),
                )
            }),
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
            Box::new(move |s, k| ends_opt(s, k, &|s: &[u32], k: usize| ends_lit(s, k, ab), g())),
            Box::new(move |s, k| w_opt(s, k, &|s: &[u32], k: usize| w_lit(s, k, ab), g())),
        ),
        (
            "a* - a",
            Box::new(|s, k| {
                ends_minus(
                    s,
                    k,
                    &|s: &[u32], k: usize| ends_star_class(s, k, &is_a, g()),
                    &|s: &[u32], k: usize| ends_class(s, k, &is_a, g()),
                    g(),
                    g(),
                )
            }),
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
            Box::new(move |s, k| {
                ends_cat3(
                    s,
                    k,
                    &|s: &[u32], k: usize| ends_class(s, k, &is_a, g()),
                    &|s: &[u32], k: usize| ends_class(s, k, &is_b, g()),
                    &|s: &[u32], k: usize| {
                        ends_star(s, k, &|s: &[u32], k: usize| ends_lit(s, k, ab), g())
                    },
                    g(),
                    g(),
                    g(),
                )
            }),
            Box::new(move |s, k| {
                w_cat3(
                    s,
                    k,
                    &|s: &[u32], k: usize| w_class(s, k, &is_a, g()),
                    &|s: &[u32], k: usize| w_class(s, k, &is_b, g()),
                    &|s: &[u32], k: usize| {
                        w_star(s, k, &|s: &[u32], k: usize| w_lit(s, k, ab), g())
                    },
                    g(),
                    g(),
                    g(),
                )
            }),
        ),
        (
            "a+ b?",
            Box::new(|s, k| {
                ends_cat_opt_class(
                    s,
                    k,
                    &|s: &[u32], k: usize| ends_plus_class(s, k, &is_a, g()),
                    g(),
                    &is_b,
                    g(),
                )
            }),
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
            Box::new(move |s, k| {
                ends_cat_sep(
                    s,
                    k,
                    &|s: &[u32], k: usize| ends_plus_class(s, k, &not_colon, g()),
                    &move |s: &[u32], k: usize| {
                        ends_cat(
                            s,
                            k,
                            &move |s: &[u32], k: usize| ends_lit(s, k, col),
                            &|s: &[u32], k: usize| ends_star_class(s, k, &is_a, g()),
                            g(),
                            g(),
                        )
                    },
                    g(),
                    g(),
                    ':' as u32,
                )
            }),
            Box::new(move |s, k| {
                w_cat_sep(
                    s,
                    k,
                    &|s: &[u32], k: usize| w_plus_class(s, k, &not_colon, g()),
                    &move |s: &[u32], k: usize| {
                        w_cat(
                            s,
                            k,
                            &move |s: &[u32], k: usize| w_lit(s, k, col),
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
fn windowed_ends_equal_dense_ends() {
    let cases = cases();
    let mut checked = 0;
    for s in strings(7) {
        for k in 0..=s.len() {
            for (name, dense, win) in &cases {
                let d = dense(&s, k);
                let w = win(&s, k);
                assert!(
                    w.lo + w.bits.len() <= w.n + 1,
                    "{name}: window out of bounds"
                );
                assert_eq!(w.to_dense(), d, "{name} on {s:?} from {k}");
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
