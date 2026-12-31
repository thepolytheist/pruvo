//! The mode of the document, by its DOCTYPE: `pruvo_html_spec::quirks`.

use crate::chars::to_lowercase;
use crate::result::DoctypeX;
#[cfg(verus_only)]
use crate::tok::doctype_view;
use crate::words::is;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::chars::lowercase;
use pruvo_html_spec::quirks::{Quirks, quirks_prefixes};
#[cfg(verus_only)]
use pruvo_html_spec::quirks::{
    html_401, quirks, quirks_prefix, same_ignoring_case, starts_with, starts_with_one_of,
};
use vstd::prelude::*;

verus! {

/// `a` starts with `s`, in an ASCII case-insensitive manner.
pub fn starts(a: &[u32], s: &'static str) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == starts_with(a@, str(s)),
        r.1@ <= a@.len() + 1,
{
    let n = s.unicode_len();
    if a.len() < n {
        return (false, Ghost(1));
    }
    let ghost x = a@.subrange(0, n as int).map_values(|c: u32| lowercase(c));
    let ghost y = str(s).map_values(|c: u32| lowercase(c));
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n <= a@.len(),
            n == s@.len(),
            x == a@.subrange(0, n as int).map_values(|c: u32| lowercase(c)),
            y == str(s).map_values(|c: u32| lowercase(c)),
            forall|j: int| 0 <= j < i ==> x[j] == y[j],
        decreases n - i,
    {
        if to_lowercase(a[i]) != to_lowercase(s.get_char(i) as u32) {
            assert(x[i as int] != y[i as int]);
            return (false, Ghost(i as nat + 1));
        }
        i += 1;
    }
    assert(x =~= y);
    (true, Ghost(i as nat + 1))
}

/// `a` is `s`, in an ASCII case-insensitive manner.
pub fn is_like(a: &[u32], s: &'static str) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == same_ignoring_case(a@, str(s)),
        r.1@ <= a@.len() + 1,
{
    let (b, c) = starts(a, s);
    proof {
        let f = |c: u32| lowercase(c);
        if a@.len() == s@.len() {
            assert(a@.subrange(0, s@.len() as int) =~= a@);
        } else {
            assert(a@.map_values(f).len() != str(s).map_values(f).len());
        }
    }
    (b && a.len() == s.unicode_len(), c)
}

/// The spec's `quirks_prefix`.
fn has_prefix(p: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == quirks_prefix(p@),
        r.1@ <= 55 * (p@.len() + 2) + 1,
{
    let t = quirks_prefixes();
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    let ghost w = (p@.len() + 2) as int;
    assert(55 * w >= 0 * w) by (nonlinear_arith)
        requires
            w >= 0,
    ;
    while i < 55
        invariant
            i <= 55,
            t@.len() == 55,
            forall|s: Seq<u32>| #[trigger] quirks_prefix(s) == starts_with_one_of(s, t@, t@.len()),
            !starts_with_one_of(p@, t@, i as nat),
            w == p@.len() + 2,
            cost <= i * w + 1,
        decreases 55 - i,
    {
        let (b, Ghost(c)) = starts(p, t[i]);
        proof {
            cost = cost + c + 1;
            assert((i + 1) * w == i * w + w) by (nonlinear_arith);
            assert((i + 1) * w <= 55 * w) by (nonlinear_arith)
                requires
                    i + 1 <= 55,
                    w >= 0,
            ;
        }
        if b {
            proof {
                lemma_one_of(p@, t@, (i + 1) as nat, 55);
            }
            return (true, Ghost(cost));
        }
        i += 1;
    }
    (false, Ghost(cost))
}

proof fn lemma_one_of(s: Seq<u32>, t: Seq<&'static str>, i: nat, n: nat)
    requires
        i <= n <= t.len(),
        starts_with_one_of(s, t, i),
    ensures
        starts_with_one_of(s, t, n),
    decreases n - i,
{
    if i < n {
        lemma_one_of(s, t, i, (n - 1) as nat);
    }
}

fn is_401(p: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == html_401(p@),
        r.1@ <= 2 * p@.len() + 2,
{
    let (a, Ghost(c)) = starts(p, "-//W3C//DTD HTML 4.01 Frameset//");
    let (b, Ghost(d)) = starts(p, "-//W3C//DTD HTML 4.01 Transitional//");
    (a || b, Ghost(c + d))
}

/// A public identifier alone means quirks mode.
fn is_old(p: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (same_ignoring_case(p@, str("-//W3O//DTD W3 HTML Strict 3.0//EN//")) || same_ignoring_case(
            p@,
            str("-/W3C/DTD HTML 4.0 Transitional/EN"),
        ) || same_ignoring_case(p@, str("HTML")) || quirks_prefix(p@)),
        r.1@ <= 60 * (p@.len() + 2),
{
    let (a, Ghost(c1)) = is_like(p, "-//W3O//DTD W3 HTML Strict 3.0//EN//");
    let (b, Ghost(c2)) = is_like(p, "-/W3C/DTD HTML 4.0 Transitional/EN");
    let (c, Ghost(c3)) = is_like(p, "HTML");
    let (d, Ghost(c4)) = has_prefix(p);
    (a || b || c || d, Ghost(c1 + c2 + c3 + c4))
}

fn is_limited(p: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (starts_with(p@, str("-//W3C//DTD XHTML 1.0 Frameset//")) || starts_with(
            p@,
            str("-//W3C//DTD XHTML 1.0 Transitional//"),
        )),
        r.1@ <= 2 * p@.len() + 2,
{
    let (a, Ghost(c)) = starts(p, "-//W3C//DTD XHTML 1.0 Frameset//");
    let (b, Ghost(d)) = starts(p, "-//W3C//DTD XHTML 1.0 Transitional//");
    (a || b, Ghost(c + d))
}

pub open spec fn string_size(s: Option<Seq<u32>>) -> nat {
    match s {
        Some(s) => s.len(),
        None => 0,
    }
}

pub open spec fn doctype_size(d: pruvo_html_spec::tokenizer::Doctype) -> nat {
    string_size(d.name) + string_size(d.public) + string_size(d.system)
}

/// The mode that the DOCTYPE token `d` sets.
#[allow(clippy::len_zero)]
pub fn find_quirks(d: &DoctypeX) -> (r: (Quirks, Ghost<nat>))
    ensures
        r.0 == quirks(doctype_view(*d)),
        r.1@ <= 70 * (doctype_size(doctype_view(*d)) + 3),
{
    if d.force_quirks {
        return (Quirks::Quirks, Ghost(0));
    }
    let (html, Ghost(c1)) = match &d.name {
        Some(n) => is(n, "html"),
        None => (false, Ghost(0)),
    };
    if !html {
        return (Quirks::Quirks, Ghost(c1));
    }
    let (ibm, no_system, Ghost(c2)) = match &d.system {
        Some(s) => {
            let (b, c) = is_like(s, "http://www.ibm.com/data/dtd/v11/ibmxhtml1-transitional.dtd");
            (b, s.len() == 0, c)
        },
        None => (false, true, Ghost(0)),
    };
    if ibm {
        return (Quirks::Quirks, Ghost(c1 + c2));
    }
    match &d.public {
        None => (Quirks::No, Ghost(c1 + c2)),
        Some(p) => {
            let (old, Ghost(c3)) = is_old(p);
            let (html4, Ghost(c4)) = is_401(p);
            let (limited, Ghost(c5)) = is_limited(p);
            let r = if old || (no_system && html4) {
                Quirks::Quirks
            } else if limited || html4 {
                Quirks::Limited
            } else {
                Quirks::No
            };
            (r, Ghost(c1 + c2 + c3 + c4 + c5))
        },
    }
}

} // verus!
