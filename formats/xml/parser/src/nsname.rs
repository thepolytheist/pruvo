//! The two namespace name rules on one name (Namespaces in XML 1.0 (Third Edition) §7): given a
//! span of the text that is a [5] `Name`, whether it is a [4] `NCName` (it has no `:`) and whether
//! it is a [7] `QName` (no `:`, or one `:` with a `Name` start other than `:` after it and something
//! before it). Each is one pass over the span.

#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::names::is_name_start_char;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::namespaces::{lemma_nc_name, lemma_qname, no_colon};
#[cfg(verus_only)]
use pruvo_xml_spec::names::{p_name, p_name_grammar, p_name_start_char};
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{ns_p_nc_name, ns_p_qname, qname_parts};
use vstd::prelude::*;

verus! {

/// The first `:` of `t[k..b]`, or `b` when there is none. At most one step per character read and
/// one more.
pub fn colon_from(t: &[u32], k: usize, b: usize) -> (r: (usize, Ghost<nat>))
    requires
        k <= b <= t@.len(),
    ensures
        k <= r.0 <= b,
        forall|i: int| k <= i < r.0 ==> #[trigger] t@[i] != 0x3A,
        r.0 < b ==> t@[r.0 as int] == 0x3A,
        r.1@ <= r.0 - k + 1,
{
    let mut i = k;
    while i < b
        invariant
            k <= i <= b <= t@.len(),
            forall|x: int| k <= x < i ==> #[trigger] t@[x] != 0x3A,
        decreases b - i,
    {
        if t[i] == 0x3A {
            return (i, Ghost((i - k + 1) as nat));
        }
        i += 1;
    }
    (i, Ghost((i - k + 1) as nat))
}

/// **[4] `NCName` on a `Name`**: whether the `Name` `t[a..b]` has no `:`. At most `b - a + 1` steps.
pub fn nc_name_at(t: &[u32], a: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        p_name_grammar()(t@.subrange(a as int, b as int)),
    ensures
        r.0 == ns_p_nc_name()(t@.subrange(a as int, b as int)),
        r.1@ <= b - a + 1,
{
    let (k, Ghost(c)) = colon_from(t, a, b);
    proof {
        let s = t@.subrange(a as int, b as int);
        pruvo_xml_spec::interp::names::lemma_name_grammar(s);
        lemma_nc_name(s);
        if k < b {
            assert(s[k - a] == t@[k as int]);
        } else {
            assert forall|i: int| 0 <= i < s.len() implies #[trigger] s[i] != 0x3A by {
                assert(s[i] == t@[a + i]);
            }
        }
    }
    (k == b, Ghost(c))
}

/// **[7] `QName` on a `Name`**: whether the `Name` `t[a..b]` is unprefixed (no `:`), or prefixed
/// with one `:` that is not its first character and is followed by a `NameStartChar` (other than
/// `:`, since there is no second one). At most `b - a + 3` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn qname_at(t: &[u32], a: usize, b: usize) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        p_name_grammar()(t@.subrange(a as int, b as int)),
    ensures
        r.0 == ns_p_qname()(t@.subrange(a as int, b as int)),
        r.1@ <= b - a + 3,
{
    let ghost s = t@.subrange(a as int, b as int);
    proof {
        pruvo_xml_spec::interp::names::lemma_name_grammar(s);
        lemma_qname(s);
        reveal_strlit(":");
        assert(str(":") =~= seq![0x3Au32]);
    }
    let (k, Ghost(c0)) = colon_from(t, a, b);
    if k == b {
        proof {
            lemma_nc_name(s);
            assert forall|i: int| 0 <= i < s.len() implies #[trigger] s[i] != 0x3A by {
                assert(s[i] == t@[a + i]);
            }
            assert(qname_parts(s, None, s));
        }
        return (true, Ghost(c0));
    }
    // A colon at `k`: the parts, if any, are `t[a..k]` and `t[k + 1..b]`.
    proof {
        assert(s[k - a] == 0x3A);
        assert forall|p: Option<Seq<u32>>, l: Seq<u32>| #[trigger] qname_parts(s, p, l) implies p is Some && p->Some_0
            =~= t@.subrange(a as int, k as int) && l =~= t@.subrange(k + 1, b as int) by {
            if p is None {
                lemma_nc_name(s);
            } else {
                let pp = p->Some_0;
                lemma_nc_name(pp);
                lemma_nc_name(l);
                assert(s =~= pp + str(":") + l);
                if pp.len() > k - a {
                    assert(pp[k - a] == s[k - a]);
                } else if pp.len() < k - a {
                    assert(s[pp.len() as int] == 0x3A);
                    assert(s[pp.len() as int] == t@[a + pp.len()]);
                }
                assert(pp.len() == k - a);
                assert forall|i: int| 0 <= i < pp.len() implies pp[i] == t@[a + i] by {
                    assert(s[i] == pp[i]);
                }
                assert forall|i: int| 0 <= i < l.len() implies l[i] == t@[k + 1 + i] by {
                    assert(s[k - a + 1 + i] == l[i]);
                }
            }
        }
    }
    if k == a || k + 1 >= b {
        proof {
            assert forall|p: Option<Seq<u32>>, l: Seq<u32>| !#[trigger] qname_parts(s, p, l) by {
                if qname_parts(s, p, l) {
                    lemma_nc_name(p->Some_0);
                    lemma_nc_name(l);
                }
            }
        }
        return (false, Ghost(c0 + 1));
    }
    let (k2, Ghost(c1)) = colon_from(t, k + 1, b);
    let ok = k2 == b && is_name_start_char(t[k + 1]);
    proof {
        let pp = t@.subrange(a as int, k as int);
        let l = t@.subrange(k + 1, b as int);
        lemma_nc_name(pp);
        lemma_nc_name(l);
        assert(s =~= pp + str(":") + l);
        assert(pp[0] == s[0]);
        assert forall|i: int| 1 <= i < pp.len() implies #[trigger] pruvo_xml_spec::names::p_name_char(pp[i]) by {
            assert(pp[i] == s[i]);
        }
        assert forall|i: int| 0 <= i < pp.len() implies #[trigger] pp[i] != 0x3A by {
            assert(pp[i] == t@[a + i]);
        }
        assert(l[0] == t@[k + 1]);
        assert forall|i: int| 1 <= i < l.len() implies #[trigger] pruvo_xml_spec::names::p_name_char(l[i]) by {
            assert(l[i] == s[k - a + 1 + i]);
        }
        if ok {
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] l[i] != 0x3A by {
                assert(l[i] == t@[k + 1 + i]);
            }
            assert(qname_parts(s, Some(pp), l));
        } else if k2 < b {
            assert(l[k2 - k - 1] == 0x3A);
        }
    }
    (ok, Ghost(c0 + c1 + 1))
}


/// The name languages the rules use: `Name` itself, `NCName` and `QName`, each a set of `Name`s.
pub open spec fn name_sub(nl: Lang) -> bool {
    forall|s: Seq<u32>| #[trigger] nl(s) ==> p_name_grammar()(s)
}

/// `NCName` and `QName` are sets of `Name`s.
pub proof fn lemma_name_subs()
    ensures
        name_sub(p_name_grammar()),
        name_sub(ns_p_nc_name()),
        name_sub(ns_p_qname()),
{
    assert forall|s: Seq<u32>| #[trigger] ns_p_nc_name()(s) implies p_name_grammar()(s) by {
        pruvo_xml_spec::interp::namespaces::lemma_nc_name(s);
        pruvo_xml_spec::interp::names::lemma_name_grammar(s);
    }
    assert forall|s: Seq<u32>| #[trigger] ns_p_qname()(s) implies p_name_grammar()(s) by {
        pruvo_xml_spec::interp::namespaces::lemma_qname(s);
        let (p, l) = choose|p: Option<Seq<u32>>, l: Seq<u32>| #[trigger] pruvo_xml_spec::namespaces::qname_parts(s, p, l);
        pruvo_xml_spec::interp::names::lemma_name_grammar(s);
        pruvo_xml_spec::interp::namespaces::lemma_nc_name(l);
        reveal_strlit(":");
        match p {
            Some(pp) => {
                pruvo_xml_spec::interp::namespaces::lemma_nc_name(pp);
                assert(s =~= pp + str(":") + l);
                assert(s[0] == pp[0]);
                assert forall|i: int| 1 <= i < s.len() implies #[trigger] pruvo_xml_spec::names::p_name_char(s[i]) by {
                    if i < pp.len() {
                        assert(s[i] == pp[i]);
                    } else if i == pp.len() {
                        assert(s[i] == 0x3A);
                    } else {
                        assert(s[i] == l[i - pp.len() - 1]);
                    }
                }
            },
            None => {},
        }
    }
}

/// A set of `Name`s is a set of runs of name characters, none empty and none starting with white
/// space.
pub proof fn lemma_name_sub_run(nl: Lang, r: Lang)
    requires
        name_sub(nl),
    ensures
        crate::element::all_in_class(nl, pruvo_xml_spec::names::name_char()),
        crate::element::starts_outside(cat(nl, r), pruvo_xml_spec::common::space()),
{
    crate::decls::lemma_name_class();
    assert forall|w: Seq<u32>| #[trigger] cat(nl, r)(w) implies w.len() >= 1 && !pruvo_xml_spec::common::space()(w[0]) by {
        let n = w.len() as int;
        assert(w.subrange(0, n) =~= w);
        let q = pruvo_xml_spec::interp::entities::lemma_mid(nl, r, w, 0, n);
        pruvo_xml_spec::interp::names::lemma_name_grammar(w.subrange(0, q));
        assert(w.subrange(0, q)[0] == w[0]);
        assert(pruvo_xml_spec::names::p_name_char(w[0])) by {
            reveal(pruvo_xml_spec::names::p_name_char);
            reveal(pruvo_xml_spec::names::p_name_start_char);
        }
    }
}


/// The names of mode `m`: `Name` (0), `QName` (1) or `NCName` (2).
pub open spec fn nl_of(m: u8) -> Lang {
    if m == 1 {
        ns_p_qname()
    } else if m == 2 {
        ns_p_nc_name()
    } else {
        p_name_grammar()
    }
}

/// The names of every mode are `Name`s.
pub proof fn lemma_nl_of(m: u8)
    ensures
        name_sub(nl_of(m)),
{
    lemma_name_subs();
}

/// **The `Name` `t[a..b]` among the names of mode `m`** (`nl_of`). At most `b - a + 3` steps.
pub fn name_in(t: &[u32], a: usize, b: usize, m: u8) -> (r: (bool, Ghost<nat>))
    requires
        a <= b <= t@.len(),
        p_name_grammar()(t@.subrange(a as int, b as int)),
    ensures
        r.0 == nl_of(m)(t@.subrange(a as int, b as int)),
        r.1@ <= b - a + 3,
{
    if m == 1 {
        qname_at(t, a, b)
    } else if m == 2 {
        let (ok, Ghost(c)) = nc_name_at(t, a, b);
        (ok, Ghost(c))
    } else {
        (true, Ghost(1))
    }
}

} // verus!
