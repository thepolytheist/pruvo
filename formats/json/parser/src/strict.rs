//! The strict profile, I-JSON (RFC 7493), on a parsed value: the first of its rules that the value
//! breaks.
//!
//! The values still to check are on a list, so nesting never uses Rust's call stack.

use crate::names::has_repeated;
#[cfg(verus_only)]
use crate::names::{lemma_lg_mono, repeated, weight};
use crate::result::{MemberX, ValueX};
#[cfg(verus_only)]
use crate::result::{member_views, view, views};
#[cfg(verus_only)]
use crate::theorems::{STRICT_WORK_C, lg, members_size, size, strict_contract, values_size};
use pruvo_json_spec::rules::StrictRule;
#[cfg(verus_only)]
use pruvo_json_spec::strict::*;
#[cfg(verus_only)]
use pruvo_json_spec::value::{Member, Value};
use vstd::prelude::*;

verus! {

// --- The profile and the size, by index -----------------------------------------------------------

proof fn lemma_views(xs: Seq<ValueX>)
    ensures
        views(xs).len() == xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] views(xs)[i] == view(xs[i]),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_views(xs.drop_first());
        assert forall|i: int| 0 <= i < xs.len() implies #[trigger] views(xs)[i] == view(xs[i]) by {
            if i > 0 {
                assert(views(xs)[i] == views(xs.drop_first())[i - 1]);
            }
        }
    }
}

proof fn lemma_member_views(xs: Seq<MemberX>)
    ensures
        member_views(xs).len() == xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] member_views(xs)[i] == (Member { name: xs[i].name@, value: view(xs[i].value) }),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_member_views(xs.drop_first());
        assert forall|i: int| 0 <= i < xs.len() implies #[trigger] member_views(xs)[i] == (Member {
            name: xs[i].name@,
            value: view(xs[i].value),
        }) by {
            if i > 0 {
                assert(member_views(xs)[i] == member_views(xs.drop_first())[i - 1]);
            }
        }
    }
}

proof fn lemma_values_unique(vs: Seq<Value>)
    ensures
        values_unique_names(vs) <==> forall|i: int| 0 <= i < vs.len() ==> unique_names(#[trigger] vs[i]),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let t = vs.drop_first();
        lemma_values_unique(t);
        if values_unique_names(t) && unique_names(vs[0]) {
            assert forall|i: int| 0 <= i < vs.len() implies unique_names(#[trigger] vs[i]) by {
                if i > 0 {
                    assert(vs[i] == t[i - 1]);
                }
            }
        }
        if forall|i: int| 0 <= i < vs.len() ==> unique_names(#[trigger] vs[i]) {
            assert forall|i: int| 0 <= i < t.len() implies unique_names(#[trigger] t[i]) by {
                assert(t[i] == vs[i + 1]);
            }
        }
    }
}

proof fn lemma_members_unique(ms: Seq<Member>)
    ensures
        members_unique_names(ms) <==> forall|i: int| 0 <= i < ms.len() ==> unique_names((#[trigger] ms[i]).value),
    decreases ms.len(),
{
    if ms.len() > 0 {
        let t = ms.drop_first();
        lemma_members_unique(t);
        if members_unique_names(t) && unique_names(ms[0].value) {
            assert forall|i: int| 0 <= i < ms.len() implies unique_names((#[trigger] ms[i]).value) by {
                if i > 0 {
                    assert(ms[i] == t[i - 1]);
                }
            }
        }
        if forall|i: int| 0 <= i < ms.len() ==> unique_names((#[trigger] ms[i]).value) {
            assert forall|i: int| 0 <= i < t.len() implies unique_names((#[trigger] t[i]).value) by {
                assert(t[i] == ms[i + 1]);
            }
        }
    }
}

proof fn lemma_values_free(vs: Seq<Value>, bad: spec_fn(u32) -> bool)
    ensures
        values_free_of(vs, bad) <==> forall|i: int| 0 <= i < vs.len() ==> strings_free_of(#[trigger] vs[i], bad),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let t = vs.drop_first();
        lemma_values_free(t, bad);
        if values_free_of(t, bad) && strings_free_of(vs[0], bad) {
            assert forall|i: int| 0 <= i < vs.len() implies strings_free_of(#[trigger] vs[i], bad) by {
                if i > 0 {
                    assert(vs[i] == t[i - 1]);
                }
            }
        }
        if forall|i: int| 0 <= i < vs.len() ==> strings_free_of(#[trigger] vs[i], bad) {
            assert forall|i: int| 0 <= i < t.len() implies strings_free_of(#[trigger] t[i], bad) by {
                assert(t[i] == vs[i + 1]);
            }
        }
    }
}

/// A member's name and value are free of `bad`.
spec fn member_free(m: Member, bad: spec_fn(u32) -> bool) -> bool {
    free_of_class(m.name, bad) && strings_free_of(m.value, bad)
}

proof fn lemma_members_free(ms: Seq<Member>, bad: spec_fn(u32) -> bool)
    ensures
        members_free_of(ms, bad) <==> forall|i: int| 0 <= i < ms.len() ==> member_free(#[trigger] ms[i], bad),
    decreases ms.len(),
{
    if ms.len() > 0 {
        let t = ms.drop_first();
        lemma_members_free(t, bad);
        if members_free_of(t, bad) && member_free(ms[0], bad) {
            assert forall|i: int| 0 <= i < ms.len() implies member_free(#[trigger] ms[i], bad) by {
                if i > 0 {
                    assert(ms[i] == t[i - 1]);
                }
            }
        }
        if forall|i: int| 0 <= i < ms.len() ==> member_free(#[trigger] ms[i], bad) {
            assert forall|i: int| 0 <= i < t.len() implies member_free(#[trigger] t[i], bad) by {
                assert(t[i] == ms[i + 1]);
            }
        }
    }
}

/// The size of the first `k` values.
spec fn size_to(xs: Seq<ValueX>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        size_to(xs, k - 1) + size(view(xs[k - 1]))
    }
}

/// The size of the first `k` members' values.
spec fn member_size_to(xs: Seq<MemberX>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        member_size_to(xs, k - 1) + size(view(xs[k - 1].value))
    }
}

proof fn lemma_size_first(xs: Seq<ValueX>, k: int)
    requires
        1 <= k <= xs.len(),
    ensures
        size_to(xs, k) == size(view(xs[0])) + size_to(xs.drop_first(), k - 1),
    decreases k,
{
    if k > 1 {
        lemma_size_first(xs, k - 1);
        assert(xs.drop_first()[k - 2] == xs[k - 1]);
    } else {
        assert(size_to(xs, 0) == 0);
        assert(size_to(xs.drop_first(), 0) == 0);
    }
}

proof fn lemma_size(xs: Seq<ValueX>)
    ensures
        values_size(views(xs)) == size_to(xs, xs.len() as int),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_size_first(xs, xs.len() as int);
        lemma_size(xs.drop_first());
        assert(views(xs).drop_first() =~= views(xs.drop_first()));
    }
}

proof fn lemma_member_size_first(xs: Seq<MemberX>, k: int)
    requires
        1 <= k <= xs.len(),
    ensures
        member_size_to(xs, k) == size(view(xs[0].value)) + member_size_to(xs.drop_first(), k - 1),
        weight(xs, k) == xs[0].name@.len() + 1 + weight(xs.drop_first(), k - 1),
    decreases k,
{
    if k > 1 {
        lemma_member_size_first(xs, k - 1);
        assert(xs.drop_first()[k - 2] == xs[k - 1]);
    } else {
        assert(member_size_to(xs, 0) == 0);
        assert(member_size_to(xs.drop_first(), 0) == 0);
        assert(weight(xs, 0) == 0);
        assert(weight(xs.drop_first(), 0) == 0);
    }
}

proof fn lemma_member_size(xs: Seq<MemberX>)
    ensures
        members_size(member_views(xs)) == member_size_to(xs, xs.len() as int) + weight(xs, xs.len() as int),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_member_size_first(xs, xs.len() as int);
        lemma_member_size(xs.drop_first());
        assert(member_views(xs).drop_first() =~= member_views(xs.drop_first()));
    }
}

// --- The list of values to check ------------------------------------------------------------------

/// The size of the values on the list.
spec fn total(st: Seq<&ValueX>) -> nat
    decreases st.len(),
{
    if st.len() == 0 {
        0
    } else {
        total(st.drop_last()) + size(view(*st.last()))
    }
}

proof fn lemma_total_push(st: Seq<&ValueX>, x: &ValueX)
    ensures
        total(st.push(x)) == total(st) + size(view(*x)),
{
    assert(st.push(x).drop_last() =~= st);
}

/// Every value on the list has distinct names throughout.
spec fn all_unique(st: Seq<&ValueX>) -> bool {
    forall|i: int| 0 <= i < st.len() ==> unique_names(view(*#[trigger] st[i]))
}

/// Every value on the list is free of `bad`.
spec fn all_free(st: Seq<&ValueX>, bad: spec_fn(u32) -> bool) -> bool {
    forall|i: int| 0 <= i < st.len() ==> strings_free_of(view(*#[trigger] st[i]), bad)
}

proof fn lemma_all_push(st: Seq<&ValueX>, x: &ValueX, bad: spec_fn(u32) -> bool)
    ensures
        all_unique(st.push(x)) == (all_unique(st) && unique_names(view(*x))),
        all_free(st.push(x), bad) == (all_free(st, bad) && strings_free_of(view(*x), bad)),
{
    let t = st.push(x);
    assert(t[st.len() as int] == x);
    assert(forall|i: int| 0 <= i < st.len() ==> t[i] == st[i]);
    if all_unique(t) {
        assert forall|i: int| 0 <= i < st.len() implies unique_names(view(*#[trigger] st[i])) by {
            assert(t[i] == st[i]);
        }
    }
    if all_free(t, bad) {
        assert forall|i: int| 0 <= i < st.len() implies strings_free_of(view(*#[trigger] st[i]), bad) by {
            assert(t[i] == st[i]);
        }
    }
}

/// Whether `s` has a surrogate, and whether it has a noncharacter.
fn scan(s: &[u32]) -> (r: (bool, bool, Ghost<nat>))
    ensures
        r.0 == !free_of_class(s@, surrogate()),
        r.1 == !free_of_class(s@, noncharacter()),
        r.2@ == s@.len(),
{
    let mut sur = false;
    let mut non = false;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
            sur == exists|j: int| 0 <= j < i && surrogate()(#[trigger] s@[j]),
            non == exists|j: int| 0 <= j < i && noncharacter()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        let c = s[i];
        let ghost sur0 = sur;
        let ghost non0 = non;
        if 0xD800 <= c && c <= 0xDFFF {
            sur = true;
        }
        if (0xFDD0 <= c && c <= 0xFDEF) || c % 0x10000 == 0xFFFE || c % 0x10000 == 0xFFFF {
            non = true;
        }
        proof {
            assert(surrogate()(s@[i as int]) || noncharacter()(s@[i as int]) || true);
            if sur0 {
                let j = choose|j: int| 0 <= j < i && surrogate()(#[trigger] s@[j]);
                assert(0 <= j < i + 1 && surrogate()(s@[j]));
            }
            if non0 {
                let j = choose|j: int| 0 <= j < i && noncharacter()(#[trigger] s@[j]);
                assert(0 <= j < i + 1 && noncharacter()(s@[j]));
            }
        }
        i += 1;
    }
    (sur, non, Ghost(s@.len()))
}

/// The list with an array's values added.
fn add_values<'a>(todo: &mut Vec<&'a ValueX>, xs: &'a [ValueX]) -> (r: Ghost<nat>)
    ensures
        final(todo)@.len() == old(todo)@.len() + xs@.len(),
        total(final(todo)@) == total(old(todo)@) + size_to(xs@, xs@.len() as int),
        all_unique(final(todo)@) == (all_unique(old(todo)@) && values_unique_names(views(xs@))),
        forall|bad: spec_fn(u32) -> bool| #[trigger] all_free(final(todo)@, bad) == (all_free(old(todo)@, bad) && values_free_of(views(xs@), bad)),
        r@ == 2 * xs@.len(),
{
    let ghost st = todo@;
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            todo@.len() == st.len() + i,
            total(todo@) == total(st) + size_to(xs@, i as int),
            all_unique(todo@) == (all_unique(st) && forall|j: int| 0 <= j < i ==> unique_names(view(#[trigger] xs@[j]))),
            forall|bad: spec_fn(u32) -> bool| #[trigger]
                all_free(todo@, bad) == (all_free(st, bad) && forall|j: int| 0 <= j < i ==> strings_free_of(view(#[trigger] xs@[j]), bad)),
        decreases xs@.len() - i,
    {
        let ghost t0 = todo@;
        todo.push(&xs[i]);
        proof {
            let x = &xs@[i as int];
            assert(todo@ == t0.push(x));
            lemma_total_push(t0, x);
            lemma_all_push(t0, x, surrogate());
            assert forall|bad: spec_fn(u32) -> bool| #[trigger] all_free(todo@, bad) == (all_free(st, bad) && forall|j: int|
                0 <= j < i + 1 ==> strings_free_of(view(#[trigger] xs@[j]), bad)) by {
                lemma_all_push(t0, x, bad);
                assert(all_free(t0, bad) == (all_free(st, bad) && forall|j: int| 0 <= j < i ==> strings_free_of(view(#[trigger] xs@[j]), bad)));
            }
        }
        i += 1;
    }
    proof {
        let vs = views(xs@);
        lemma_views(xs@);
        lemma_values_unique(vs);
        assert forall|j: int| 0 <= j < xs@.len() implies view(#[trigger] xs@[j]) == vs[j] by {}
        assert(values_unique_names(vs) == forall|j: int| 0 <= j < xs@.len() ==> unique_names(view(#[trigger] xs@[j]))) by {
            if values_unique_names(vs) {
                assert forall|j: int| 0 <= j < xs@.len() implies unique_names(view(#[trigger] xs@[j])) by {
                    assert(unique_names(vs[j]));
                }
            }
        }
        assert forall|bad: spec_fn(u32) -> bool| #[trigger] all_free(todo@, bad) == (all_free(st, bad) && values_free_of(vs, bad)) by {
            lemma_values_free(vs, bad);
            if values_free_of(vs, bad) {
                assert forall|j: int| 0 <= j < xs@.len() implies strings_free_of(view(#[trigger] xs@[j]), bad) by {
                    assert(strings_free_of(vs[j], bad));
                }
            }
        }
    }
    Ghost((2 * xs@.len()) as nat)
}

/// The first `k` names are free of `bad`.
spec fn names_free(xs: Seq<MemberX>, k: int, bad: spec_fn(u32) -> bool) -> bool {
    forall|j: int| 0 <= j < k ==> free_of_class((#[trigger] xs[j]).name@, bad)
}

/// The list with an object's values added, and whether one of its names has a surrogate or a
/// noncharacter.
fn add_members<'a>(todo: &mut Vec<&'a ValueX>, xs: &'a [MemberX]) -> (r: (bool, bool, Ghost<nat>))
    ensures
        final(todo)@.len() == old(todo)@.len() + xs@.len(),
        total(final(todo)@) == total(old(todo)@) + member_size_to(xs@, xs@.len() as int),
        all_unique(final(todo)@) == (all_unique(old(todo)@) && members_unique_names(member_views(xs@))),
        (!r.0 && all_free(final(todo)@, surrogate())) == (all_free(old(todo)@, surrogate()) && members_free_of(member_views(xs@), surrogate())),
        (!r.1 && all_free(final(todo)@, noncharacter())) == (all_free(old(todo)@, noncharacter()) && members_free_of(
            member_views(xs@),
            noncharacter(),
        )),
        r.2@ <= 2 * weight(xs@, xs@.len() as int),
{
    let ghost st = todo@;
    let mut sur = false;
    let mut non = false;
    let ghost mut cost: nat = 0;
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            todo@.len() == st.len() + i,
            total(todo@) == total(st) + member_size_to(xs@, i as int),
            all_unique(todo@) == (all_unique(st) && forall|j: int| 0 <= j < i ==> unique_names(view((#[trigger] xs@[j]).value))),
            forall|bad: spec_fn(u32) -> bool| #[trigger]
                all_free(todo@, bad) == (all_free(st, bad) && forall|j: int| 0 <= j < i ==> strings_free_of(view((#[trigger] xs@[j]).value), bad)),
            sur == !names_free(xs@, i as int, surrogate()),
            non == !names_free(xs@, i as int, noncharacter()),
            cost <= 2 * weight(xs@, i as int),
        decreases xs@.len() - i,
    {
        let ghost t0 = todo@;
        let (a, b, Ghost(c)) = scan(&xs[i].name);
        let ghost sur0 = sur;
        let ghost non0 = non;
        if a {
            sur = true;
        }
        if b {
            non = true;
        }
        todo.push(&xs[i].value);
        proof {
            let x = &xs@[i as int].value;
            assert(todo@ == t0.push(x));
            lemma_total_push(t0, x);
            lemma_all_push(t0, x, surrogate());
            assert forall|bad: spec_fn(u32) -> bool| #[trigger] all_free(todo@, bad) == (all_free(st, bad) && forall|j: int|
                0 <= j < i + 1 ==> strings_free_of(view((#[trigger] xs@[j]).value), bad)) by {
                lemma_all_push(t0, x, bad);
                assert(all_free(t0, bad) == (all_free(st, bad) && forall|j: int| 0 <= j < i ==> strings_free_of(view((#[trigger] xs@[j]).value), bad)));
            }
            lemma_names_free(xs@, i as int, surrogate());
            lemma_names_free(xs@, i as int, noncharacter());
            cost = cost + c + 2;
        }
        i += 1;
    }
    proof {
        let ms = member_views(xs@);
        let n = xs@.len() as int;
        lemma_member_views(xs@);
        lemma_members_unique(ms);
        assert(members_unique_names(ms) == forall|j: int| 0 <= j < n ==> unique_names(view((#[trigger] xs@[j]).value))) by {
            if members_unique_names(ms) {
                assert forall|j: int| 0 <= j < n implies unique_names(view((#[trigger] xs@[j]).value)) by {
                    assert(unique_names(ms[j].value));
                }
            }
        }
        lemma_member_parts(xs@, surrogate());
        lemma_member_parts(xs@, noncharacter());
        assert(all_free(todo@, surrogate()) == (all_free(st, surrogate()) && values_part(xs@, surrogate())));
        assert(all_free(todo@, noncharacter()) == (all_free(st, noncharacter()) && values_part(xs@, noncharacter())));
    }
    (sur, non, Ghost(cost))
}

proof fn lemma_names_free(xs: Seq<MemberX>, k: int, bad: spec_fn(u32) -> bool)
    requires
        0 <= k < xs.len(),
    ensures
        names_free(xs, k + 1, bad) == (names_free(xs, k, bad) && free_of_class(xs[k].name@, bad)),
{
    if names_free(xs, k + 1, bad) {
        assert(free_of_class(xs[k].name@, bad));
    }
}

/// The members' values are free of `bad`.
spec fn values_part(xs: Seq<MemberX>, bad: spec_fn(u32) -> bool) -> bool {
    forall|j: int| 0 <= j < xs.len() ==> strings_free_of(view((#[trigger] xs[j]).value), bad)
}

proof fn lemma_member_parts(xs: Seq<MemberX>, bad: spec_fn(u32) -> bool)
    ensures
        members_free_of(member_views(xs), bad) == (names_free(xs, xs.len() as int, bad) && values_part(xs, bad)),
{
    let ms = member_views(xs);
    lemma_member_views(xs);
    lemma_members_free(ms, bad);
    if members_free_of(ms, bad) {
        assert forall|j: int| 0 <= j < xs.len() implies free_of_class((#[trigger] xs[j]).name@, bad) by {
            assert(member_free(ms[j], bad));
        }
        assert forall|j: int| 0 <= j < xs.len() implies strings_free_of(view((#[trigger] xs[j]).value), bad) by {
            assert(member_free(ms[j], bad));
        }
    }
    if names_free(xs, xs.len() as int, bad) && values_part(xs, bad) {
        assert forall|j: int| 0 <= j < ms.len() implies member_free(#[trigger] ms[j], bad) by {
            assert(free_of_class(xs[j].name@, bad) && strings_free_of(view(xs[j].value), bad));
        }
    }
}

proof fn lemma_distinct(xs: Seq<MemberX>)
    ensures
        distinct_names(member_views(xs)) == !repeated(xs),
{
    let ms = member_views(xs);
    lemma_member_views(xs);
    if repeated(xs) {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < xs.len() && (#[trigger] xs[i]).name@ == (#[trigger] xs[j]).name@;
        assert(ms[i].name == ms[j].name);
    }
    if !distinct_names(ms) {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < ms.len() && (#[trigger] ms[i]).name == (#[trigger] ms[j]).name;
        assert(xs[i].name@ == xs[j].name@);
    }
}

/// There are at most as many names as they weigh.
proof fn lemma_weight_len(xs: Seq<MemberX>, k: int)
    requires
        0 <= k,
    ensures
        weight(xs, k) >= k,
    decreases k,
{
    if k > 0 {
        lemma_weight_len(xs, k - 1);
    }
}

proof fn lemma_total_ge(st: Seq<&ValueX>)
    ensures
        total(st) >= st.len(),
    decreases st.len(),
{
    if st.len() > 0 {
        lemma_total_ge(st.drop_last());
    }
}

/// The work of checking one value: of its size, `own` is its own and `inner` is that of the `kids` values it adds to
/// the list. `cost` steps so far, and `c` for this value, stay within the bound.
proof fn lemma_pay(n: nat, m: nat, rest: nat, own: nat, inner: nat, len: nat, kids: nat, cost: nat, c: nat)
    requires
        m >= 1,
        rest + own + inner <= n,
        cost <= 16 * m * (n - (rest + own + inner)) + 3 * (len + 1),
        c + 3 <= 16 * m * own + 3 * kids,
    ensures
        cost + c <= 16 * m * (n - (rest + inner)) + 3 * (len + kids),
{
    assert(16 * m * (n - (rest + own + inner)) + 16 * m * own == 16 * m * (n - (rest + inner))) by (nonlinear_arith);
}

/// The first rule of the strict profile that `v` breaks, or `None` if it keeps them all, within
/// `STRICT_WORK_C * N * (lg N + 1)` steps for a value of size `N`.
pub fn strict(v: &ValueX) -> (r: (Option<StrictRule>, Ghost<nat>))
    ensures
        strict_contract(view(*v), r.0, r.1@),
{
    let ghost whole = view(*v);
    let ghost n = size(whole);
    let ghost m = lg(n) + 1;
    let mut sur = false;
    let mut non = false;
    let mut todo: Vec<&ValueX> = Vec::new();
    todo.push(v);
    let ghost mut cost: nat = 1;
    proof {
        let none = Seq::<&ValueX>::empty();
        assert(todo@ =~= none.push(v));
        lemma_total_push(none, v);
        assert(total(none) == 0);
        lemma_all_push(none, v, surrogate());
        lemma_all_push(none, v, noncharacter());
        assert(16 * m * (n - n) == 0) by (nonlinear_arith);
        assert(STRICT_WORK_C as nat * n * (lg(n) + 1) == 16 * m * n) by (nonlinear_arith)
            requires
                m == lg(n) + 1,
                STRICT_WORK_C == 16,
        ;
    }
    let ghost mut before = todo@;
    while let Some(x) = todo.pop()
        invariant
            before == todo@,
            whole == view(*v),
            n == size(whole),
            m == lg(n) + 1,
            STRICT_WORK_C as nat * n * (lg(n) + 1) == 16 * m * n,
            total(todo@) <= n,
            unique_names(whole) == all_unique(todo@),
            strings_free_of(whole, surrogate()) == (!sur && all_free(todo@, surrogate())),
            strings_free_of(whole, noncharacter()) == (!non && all_free(todo@, noncharacter())),
            cost <= 16 * m * (n - total(todo@)) + 3 * todo@.len(),
        ensures
            todo@.len() == 0,
        decreases total(todo@),
    {
        let ghost st = todo@;
        proof {
            assert(before =~= st.push(x));
            lemma_total_push(st, x);
            lemma_all_push(st, x, surrogate());
            lemma_all_push(st, x, noncharacter());
        }
        match x {
            ValueX::String(c) => {
                let (a, b, Ghost(k)) = scan(c);
                if a {
                    sur = true;
                }
                if b {
                    non = true;
                }
                proof {
                    assert(unique_names(view(*x)));
                    let own = 1 + c@.len();
                    assert(k + 4 <= 16 * m * own) by (nonlinear_arith)
                        requires
                            m >= 1,
                            own == 1 + k,
                    ;
                    lemma_pay(n, m, total(st), own, 0, st.len(), 0, cost, k + 1);
                    cost = cost + k + 1;
                }
            },
            ValueX::Array(xs) => {
                proof {
                    lemma_size(xs@);
                }
                let Ghost(k) = add_values(&mut todo, xs);
                proof {
                    assert(unique_names(view(*x)) == values_unique_names(views(xs@)));
                    assert(strings_free_of(view(*x), surrogate()) == values_free_of(views(xs@), surrogate()));
                    assert(strings_free_of(view(*x), noncharacter()) == values_free_of(views(xs@), noncharacter()));
                    lemma_pay(n, m, total(st), 1, size_to(xs@, xs@.len() as int), st.len(), xs@.len(), cost, k + 1);
                    cost = cost + k + 1;
                }
            },
            ValueX::Object(xs) => {
                let ghost w = weight(xs@, xs@.len() as int);
                let ghost inner = member_size_to(xs@, xs@.len() as int);
                let (twice, Ghost(k1)) = has_repeated(xs);
                proof {
                    lemma_member_size(xs@);
                    lemma_distinct(xs@);
                    lemma_weight_len(xs@, xs@.len() as int);
                    lemma_lg_mono(xs@.len(), n);
                    let g = lg(xs@.len()) + 1;
                    assert(10 * w * g <= 10 * w * m) by (nonlinear_arith)
                        requires
                            g <= m,
                    ;
                    assert(10 * w * m + 2 * w + 5 <= 16 * m * (1 + w)) by (nonlinear_arith)
                        requires
                            m >= 1,
                    ;
                }
                if twice {
                    proof {
                        assert(!unique_names(view(*x)));
                        lemma_pay(n, m, total(st), 1 + w, inner, st.len(), 0, cost, k1 + 1);
                        lemma_total_ge(st);
                        let rest = total(st) + inner;
                        assert(16 * m * (n - rest) + 3 * rest <= 16 * m * n) by (nonlinear_arith)
                            requires
                                m >= 1,
                                0 <= rest,
                        ;
                    }
                    return (Some(StrictRule::UniqueNames), Ghost(cost + k1 + 1));
                }
                let (a, b, Ghost(k2)) = add_members(&mut todo, xs);
                proof {
                    assert(unique_names(view(*x)) == members_unique_names(member_views(xs@)));
                    assert(strings_free_of(view(*x), surrogate()) == members_free_of(member_views(xs@), surrogate()));
                    assert(strings_free_of(view(*x), noncharacter()) == members_free_of(member_views(xs@), noncharacter()));
                }
                if a {
                    sur = true;
                }
                if b {
                    non = true;
                }
                proof {
                    lemma_pay(n, m, total(st), 1 + w, inner, st.len(), xs@.len(), cost, k1 + k2 + 1);
                    cost = cost + k1 + k2 + 1;
                }
            },
            _ => {
                proof {
                    assert(unique_names(view(*x)));
                    assert(strings_free_of(view(*x), surrogate()));
                    assert(strings_free_of(view(*x), noncharacter()));
                    let own = size(view(*x));
                    assert(4 <= 16 * m * own) by (nonlinear_arith)
                        requires
                            m >= 1,
                            own >= 1,
                    ;
                    lemma_pay(n, m, total(st), own, 0, st.len(), 0, cost, 1);
                    cost = cost + 1;
                }
            },
        }
        proof {
            before = todo@;
        }
    }
    proof {
        assert(total(todo@) == 0);
    }
    let r = if sur {
        Some(StrictRule::NoSurrogates)
    } else if non {
        Some(StrictRule::NoNoncharacters)
    } else {
        None
    };
    (r, Ghost(cost))
}

} // verus!
