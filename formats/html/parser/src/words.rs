//! Comparing names with the words of the spec, which are string literals of the program.
//!
//! The steps counted are those over the name. Looking at a literal itself, whose length is fixed, is part
//! of the step that uses it.

use crate::chars::{append, same};
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::tree::names;
use vstd::prelude::*;
use vstd::string::StrSliceExecFns;
#[cfg(verus_only)]
use vstd::string::is_ascii_spec_bytes;

verus! {

/// `a` is the word `s`.
pub fn is(a: &[u32], s: &'static str) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (a@ == str(s)),
        r.1@ <= a@.len() + 1,
        r.1@ <= s@.len() + 1,
{
    if s.is_ascii() {
        let b = s.as_bytes();
        proof {
            broadcast use is_ascii_spec_bytes;

            assert(b@ =~= Seq::new(s@.len(), |i: int| s@[i] as u8));
        }
        if a.len() != b.len() {
            return (false, Ghost(1));
        }
        let mut i: usize = 0;
        while i < a.len()
            invariant
                i <= a@.len(),
                a@.len() == b@.len() == s@.len(),
                forall|j: int| 0 <= j < s@.len() ==> #[trigger] b@[j] == s@[j] as u8 && s@[j] as u32 <= 127,
                forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == str(s)[j],
            decreases a@.len() - i,
        {
            assert(b@[i as int] == s@[i as int] as u8);
            if a[i] != b[i] as u32 {
                assert(str(s)[i as int] == s@[i as int] as u32);
                return (false, Ghost(i as nat + 1));
            }
            i += 1;
        }
        assert(a@ =~= str(s));
        (true, Ghost(i as nat + 1))
    } else {
        // No word of the spec has other characters, and this does not rely on it.
        if a.len() != s.unicode_len() {
            return (false, Ghost(1));
        }
        let mut i: usize = 0;
        while i < a.len()
            invariant
                i <= a@.len(),
                a@.len() == s@.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == str(s)[j],
            decreases a@.len() - i,
        {
            if a[i] != s.get_char(i) as u32 {
                assert(str(s)[i as int] == s@[i as int] as u32);
                return (false, Ghost(i as nat + 1));
            }
            i += 1;
        }
        assert(a@ =~= str(s));
        (true, Ghost(i as nat + 1))
    }
}

/// The words are few and short, so that looking for a name among them takes at most [`SET_C`] steps.
pub open spec fn short(t: Seq<&'static str>) -> bool {
    &&& t.len() <= 100
    &&& forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i])@.len() <= 16
}

pub const SET_C: u64 = 2000;

/// `a` is one of the words `t`.
pub fn is_in(a: &[u32], t: &[&'static str]) -> (r: (bool, Ghost<nat>))
    requires
        short(t@),
    ensures
        r.0 == names(t@).contains(a@),
        r.1@ <= SET_C,
{
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    while i < t.len()
        invariant
            i <= t@.len(),
            short(t@),
            forall|j: int| 0 <= j < i ==> a@ != #[trigger] names(t@)[j],
            cost <= 18 * i + 1,
        decreases t@.len() - i,
    {
        assert(t@[i as int]@.len() <= 16);
        let (b, Ghost(c)) = is(a, t[i]);
        proof {
            cost = cost + c + 1;
        }
        if b {
            assert(names(t@)[i as int] == a@);
            return (true, Ghost(cost));
        }
        i += 1;
    }
    (false, Ghost(cost))
}

/// A set of names: the spec's `Seq<Seq<u32>>`.
#[derive(Clone, Copy)]
pub enum Set<'a> {
    Words(&'static [&'static str]),
    Name(&'a [u32]),
    Empty,
}

impl<'a> Set<'a> {
    pub open spec fn v(self) -> Seq<Seq<u32>> {
        match self {
            Set::Words(t) => names(t@),
            Set::Name(n) => seq![n@],
            Set::Empty => Seq::empty(),
        }
    }

    pub open spec fn ok(self) -> bool {
        self matches Set::Words(t) ==> short(t@)
    }

    /// Looking for a name takes `SET_C` times this at most.
    pub open spec fn weight(self) -> nat {
        match self {
            Set::Name(n) => n@.len() + 1,
            _ => 1,
        }
    }

    pub fn has(&self, a: &[u32]) -> (r: (bool, Ghost<nat>))
        requires
            self.ok(),
        ensures
            r.0 == self.v().contains(a@),
            r.1@ <= SET_C * self.weight(),
    {
        match self {
            Set::Words(t) => is_in(a, t),
            Set::Name(n) => {
                let (r, Ghost(c)) = same(n, a);
                proof {
                    assert(self.v()[0] == n@);
                    assert(self.v().contains(a@) == (n@ == a@));
                }
                (r, Ghost(c))
            },
            Set::Empty => (false, Ghost(1)),
        }
    }
}

/// The characters `s` again.
pub fn copy(s: &[u32]) -> (r: (Vec<u32>, Ghost<nat>))
    ensures
        r.0@ == s@,
        r.1@ == 2 * s@.len(),
{
    let mut v: Vec<u32> = Vec::new();
    let c = append(&mut v, s);
    assert(v@ =~= s@);
    (v, c)
}

/// The word `s` as characters.
pub fn word(s: &'static str) -> (r: (Vec<u32>, Ghost<nat>))
    ensures
        r.0@ == str(s),
        r.1@ <= 2 * s@.len() + 1,
{
    let mut v: Vec<u32> = Vec::new();
    let n = s.unicode_len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == s@.len(),
            v@ =~= str(s).take(i as int),
        decreases n - i,
    {
        v.push(s.get_char(i) as u32);
        i += 1;
    }
    assert(v@ =~= str(s));
    (v, Ghost(2 * s@.len() + 1))
}

} // verus!

/// Words written out, as a slice that is known to be [`short`]. In a proof it is the same `seq![…]`.
macro_rules! words {
    ($($s:literal),* $(,)?) => {
        verus_exec_expr!{{
            let w: &'static [&'static str] = &[$($s),*];
            proof {
                assert(w@ =~= seq![$($s),*]);
                assert(short(w@)) by {
                    $(reveal_strlit($s);)*
                }
            }
            w
        }}
    };
}

pub(crate) use words;
