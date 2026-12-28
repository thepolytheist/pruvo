//! What comes after each position of a text, computed once from its end back: where its white space, its
//! line and the blank lines after it end. With these the parser looks past a gap in one step, so it never
//! pays for the same one twice.

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::block::*;
#[cfg(verus_only)]
use crate::coll::mark_at;
#[cfg(verus_only)]
use crate::directive::lit_at;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::oneline::*;
#[cfg(verus_only)]
use crate::stream::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
use vstd::prelude::*;

verus! {

// --- Characters -----------------------------------------------------------------------------------

pub fn nb(c: u32) -> (r: bool)
    ensures
        r == is_nb_char(c),
{
    c == 0x09 || (0x20 <= c && c <= 0x7E) || c == 0x85 || (0xA0 <= c && c <= 0xD7FF) || (0xE000 <= c && c
        <= 0xFFFD && c != 0xFEFF) || (0x010000 <= c && c <= 0x10FFFF)
}

pub fn solid_char(c: u32) -> (r: bool)
    ensures
        r == is_ns_char(c),
{
    nb(c) && c != 0x20 && c != 0x09
}

pub fn eol(c: u32) -> (r: bool)
    ensures
        r == is_b_char(c),
{
    c == 0x0A || c == 0x0D
}

/// Characters that are no line break.
pub open spec fn on_line() -> spec_fn(u32) -> bool {
    |c: u32| !is_b_char(c)
}

// --- The table ------------------------------------------------------------------------------------

/// What comes after a position `i`.
#[derive(Clone, Copy)]
pub struct Row {
    /// `wend`: where its white space ends.
    pub w: usize,
    /// How many spaces come first.
    pub sp: usize,
    /// Where the characters that a comment can have end.
    pub nl: usize,
    /// The next line break, or the end.
    pub br: usize,
    /// `skip_lines`: the first line that is not blank, if `i` starts a line.
    pub sk: usize,
    /// `limit`: the next line with `---` or `...`, or the end.
    pub lim: usize,
    /// Whether `i` starts a line.
    pub start: bool,
}

pub open spec fn row_ok(t: Seq<u32>, i: int, r: Row) -> bool {
    &&& r.w == wend(t, i)
    &&& r.sp == spaces(t, i)
    &&& r.nl == cend(nbs(), t, i)
    &&& r.br == cend(on_line(), t, i)
    &&& r.sk == skip_lines(t, i)
    &&& r.lim == limit(t, i)
    &&& r.start == starts_line(t, i)
}

/// `rows` has the right row for each position from `lo` on.
pub open spec fn rows_ok(t: Seq<u32>, rows: Seq<Row>, lo: int) -> bool {
    &&& rows.len() == t.len() + 1
    &&& forall|i: int| lo <= i <= t.len() ==> row_ok(t, i, #[trigger] rows[i])
}

/// The rows of a text, with nothing but whether each position starts a line.
#[allow(clippy::ptr_arg)]
fn line_starts(t: &Vec<u32>) -> (r: (Vec<Row>, Ghost<nat>))
    requires
        t@.len() <= usize::MAX / 2,
    ensures
        r.0@.len() == t@.len() + 1,
        forall|i: int| 0 <= i <= t@.len() ==> (#[trigger] r.0@[i]).start == starts_line(t@, i),
        r.1@ <= 2 * t@.len() + 1,
{
    let row = Row { w: 0, sp: 0, nl: 0, br: 0, sk: 0, lim: 0, start: true };
    let mut rows: Vec<Row> = Vec::new();
    rows.push(row);
    let ghost mut cost: nat = 1;
    let mut start = true;
    let mut i: usize = 0;
    let n = t.len();
    while i < n
        invariant
            n == t@.len(),
            i <= n,
            n <= usize::MAX / 2,
            rows@.len() == i + 1,
            start == starts_line(t@, i as int),
            forall|k: int| 0 <= k <= i ==> (#[trigger] rows@[k]).start == starts_line(t@, k),
            cost <= 2 * i + 1,
        decreases n - i,
    {
        let c = t[i];
        start = c == 0x0A || (c == 0x0D && !(i + 1 < n && t[i + 1] == 0x0A)) || (c == 0xFEFF && start);
        i += 1;
        rows.push(Row { w: 0, sp: 0, nl: 0, br: 0, sk: 0, lim: 0, start });
        proof {
            cost = cost + 2;
        }
    }
    (rows, Ghost(cost))
}

/// `c c c` at `i`, as a word.
#[allow(clippy::ptr_arg)]
pub fn three(t: &Vec<u32>, i: usize, c: u32) -> (r: bool)
    requires
        i <= t@.len() <= usize::MAX / 2,
    ensures
        r == marker(seq![c, c, c], t@, i as int),
{
    let n = t.len();
    let r = i + 3 <= n && t[i] == c && t[i + 1] == c && t[i + 2] == c && (i + 3 == n || eol(t[i + 3]) || t[i
        + 3] == 0x20 || t[i + 3] == 0x09);
    proof {
        let s = seq![c, c, c];
        assert(s[0] == c && s[1] == c && s[2] == c);
        if lit_at(t@, i as int, s) {
            assert(s[0] == t@[i + 0] && s[1] == t@[i + 1] && s[2] == t@[i + 2]);
        }
    }
    r
}

/// `comment_break`, in a text whose row at `q` is known.
#[allow(clippy::ptr_arg)]
fn break_after(t: &Vec<u32>, q: usize) -> (r: Option<usize>)
    requires
        q <= t@.len() <= usize::MAX / 2,
    ensures
        match r {
            Some(p) => comment_break(t@, q as int) == Some(p as int),
            None => comment_break(t@, q as int) is None,
        },
{
    let n = t.len();
    if q == n {
        Some(q)
    } else if t[q] == 0x0A {
        Some(q + 1)
    } else if t[q] == 0x0D {
        if q + 1 < n && t[q + 1] == 0x0A {
            Some(q + 2)
        } else {
            Some(q + 1)
        }
    } else {
        None
    }
}

/// The whole table.
pub fn rows_of(t: &Vec<u32>) -> (r: (Vec<Row>, Ghost<nat>))
    requires
        t@.len() <= usize::MAX / 2,
    ensures
        rows_ok(t@, r.0@, 0),
        r.1@ <= 3 * t@.len() + 2,
{
    let (mut rows, Ghost(c0)) = line_starts(t);
    let ghost mut cost: nat = c0;
    let n = t.len();
    let last = Row { w: n, sp: 0, nl: n, br: n, sk: n, lim: n, start: rows[n].start };
    rows.set(n, last);
    proof {
        lemma_before_break(t@, n as int);
    }
    let mut i = n;
    while i > 0
        invariant
            n == t@.len(),
            i <= n <= usize::MAX / 2,
            rows_ok(t@, rows@, i as int),
            forall|k: int| 0 <= k < i ==> (#[trigger] rows@[k]).start == starts_line(t@, k),
            cost <= 2 * n + 1 + (n - i),
        decreases i,
    {
        let ghost old = rows@;
        i -= 1;
        let c = t[i];
        let next = rows[i + 1];
        let white = c == 0x20 || c == 0x09;
        let start = rows[i].start;
        let w = if white {
            next.w
        } else {
            i
        };
        proof {
            assert(row_ok(t@, i + 1, old[i + 1]));
            lemma_cend(whites(), t@, i as int);
            lemma_before_break(t@, i as int);
        }
        let q = if w < n && t[w] == 0x23 && (w > i || start) {
            proof {
                lemma_cend(nbs(), t@, w + 1);
                assert(row_ok(t@, w + 1, old[w + 1]));
            }
            rows[w + 1].nl
        } else {
            w
        };
        let sk = match break_after(t, q) {
            Some(p) => {
                proof {
                    assert(row_ok(t@, p as int, old[p as int]));
                }
                rows[p].sk
            },
            None => i,
        };
        let stop = start && (three(t, i, 0x2D) || three(t, i, 0x2E));
        proof {
            lemma_spaces(t@, i + 1);
        }
        let row = Row {
            w,
            sp: if c == 0x20 {
                next.sp + 1
            } else {
                0
            },
            nl: if nb(c) {
                next.nl
            } else {
                i
            },
            br: if eol(c) {
                i
            } else {
                next.br
            },
            sk,
            lim: if stop {
                i
            } else {
                next.lim
            },
            start,
        };
        rows.set(i, row);
        proof {
            cost = cost + 1;
            assert(row_ok(t@, i as int, row));
            assert forall|k: int| i <= k <= n implies row_ok(t@, k, #[trigger] rows@[k]) by {
                if k > i {
                    assert(rows@[k] == old[k]);
                }
            }
        }
    }
    (rows, Ghost(cost))
}

// --- A document's part of the text ----------------------------------------------------------------

/// The text `t` up to `hi`, with its table.
#[derive(Clone, Copy)]
pub struct Text<'a> {
    pub t: &'a Vec<u32>,
    pub rows: &'a Vec<Row>,
    pub hi: usize,
}

/// Up to a cut, a run of characters that no line break and no byte order mark is in ends at the same place.
pub proof fn lemma_take_run(c: spec_fn(u32) -> bool, t: Seq<u32>, x: int, i: int)
    requires
        cut_at(t, x),
        0 <= i < x,
        !c(0x0A),
        !c(0x0D),
        !c(0xFEFF),
    ensures
        cend(c, t.take(x), i) == cend(c, t, i) <= x,
{
    lemma_cend(c, t, i);
    if x < t.len() {
        assert(!c(t[x - 1]));
    }
    lemma_take_cend(c, t, x, i);
}

impl<'a> Text<'a> {
    pub open spec fn s(&self) -> Seq<u32> {
        self.t@.take(self.hi as int)
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.t@.len() <= usize::MAX / 2
        &&& self.hi <= self.t@.len()
        &&& cut_at(self.t@, self.hi as int)
        &&& rows_ok(self.t@, self.rows@, 0)
    }

    pub fn at(&self, i: usize) -> (c: u32)
        requires
            self.wf(),
            i < self.s().len(),
        ensures
            c == self.s()[i as int],
    {
        self.t[i]
    }

    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> (n: usize)
        requires
            self.wf(),
        ensures
            n == self.s().len(),
            n <= usize::MAX / 2,
    {
        self.hi
    }

    /// Whether the character at `i` is `c`.
    pub fn is(&self, i: usize, c: u32) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (i < self.s().len() && self.s()[i as int] == c),
    {
        i < self.hi && self.t[i] == c
    }

    pub fn starts(&self, i: usize) -> (r: bool)
        requires
            self.wf(),
            i <= self.s().len(),
        ensures
            r == starts_line(self.s(), i as int),
    {
        proof {
            lemma_take_line(self.t@, self.hi as int, i as int);
            assert(row_ok(self.t@, i as int, self.rows@[i as int]));
        }
        self.rows[i].start
    }

    pub fn wend(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
            i <= self.s().len(),
        ensures
            r == wend(self.s(), i as int),
            i <= r <= self.s().len(),
    {
        proof {
            lemma_take_line(self.t@, self.hi as int, i as int);
            lemma_cend(whites(), self.t@, i as int);
            assert(row_ok(self.t@, i as int, self.rows@[i as int]));
        }
        self.rows[i].w
    }

    pub fn spaces(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
            i <= self.s().len(),
        ensures
            r == spaces(self.s(), i as int),
            i + r <= wend(self.s(), i as int) <= self.s().len(),
    {
        proof {
            lemma_take_line(self.t@, self.hi as int, i as int);
            lemma_spaces_wend(self.s(), i as int);
            assert(row_ok(self.t@, i as int, self.rows@[i as int]));
        }
        self.rows[i].sp
    }

    /// Where the characters that a line can have end.
    pub fn line_end(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
            i <= self.s().len(),
        ensures
            r == cend(nbs(), self.s(), i as int),
            i <= r <= self.s().len(),
    {
        proof {
            lemma_cend(nbs(), self.s(), i as int);
            if i < self.hi {
                lemma_take_run(nbs(), self.t@, self.hi as int, i as int);
            }
            assert(row_ok(self.t@, i as int, self.rows@[i as int]));
        }
        if i < self.hi {
            self.rows[i].nl
        } else {
            i
        }
    }

    pub fn one_line(&self, i: usize, j: usize) -> (r: bool)
        requires
            self.wf(),
            i <= j <= self.s().len(),
        ensures
            r == one_line(self.s(), i as int, j as int),
    {
        let r = self.rows[i].br >= j;
        proof {
            assert(row_ok(self.t@, i as int, self.rows@[i as int]));
            lemma_cend(on_line(), self.t@, i as int);
            let b = self.rows@[i as int].br as int;
            let s = self.s();
            if b < j {
                assert(is_b_char(s[b]));
            } else {
                assert forall|k: int| i <= k < j implies !is_b_char(#[trigger] s[k]) by {
                    assert(on_line()(self.t@[k]));
                }
            }
        }
        r
    }

    /// How long the line break at `i` is.
    pub fn brk(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == brk(self.s(), i as int),
            r <= 2,
            r > 0 ==> i + r <= self.s().len(),
    {
        if i >= self.hi {
            0
        } else if self.t[i] == 0x0A {
            1
        } else if self.t[i] == 0x0D {
            if i + 1 < self.hi && self.t[i + 1] == 0x0A {
                2
            } else {
                1
            }
        } else {
            0
        }
    }

    pub fn rest_of_line(&self, i: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            i <= self.s().len(),
        ensures
            match r {
                Some(q) => rest_of_line(self.s(), i as int) == Some(q as int) && i <= q <= self.s().len(),
                None => rest_of_line(self.s(), i as int) is None,
            },
    {
        let w = self.wend(i);
        let start = self.starts(i);
        proof {
            lemma_before_break(self.s(), i as int);
        }
        let q = if w < self.hi && self.t[w] == 0x23 && (w > i || start) {
            self.line_end(w + 1)
        } else {
            w
        };
        if q == self.hi {
            Some(q)
        } else {
            let b = self.brk(q);
            if b > 0 {
                Some(q + b)
            } else {
                None
            }
        }
    }

    pub fn skip_lines(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
            i <= self.s().len(),
            line_or_end(self.s(), i as int),
        ensures
            r == skip_lines(self.s(), i as int),
            i <= r <= self.s().len(),
    {
        proof {
            lemma_take_skip(self.t@, self.hi as int, i as int);
            lemma_skip_lines(self.s(), i as int);
            assert(row_ok(self.t@, i as int, self.rows@[i as int]));
        }
        self.rows[i].sk
    }

    pub fn after_comments(&self, i: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            i <= self.s().len(),
        ensures
            match r {
                Some(q) => after_comments(self.s(), i as int) == Some(q as int) && i <= q
                    <= self.s().len() && line_or_end(self.s(), q as int),
                None => after_comments(self.s(), i as int) is None,
            },
    {
        proof {
            lemma_before_break(self.s(), i as int);
        }
        if self.starts(i) {
            proof {
                lemma_skip_lines(self.s(), i as int);
            }
            Some(self.skip_lines(i))
        } else {
            match self.rest_of_line(i) {
                Some(q) => {
                    proof {
                        lemma_skip_lines(self.s(), q as int);
                    }
                    Some(self.skip_lines(q))
                },
                None => None,
            }
        }
    }

    pub fn separated(&self, n: usize, i: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            i <= self.s().len(),
        ensures
            match r {
                Some(q) => separated(n as int, self.s(), i as int) == Some(q as int) && i <= q
                    <= self.s().len(),
                None => separated(n as int, self.s(), i as int) is None,
            },
    {
        match self.rest_of_line(i) {
            None => {
                let w = self.wend(i);
                if w > i || self.starts(i) {
                    Some(w)
                } else {
                    None
                }
            },
            Some(_) => match self.after_comments(i) {
                Some(p) => if self.spaces(p) >= n {
                    Some(self.wend(p))
                } else {
                    None
                },
                None => None,
            },
        }
    }

    pub fn solid(&self, i: usize) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == solid(self.s(), i as int),
    {
        i < self.hi && solid_char(self.t[i]) && self.t[i] != 0x23
    }

    #[allow(clippy::manual_filter)]
    pub fn next_solid(&self, n: usize, i: usize) -> (r: Option<usize>)
        requires
            self.wf(),
            i <= self.s().len(),
        ensures
            match r {
                Some(q) => next_solid(n as int, self.s(), i as int) == Some(q as int) && i <= q
                    < self.s().len() && solid(self.s(), q as int),
                None => next_solid(n as int, self.s(), i as int) is None,
            },
    {
        if self.solid(i) {
            return Some(i);
        }
        match self.separated(n, i) {
            Some(q) => if self.solid(q) {
                Some(q)
            } else {
                None
            },
            None => None,
        }
    }

    pub fn mark(&self, c: u32, i: usize) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == mark(c, self.s(), i as int),
    {
        i < self.hi && self.t[i] == c && !(i + 1 < self.hi && solid_char(self.t[i + 1]))
    }

    pub fn mark_at(&self, c: u32, w: usize, p: usize) -> (r: bool)
        requires
            self.wf(),
            p <= self.s().len(),
        ensures
            r == mark_at(c, w as int, self.s(), p as int),
    {
        let s = self.spaces(p);
        s == w && self.mark(c, p + w)
    }
}

/// The spaces come first in the white space.
pub proof fn lemma_spaces_wend(t: Seq<u32>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        i + spaces(t, i) <= wend(t, i) <= t.len(),
    decreases t.len() - i,
{
    lemma_cend(whites(), t, i);
    if i < t.len() && is_s_space(t[i]) {
        lemma_spaces_wend(t, i + 1);
    }
}

} // verus!
