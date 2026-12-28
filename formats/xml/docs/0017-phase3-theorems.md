# 0017: The Phase 3 theorem statements

- **Status:** Accepted (#135; accepted 2026-12-10). The statements in `formats/xml/parser/src/theorems.rs`
  and the entry point's signature below are frozen: changing one needs a new decision record
  (AGENTS.md, rules for proofs and code). One exception: the value of `WORK_C` in T4b is set
  once, by the PR with the first T4b proof, as an amendment of this record (see T4b below);
  from then on it is frozen like the rest. Decision 0019 amends `work_bound` with a term for
  Bind (`bind_work`), and `work_bound` now takes the input itself rather than its length.
  Decision 0020 adds a term for the reference graph's default-value roots and No Recursion
  across contexts (`ref_work`). Decision 0021 adds the budget's count to `N`. The first T4b
  proof sets `WORK_C` to 2^22 (4,194,304); it is frozen from then on.
  [Decision 0031](0031-unsupported-outcome.md) adds the outcome `Unsupported(Rule)`: an arm of
  `outcome_ok`, which T5 to T7 use, and a conjunct of `t7_classes`.
- **Date:** 2026-12-09
- **Plan step:** Phase 3, step 1 of plan §6.3: write the theorem statements first, review them
  (with the advisor, Phase 0 step 0.5), freeze them, then prove them.

## Context

Plan §6.2 lists eight properties of the verified parser, T1 to T8, in prose. T4's spec half,
T4a, is already a statement (`expansion::t4a_statement`) and is proven (`interp::t4a`). The rest
need a precise form before any parser code exists, for two reasons. A statement written after the
proof tends to say what the proof happens to show. And the statements decide the parser's shape:
whether it must reproduce the spec's choice of rule, how much work it may do, and what it returns.

Since Phase 1 the spec has everything the statements need:

- `outcome::spec_bytes_result(x, b)`: the outcome of the bytes `x` under the budget `b`, one of
  `Accepted(Document)`, `NotWellFormed(Rule)` and `ResourceLimit(Limit)` (decisions 0012 and
  0014).
- `interp::outcome::OutcomeX` and `outcome_ok(s, r, o)`: an exec outcome and the relation between
  it and a spec outcome. On acceptance it compares trees with `interp::docmodel::doc_ok`; on
  rejection or a limit it requires the same rule or the same limit.
- `interp::outcome::bytes_result`, the spec's own checker, already ensures
  `outcome_ok(chars, r, spec_bytes_result(x, b))`. It is the existence proof that the statements
  below are satisfiable, but it is not the parser: it has no proven bound on its work and takes
  seconds on some inputs of a few kilobytes found by fuzzing.

## Decision

### The entry point

```text
pub fn parse(x: &[u8], b: Budget) -> (res: (OutcomeX, Ghost<nat>))
    ensures parse_contract(x@, b, res.0, res.1@)
```

`parse` takes the input as bytes, so the decoder (plan §6.1) is inside the proof. The budget is a
parameter, not a constant: the spec's outcome depends on it, and callers (the FFI shim, Phase 4)
choose it. The ghost `nat` is the step count for T4b; it is erased from the compiled parser.

The output type is the spec crate's `OutcomeX`, so that `outcome_ok` and `doc_ok` are the only
view functions in the trusted base. A faster representation inside the parser is fine; `parse`
converts at the end, and the conversion is part of the proven code.

### The statements

All are `spec fn`s in `formats/xml/parser/src/theorems.rs`, over `x: Seq<u8>`, `b: Budget` and the parser's
result `r: OutcomeX`. `chars_of(x)` is the decoded text, or empty when the bytes do not decode
(as in `bytes_result`'s contract).

| # | Statement | Form |
|---|---|---|
| T1 | Memory safety | A property of the crate, checked in CI (below) |
| T2 | No panics | Likewise |
| T3 | Termination | Likewise |
| T4a | Expansion stays within the budget | `expansion::t4a_statement()`, proven |
| T4b | Work is bounded | `t4b_work(x, b, steps)`: `steps <= work_bound(x, b, out_size(spec_bytes_result(x, b)))` (decision 0019 added Bind's term, decision 0020 the reference graph's term) |
| T5 | Soundness | `t5_sound`: `r is Accepted ==> outcome_ok(chars_of(x), r, spec_bytes_result(x, b))` |
| T6 | Completeness | `t6_complete`: `spec_bytes_result(x, b) is Accepted ==> outcome_ok(...)` |
| T7 | Error agreement | `t7_exact`: `outcome_ok(...)` in every case |
| T8 | The spec is right | Not provable; the ledger (Phase 2) |

`parse_contract` is the conjunction of T5, T6, T7 and T4b. T7 in its exact form implies T5 and
T6; they are stated on their own anyway, so that the table above maps one to one onto the plan,
and so that the fallback below keeps them.

**T1 to T3** are not statements about a result, so they are checked on the crate. CI fails
unless, in `formats/xml/parser/`:

1. `#![forbid(unsafe_code)]` holds (T1, together with Verus's bounds and overflow checks on
   every index and arithmetic operation);
2. no `assume`, `admit`, `#[verifier::external_body]`, `#[verifier::external]` or
   `assume_specification` appears outside an allowlist kept in this record (empty today);
3. no `#[verifier::exec_allows_no_decreases_clause]` appears (T3: every loop and recursive exec
   function then carries a `decreases` clause Verus checks);
4. no `unwrap`, `expect`, `panic!`, `unreachable!` or slice indexing appears in exec code unless
   Verus proves its precondition (T2: Verus already requires this for indexing and arithmetic;
   for the rest, a grep in CI keeps it visible to reviewers);
5. `cargo verus verify --workspace` passes.

**T4 splits in three.** T4a (the spec's expansion stays within the budget) is done. T4b bounds
the parser's work by a ghost step counter. A step is one loop iteration or one recursive call, and
allocating or growing a buffer by `k` elements costs `k` steps, so the bound on work also bounds
the memory the parser allocates. The counter's honesty is not proven: that every loop ticks is a
review rule for `formats/xml/parser/`, checked by reading the code. This is an acknowledged gap in the
evidence for T4b, listed in the trusted base below. T4c, the size of the output, is a fact
about the spec alone, since T5 makes the parser's tree the spec's, so it needs no parser
statement. What it can say is limited (next paragraph): neither the raw tree (`doc_tree`, before
namespace processing) nor the namespace-processed document is linear in the input in general.
The budget counts the characters of default values but not the names of defaulted attributes,
which are copied onto every element of the declared type. T4c will be stated and proven in
`formats/xml/spec/` as a lemma next to T4a; its bounds on the raw tree and on `doc_size` are left to that
lemma. `doc_size` depends on more than the raw tree's size and depth: it also counts the comments
and processing instructions outside the document element, which the raw tree does not hold.

**The work bound** was first `WORK_C · N · (lg N + 1)`. Decisions 0019 and 0020 add
`WORK_C · bind_work(x) · (lg N + 1)` and `WORK_C · ref_work(x, b) · (lg N + 1)`, and
`formats/xml/parser/src/theorems.rs` states the whole bound. The first term has `N = x.len() + b.max_size + out + 1`
(decision 0021 adds `b.max_count`), where
`out` is `out_size` of the spec's outcome: `doc_size` of the accepted document, or 0. `b.max_size`
enters because expansion and copied defaults can produce that many characters from a short input
(decisions 0006, 0008, 0009, 0012). `out` enters because the output can be larger than both:
`OutcomeX` gives every start tag its own copy of its namespace name and of the namespace bindings
in scope, as the data model does (decision 0002, Infoset [in-scope namespaces]), and no entity or
default is involved. A root that declares a default namespace with a URI of `k` characters, with
`k` empty children `<c/>`, is about `5k` bytes of input and more than `2k²` characters of output
(each child's namespace name and its binding in scope). A bound in the
input and the budget alone would then contradict T6, since returning `ResourceLimit` there is
not the spec's outcome (found in review of the first draft). `doc_size` counts every string the
output owns and one per item, so it is, up to a constant, what any `OutcomeX` that `doc_ok`
accepts must allocate. The `lg N` factor leaves room for sorted lookups (attribute
uniqueness, entity and attribute-list tables) without hashing, whose worst case is not linear.
`WORK_C` was 64 until the PR with the first T4b proof set its value once, by amending this
record (the exception in the status line): `WORK_C = 2^22 = 4,194,304`. The proof
(`formats/xml/parser/src/parse.rs`, `parse`) bounds the decode stage by `25 · |x| + 200`, line-end
normalization by `2 · |x| + 1`, and the document stage by
`4,000,000 · (n0 + bind_work + ref_work + out) · (lg n0 + 1)` with `n0 = |t| + max_size +
max_count + 1` (`formats/xml/parser/src/wcost.rs`, `lemma_doc_le`); 2^22 is the first power of two above
their sum. The form of the bound does not change, and the value is frozen from then on.

**T7 is exact.** The parser returns the spec's rule, not just a rejection. The spec's rule is
the first violated rule in the fixed order of `spec_document_result` (and of `bytes_chars` for
encoding rules), so the parser must check constraints in an order that lets it report the same
one. That costs design freedom (a streaming parser cannot stop at the first violation it sees if
an earlier rule in the spec's order might fail later in the input), but it is what makes the
parser's error messages as trustworthy as its trees, and it is what `bytes_result` already
achieves. The plan allows a weaker T7 for v1; `t7_classes` (rejects exactly when the spec
rejects, stops at a limit exactly when the spec does) is that weaker form. Moving to it requires
a decision record with the reason, and keeps T5 and T6 unchanged.

### The trusted base for Phase 3

Plan §6.4, made concrete: Verus and Z3; rustc; vstd and the `assume_specification`s it ships; the
spec (`formats/xml/spec/src/*.rs`, checked against the W3C text by review and against the reference parsers by
the ledger); the view functions `outcome_ok` and `doc_ok`, which say what "the same tree" means;
the honesty of the T4b step counter; the allocator (glibc's `malloc` for the parser's own tests and
the preload library, mimalloc for `libpruvo_xml_ffi` and `pruvo-xmllint`, [decision
0030](0030-rust-allocator.md)), and the process abort on allocation failure (allocation size is
bounded by T4b, availability is not); the FFI shim (Phase 4, unverified, fuzzed); and the harness
and canonicalizer, for claims made from test runs.

## Alternatives considered

- **Return `Result<DocumentX, Error>`** with limits as one kind of error. Rejected: a limit says
  nothing about well-formedness, and the spec keeps it a separate outcome; the
  parser's type should not blur what the spec keeps apart.
- **A fixed budget** (`DEFAULT_BUDGET`) instead of a parameter. Rejected: callers need to choose
  it (libxml2 exposes its limits), and T6 would then only cover one budget.
- **Class-level T7 as the target.** Kept as the fallback, not the target: the exact form is
  already achieved by the spec's checker, so it is known to be possible, and downgrading later is
  cheap while upgrading later would mean restructuring a proven parser.
- **A bound in the input and the budget alone**, as in the first draft. Unsatisfiable together
  with T6 while the output owns its copies (above). It becomes possible only with a shared
  representation of in-scope namespaces in `OutcomeX` and a view relation for it; that is open
  question 4, and choosing it would amend the frozen signature by a decision record.
- **Quadratic work bound** (`N²`). Easier to meet, and still rules out exponential blowup, but it
  admits a parser that takes minutes on a 10 MB document. `N log N` is what a production parser
  achieves; if the first proofs show it is unreachable for some part of the spec, the record is
  amended with the reason.
- **Prove T4b with an instrumented cost model in Verus** instead of a hand-maintained counter.
  Verus has no such model today; revisit if one appears.

## Consequences

- `formats/xml/parser/` depends on `pruvo-xml-spec` and has `src/theorems.rs` with the statements. It has no
  exec code yet; the next step is the decoder (plan §6.1), proven against `encoding::bytes_chars`.
- CI gains the crate checks for T1 to T3 when `formats/xml/parser/` gets its first exec function.
- T4c is a new spec lemma, to add in its own PR.
- Open questions for review:
  1. Is `N log N` the right shape for T4b, and are `b.max_size` and the output's size the right
     extra terms?
  2. Should memory be bounded separately from work (for a streaming parser, by something like
     the depth and the largest token rather than the input), or is "memory ≤ work" enough for v1?
  3. Exact T7 versus class T7, given the cost to a streaming design.
  4. The output can be quadratic in the input (T4b above), which T4b allows and the budget does
     not limit. Should v1 accept that, give `OutcomeX` a shared representation of namespace
     scopes so that the output is linear, or add a limit on the output's size to the spec? The
     last is a spec change, with a ledger entry and its own decision.
