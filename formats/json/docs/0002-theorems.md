# JSON 0002: The spec's shape and the theorem statements

- **Status:** Accepted 2026-12-27 (#266). The statements in `formats/json/parser/src/theorems.rs` are
  frozen, and changing one needs a new record. One exception: `PARSE_WORK_C` and `STRICT_WORK_C` are
  set once, by the PRs with the proofs that need them, as decision 0017 did with `WORK_C`.
- **Date:** 2026-12-27

## Context

[Record 0001](0001-scope.md) says what JSON's spec accepts and what is to be proven. This one says
how the spec is written and states the theorems exactly, before any parser code exists.

## Decision

### 1. The spec: `formats/json/spec` (`pruvo-json-spec`)

| Module | What it holds |
|---|---|
| `syntax` | The grammar of RFC 8259 §2 to §7, one function per ABNF rule |
| `value` | The values, `text_of(v)`: the texts that stand for `v`, `depth`, and a number's exact value (`decimal`) |
| `outcome` | `spec_result(bytes, max_depth)`: the value, a rule, or the limit |
| `strict` | `strict_violation(v)`: the first I-JSON rule a value breaks |
| `rules` | The stable IDs |

- **The grammar and the values are written separately.** The grammar follows the RFC's text rule by
  rule. `text_of` follows the shape of a value. Two short definitions that must agree are easier to
  check than one that does both, and `interp::value::lemma_value_has_text` proves that they do: a text
  is a `value` exactly when some `Value` has it.
- **Nesting** is written by depth, as in decision 0004, and `lemma_value_fixpoint` proves that the
  result satisfies the rule `value` as the RFC writes it. The proof goes through the values, so the
  core's nesting lemmas did not need the change that decision 0016, section 3 expected.
- **A number is its text.** `decimal` defines its exact value.
- **UTF-8 decoding** is XML's, moved unchanged to `pruvo_core::utf8`.
- **There is no separate checker** (decision 0016, section 3, item 11). `interp::examples` holds
  worked examples that Verus checks. The spec itself cannot be run. The
  parser, proven equal to it, is how JSONTestSuite tests it.

### 2. The parser's result: `formats/json/parser` (`pruvo-json`)

`parse(bytes, max_depth)` returns a tree (`ValueX`), a rule or the limit. `outcome_view` says which
spec outcome that is, by plain recursion, so "the same value" is an equality.

### 3. The statements

| # | Statement | Form |
|---|---|---|
| T1 to T3 | Memory safety, no panics, termination | Crate checks (`scripts/check-parser.sh`) and Verus |
| T4b | Linear work | `t4b_work`: steps at most `PARSE_WORK_C * (length + 1)` |
| T5 | Soundness | `t5_sound`: an accepted input is accepted by the spec, with the same value |
| T6 | Completeness | `t6_complete`: the converse |
| T7 | Exact agreement | `t7_exact`: the parser's outcome is the spec's, rule and limit included |
| | One value per text | `value_unique`: no text stands for two values |
| | The strict profile | `strict_contract`: it names the first rule broken, within `STRICT_WORK_C * N * (lg N + 1)` steps for a value of size `N` |

- **There is no size limit.** `parse` requires a length of at most `usize::MAX / 2`, which every Rust
  byte slice meets.
- **`value_unique` is needed.** The spec picks *a* value of an accepted text. It is well defined only
  if there is one to pick, which was not proven when this record was written.
- **The trusted base** is that of decision 0017 with this spec and `parser/src/result.rs` in place of
  XML's, and the same gap: that every loop counts its steps is checked by review.

### 4. The proof (added with the parser)

- `parse::parse` meets `parse_contract`: T5, T6, T7 and T4b, for every input and depth limit.
  `unique::lemma_value_unique` proves `value_unique`. `strict::strict` meets `strict_contract`.
- **`PARSE_WORK_C` is 16**, now frozen. The proof gives at most `10 * length + 5` steps.
- **How it goes.** One loop reads the characters with the open arrays and objects on its own stack. Its
  invariant (`state::exact`) says that the values the rest of the text can still complete are exactly
  those the whole text stands for. So one invariant gives soundness and completeness, and at the
  end the only value left is the one built. `parse` therefore meets T7 without `value_unique`, which
  has its own proof by the same steps.
- **Past the depth limit** the parser reads on, because text that is not JSON is reported as that
  first, but it stores nothing more. No value deeper than the limit is ever built.
- **`STRICT_WORK_C` is 16** too, now frozen.
- **The strict profile** walks the value with a list of what is left to check, so nesting uses no call
  stack here either. Repeated names are found by merge sorting each object's names: two equal names
  meet in some merge, and if none do, the names are in strictly increasing order.

## Alternatives considered

- **One grammar that also builds the value**, as XML's tree does with traced grammars (decision 0012).
  One definition instead of two, but the RFC's rules are then harder to recognize in it.
- **A relation instead of `outcome_view`**, as XML's `outcome_ok`. JSON's tree is simple enough for a
  function, which cannot be vacuous.
- **Returning a flat list of events.** Dropping a tree recurses as deep as it nests; a list does not.
  But a tree is what callers want, and the caller's own limit bounds its depth.

## Consequences

- The parser agrees with JSONTestSuite: `formats/json/parser/tests/suite.rs`, with the 35 open cases
  recorded in `suite-open-cases.txt`.
- JSON's rules and where they are encoded are in [traceability.md](traceability.md).
