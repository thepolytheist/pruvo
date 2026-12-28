# TOML 0002: The spec and the theorem statements

- **Status:** Accepted (merged with #283), so the statements are frozen. Changing one needs a new
  record.
- **Date:** 2026-12-27

## Context

[Record 0001](0001-scope.md) chose the standard, the choices it leaves open and the table rule. This
record is about their form in Verus, and what the parser must prove. As for XML ([decision
0017](../../../docs/decisions/0017-phase3-theorems.md)) and [JSON](../../json/docs/0002-theorems.md),
the statements are written and reviewed before any proof.

## Decision

### 1. The spec: `formats/toml/spec` (`pruvo-toml-spec`)

| Module | What it says |
|---|---|
| `syntax` | The grammar, one function per ABNF rule |
| `scalar` | What a string, a number, a boolean or a date-time stands for, and which dates and times exist |
| `document` | A document as it is written, line by line, and the texts of each |
| `table` | The table rule: the tables those lines define, and which lines may not follow which |
| `outcome` | `spec_result(bytes, max_depth)`: a value, the rule broken, or the limit |
| `rules` | The rule IDs |

- **Two steps, where JSON has one.** The grammar and `document` say what is written; `table` says what it
  means. Escapes and dates are checked between the two, on what is written, so the table rule can be read
  alone.
- **The grammar and the documents agree.** `interp::document::lemma_toml_has_document` proves that a text
  matches `toml` exactly when it writes some document. The three rules that contain themselves, `val`,
  `array-values` and `inline-table-keyvals`, are proven to satisfy the grammar as written.
- **What trimming means is in the value, not the grammar.** `scalar::string` reads a string from the
  left, so a text that the grammar can split in two ways still has one value.
- **The table rule is one step per line** (`table::header`, `table::add_key`), and each step names the
  sentence of the text it carries out. `interp::examples` checks the text's own examples.
- **No table has the same name twice.** `interp::table::lemma_document_names_distinct` proves it of every
  value the rule gives.
- **Numbers are their texts.** `scalar::integer` and `scalar::float` define their exact values, with the
  sign of `-0.0`. So `+0` and `0` are different texts with the same value.
- **Nesting counts the document's own table**, which is 1 deep, as the same data in JSON would be.
  `[a.b.c]` is 4 deep.

### 2. The parser's result: `formats/toml/parser` (`pruvo-toml`)

`parse(bytes, max_depth)` returns a tree (`ValueX`), a rule or the limit. `outcome_view` says which spec
outcome that is, by plain recursion, so "the same value" is an equality. Dates and times are numbers, and
every digit of a fraction is kept.

### 3. The statements

| # | Statement | Form |
|---|---|---|
| T1 to T3 | Memory safety, no panics, termination | Crate checks (`scripts/check-parser.sh`) and Verus |
| T4b | Bounded work | `t4b_work`: steps at most `PARSE_WORK_C * (n + 1) * (lg n + 1)` for `n` bytes |
| T5 | Soundness | `t5_sound`: an accepted input is accepted by the spec, with the same value |
| T6 | Completeness | `t6_complete`: the converse |
| T7 | Exact agreement | `t7_exact`: the parser's outcome is the spec's, rule and limit included |
| | One document per text | `document_unique`: no text writes two documents |

- **There is no size limit.** `parse` requires a length of at most `usize::MAX / 2`, which every Rust
  byte slice meets.
- **`document_unique` is needed.** The spec picks *a* document that the text writes. It is well defined
  only if there is one to pick, which was not proven when this record was written.
- **The trusted base** is that of decision 0017 with this spec and `parser/src/result.rs` in place of
  XML's, and the same gap: that every loop counts its steps is checked by review.

### 4. The proof (added with the parser)

- `parse::parse` meets `parse_contract`: T5, T6, T7 and T4b, for every input and depth limit.
  `line::lemma_document_unique` proves `document_unique`.
- **`PARSE_WORK_C` is 600**, now frozen (it was a placeholder, 64). It counts the worst case of every
  stage at once, and most of it is the table rule's: each name in a key may make a table, an entry and a
  copy of the name.
- **Reading and meaning are apart**, as in the spec. The reader writes the document as a flat list of
  steps, each value after the ones it holds, so neither stage recurses. The spec's rules on escapes and
  dates are then checked over that list, before the table rule, in the spec's order.
- **How one document per text goes.** `line::doc_at` reads a text in the only way it can be read.
  `line::lemma_doc` proves that a text writes a document exactly when `doc_at` gives it, and the reader is
  proven to follow `doc_at`.
- **How the table rule goes.** The spec goes down from the document's table at every line and rebuilds
  it on the way back. The parser keeps all tables in one list, stays in the table the last header
  named, and changes one table at a time. `arena::lemma_change` proves that such a change is the spec's
  to the whole document: the tables form a tree, so no other table holds the changed one.
- **The logarithm** is from looking names up. All names are sorted once, equal names get equal numbers, and
  each table finds a name by its number's bits. So no choice of names makes a lookup slow, and nothing
  hashes.
- **Past the depth limit** a value is dropped as it closes, and only the fact that it is too deep is kept.
  Lines are still read, because a rule is reported before the limit.

### 5. What was tried before the review

A script translated the grammar from `syntax.rs` by program, and the other modules by hand, into Python.
The Verus text itself cannot be run, so a slip in the translation by hand could hide one in the spec.

- **toml-test's list for 1.1.0**: all 218 valid files are accepted with the expected values, and all 502
  invalid ones are rejected. No file writes two documents.
- **135,000 random short texts, against tomli 2.5.0**: the same verdict and value on every one, except
  248 texts with second 60 ([ledger 0003](../ledger/0003.md)). None writes two documents.
- **Six definitions broken on purpose**, in the table rule, the grammar, strings and floats: Verus rejected
  every one. One was missed at first, and an example was added for it.

## Alternatives considered

- **The tables as a set of facts about paths**, with no order of lines. It reads less like the text, which
  speaks of what is defined "already", and the first line that breaks the rule must be named anyway.
- **An integer as its value alone.** It would hide the text, and a caller who wants to report or write
  back `0xff` needs it.
- **A linear work bound**, as JSON's. A parser may well meet one, but names must be looked up, and the
  statement should not force how.

## Consequences

- The parser agrees with toml-test's list for 1.1.0, values and all, with no exception:
  `formats/toml/parser/tests/suite.rs`.
- TOML's rules and where they are encoded are in [traceability.md](traceability.md).
