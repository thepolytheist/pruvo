# YAML 0002: The spec and the theorem statements

- **Status:** Accepted (merged with #298), so the statements are frozen. Changing one needs a new
  record.
- **Date:** 2026-12-28

## Context

[Record 0001](0001-scope.md) chose the standard, the conditions that leave one reading, and the outcomes. This
record is about their form in Verus, and what the parser must prove. As for XML ([decision
0017](../../xml/docs/0017-phase3-theorems.md)), JSON and [TOML](../../toml/docs/0002-theorems.md),
the statements are written and reviewed before the parser.

## Decision

### 1. The spec: `formats/yaml/spec` (`pruvo-yaml-spec`)

| Module | What it says |
|---|---|
| `encoding` | Which encoding the bytes are in, and their characters (§5.2) |
| `chars`, `structures`, `flow`, `block`, `stream` | The 211 productions, by chapter |
| `tree` | Nodes and documents, and how a production makes a node of what its parts emit |
| `compose` | The rules on escapes, directives, tags, aliases and nesting |
| `outcome` | `spec_result(bytes, max_depth)`: the documents, the rule broken, or the limit |
| `rules` | The rule IDs |

- **A production matches a part of a text and emits items**, with the combinators of `core/src/context.rs`
  ([decision 0032](../../../docs/decisions/0032-grammars-in-context.md)). So the grammar itself says which
  documents a text writes (`stream::writes`). JSON and TOML have a second description for that.
- **The productions refer to each other in a circle**, so they are cut at three of them: [157]
  `c-flow-json-content`, [185] `s-l+block-indented` and [196] `s-l+block-node`. Each is defined by nesting depth
  (decision 0004). Lines of a quoted scalar and the entries of a flow collection are defined by their number.
- **They are the standard's productions.** `interp::recursion` proves that each production cut this way satisfies
  its definition as printed, for every text, indentation and context.
- **The rules on meaning come after the grammar**, on the documents written, in the order of record 0001, section 4.

### 2. Where the spec differs from record 0001

Writing the spec changed two conditions of its section 3 and made one rule exact:

| Where | Change | Why |
|---|---|---|
| [85] directive parameter | **New condition:** it does not start with `#` | `%FOO bar # baz` had two readings: one parameter and a comment, or three parameters. The trial missed it because it compared documents, not directives ([ledger 0008](../ledger/0008.md)) |
| [189] explicit entry | "No value follows" is now "no `:` at this indentation, followed by white space, a line break or the end" | A condition that says that a whole recursive production does *not* match has no definition by depth: more depth could make it false. On every text tried, both give the same documents |
| `<start-of-line>` after a byte order mark | Only if the mark is itself at the start of a line | A mark may stand inside a quoted scalar, where no line starts ([ledger 0004](../ledger/0004.md)) |

One choice in `block::detected_indent` is a reading of §8.1.1.1, not its words: the content of a block scalar is
indented at least one more than its parent node, as [170] and [174] need with an `m` that is found. So a first
non-empty line indented no more than the parent is not in the scalar.

### 3. The parser's result: `formats/yaml/parser` (`pruvo-yaml`)

`parse(bytes, max_depth)` returns the documents (`DocumentX`), a rule or the limit. `outcome_view` says which
spec outcome that is, by plain recursion, so "the same documents" is an equality. A tag is a prefix, shared by
every tag that uses it, and a suffix, so the result is linear in the text.

### 4. The statements

| # | Statement | Form |
|---|---|---|
| T1 to T3 | Memory safety, no panics, termination | Crate checks (`scripts/check-parser.sh`) and Verus |
| T4b | Bounded work | `t4b_work`: steps at most `PARSE_WORK_C * (n + 1) * (lg n + 1)` for `n` bytes |
| T5 | Soundness | `t5_sound`: an accepted input is accepted by the spec, with the same documents |
| T6 | Completeness | `t6_complete`: the converse |
| T7 | Exact agreement | `t7_exact`: the parser's outcome is the spec's, rule and limit included |
| | One stream per text | `stream_unique`: no text writes two lists of documents |

- **`PARSE_WORK_C`** was a placeholder, 64, when the statements were reviewed. The PR with the proof set it once
  (section 6).
- **There is no size limit.** `parse` requires a length of at most `usize::MAX / 2`, which every Rust byte
  slice meets.
- **`stream_unique` is needed.** The spec picks a list of documents that the text writes. That is well
  defined only if there is one to pick.
- **The trusted base** is that of decision 0017 with this spec, `core`'s trusted modules and
  `parser/src/result.rs` in place of XML's, and the same gap: that every loop counts its steps is checked by
  review.

### 5. What was tried before the review

A script translated the spec's Verus text, every trusted module, into Python by program, and ran it.

| Inputs | Result |
|---|---|
| The YAML test suite, 308 valid | 306 give the expected events. The others are record 0001's two exceptions, `JEF9/02` and `L24T/01` |
| The same, 94 invalid | All rejected: 92 `YAML-STREAM`, 1 `YAML-DIRECTIVE`, 1 `YAML-TAG` |
| JSONTestSuite's 95 valid texts | All accepted |
| 37,968 random texts, against record 0001's trial | The same, but for 165 with a tag that has no scheme, which the trial did not check |
| All 308,975 short texts over 18 small alphabets | None has two readings, nor has any text above |

The inputs of the ledger were also run through the five parsers of record 0001, and each entry has their results.
Ten definitions were then broken on purpose, one at a time, and Verus rejected each.

This is evidence, not proof, and a slip in the translator could hide one in the spec.

### 6. The proof (added with the parser)

- `parse::parse` meets `parse_contract`: T5, T6, T7 and T4b, for every input and depth limit.
  `one_stream::lemma_stream_unique` proves `stream_unique`.
- **`PARSE_WORK_C` is 140,000**, now frozen. It adds up the worst case of every stage at once, with loose
  bounds that keep the proofs short. The reader is allowed 200 steps for each character, and so tokens of that size,
  and most of the constant is the bound on sorting the names among so many tokens. It says how the work grows, not
  how long it takes.
- **The grammar is run one step at a time** (`run.rs`). `run(a, t, i, k)` is the set of everything the text `t`
  can still write if the part `a` of the grammar comes next, at `i`, and then whatever `k` stands for. For each
  place in the grammar, a lemma says that this set equals the set of one next step, found from the next characters
  alone. YAML's grammar has many overlapping choices, and here they are shown to be empty or the same.
- **So the reader needs no second description of the grammar.** Its state is what is left of the grammar, and each
  step keeps the set. If the last step leaves one list of documents, the text writes that and nothing else. If it
  leaves none, the text is no YAML. Soundness and completeness come together.
- **Nothing recurses and nothing is read twice.** Flow nodes (`mflow.rs`) and block nodes (`mblock.rs`) are read with
  a stack, into a flat list of tokens. A node that may be the key of a mapping is read once, and a place kept
  before it becomes the mapping's start if a `:` follows. A table made first says where the white space,
  the comments and the line at each position end (`table.rs`).
- **The rules on meaning come after**, over the tokens, in the spec's order (`checks.rs`, `resolve.rs`). The result is
  built last, within the depth limit (`build.rs`).
- **How one stream per text goes** (`one.rs`, `one_block.rs`, `one_stream.rs`). The parser's contract covers only texts
  that fit in memory. For all others, the same steps show by induction that if each thing that can follow a part
  has one reading at most, the part has too.
- **The logarithm** is from sorting anchors and tag handles, as TOML's names are.

## Alternatives considered

- **Documents described apart from the grammar**, as for TOML. YAML's value depends on the same choices as its
  syntax, such as which spaces are content, so the grammar would be written twice.
- **[189]'s condition as in record 0001.** See section 2.
- **A linear work bound.** Anchors and tag handles must be looked up, and the statement should not force how.

## Consequences

- The parser agrees with the YAML test suite, events and all, but for the two exceptions of record 0001, and with
  JSONTestSuite's valid texts: `formats/yaml/parser/tests/suite.rs`.
- It is [compared with five other parsers](../fuzz/README.md), which found no fault in the spec or the parser. The effort is
  in [record 0003](0003-effort.md).
- YAML's rules and where they are encoded are in [traceability.md](traceability.md). The slips and ambiguities
  found while writing the spec are ledger entries [0001](../ledger/0001.md) to [0008](../ledger/0008.md).
