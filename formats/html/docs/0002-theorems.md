# HTML 0002: The tokenizer's spec and the theorem statements

- **Status:** Accepted ([#315](https://github.com/thepolytheist/pruvo/pull/315)). The statements are frozen, and changing one
  needs a new record. They are proven (section 6).
- **Date:** 2026-12-29

## Context

[Record 0001](0001-scope.md) chose the standard and two milestones, and [decision
0033](../../../docs/decisions/0033-algorithms-as-machines.md) says how an algorithm is specified. This
record is about the first milestone: the form of the tokenizer's spec, and what the tokenizer must prove. As
for the other formats, the statements are written and reviewed before the parser.

## Decision

### 1. The spec: `formats/html/spec` (`pruvo-html-spec`)

| Module | What it says |
|---|---|
| `chars` | The classes of characters |
| `input` | From bytes to characters, and the errors that single characters are |
| `errors` | The 51 parse errors of the tokenizer and the input stream, by the standard's names |
| `tokenizer` | The tokens, the tokenizer's memory, and each phrase of the standard as a function |
| `text`, `script`, `tag`, `comment`, `doctype`, `instruction`, `reference` | The 84 states, one function each |
| `entities` | The 2,231 named character references |
| `outcome` | Which function is which state, and `spec_characters` and `spec_bytes`, the outcome of any input |

- **A state reads like the standard's text.** "This is a missing-end-tag-name parse error. Switch to the data
  state" is `k.error(Error::MissingEndTagName).switch(State::Data)`, under a comment with the characters it is
  for.
- **States that the standard writes out several times share a body.** The four end tag name states differ only
  in the state they go back to, and so do the four end tag open states. The two public identifier states differ
  only in the quotation mark, and so do the two system identifier states.
- **A duplicate attribute leaves its tag late.** The standard removes it at once, but goes on writing its value.
  The spec marks it, and removes it when the next attribute starts or the tag is emitted. Nothing reads the
  attributes in between, except the search for a later attribute's name, and the first of the two has that name.
- **The spec has no positions**, since the standard gives errors none. Tokens and errors are two lists, so
  the spec does not say which came first of a token and an error.
- **The step is ready for milestone 2.** The tree builder will take the tokens out of `emitted` between two
  steps, set the state, and keep `foreign`, which says how `<![CDATA[` is read.
- **The order of errors** is open in two places, which [the ledger](../ledger/README.md) lists.

### 2. The spec is total

`interp::total` proves that every input has an outcome: the tokenizer ends, and the standard never speaks of a
token, an attribute or an identifier that is not there. It says for each state what it needs, and gives the
states an order in which every step that consumes nothing goes down.

One state needs an argument of its own. "After attribute name" goes on to an attribute's value at `=`, but the
tokenizer can come there with no attribute, from `<a /`. It then always finds `/`, `>` or the end of the input,
never `=`.

### 3. The parser's result: `formats/html/parser` (`pruvo-html`)

`tokenize` takes bytes and `tokenize_characters` takes characters. Both take the start: what the text is
(ordinary, RCDATA, RAWTEXT, script data, PLAINTEXT or a CDATA section), the name of the last start tag, and
whether it is inside SVG or MathML. They return tokens and errors, or `Unsupported`. A run of character tokens
is one `Text`, and `outcome_view` says which spec outcome a result is.

### 4. The statements

| # | Statement | Form |
|---|---|---|
| T1 to T3 | Memory safety, no panics, termination | Crate checks (`scripts/check-parser.sh`) and Verus |
| | The spec is total | `spec_total`: every input has an outcome |
| T4b | Bounded work | `t4b_work`: steps at most `TOKENIZE_WORK_C * (n + 1) * (lg n + 1)`, for `n` characters or bytes with the last start tag's name |
| T5 | Soundness | `t5_sound`: tokens that are given are the spec's, with its errors |
| T6 | Completeness | `t6_complete`: the converse |
| T7 | Exact agreement | `t7_exact`: the outcome is the spec's |

- **There is no limit.** T4b bounds the size of the result too. The limits of record 0001 are the tree's.
- **The logarithm** leaves room to look for an attribute's name among many. `TOKENIZE_WORK_C` was a
  placeholder that the pull request with the proof set (section 6).
- **`tokenize` requires** a length of at most `usize::MAX / 2`, which every Rust slice meets.
- **The trusted base** is that of [decision 0017](../../xml/docs/0017-phase3-theorems.md) with this spec,
  `core/src/machine.rs`, `core/src/utf8.rs`, `core/src/grammar.rs`'s `str`, and `parser/src/result.rs`.

### 5. What was tried before the review

A program turned the spec's own Verus text into Rust and ran it. The proofs and the generic machine are left
out, so what ran is the definitions as they stand, and `outcome` by its meaning.

- **html5lib-tests**: all 7,046 runs give the expected tokens, and the expected errors in order.
- **Against the standard's text**: record 0001's program, which carries out the standard's own sentences, gives
  the same tokens and errors on 460,000 random inputs. Its rule for `<!` was first changed to ledger 0001's.
  Between them the runs reach every case of every state.
- **Bytes**: 150,000 random byte strings decode as Python's UTF-8 decoder does with replacement.
- **84 definitions broken on purpose**, at random places: the runs above caught every one. Verus rejected five
  more that break totality.

The program and its results are not in the repository. html5lib-tests now runs in CI against the tokenizer,
which is proven equal to the spec.

### 6. The proof (added with the tokenizer)

All the statements are proven, T4b with `TOKENIZE_WORK_C = 6010`.

- **State by state.** `tok` has the tokenizer's memory, `Tok`, and a method for each phrase of the standard,
  proven to do what the spec's function of the same name does. So each state's function reads like the spec's,
  and is proven to take the same step. `tokenize` runs them, and decision 0033's lemmas make the run the
  spec's run.
- **Tokens are moved, not copied.** The spec keeps the current token after it is emitted. The tokenizer keeps
  only a ghost of it, and proves that no state asks for it.
- **The names of character references** are found by halves, in the spec's table. It must be in order for
  that, which `spec/src/interp/entities.rs` proves. The order is a fact about the table, not a condition on it.
  For these proofs `entities.rs` lets its crate see the table, and says what `rows` and `name` are in
  `lemma_table`. No definition changed.
- **Repeated attributes** are found by comparing, up to eight attributes. From then on `index` holds their
  names in a tree with sixteen branches at each node, so a tag with many attributes costs time in proportion to
  its length, and no input can make it slow. The logarithm in T4b was not needed.
- **The constant** counts a step as if it were always the costliest, a named character reference, and allows
  five steps for each character.

What was run on the compiled tokenizer:

- **html5lib-tests**: 7,046 of 7,046 runs, tokens and errors (`formats/html/parser/tests/suite.rs`).
- **Against the standard's text**, as in section 5: no difference on 120,000 random inputs, nor in the
  decoding of 150,000 byte strings.
- **17 faults put into the tokenizer on purpose**, in the states, the name search, repeated attributes, decoding
  and the entry point: Verus rejected every one. It also rejected a cost that grows with the input, and
  5900 for the constant.

## Alternatives considered

- **States written as tables** of characters, new states and actions. Shorter, but further from the standard's
  sentences, and several states do not fit.
- **The errors as a set.** The standard does not say much on their order, but the test suite does, and a list is
  the stronger claim.
- **Tokens with a run of text as one token.** The standard has one token for each character, and its tree builder
  handles them one by one.
- **The table of names as a condition on the parser** (for example, "it agrees with `entities.json`"). It would
  leave the standard's own data out of the spec.

## Consequences

- The tokenizer agrees with html5lib-tests with no exception. [Differential fuzzing](../fuzz/README.md)
  compares it with four others. The tree builder comes next.
- The states and where they are encoded are in [traceability.md](traceability.md).
