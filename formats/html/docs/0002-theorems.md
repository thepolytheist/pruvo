# HTML 0002: The tokenizer's spec and the theorem statements

- **Status:** Proposed. Merging the pull request that adds it freezes the statements. Changing one then
  needs a new record.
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
- **The logarithm** leaves room to look for an attribute's name among many. `TOKENIZE_WORK_C` is a placeholder
  that the pull request with the proof sets.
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

The program and its results are not in the repository. From the next pull request on, html5lib-tests runs in
CI against the tokenizer, which is proven equal to the spec.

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

- The tokenizer, its proof and html5lib-tests in CI are the next pull request.
- The states and where they are encoded are in [traceability.md](traceability.md).
