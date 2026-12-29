# YAML 0005: The spec of values and the theorem statements

- **Status:** Accepted ([#310](https://github.com/thepolytheist/pruvo/pull/310)). The statements are frozen, and changing one
  needs a new record. They are proven (section 6).
- **Date:** 2026-12-28

## Context

[Record 0004](0004-values-scope.md) chose what a loader gives: the value of each document, a rule, or a limit. This
record is about the form of that in Verus, and what the loader must prove. As in the first milestone ([record
0002](0002-theorems.md)), it is reviewed before the loader is written.

## Decision

### 1. The spec: two new modules of `formats/yaml/spec`

| Module | What it says |
|---|---|
| `value` | The Core schema's table (§10.3.2), what each tag allows, the number that a text stands for, when two values are equal (§3.2.1.3), and the size and nesting of a value |
| `load` | What an alias copies, and `load_result(bytes, limits)`: the values, the rule broken, or the limit |

`load_result` starts from `spec_result`, which does not change. Nor does any other existing definition. `rules` gains
`YAML-TAG-CONTENT`, `YAML-CYCLE`, `YAML-DUPLICATE-KEY`, `LIMIT-EXPANSION` and `LIMIT-INTEGER-DIGITS`.

- **The table is written with the grammar combinators** of `core`, symbol for symbol.
- **Numbers are exact.** `int_value` is an integer of any size. A float is an integer times a power of ten, and two
  are compared without rounding.
- **Loading is one walk in the order of the text.** It keeps the nodes with an anchor in the order in which they
  start, each with its value once it ends. An alias takes the latest of its name. If that node has not ended yet, the
  alias is inside it, which is the cycle. The walk also adds up what aliases copy.

### 2. What writing the spec found

- **The latest anchor is the latest to start** (§3.2.2.2). In `[&a [&a x], *a]` the alias is `x` and not `[x]`,
  since the inner node starts later. The script that tried record 0004's rules had this wrong. The spec and four
  parsers agree.
- **A null or a boolean counts as one** in the expansion limit, whatever its text. Record 0004 has the amendment.

### 3. The loader's result: `formats/yaml/parser`

`load(bytes, limits)` returns the values (`ValueX`), a rule or a limit, and `loaded_view` says which spec outcome that
is. Copies of a node share its tag, because the limit counts characters of numbers and texts and not of tags.

### 4. The statements: `parser/src/load_theorems.rs`

| # | Statement | Form |
|---|---|---|
| T1 to T3 | Memory safety, no panics, termination | Crate checks (`scripts/check-parser.sh`) and Verus |
| T4a | Bounded values | `t4a_bounded`: the values together have a size of at most `VALUE_SIZE_C * (n + 1) + max_copied` for `n` bytes, and none nests deeper than `max_depth` |
| | Limits only stop | `t4a_monotone`: an accepted input is accepted within larger limits, with the same values |
| T4b | Bounded work | `load_work`: steps at most `LOAD_WORK_C * m * ((lg m + 1)² + max_key_digits)`, where `m` is `n + 1` and what the aliases copy within the limit |
| T5 | Soundness | `load_sound` |
| T6 | Completeness | `load_complete` |
| T7 | Exact agreement | `load_exact`: the same values, rule or limit |
| | Unique keys | `keys_unique`: no mapping in an accepted value has two equal keys |

- **`VALUE_SIZE_C` and `LOAD_WORK_C`** were placeholders, 64, when the statements were reviewed. The PR with the proofs
  set each once (section 6).
- **A bomb costs no more than a harmless text.** If the aliases copy more than the limit, `m` is `n + 1`. So the loader has to
  find the total before it copies anything.
- **The second logarithm** is for keys inside keys. Sorting the keys of a mapping reads each at most about `lg m` times. When
  mappings nest in keys, a comparison stops at the end of the smaller one, so a character is read again only when
  the key around it at least doubles, which gives the other `lg m`.
- **`max_key_digits`** is for integers in keys whose bases differ. Turning `d` digits into decimal takes `d²` steps.
- **Tags** can share a prefix that is much longer than the text of each, so comparing them as text would not be
  within the bound. The plan is to number them once with a tree of their characters, in which a prefix is
  entered once.
- **Two size requirements**: the length and `max_copied` are each at most `usize::MAX / 2`. No machine has memory for
  more.
- **The trusted base** gains `value`, `load` and `parser/src/loaded.rs`.

### 5. What was tried before the review

A script translated the spec's Verus text into Python by program, as for record 0002, and ran it on the trees that
the verified parser gives. A second description of the rules, written by hand for record 0004, gave the same
outcome on every text:

| Inputs | Result |
|---|---|
| The YAML test suite, 402 | The same. 277 of the 279 valid inputs with an expected JSON agree with it. The others are record 0001's two exceptions |
| 37,448 plain scalars of up to five characters | The same |
| 4,371 mappings with two keys out of 47, equal and unequal, some through an alias | The same |
| 66,429 short texts of anchors, aliases and brackets | The same, 3,197 accepted and 296 with a cycle |

- **Against saphyr, eemeli/yaml, snakeyaml-engine and js-yaml:** all four give the same values for the 1,039 texts of anchors and
  aliases tried without a cycle. On 1,521 of the mappings, the differences are those of record 0004, section 8.
- **Each limit** was tried at the last value that accepts a text and the first that does not.
- **Seven definitions were broken on purpose**, one at a time, and Verus rejected an example of `interp/examples.rs` for each.

This is evidence, not proof, and a slip in the translator could hide one in the spec.

### 6. The proofs

`load::load` meets `load_contract`, and `bounds.rs` proves `t4a_bounded`, `t4a_monotone` and `keys_unique`. The allowlist
of `scripts/check-parser.sh` stays empty.

1. **The tokens** come from the same code as `parse`, which now shares it as `parse::read`. No tree of the text is
   built.
2. **One cell for each node** (`graph.rs`), with a stack. An alias is a link to a cell. Each cell holds the size and
   nesting of its value, so what the copies would take is known before any is made.
3. **Equal keys** (`number.rs`, `same.rs`). The cells are numbered from the leaves up, a level at a time, by sorting:
   two have the same number exactly when their values are equal. A mapping has equal keys if two of its keys have
   the same number. The characters of tags are numbered in the same way, with a shared prefix entered once.
4. **The values** are made last (`unfold.rs`), when nothing can be rejected any more.

- **`VALUE_SIZE_C` is 2**: each byte writes at most one node and one character of a text. `measure.rs` proves it of
  every production that writes something.
- **`LOAD_WORK_C` is 6,000,000.** The bounds of the stages add up to about 5.2 million. They are loose, as those behind
  `PARSE_WORK_C` are, so the constant says how the work grows and not how long it takes.
- **One logarithm is enough.** Section 4 allowed a second one for keys inside keys, which numbering the cells
  does not need. The statement stays as it was reviewed, and is a little weaker than what the loader does.

What was checked beside the proofs:

| Inputs | Result |
|---|---|
| The YAML test suite, in CI | 277 of the 279 valid inputs with an expected JSON agree. The others are record 0001's two exceptions. Two valid texts without one, `2JQS` and `X38W`, have equal keys, so they get `YAML-DUPLICATE-KEY` |
| JSONTestSuite, in CI | 93 of the 95 valid texts give the values of Pruvo's JSON parser. The other two repeat a name |
| The inputs of section 5 | The compiled loader and the hand-written description of the rules give the same outcome on every one |
| 400,000 random texts of anchors, aliases, tags and mappings in keys; 4,000 pairs of numbers of up to 400 bits | The same |
| Ten faults put into the loader on purpose | Verus rejected each |

The random texts found one slip in the description, which looked for cycles and for tags at once. The spec
looks at every tag first (`load_result`), and the loader follows it.

## Alternatives considered

- **A canonical form for each value**, compared character by character, as §3.2.1.3 words it. For numbers it needs a
  procedure that writes them, which is longer to review than comparing the numbers.
- **Leave `max_key_digits` out of the work bound**, with a fast conversion between bases. Such a
  conversion is a project of its own, for keys that no real file has.
- **One limit for everything.** Nesting, copying and digits fail for different reasons, and a caller needs to know which.

## Consequences

- [Fuzzing](../fuzz/README.md#comparing-values) and the [effort](0006-values-effort.md) complete the milestone (record 0004,
  section 10).
- Ledger entries [0034](../ledger/0034.md) and [0035](../ledger/0035.md) record the two choices that are Pruvo's own.
