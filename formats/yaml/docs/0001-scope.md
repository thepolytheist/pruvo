# YAML 0001: Scope and first milestone

- **Status:** Accepted ([#295](https://github.com/thepolytheist/pruvo/pull/295)). Carries out [decision 0016](../../../docs/decisions/0016-format-roadmap.md),
  which asks each format for a scope record. The choice of YAML itself is made: Mason, 2026-12-27.
- **Date:** 2026-12-28

## Context

YAML is the fourth format, after XML, JSON and TOML. Its grammar is the largest so far: 211
productions, 95 of them with parameters (indentation, context, chomping). Three things are new:

- **The productions cannot be used exactly as printed.** Some need a rule that only the prose states, and
  some let one text be read in two ways. Section 3 says what is added to them.
- **What a text says and what it means are two stages** in the standard. Reading `a: 1` gives a mapping
  with two plain scalars. That `1` is an integer, that two keys are equal, and what an alias copies come
  after.
- **Aliases can make a small text stand for a huge value**, like XML's entities.

NASA JPL's [L4YAML](https://nasa-jpl.github.io/L4YAML/) already claims a YAML 1.2.2 parser proven sound
and complete in Lean. What Pruvo adds is the rule that each rejected text breaks, a proven work bound, and
a ledger of where the widely used parsers disagree.

## Decision

### 1. The standard

YAML 1.2.2 (2021-10-01), at `80c6bde43887cf83424defb5c45c2485464659b9` of
[yaml/yaml-spec](https://github.com/yaml/yaml-spec/tree/1.2.2), `spec/1.2.2/spec.md`. It lists no errata.
YAML 1.1 is out of scope, although many deployed parsers still follow it. As the standard asks, a document
marked `%YAML 1.1` is read as 1.2.

### 2. Two parts

| | Part 1: reading | Part 2: meaning |
|---|---|---|
| Gives | The documents of a stream, each a tree of scalars, sequences, mappings and aliases (the standard's serialization tree) | The value of a document under the Core schema (§10.3) |
| Decides | The syntax, directives, tag shorthands, anchors | Which plain scalars are null, booleans, integers or floats; that keys are unique; what aliases copy |
| Size of the result | Linear in the text: an alias stays a reference, and so does a tag's prefix | May be exponential, so it has an expansion budget, as XML has |
| When | The first milestone, and the rest of this record | The second milestone, with its own scope record |

*Amended 2026-12-28:* part 2's scope is [record 0004](0004-values-scope.md), proposed.

The split is the standard's own (§3.1), and the YAML test suite tests the first part. It means that no
input can expand in the first milestone, so the reusable expansion bound that decision 0016 asks for
(section 3, item 9) is needed before part 2 and not before YAML starts.

**Until part 2 exists, a caller gets no protection from duplicate keys or alias bombs, only a tree in
which both are visible.**

### 3. The grammar

The spec transcribes the 211 productions, and a text is a YAML stream when some way of splitting it matches
them. That is how Pruvo reads XML, JSON and TOML. The standard's notation also says that `A | B` is A "if
possible" and that repetition is "always greedy". Taken as an algorithm that never goes back, that rejects
valid YAML, such as `!!str a: b`. So greed is stated only where it changes the result, in the table below.

**Rules the productions leave to the prose or a comment:**

- the indentation of a block scalar without an indicator (§8.1.1.1), with its two errors;
- a key on one line is at most 1024 characters with its trailing space ([154], [155]);
- a document stops at a line that starts with `---` or `...` ([206], [207]).

**Slips in the printed productions**, each a ledger entry, class `STD-AMBIGUITY`:

- [162] requires an indentation indicator, so that `|` alone would never start a block scalar. It is optional.
- [121] leaves out the parameter `n`, and [140] uses `in-flow(c)`, which is not defined in that form.
- A document may begin with a byte order mark, but its first line can then not match `<start-of-line>`. The
  position after the mark counts as the start of a line.

**Conditions that leave one reading.** Each is a lookahead added to the production:

| Production | Without it | Condition |
|---|---|---|
| [28] line break | CR LF is one line break or two | A CR before an LF is not a break alone |
| [83] reserved directive | `%YAML 1.2 foo` is accepted, as an unknown directive called `YAML` | The name is not `YAML` or `TAG` |
| [99], [100], [103] tags and anchor names | `*a:` is an alias to `a:`, or a key `*a` with no value | The name takes every character it can |
| [168], [173], [176], [179], [181], [182] block scalars | The last lines are content or not; a folded line break is a space or a newline | Each repeated or optional part takes what it can |
| [189] explicit entry | `? a` then `: b` is one entry or two | The value is left out only if there is none |
| [190], [191] `?` and `:` of an explicit entry | `?foo: x` is the key `?foo`, or an explicit key holding `foo: x` | Only white space, a line break or the end may follow. The standard says so in a comment |

*Amended 2026-12-28:* writing the spec added a condition to [85] and made [189]'s one of characters only
([record 0002](0002-theorems.md), section 2).

**This was tried before it was written down.** A script read the productions out of `spec.md` by program
and ran them, with the slips corrected and the prose rules added, on the YAML test suite's 402 inputs
(308 valid, 94 invalid):

| Productions read as | Valid, with the expected events first | Invalid, rejected |
|---|---|---|
| An algorithm that never goes back | 292 | 94 |
| Every split, without the conditions | 304; 40 inputs have more than one reading | 91 |
| **Every split, with the conditions** | **306, each with one reading** | **94** |

The other two are the first choice in section 5. With the conditions, none of about 59,000 random short
texts had two readings, and each of JSONTestSuite's 95 valid texts had one. This is evidence, not proof:
the proof is a theorem of the milestone (section 6).

### 4. The outcome

The input is bytes, and the result is the documents, a rule, or a limit.

| Input | Outcome |
|---|---|
| Bytes that are ill-formed in their encoding | Rejected, `YAML-ILLEGAL-BYTE-SEQUENCE`. UTF-8, UTF-16 and UTF-32 are all read, detected by the table of §5.2, since a processor must support them |
| Not in the grammar, with section 3's rules | Rejected, `YAML-STREAM` |
| An escape that is not a Unicode scalar value (`\uD800`, `\U00110000`) | Rejected, `YAML-ESCAPE`. A high and a low surrogate escaped in turn are one character, as in JSON |
| Two `%YAML` directives, or two `%TAG` for one handle, in a document; a major version other than 1 | Rejected, `YAML-DIRECTIVE` |
| `%YAML 1.3`, or an unknown directive | Accepted. The standard asks for a warning, so the result lists the directives |
| An undeclared tag handle, or a tag that is neither local (`!` and more) nor starts with a URI scheme | Rejected, `YAML-TAG`. The rest of the URI is not checked |
| `%21` in a tag shorthand | Decoded, as the standard's example 6.26 shows. Rejected, `YAML-TAG`, if the bytes are not UTF-8. A verbatim tag is kept as written |
| An alias whose anchor does not occur before it in the document | Rejected, `YAML-ALIAS` |
| An anchor used twice | Accepted; an alias refers to the latest before it |
| An alias to a collection it is inside (`&a [*a]`) | Accepted; the standard allows cycles |
| Duplicate keys | Accepted; every entry is kept, in order. They are part 2's to reject |
| Nested deeper than the caller's limit | `LIMIT-NESTING-DEPTH`: it says nothing about whether the text is YAML |

Rules are checked in the table's order, and a rule covers the whole stream before the next is checked, as
for TOML.

A node keeps its tag (none, the non-specific `!`, or a full tag), its anchor, and for a scalar its text and
whether it was plain, which part 2 needs. Comments, other styles and indentation are not kept. The parser
keeps a tag as its prefix, shared, and its suffix: one long `%TAG` prefix used many times would otherwise
make the result quadratic in the text.

### 5. Where the text and the parsers part

Pruvo follows the standard's text here, against most parsers. Each is a ledger entry:

| Input | This spec | libfyaml | saphyr | eemeli/yaml | snakeyaml-engine | libyaml |
|---|---|---|---|---|---|---|
| A block scalar whose last line has no line break: `- \|`, then ` a` | `a`. [165] lets the end of the input stand in for the break, and adds nothing | adds a newline | adds a newline | adds a newline | adds a newline | `a` |
| An indicator at the top level: `\|1`, then ` a` | ` a`: the parent's indentation is −1, so the content's is 0 | `a` | `a` | `a` | `a` | `a` |

The first is also the test suite's two exceptions (`JEF9/02` and `L24T/01`), where it expects the added
newline. No suite input tests the second.

Other differences seen, on which the text is clear or a choice is made above:

| Input | This spec | libfyaml | saphyr | eemeli/yaml | snakeyaml-engine | libyaml |
|---|---|---|---|---|---|---|
| `"\uD83D\uDE00"` | one character | same | rejects | same | same | rejects |
| `%YAML 2.0` | rejects | same | accepts | accepts | same | same |
| `%YAML 1.3` | accepts | same | same | same | same | rejects |
| A key of 1100 characters | rejects | accepts | same | same | same | same |
| `a: "b`, then `c"` with no indentation | rejects | same | same | same | accepts | accepts |
| A tab before `a: b` | rejects | same | accepts | same | same | same |
| CR alone as a line break | accepts | same | same | keeps it as text | same | same |
| U+0085 in a plain scalar | content | same | same | same | same | a line break, as in 1.1 |

### 6. The implementation and what is proven

One implementation, the parser (decision 0016, section 3, item 11), and the theorems of JSON and TOML:

- T1 to T3: no unsafe code, no panics, termination;
- T4b: its work is within a constant times `n · (lg n + 1)`, whatever the nesting and the indentation;
- T5 to T7: it gives the spec's outcome for every input: the documents, the rule, or the limit;
- a text stands for at most one stream, which is what section 3's conditions are for.

The statements are written and reviewed before the parser. The layout is JSON's: `formats/yaml/spec/`
(`pruvo-yaml-spec`), `formats/yaml/parser/` (`pruvo-yaml`), `fuzz/`, `docs/` and `ledger/`.

**What the core needs.** The combinators of `core/src/grammar.rs` see only the string a production matches.
YAML's productions also look at what is around it: lookahead, lookbehind, the start of a line, the end of
the input. So `pruvo-core` gains combinators over a text and two positions in it, which also carry what each
part stands for, as XML's `traced.rs` does. They are new and trusted. No existing definition changes.
They have their own record, [decision 0032](../../../docs/decisions/0032-grammars-in-context.md), which
settles decision 0016's item 3. That item also expected matcher tables for each indentation. With one implementation there is no
generic matcher, as for JSON and TOML, so none are planned.

### 7. How it is tested

1. **The YAML test suite**, its generated data at `6ad3d2c62885d82fc349026c136ef560838fdf3d`: 308 valid
   inputs, whose events must match, and 94 invalid ones.
2. **JSONTestSuite's** valid texts, since YAML 1.2 means to include JSON.
3. **Differential fuzzing** against the five parsers above. In the trial, through drivers written for it,
   libfyaml 1.0.0-rc2 and saphyr (its main branch) agreed with all 402 inputs of the suite, eemeli/yaml
   2.9.1 with 397, snakeyaml-engine 3.2 with 357, and libyaml 0.2.5 with 330. libyaml follows YAML 1.1 in
   places; it is there because so many programs use it. Each is pinned by the PR that first uses it.
4. **Every short text** over small alphabets of indicators, spaces and line breaks.
5. **Mutation checks**: each proof is seen to fail on a parser broken on purpose.

### 8. The milestone is reached when

- the proofs pass in CI, with an empty allowlist;
- the YAML test suite agrees, with the two exceptions of section 5 in the ledger;
- one fuzzing campaign ends with no untriaged disagreement;
- every rule ID has a test that names it;
- the effort is recorded beside the other formats', with how much of the core was reused.

## Out of scope

YAML 1.1's rules, writing YAML, keeping comments or styles, schemas other than Core, merge keys (`<<`) and
other types of the 1.1 type repository, a C interface, a command line and speed targets. Each needs its own
record.

## Alternatives considered

- **Both parts in one milestone.** Callers want the value, and the alias bound is the clearest security
  claim. But part 1 is already the largest grammar of the project, and it can be tested alone.
- **The productions as an algorithm**, as the project's own reference parser reads them. It is closer to the
  notation's wording, but as printed it rejects 13 valid inputs of the suite, and that parser's
  grammar differs from the printed one in places.
- **Follow the suite and most parsers on a missing last line break.** It would remove both exceptions. But
  the prose says that a final line break is preserved, and there is none.
- **Leave out UTF-32.** Few files use it. But the standard requires it, and its decoding is short.
- **Reject duplicate keys in part 1.** Most callers want that, but whether `1` and `0x1` are the same key
  depends on the schema, and the suite's valid input `2JQS` repeats a key.

## Consequences

- YAML's ledger is `formats/yaml/ledger/`, numbered from 0001, with the classes of `formats/xml/ledger/`.
- The suite and the reference parsers are pinned in `PINS.md` by the PRs that first use them.
