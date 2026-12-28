# YAML 0004: Scope of the second milestone, values

- **Status:** Accepted ([#309](https://github.com/thepolytheist/pruvo/pull/309)). Carries out part 2 of [record 0001](0001-scope.md), section 2. The spec, the
  statements and the proofs are in [record 0005](0005-values-theorems.md), and the milestone is reached: the fuzzing is in
  its [README](../fuzz/README.md#comparing-values) and the effort in [record 0006](0006-values-effort.md).
- **Date:** 2026-12-28

## Context

The first milestone reads a text into a tree of scalars, sequences, mappings and aliases. It does not say
that `1` is an integer, that `{a: 1, a: 2}` repeats a key, or what `*x` copies. A caller needs all three, and
they are where YAML parsers do the most harm:

- **Types.** YAML 1.1 reads `no` as false, `0123` as 83 and `1:30` as 90. YAML 1.2 reads a string, 123 and a
  string. PyYAML still does the former.
- **Keys.** The standard requires the keys of a mapping to be unique (§3.2.1.1), and equal keys can be
  written differently, as `1` and `0x1`. PyYAML keeps the last one and says nothing.
- **Aliases.** In the well-known "billion laughs" text, nine lines, 414 bytes in all, stand for 1.6 billion
  nodes and characters.

## Decision

### 1. What is added

A second function, `load`, gives the value of each document in a stream. It parses as `parse` does, then
reads the tree. `parse`, its spec and its frozen theorems do not change, and a caller who wants the tree still has it.

A value is one of:

| Value | Holds |
|---|---|
| Null, boolean | |
| Integer, of any size | Its text, and with it its exact value |
| Float | Its text, and with it its exact decimal value, an infinity, or not-a-number. No binary floating point |
| String | Its characters |
| Sequence | Its values in order |
| Mapping | Its entries in the order of the text, no two with equal keys |
| Tagged | A tag that the Core schema does not define, and the string, sequence or mapping under it |

Anchors, aliases, directives, and whether a tag was written or worked out are not kept.

### 2. Types: the Core schema (§10.3)

It is the schema the standard recommends by default. For a node without a tag:

- a sequence, a mapping or a scalar that is not plain (`"1"`, `'1'`, a block scalar) is what it looks like;
- a plain scalar takes the first row of §10.3.2's table that matches it: null (also when empty), boolean,
  integer (decimal, `0o` octal, `0x` hexadecimal), float, and otherwise string.

For a node with a tag:

| Tag | Result |
|---|---|
| `!` | A string, sequence or mapping, whatever the text looks like (§3.3.2): `! 12` is a string |
| `!!str`, `!!seq`, `!!map` on a node of that kind | The same |
| `!!null`, `!!bool`, `!!int`, `!!float` on a scalar | The text must match one of the table's rows for that tag, quoted or not: `!!int "3"` is 3, and `!!float 1` is a float |
| One of these seven on another kind of node, or on a text that does not match | Rejected, `YAML-TAG-CONTENT`: `!!int x`, `!!bool yes`, `!!seq {a: 1}` |
| Any other | A tagged value. Its scalars are strings: `!foo 12` holds `12` as text |

The last row covers local tags such as CloudFormation's `!Ref`, and YAML 1.1's `!!set`, `!!omap`, `!!binary`
and `!!timestamp`, which 1.2.2 does not define. The standard says that a processor which does not know a scalar's
tag has only a partial representation (§3.3.3). A tagged value is that: Pruvo says what was written and
does not guess what it means.

### 3. Equal keys (§3.2.1.3)

Two equal keys in one mapping are rejected, `YAML-DUPLICATE-KEY`. Values are equal when they have the same
type or tag, and:

- **integers**, the same number, so `1` and `0x1` are equal, and so are `0` and `-0`;
- **floats**, the same canonical form (§10.2.1.4), so `1.0` and `1e0` are equal. That form has one zero and
  one `.nan`: `0.0` equals `-0.0`, and `.nan` equals `.nan`, unlike in IEEE 754;
- **sequences**, equal values in order;
- **mappings**, equal entries in any order;
- **tagged values**, equal tags, character by character, and equal contents.

An integer and a float are never equal, since their tags differ: `{1: a, 1.0: b}` is accepted.
An alias is equal to what it copies: `{&a k: 1, *a : 2}` is rejected.

**A limit on what this promises:** two scalars under an unknown tag are compared as text, because only the
tag's owner knows its canonical form. Such keys can mean the same thing and still be accepted.

### 4. Aliases

An alias becomes a copy of what it names. Two kinds of text then need a rule:

- **An alias inside the node it names** (`&a [*a]`) has no finite value. It is rejected, `YAML-CYCLE`. The
  standard allows such graphs, and `parse` still accepts them, so this is a limit of values as trees and
  not a claim that the text is not YAML. It gets a ledger entry.
- **Aliases that copy too much** stop at `LIMIT-EXPANSION`. The count goes up, at each alias, by the size of what
  it copies: one for each node, and one for each character of its numbers and texts, with aliases inside it
  already copied. The caller gives the limit for the whole stream. As with XML's entities ([XML 0006](../../xml/docs/0006-entity-expansion.md)),
  what is counted is what is copied and not the size of the result, so a long text without aliases never
  reaches it.

*Amended 2026-12-28:* the characters of a null or a boolean (`~`, `true`) are not counted, since its value does
not hold them.

Copying also nests: ten levels inside an alias inside ten levels are twenty. The caller's nesting
limit therefore applies to the value as well as to the text.

### 5. The outcome

After every outcome of [record 0001](0001-scope.md), section 4, which come first and in its order:

| Input | Outcome |
|---|---|
| A scalar or collection that its Core schema tag does not allow | Rejected, `YAML-TAG-CONTENT` |
| An alias inside the node it names | Rejected, `YAML-CYCLE` |
| A value nested deeper than the caller's limit | `LIMIT-NESTING-DEPTH` |
| Aliases that copy more than the caller's limit | `LIMIT-EXPANSION` |
| An octal or hexadecimal integer, in a key, with more digits than the caller's limit | `LIMIT-INTEGER-DIGITS` |
| Two equal keys in a mapping | Rejected, `YAML-DUPLICATE-KEY` |

Each row covers the whole stream before the next is checked. The limits come before the keys because
comparing keys needs the copies. So a limit says nothing about whether the keys are unique.

The integer limit exists because telling whether `0x…` and a decimal key are the same number means converting
one of them, and the direct way takes quadratic time. It is only for keys: a long hexadecimal text elsewhere,
such as compiled code, is not converted.

### 6. What is proven

The theorems of the first milestone, for `load`:

- T1 to T3: no unsafe code, no panics, termination;
- T4a: the size of an accepted value is within a constant times the text's length plus the expansion limit, its
  nesting is within the nesting limit, and raising a limit never changes an accepted value;
- T4b: a work bound that is close to linear in the text plus what is copied, whatever the outcome;
- T5 to T7: it gives the spec's outcome for every input: the values, the rule, or the limit;
- no mapping in an accepted value has two equal keys, stated on its own so that a caller can use it
  without reading the outcome.

The statements are reviewed before the proofs, then frozen, as before. T4b's exact form is settled there. Three
things can break it, and need a design before the statement is written: large keys inside keys, which a
simple sort reads again at each level; a long `%TAG` prefix that many keys share; and the integers of section 5.

### 7. The shared expansion bound

[Decision 0016](../../../docs/decisions/0016-format-roadmap.md), section 3, item 9, expected the budget to
become code in `pruvo-core`. **This record proposes to share the statement and not the code.** XML's entities
expand strings that are parsed again in the place of each reference. YAML's aliases copy trees that are already
read. What carries over is what to count (what is copied), that a limit is not a rejection, and T4a's three
parts. That belongs in the [method guide](../../../docs/method/README.md). If the proofs turn out to share
lemmas, those move to the core then.

### 8. What was tried

The rules of sections 2 to 4 were run as a script on the verified parser's trees, before they were written
down here. The nesting and integer limits, and the order in section 5, were not part of it.

**The YAML test suite** gives the expected value of 279 of its 308 valid inputs, as JSON. 277 agree. The other two
are `JEF9/02` and `L24T/01`, the known exceptions of record 0001, section 5, whose
strings differ and not their types. Two inputs without an expected value, `2JQS` and `X38W`, repeat a key,
and are rejected.

**JSONTestSuite.** Of its 95 valid texts, 93 give the values that Python's `json` does. The other two repeat a
name, and are rejected.

**Types.** Every plain scalar of up to five characters of `01.e+-xo`, and the named words in every mix of
cases, 37,556 in all. saphyr, eemeli/yaml and js-yaml agree on every one (the last two cannot tell `1` from
`1.0`), and snakeyaml-engine on all but `+.inf` in its three cases, which it fails on.

**Everything else.** 50 texts, through saphyr, eemeli/yaml 2.9.1, snakeyaml-engine 3.2 and js-yaml 5.6.1, each
with its default options (the Core schema for snakeyaml-engine). The main differences:

| Input | This spec | saphyr | eemeli/yaml | snakeyaml-engine | js-yaml |
|---|---|---|---|---|---|
| `{1: a, 1.0: b}` | accepts | same | rejects | same | rejects |
| `{1: a, "1": b}` | accepts | same | same | same | rejects |
| `{0.0: a, -0.0: b}` | rejects | same | same | accepts | same |
| `{.nan: a, .NaN: b}` | rejects | same | keeps the last | same | same |
| `{[1]: a, [0x1]: b}` | rejects | same | accepts | rejects any such key | rejects any such key |
| `{{a: 1, b: 2}: x, {b: 2, a: 1}: y}` | rejects | accepts | accepts | rejects any such key | rejects any such key |
| `{&a k: 1, *a : 2}` | rejects | same | keeps the last | same | same |
| `! 12` | the string `12` | the integer 12, tagged `!` | same | same | same |
| `!!int "3"` | 3 | the string `3` | same | same | same |
| `!!float 1` | a float | same | the string `1`, with a warning | same | an integer |
| `!!int x` | rejects | a "bad value" | the string `x`, with a warning | same | same |
| `!!bool yes`, `!!null x` | rejects | a "bad value" | the string, with a warning | null | same |
| `!foo 12` | tagged, the string `12` | tagged, the integer 12 | the string `12`, with a warning | rejects | rejects |
| `&a [*a]` | rejects | a "bad value" inside | a cycle | a cycle | a cycle |
| `123456789012345678901234567890` | exact | a float | rounded | same | rounded |

Pruvo follows the standard's text in every row, except for its own choices on cycles and unknown tags. PyYAML and ruamel.yaml were run too. They follow YAML 1.1 in places, so they are not used as
references.

### 9. How it is tested

1. **The YAML test suite's** expected JSON, in CI.
2. **JSONTestSuite's** valid texts: the values must be those of Pruvo's JSON parser, except where a text
   repeats a name.
3. **Differential fuzzing** of values against the four parsers of section 8. js-yaml is new and is pinned by the PR that
   first uses it. libfyaml and libyaml are left out here, since their drivers give events and not values.
4. **Every short plain scalar**, as in section 8, and every short mapping over a few equal and unequal keys.
5. **Alias bombs**, wide, deep and through keys, for each limit.
6. **Mutation checks**: each proof is seen to fail on a loader broken on purpose.

### 10. The milestone is reached when

- the proofs pass in CI, with an empty allowlist;
- the suite's expected JSON agrees, with the two known exceptions;
- one fuzzing campaign ends with no untriaged disagreement;
- every new rule and limit has a test that names it;
- the effort is recorded beside the first milestone's.

## Out of scope

Merge keys: `<<` is an ordinary string key, since 1.2.2 has no merge type. The types of YAML 1.1 (`!!set`,
`!!omap`, `!!binary`, `!!timestamp`), whose tags are kept but not read. The Failsafe and JSON schemas, a
caller's own tags, conversion to binary floating point, cyclic values, writing YAML, a C interface and a command line.
Each needs its own record.

## Alternatives considered

- **Share what an alias names instead of copying it.** The result would be small whatever the text says. But a
  caller who walks it still meets the billion nodes, so the bomb is only passed on. With copies, the
  size of the value is the size a caller sees.
- **Keep cycles, as a graph.** The standard allows them, and leaves their equality to the implementation. Every
  caller would have to guard against walking forever, for texts that are rare outside of tests.
- **Reject unknown tags.** js-yaml and snakeyaml-engine do. It is the safest reading of §3.3.3, but it would
  reject CloudFormation templates that use `!Ref`, where the tag is what the caller is looking for.
- **Accept `!!int x` as a string**, as eemeli/yaml does with a warning. The text says it is an integer and it is not,
  and a value cannot carry the warning.
- **Treat `1` and `1.0` as equal keys**, as JavaScript does. The standard compares tags first. A caller who
  turns both into one kind of number has to check again.
- **Reject duplicate keys in `parse` too.** That would change a frozen spec, and the suite's `2JQS` is valid.

## Consequences

- New rule IDs: `YAML-TAG-CONTENT`, `YAML-CYCLE`, `YAML-DUPLICATE-KEY`. New limits: `LIMIT-EXPANSION`,
  `LIMIT-INTEGER-DIGITS`. No existing one changes.
- The spec and the theorem statements come next, in a PR of their own, once this scope is accepted.
