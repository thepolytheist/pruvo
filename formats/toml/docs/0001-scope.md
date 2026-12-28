# TOML 0001: Scope and first milestone

- **Status:** Accepted ([#279](https://github.com/thepolytheist/pruvo/pull/279)). Carries out [decision 0016](../../../docs/decisions/0016-format-roadmap.md),
  which asks each format for a scope record. The choice of TOML itself is made: Mason, 2026-12-27.
- **Date:** 2026-12-27

## Context

TOML is the third format, after XML and JSON. It is between them in size: its grammar has 107 rules,
where JSON's spec has 22. What is new is a rule no grammar states: when a table may be defined,
extended or defined again. TOML 1.1.0 gives it as prose and examples, in four sections. Pruvo has to
write it as one definition that a person can check against that prose.

## Decision

### 1. The standard

TOML 1.1.0 (2025-12-18), at `bcbbd1c1f03473ffe97b8bf26a0fc945efe2b4a1` of
[toml-lang/toml](https://github.com/toml-lang/toml/tree/1.1.0): the text, `toml.md`, and its grammar,
`toml.abnf`. The text wins where they differ. TOML 1.0.0 is out of scope. Clarifications made since
1.1.0 are not part of the standard, but a ledger entry may cite them.

### 2. The spec

The input is bytes and the result is a value, a rule, or a limit, as for JSON.

| Input | Outcome |
|---|---|
| Ill-formed UTF-8 | Rejected, `TOML-ILLEGAL-BYTE-SEQUENCE`. The text allows replacing the bytes with U+FFFD but prefers this |
| A leading byte order mark | Rejected, `TOML-BYTE-ORDER-MARK`. 1.1.0 does not mention one and its grammar has none; a later clarification lets a parser accept it |
| Not in the grammar | Rejected, `TOML-TEXT` |
| An escape that is not a Unicode scalar value (`\uD800`) | Rejected, `TOML-ESCAPE`. The grammar allows it and the text does not |
| A date or time that does not exist (February 30, 25:00, an offset of `+24:00`) | Rejected, `TOML-DATE-TIME`, by RFC 3339's ranges |
| Second 60 | Accepted in any date or time. RFC 3339 allows it only at a leap second, which takes a table to decide |
| Year 0000 | Accepted: RFC 3339 allows years 0000 to 9999 |
| A key or header that breaks the table rule (section 3) | Rejected, `TOML-KEY` or `TOML-TABLE` |
| Nested deeper than the caller's limit, in values or in the parts of a key | `LIMIT-NESTING-DEPTH`: it says nothing about whether the text is TOML |
| An integer beyond 64 bits | Accepted, with its exact value. The text allows any size and forbids only loss |
| A float | Accepted; its text is kept, and with it its exact value. No floating point. `inf` and `nan` keep their sign |
| Fractions of a second | Accepted; every digit is kept |
| A line end in a multi-line string | Kept as it is written, LF or CRLF. The text lets a parser normalize it |

Rules are checked in the table's order, and a rule covers the whole document before the next is
checked. So a document with a syntax error is `TOML-TEXT` even if a key above the error is repeated.
The table rule is checked line by line, and names the first line that breaks it.

The value keeps each table's members in the order their keys first appear. TOML gives them no order,
so nothing may rely on it.

**Where the grammar gives two readings.** A newline right after `"""` or `'''`, and white space after
a line-ending backslash, can each be read as content or as trimmed. The text says that they are
trimmed, all of them, and the values are defined that way.

### 3. The table rule

Every table in a document has one origin, set by what makes it:

| Origin | Made by |
|---|---|
| defined | A `[header]`'s last part, each `[[header]]`, and the root table |
| implied | An earlier part of a header, when there is no such table yet |
| dotted | An earlier part of a dotted key |
| closed | An inline table, and every table inside one |

An array of tables is made by `[[header]]`. An array written as a value is only a value.

- **The parts of a header before the last** each go into the table with that name: an implied one is
  made if there is none, and for an array of tables it is the last element. A closed table, or
  anything that is not a table, breaks the rule.
- **The last part of `[header]`** makes a defined table, or turns an implied one into a defined one.
  Anything else with that name breaks the rule.
- **The last part of `[[header]]`** makes an array of tables, or adds an element to one. Anything else
  with that name breaks the rule.
- **The parts of a dotted key before the last** each go into the table with that name in the current
  table: a dotted one is made if there is none, and an implied one becomes dotted. A defined or closed
  table, an array, or a value breaks the rule.
- **The last part of a key** must be new in its table.

The keys inside an inline table follow the last two while it is read, and then it is closed.

The one step the text does not state is that an implied table may be extended by a dotted key
(`[a.b.c]`, then `b.x = 1` under `[a]`). The text forbids that only for a table "already defined in
`[table]` form". All four parsers below accept it ([ledger 0001](../ledger/0001.md)).

**This was tried before it was written down.** A short script of these rules read 400,000 random
documents of headers, dotted keys, inline tables and arrays, and so did four parsers. It gave the
same verdict and value as tomli, and the same verdict as toml++, on every one. toml-rs accepted 114
documents that the rule rejects, such as `[[b.b]]`, `[b]`, `b.c.a = 1`, and BurntSushi/toml accepted
25,402, such as `b.c = 1`, `[b]`. toml-test has the first as invalid
(`invalid/table/append-with-dotted-keys-03`), and the text forbids the second.

### 4. The implementation and what is proven

One implementation, the parser, as for JSON (decision 0016, section 3, item 11), and the same
theorems:

- T1 to T3: no unsafe code, no panics, termination;
- T4b: its work is within a constant times `n · (lg n + 1)`. It is not linear, since names must be
  looked up;
- T5 to T7: it gives the spec's outcome for every input: the value, the rule, or the limit;
- a document stands for at most one value, so that the two readings above cannot give two.

The statements are written and reviewed before the parser. The layout is JSON's:
`formats/toml/spec/` (`pruvo-toml-spec`), `formats/toml/parser/` (`pruvo-toml`), `fuzz/`, `docs/`
and `ledger/`.

### 5. How it is tested

1. **toml-test** at commit `96fd088448ec0f4d9f061c730ed7854399c46faf`, with its list for 1.1.0: 218
   valid files, whose values must match, and 502 invalid ones.
2. **Differential fuzzing** against four parsers that support 1.1.0: tomli 2.5.0 (the library behind
   Python's `tomllib`), toml-rs 1.2.3, toml++ and BurntSushi/toml 1.6.0. They convert floats, and
   some limit integers, so numbers are compared after the same conversion. Each is pinned by the PR
   that first uses it.
3. **Every short text** over small alphabets, and every short sequence of headers and keys.
4. **Mutation checks**: each proof is seen to fail on a parser broken on purpose.

These differences between the parsers are known before starting, and each will be a ledger entry:

| Input | tomli | toml-rs | toml++ | BurntSushi/toml |
|---|---|---|---|---|
| A leading byte order mark | rejects | accepts | accepts | accepts |
| Second 60 | rejects | accepts | only at 23:59 | rejects |
| Year 0000 | rejects | accepts | accepts | accepts |
| An offset of `+24:00` | rejects | rejects | rejects | accepts |
| 2^63 | accepts | rejects | rejects | rejects |
| `1e400` | infinity | rejects | rejects | rejects |
| CRLF in a multi-line string | LF | CRLF | LF | LF |

### 6. The milestone is reached when

- the proofs pass in CI, with an empty allowlist;
- toml-test agrees, with any exception in the ledger;
- one fuzzing campaign ends with no untriaged disagreement;
- every rule ID has a test that names it;
- the effort is recorded beside XML's and JSON's, with how much of the core was reused.

## Out of scope

TOML 1.0.0, writing TOML, keeping comments or layout, a C interface, a command line and speed
targets. Each needs its own record.

## Alternatives considered

- **YAML 1.2.2 third.** More useful, but it first needs parameterized productions and a reusable
  bound on expansion (decision 0016, section 3, items 3 and 9). It is next.
- **Reject integers beyond 64 bits.** Most parsers do, and it would be simpler to compare. But the
  text allows them, and the value is kept exactly at no cost. A caller that needs 64 bits can check.
- **Normalize line ends to LF.** Easier to compare, but it loses what was written, and the text leaves
  it to the parser.
- **Reject second 60**, as two of the four parsers do. RFC 3339 allows it, and a log may hold one.

## Consequences

- TOML's ledger is `formats/toml/ledger/`, numbered from 0001, with the classes of `formats/xml/ledger/`.
- The suite and the reference parsers are pinned in `PINS.md` by the PRs that first use them.
