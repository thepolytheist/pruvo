# JSON 0001: Scope and first milestone

- **Status:** Accepted 2026-12-27 (#260). Carries out [decision 0016](../../../docs/decisions/0016-format-roadmap.md),
  which asks each format for a scope record.
- **Date:** 2026-12-27

## Context

JSON is the second format. RFC 8259 leaves several inputs to the implementation, and parsers
differ on them. Section 9 requires a parser to accept every text that conforms to the grammar, and
lets it limit size, nesting depth, number range and precision, and string contents. So a spec that
rejected, say, duplicate names as "not JSON" would be wrong: section 4 only says that names SHOULD
be unique.

## Decision

### 1. The standard

RFC 8259 as published. No erratum has been verified, so none changes the rules. *Amended
2026-12-27:* this record first called erratum 5318 verified; it is only reported. It would leave
U+002F out of the `unescaped` rule, so a bare `/` in a string would not be JSON. The published
grammar allows it, and JSONTestSuite requires it (`y_string_comments.json`). This is JSON's first
[ledger entry](../ledger/0001.md), `STD-AMBIGUITY`: the published rule is kept.

### 2. The base spec

The input is bytes and the result is a value, a rule, or a limit, as for XML.

| Input | Outcome |
|---|---|
| Ill-formed UTF-8 | Rejected, `JSON-ILLEGAL-BYTE-SEQUENCE` |
| A leading byte order mark | Rejected, `JSON-BYTE-ORDER-MARK`. §8.1 lets a parser ignore one, but the grammar has none |
| Not a `JSON-text` | Rejected, `JSON-TEXT` |
| Nested deeper than the caller's limit | `ResourceLimit`: it says nothing about whether the text is JSON |
| Duplicate names | Accepted; every member is kept, in order |
| A lone surrogate (`"\uD800"`) | Accepted; the string holds that code point. A high and a low surrogate escaped in turn are one character |
| Any number of the grammar | Accepted; its text is kept, and with it its exact decimal value. No floating point |

*Amended 2026-12-27:* the table first counted UTF-16 as ill-formed UTF-8. That holds with a UTF-16
byte order mark. Without one, UTF-16 can be well-formed UTF-8 full of U+0000, and is then rejected
as `JSON-TEXT`. It also first kept a number's value only; keeping the text is stronger, and spares
the parser arithmetic on exponents of any length.

The rules are checked in the table's order, and the grammar before the depth limit, so a text that
is both malformed and too deep is malformed.

### 3. The strict profile

A second predicate over an accepted value, for callers who need every parser to agree. It takes
the MUST rules of I-JSON (RFC 7493) on contents:

| Rule | From |
|---|---|
| `IJSON-UNIQUE-NAMES`: no two members of an object have the same name, compared after escapes are decoded | §2.3 |
| `IJSON-NO-SURROGATES`: no lone surrogate in a name or a string | §2.1 |
| `IJSON-NO-NONCHARACTERS`: no noncharacter, such as U+FFFF, in a name or a string | §2.1 |

§2.1 names member names and the strings in arrays and objects. It does not mention a string that is
the whole text; the profile applies the last two rules to it as well.

I-JSON's advice on numbers (§2.2) is a SHOULD NOT for senders and is left out.

### 4. What is proven

One implementation (decision 0016, item 11), under the crate checks of `scripts/check-parser.sh`:

- T1 to T3: memory safety, no panics, termination.
- T5 to T7, exact: for every input and depth limit, the outcome is the spec's, with the same value,
  rule or limit.
- T4b: the steps are linear in the input's length for the base parser, and within
  `N · (lg N + 1)` for the strict profile, which has to find equal names.
- The strict profile rejects exactly the values that break one of its rules, and names the first.

The statements are in [record 0002](0002-theorems.md). They are written and reviewed before the
proofs, then frozen, as decision 0017 did.
The nesting is kept on an explicit stack, and no tree deeper than the limit is built. The
implementation is meant to read the bytes in one pass; if that proof costs too much, it decodes
first, as XML's does.

### 5. How it is tested

1. **JSONTestSuite** at commit `1ef36fa01286573e846ac449e8683f8833c5b26a`. The 95 `y_` files must
   be accepted and the 188 `n_` files rejected. The 35 `i_` files each get a recorded outcome:
   21 accepted, 13 ill-formed UTF-8 and one byte order mark. Python's `json`, set to section 2's
   choices, gives these counts.
2. **Differential fuzzing** against three independent parsers that can report a number's text and
   every duplicate member. The candidates are yyjson, RapidJSON and Python's `json`; each is
   confirmed before it is pinned. The outputs are compared in a lossless form: members in order,
   normalized decimal numbers, lone surrogates as `\uXXXX`. *Amended 2026-12-27:* numbers are
   compared as written, since all three can report that, and strings as code points. The runner,
   the contract and the campaigns are in [`fuzz/`](../fuzz/README.md).
3. **Every short text** over a small alphabet of JSON characters, against the same parsers.
4. **Mutation checks**: each proof is seen to fail on a checker broken on purpose.

### 6. The milestone is reached when

*Reached 2026-12-27:* the proofs with #273, the campaign with #276, and the effort in
[record 0003](0003-effort.md).

- the proofs pass in CI, with an empty allowlist;
- the suite agrees, with its 35 open cases recorded;
- one fuzzing campaign ends with no untriaged disagreement;
- every rule ID has a test that names it;
- the effort is recorded beside XML's (decision 0016, section 1).

## Out of scope

Comments, trailing commas and other extensions (JSON5, JSONC), JSON Lines, JSON Schema, a
serializer, RFC 8785 output, a C interface, a command line and speed targets. Each needs its own
record. An extension is rejected as `JSON-TEXT`.

## Alternatives considered

- **Reject duplicates and lone surrogates in the base spec.** Safer for most callers, but it is a
  profile of JSON and not RFC 8259, and the suite requires the duplicates
  (`y_object_duplicated_key.json`). The strict profile gives those callers the same safety.
- **Keep the last of two equal names**, as many parsers do. It hides the disagreement that makes
  duplicates a security problem.
- **Numbers as binary64.** Two different numbers could become one value, and the spec would have
  to define rounding.
- **Ignore a byte order mark.** Allowed by §8.1. Rejecting it is stricter and easy to relax later.

## Consequences

- The suite and the reference parsers are pinned in `PINS.md` by the PRs that first use them.
- JSON's ledger is `formats/json/ledger/`, numbered from 0001, with the classes of `formats/xml/ledger/`.
