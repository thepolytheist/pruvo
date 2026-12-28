# [Format]: scope and first milestone

- **Status:** [Proposed | Accepted by NAME, DATE]
- **Date:** [YYYY-MM-DD]

## The standard

[Name, version, date and a permanent link.] If the text and the grammar differ, [the text] wins.

| Erratum or clarification | Status | What we do |
|---|---|---|
| [ID] | [verified, reported, rejected] | [follow it, or not, and why] |

## Outcomes

The input is [bytes]. The result is one of:

- **Accepted**, with a value
- **Rejected**, with the ID of the rule that was broken
- **Limit reached**, which says nothing about whether the input is valid
- **Unsupported**, which says nothing about it either

| Input | Outcome |
|---|---|
| Bytes that do not decode | [rejected, ID] |
| A leading byte order mark | [...] |
| Not in the grammar | [rejected, ID] |
| [Each case the standard leaves open] | [...] |
| [Each feature you leave out] | [unsupported, ID] |
| Nested deeper than the caller's limit | [limit] |
| [Numbers too large or too precise for common types] | [...] |

If an input breaks several rules, the first in this order is reported: [the order].

## Rules that the grammar does not state

[For each: one definition in plain words, the sections it comes from, any step that the text never states,
and how it was tried against other parsers before being adopted.]

## What will be proven

[One line per property. The exact statements go in the theorem record.]

## How it is tested

1. [The official suite, with its version and the number of tests]
2. [The independent parsers, with versions]
3. [The kinds of generated input]

## The milestone is reached when

- the proofs pass in CI, with no exceptions;
- the suite agrees, with any exception in the ledger;
- a fuzzing campaign ends with no unexplained disagreement;
- every rule ID has a test;
- the effort is recorded.

## Out of scope

[List. Adding any of these later needs its own decision.]

## Alternatives considered

- **[Option].** [Why not.]
