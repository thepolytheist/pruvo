# [Format]: the theorem statements

- **Status:** [Proposed | Accepted by NAME, DATE. Frozen from then on]
- **Date:** [YYYY-MM-DD]

## The function they are about

```text
[parse(bytes, limits) -> outcome]
```

It requires [any condition, such as a maximum size]. Callers must check this, because the theorems say
nothing about other inputs.

## The statements

| Property | In plain words | Where it is stated |
|---|---|---|
| Memory safety, no panics, termination | It never crashes or hangs | [CI checks and the proof tool] |
| Bounded work | At most [C · (n + 1)] steps for [n] bytes | [definition] |
| Soundness | If it accepts, the specification accepts, with the same value | [definition] |
| Completeness | If the specification accepts, it accepts, with the same value | [definition] |
| Exact agreement | Its outcome is always the specification's: value, rule or limit | [definition] |
| One meaning | No input stands for two values | [definition] |

- **The constant** [C] is a placeholder. The first proof sets it once, and then it is frozen too.
- **The hardest input for the bound** is [the input that makes the most work or output for its size]. The
  bound can be met on it because [reason].
- **"The same value"** is defined in [definition], which a person must review.

## What was tried before the review

[The specification run on the official suite, compared with other parsers on short and random inputs, and
definitions broken on purpose. Say what was run and what it found.]

## What is still trusted

| Trusted | What supports it |
|---|---|
| The specification | [review, suite, other parsers, ledger] |
| The definition of "the same value" | [review] |
| The proof tool, its solver, the compiler and libraries | [pinned versions, planted mistakes] |
| That every loop counts its steps | [review] |
| [Any code between the proven function and its users] | [tests, fuzzing] |

## Changes since it was frozen

| Date | Change | Does the claim grow or shrink? | Decision |
|---|---|---|---|
