# 6. Freeze the theorems, then prove

Decide exactly what will be proven, have a person review it, and freeze it. Only then start proving.

## Why the order matters

A statement written after the proof tends to say what the proof happens to show. If an agent is stuck,
the easiest way out is to weaken the claim a little, and the result still says "verified".

Statements also shape the code. Whether the parser must report the same error as the specification, and
how much work it may do, are design decisions. Pruvo wrote its statements for XML before any parser code
([decision 0017](../../formats/xml/docs/0017-phase3-theorems.md)).

## What to state

Pruvo states these for every format, about one function that takes bytes and returns an outcome:

| Property | In plain words |
|---|---|
| Memory safety, no panics, termination | It never crashes or hangs, whatever the input |
| Bounded work | The number of steps stays under a formula in the size of the input |
| Soundness | If the parser accepts, the specification accepts, with the same value |
| Completeness | If the specification accepts, the parser accepts, with the same value |
| Exact agreement | The parser's outcome is always the specification's: the same value, rule or limit |

- **Soundness alone is not enough.** A parser that rejects everything is sound.
- **Exact agreement implies the two before it.** They are still stated, because readers look for them.
- **Start from bytes.** If the proof starts from decoded text, the decoder is trusted without anyone
  having decided that.
- **Check that the specification gives one answer.** If a text could stand for two values, "the same value
  as the specification" means little. JSON and TOML each have a theorem that no text does.

## State the work bound carefully

The first draft of XML's bound could not be met. It used only the size of the input and the caller's
limits, but a short XML document can produce output that grows with the square of its length, because
every element carries the namespaces in scope. An automated review caught it before any proof was attempted
([decision 0017](../../formats/xml/docs/0017-phase3-theorems.md), "The work bound").

The constant in such a bound is hard to guess in advance. Pruvo leaves a placeholder, lets the first
proof set it once, and freezes it after that. The constants are 16 for JSON, 600 for TOML, and
4,194,304 for XML. A bound with a constant that large shows how the work grows, so no input can make it
explode. It says nothing about speed, which has to be measured.

## When a frozen statement must change

It will happen. The rule is that a change needs a decision record, and a person approves it. XML's
statements changed several times:

- The work bound gained terms for two parts of the DTD that the first version had not foreseen
  ([0019](../../formats/xml/docs/0019-bind-work.md), [0020](../../formats/xml/docs/0020-reference-work.md)).
- The parser gained a maximum input size of 16 MiB, because the proofs needed one
  ([0022](../../formats/xml/docs/0022-parse-sizes.md)). This makes the claim smaller, so it has to be told to users.
- A new outcome, `Unsupported`, made the statements say more
  ([0031](../../formats/xml/docs/0031-unsupported-outcome.md)).

Freezing doesn't mean that the first version was right. It means that a change is visible, has a
reason, and can't happen quietly in the middle of a proof.

## Never change a definition to finish a proof

When a proof is stuck, there are three possible causes, and each has its own response:

| Cause | Response |
|---|---|
| The proof needs more work | Work on the proof |
| The code is wrong | Fix the code |
| The specification is wrong | Stop. Write a ledger entry that argues from the standard's text, and fix the definition in a change of its own |

The third does occur. Five of XML's ledger entries came from proof work. In
[0010](../../formats/xml/ledger/0010.md), the character reference `&#4294967297;` was given an unknown value, because
the number does not fit the type it was put in. No checker could be proven equal to that. The proof
exposed the fault, and the XML standard, which forbids such a reference, decided the fix.

## What to do

- Write the statements as definitions in code before the implementation starts, with a table in plain words.
- State soundness, completeness and which error is reported, from bytes to result.
- Look for an input that makes each bound impossible to meet.
- Have a person review the statements, then freeze them.
- Require a decision record for a change, and say whether the claim grew or shrank.
- Send a fault in the specification back through the ledger, never through the proof.

Template: [theorem record](templates/theorem-record.md)

Next: [Make proofs able to fail](07-make-proofs-able-to-fail.md)
