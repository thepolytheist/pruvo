# 0033: Algorithms written as machines

- **Status:** Accepted ([#314](https://github.com/thepolytheist/pruvo/pull/314)). Settles [decision 0016](0016-format-roadmap.md)'s item 2 (section 3), as HTML's
  [scope record](../../formats/html/docs/0001-scope.md) asks in section 6.
- **Date:** 2026-12-29

## Context

XML, JSON, TOML and YAML are defined by grammars, and their specs say which strings match. The HTML
standard gives an algorithm instead: a tokenizer of 84 states and a tree builder of 21 insertion modes,
each saying what to do with the next character or token. A spec that follows the standard has to say what
running such an algorithm gives, for every input, without assuming that it ends.

## Decision

A new trusted module, `core/src/machine.rs`, of five definitions. No existing definition changes, and
the four formats do not use it.

1. **A machine is a state and a step.** Both belong to the format. The step says that the machine goes on
   from another state (`Go`), ends with a result (`Done`), or is `Broken`.
2. **`Broken` is for what the standard rules out**: an assertion that fails, or "the current tag token"
   when there is none. The spec writes it down where it could happen, instead of choosing a value nobody
   sees. A format proves that no input leads there.
3. **`outcome(step, s)` is the result of the run from `s`**, or `None` if the run breaks or never ends.
   Nothing in the trusted part says why a run ends. Decision 0016 expected a termination measure there. It
   belongs in the proof instead, so a reviewer need not read it.
4. **There is one theorem more than for a grammar: the machine is total.** For every input, `outcome` is
   not `None`. Without it, the theorem that the parser gives the spec's outcome could be about nothing.

`core/src/interp/machine.rs` has the lemmas: a machine gives one result, the outcome stays the same from
one step to the next, and what it is where the machine ends or breaks. They replace `is_ends` in a parser's
proof: the parser's loop keeps the outcome of the state it stands for equal to that of the first state.

### How HTML uses it

These rules are for HTML's spec, which the next pull request starts.

- **One function per tokenizer state and per insertion mode**, one line for each sentence of the standard.
- **"Consume" moves the position on, at the end of the input too**, and "reconsume" moves it back. So the
  spec needs no special case at the end that the standard does not have.
- **Emitted tokens wait in a queue in the state.** Before the tokenizer's next step, the tree builder takes
  them one by one. That is how `<title>` changes the tokenizer's state. The standard has the tree builder
  act on a token at once, in the middle of a step. The two agree because a start tag is always the
  last thing its step does: in the standard's text, no instruction follows "Emit the current tag token".
- **Milestone 1 runs the tokenizer alone**, and milestone 2 the two together. They share the tokenizer's
  step, and with it the parser's proofs about each state.
- **A limit that is passed and an `Unsupported` feature are results** (`Done`), not `Broken`.

## The trial

The design was tried before it was written down, on ten tokenizer states: text, tags, the inside of
`<title>` and the start of a character reference. A stand-in for the tree builder switches the tokenizer
after `<title>`. The trial leaves out attributes, comments and named references, and is not in the
repository.

- The states read line by line like the standard's text.
- The proof that this machine is total is about 30 lines, with its invariant. What falls at each step is the input left, then a rank
  of the states, then the queue.
- A parser's loop that takes a whole run of plain text in one turn is proven to keep the outcome, though
  the machine takes two steps for each character. So the parser can be fast where the spec is slow.
- Verus checks all of it in under two seconds.

The parts were broken on purpose, one at a time: the three definitions of the run in four ways, three of
the tokenizer's steps and two lines of the parser's loop. Verus rejected all nine.

What the trial does not show is the cost of the tree builder's proofs. Its states hold a tree and a stack
of open elements, and its steps are longer.

## Alternatives considered

- **A recursive spec function over the input.** It is shorter, but Verus accepts it only with a
  termination measure and its proof inside the trusted definition.
- **Run for a fixed number of steps**, with the number computed from the input's length. A number that is
  too small would change the outcome without a sign of it.
- **A relation between states**, as in many semantics of programming languages. It allows several results,
  so the spec would need a theorem that there is one. The standard's algorithm has no choices.
- **Verus's `state_machine!` macro.** It is made for proving invariants of concurrent protocols, and
  describes transitions as relations.
- **A crate of its own, `pruvo-algo`**, as decision 0016 first planned. It would hold about 60 lines.

## Consequences

- `machine.rs` is held to the rules for the spec in `AGENTS.md`, and `scripts/check-pr-review.py` asks for a
  human review of any change to it.
- The specification of HTML's tokenizer and the statements of its theorems are the next pull request.
