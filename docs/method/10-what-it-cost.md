# 10. What it cost

These are Pruvo's numbers for its first three formats, and what can and can't be concluded from them.

## The effort

| | XML | JSON | TOML |
|---|---|---|---|
| Pull requests for the specification and its testing | 131 | 2 | 1 |
| Pull requests for the parser | 74 | 2 | 1 |
| Time from the first to the last | 24 days | 9 hours | 4 hours |
| Grammar rules | 73 | 22 | 74 |
| Lines of trusted specification | 4,253 | 523 | 1,241 |
| Lines of code and proof around it | 168,010 | 5,134 | 12,484 |
| Lines of proof per grammar rule | 1,148 | 125 | 88 |

The times are of agents' work and one person's review together, and they include waiting: about 6 of
JSON's 9 hours, and at least part of the 2.5 hours before TOML's specification was merged. They leave out
the scope records and the shared library. The counts and how they were made are in
[JSON's](../../formats/json/docs/0003-effort.md) and [TOML's](../../formats/toml/docs/0003-effort.md) effort
records.

## What the numbers suggest

- **The second and third formats were far cheaper than the first.** TOML has as many grammar rules as XML
  and took a thirteenth of the proof per rule.
- **The size of the grammar is not what costs.** XML's effort went into entities, default attributes and
  namespaces. TOML's went into one rule about tables that no grammar states. Look for such rules when you
  estimate, and count them, not productions.
- **Little of the gain came from shared code.** JSON reused the grammar library and four small lemmas. What
  carried over was the way of working: the shape of the specification, the frozen statements, the ledger and
  the fuzzer's design.

## What they don't show

- **How much was the method.** JSON and TOML have nothing like XML's entities, XML was built twice (a simple
  checker and then a fast parser), and XML's count includes everything that was tried and replaced.
- **What it costs in money or in tokens.** Pruvo didn't record that. Record it from the start if you can.
- **How long the person's part takes.** That wasn't measured either, and it is likely to be the limit.
- **What other kinds of format cost.** They have records of their own: [YAML](../../formats/yaml/docs/0003-effort.md), whose
  grammar depends on indentation, [HTML](../../formats/html/docs/0003-effort.md), which is an algorithm, and
  [CBOR](../../formats/cbor/docs/0003-effort.md), which is binary and has a specification and no parser.

## Speed came last, with the proofs in place

The first measurements had the XML parser 5 to 9 times slower than libxml2, the C library it is compared
with ([decision 0026](../../formats/xml/docs/0026-benchmarks.md)). The goal is to take at most twice as long.

The parser was then reworked in steps. It reads text in blocks, makes fewer passes and shares repeated
data. The proofs were kept in step with every change, and the statement about the parser's result was
never weakened for speed. That is the practical value of a proof here: an
optimization that changes any answer is rejected, however rare the input.

The first version to meet the goal met it on an AMD processor only. On an Intel processor it took 2.07 and
2.10 times as long for the largest document with many entities
([PR 300](https://github.com/thepolytheist/pruvo/pull/300)). So Pruvo did not call the goal met until the next
version had passed six runs on four kinds of processor. The [published report](../../formats/xml/docs/bench.md) is the hardest of
them, on that Intel processor: every document is within the goal, from 1.05 to 1.89 times libxml2's time. The
lesson is general: one run on one machine is not a result.

## What to do

- Start with a small format, even if a large one is the goal. XML first was the expensive order.
- Record pull requests, dates, sizes, cost and the reviewer's hours from the first day.
- Estimate from the rules outside the grammar.
- Get the proof first and then the speed, but measure early enough to know how far away you are.
- Measure on more than one kind of machine before you claim a speed.
- Publish the caveats next to the numbers.

Template: [checklist for a new format](templates/new-format-checklist.md)

Back to [the method in one page](README.md)
