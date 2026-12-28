# 7. Make proofs able to fail

A proof tool that reports no errors may have checked what you meant, or something weaker. Two habits
tell you which: close the ways around the proof, and break things on purpose.

## Close the ways around the proof

Proof tools have features that make them accept a claim without checking it. In Verus, `assume` and
`admit` take a fact for granted, and `external_body` skips the inside of a function. They are useful while
working. Left in, they turn a proof into a promise.

An agent told to make the check pass may reach for one, so don't rely on instructions alone. For each
parser, a script in CI rejects:

- `assume`, `admit`, `external_body` and their relatives;
- the option that lets a loop go without a termination proof;
- unsafe code;
- calls that can panic, such as `unwrap`;
- source files pulled in from outside the checked directory.

Exceptions would have to be listed in the script and in a decision record. There are none
([check-parser.sh](../../scripts/check-parser.sh)).

## Break the code on purpose

After a proof passes, change the code so that it is wrong, and run the proof again. It must fail. If it
doesn't, the statement is weaker than you think.

Pruvo did this from the first experiment, where Verus rejected four of four planted bugs. One was a
character range that was off by one
([decision 0001](../decisions/0001-proof-stack.md)). For the later parsers:

| Parser | Mistakes made on purpose | Rejected |
|---|---|---|
| JSON ([PR 270](https://github.com/thepolytheist/pruvo/pull/270)) | 11, in the parser, the work constant and a lemma | 11 |
| TOML ([PR 286](https://github.com/thepolytheist/pruvo/pull/286)) | 15, across twelve modules | 15 |

Choose mistakes that someone might really make: a boundary moved by one, a missing case, the wrong rule
reported, one check skipped.

**A mistake that survives needs an explanation.** For XML's character references, one loosened bound was
accepted. The change turned out to make no difference, because another check already excluded the value
([decision 0003](../decisions/0003-grammar-encoding.md)). That is a fine answer, but you only have it if
you look.

## Break the specification too

If a definition is wrong and the code follows it, the proof still passes. So break the definitions as
well, and see whether anything notices. What should notice are small worked examples, proven with the
specification: this text is accepted, that one is rejected for this reason.

For TOML, six definitions were broken this way. One was missed at first. An example was added for it, and
all six are now rejected
([TOML's record 0002, section 5](../../formats/toml/docs/0002-theorems.md)). That miss is the best argument
for the exercise.

## Plant faults in the test harness

The same goes for a fuzzer. A harness that compares nothing also reports no differences.
[Chapter 4](04-test-it-against-things-you-did-not-write.md) describes the faults planted for JSON and TOML.

## The limit of this evidence

These checks are samples, chosen by whoever wrote the proof, and in Pruvo they are run by hand and
recorded in the pull request. CI doesn't repeat them. They show that a proof can fail, not that it would
catch every mistake.

## What to do

- Ban the proof tool's shortcuts in CI, with an explicit list of exceptions.
- For every important proof, break the code in a few realistic ways and record what happened.
- Do the same to the definitions, with proven examples to catch it.
- Explain every planted mistake that survives, or add what was missing.
- Undo each planted mistake, and run the full proof once more at the end.

Template: [agent rules](templates/agent-rules.md)

Next: [Divide the work between agents and people](08-divide-the-work-between-agents-and-people.md)
