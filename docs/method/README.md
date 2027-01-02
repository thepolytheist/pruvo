# The Pruvo method

How to write a specification that people can trust, when agents write most of the code and proofs.

This method is what Pruvo is. The specifications and parsers in [`formats/`](../../formats) are what it has been
applied to so far, and where this guide's examples come from.

> **Status:** The ten chapters and the [templates](templates/README.md) are written. Nobody outside Pruvo has
> tried them yet.

This guide is for engineers who have a standard written in prose, agents that can write code and
proofs, and no reason yet to trust what comes out. You don't need to know
[Verus](https://github.com/verus-lang/verus), the proof tool Pruvo uses. The steps are described
without it where possible, and the examples come from Pruvo's own work on XML, JSON and TOML, with a few from CBOR.

## The method in one page

1. Fix the scope: which version of the standard, and what happens to everything else.
2. Write the specification in the standard's own shape, one definition for each rule.
3. Test it against things you did not write: the official suite, independent parsers, and a fuzzer.
4. Explain every disagreement in a public ledger. The standard's text decides, not the majority.
5. Write down what will be proven, have a person review it, and freeze it.
6. Prove the code against the specification, and check that each proof can fail.
7. Say what is still trusted.

Steps 2 to 4 repeat. Later steps send you back too: writing proofs and reviewing designs both found
faults in Pruvo's specification.

## Chapters

1. [The specification is the weak point](01-the-specification-is-the-weak-point.md)
2. [Fix the scope first](02-fix-the-scope-first.md)
3. [Write it in the standard's own shape](03-write-it-in-the-standards-shape.md)
4. [Test it against things you did not write](04-test-it-against-things-you-did-not-write.md)
5. [Explain every disagreement](05-explain-every-disagreement.md)
6. [Freeze the theorems, then prove](06-freeze-the-theorems-then-prove.md)
7. [Make proofs able to fail](07-make-proofs-able-to-fail.md)
8. [Divide the work between agents and people](08-divide-the-work-between-agents-and-people.md)
9. [Say what is still trusted](09-say-what-is-still-trusted.md)
10. [What it cost](10-what-it-cost.md)

## Templates

[Eight short documents to copy](templates/README.md), from the scope record to the pull request checklist. To
begin, take the [checklist for a new format](templates/new-format-checklist.md).

## What this guide does not claim

- **That the method alone made the later formats cheaper.** JSON and TOML took far less proof per
  grammar rule than XML, but they also lack what was hardest in XML ([chapter 10](10-what-it-cost.md)).
- **That it works for other teams.** One maintainer has used it, with agents.
- **That it works for every kind of standard.** It has been tried on data formats: most defined by a grammar, one
  binary (CBOR, [chapter 3](03-write-it-in-the-standards-shape.md#a-binary-format-has-no-grammar)) and one defined as an
  algorithm (HTML, [its record](../../formats/html/docs/0003-effort.md)). The chapters draw mostly on the first kind.
