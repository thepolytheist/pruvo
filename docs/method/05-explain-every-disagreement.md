# 5. Explain every disagreement

Every time the specification, the test suite and the other parsers differ, write an entry in a public
ledger. The entry says who is right and why. When none is left unexplained, you have evidence that
the specification is right, and a reader can check it.

## Give each entry one class

| Class | Meaning | What you do |
|---|---|---|
| `SPEC-BUG` | Your specification is wrong | Fix it in a change of its own, and add a test |
| `IMPL-BUG` | Another parser is wrong by the text | Consider a report to its maintainers |
| `STD-AMBIGUITY` | The text supports more than one reading | Record both, choose one, say why |
| `SUITE-BUG` | The test's expectation is wrong | Justify it from the text |
| `CONFIG` | An option or default, not a difference in meaning | Adjust the harness, or note it |
| `OUT-OF-SCOPE` | It involves something you excluded | Record it |

Pruvo's XML ledger has a seventh, `SUPERSEDED`, used once for a definition that a fuller one replaced.
These are its [67 entries](../../formats/xml/ledger/README.md):

| Class | Entries |
|---|---|
| `IMPL-BUG` | 26 |
| `SPEC-BUG` | 22 |
| `CONFIG` | 11 |
| `STD-AMBIGUITY` | 4 |
| `OUT-OF-SCOPE` | 3 |
| `SUPERSEDED` | 1 |

A ledger with no `SPEC-BUG` entries is a warning sign. Either the specification was right the first
time, or nobody looked hard. Pruvo's two newer ledgers have none so far. TOML's first fuzzing campaign
read 6.8 million texts and left no difference unexplained: of the ledger's 13 entries, eight are faults
in other parsers and five are ambiguities ([TOML's ledger](../../formats/toml/ledger/README.md)). For XML,
the last five faults in the specification were found by review after the fuzzing had gone quiet, so a
clean campaign alone should not settle the question.

## The text decides, not the majority

It is tempting to follow the parsers when they all agree. The `%u;` document in
[chapter 1](01-the-specification-is-the-weak-point.md) is why Pruvo does not: three parsers and the
specification agreed, and the text said otherwise.

Agreement is still useful. When you stand alone against every other parser, reread the text before
you write anything else. In the first XML fuzzing run, three groups had Pruvo alone accepting a
document. One was Pruvo's fault ([ledger 0042](../../formats/xml/ledger/0042.md)), and two were an ambiguity in
the text ([ledger 0046](../../formats/xml/ledger/0046.md)).

## What an entry holds

- The smallest input that shows the difference, as bytes and as text
- What each implementation did, with its version
- The section of the standard that decides it
- The class, and the reasoning in a few sentences
- How it was found
- Who reviewed it, and when

The [template](../../formats/xml/ledger/TEMPLATE.md) is one page. The reasoning is the part that matters. Someone
who disagrees should be able to tell which sentence they disagree with.

## Two examples

**An ambiguity.** XML forbids parameter-entity references inside declarations "in the internal DTD
subset". Does that cover a declaration that arrives from another entity's text? Xerces-C says yes.
libxml2 and expat say no. Pruvo says yes, and the entry gives both readings
([ledger 0019](../../formats/xml/ledger/0019.md)).

**Another parser's bug.** RapidJSON accepts `[]` followed by a zero byte and anything after it, even
when it is told the length. Only white space may follow a JSON value
([JSON ledger 0004](../../formats/json/ledger/0004.md)). Xerces-C does the same with XML
([ledger 0052](../../formats/xml/ledger/0052.md)).

## Tie changes to the ledger

In Pruvo, a change to an existing definition must link the ledger entry that explains it, and
may change nothing else but the proofs that follow from it. This keeps the history of the
specification readable. It also stops an agent, or a person, from adjusting a definition to get past a
failing proof.

## Who writes and who decides

Agents can do nearly all the work of an entry: run the parsers, reduce the input, find the section and
draft the reasoning. A person decides whether the reasoning is right, and only a person marks an entry
as reviewed.

Reread old entries. When Pruvo's maintainer and agents went through a batch of 55 together, the review
led to three new faults in the specification: 0063, 0066 and 0067.

## What to do

- Start the ledger on the first day, with a template and a fixed list of classes.
- Write an entry for every disagreement, including the dull ones about configuration.
- Quote or cite the text that decides each entry.
- Accept changes to the specification only with an entry.
- Decide early how you will report other projects' bugs, and handle anything security-relevant
  privately first.
- Publish the ledger with its unflattering entries included.

Template: [ledger entry](templates/ledger-entry.md)

Next: [Freeze the theorems, then prove](06-freeze-the-theorems-then-prove.md)
