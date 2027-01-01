# 4. Test it against things you did not write

Tests written by the author of a specification, person or agent, tend to share the author's
misunderstandings. The useful evidence comes from elsewhere.

## Make the specification runnable

You can only test what runs. There are three ways to get there:

- **XML:** a simple checker, proven equal to the specification, ran the tests before the real parser
  existed.
- **JSON and TOML:** the proven parser is the only implementation, so testing the parser tests the
  specification. For TOML, a script also carried the specification over to Python, so that it could run
  on the official suite before the parser was written
  ([TOML's record 0002, section 5](../../formats/toml/docs/0002-theorems.md)).

- **CBOR:** a simple checker, proven equal to the specification, and no parser at all. It is enough to test
  the specification and to check other people's parsers.

The first costs much more, but it tells you about the specification before you build on it. The
second is reasonable when the parser follows within days. The third fits when good parsers exist already and what is
missing is a precise account of the standard.

## Run the official suite

Compare every verdict, and the output where the suite gives one. Report what you leave out and why.
Of the W3C suite's 2,585 tests, Pruvo's run of December 27, 2026 compared 1,736 and set aside 849 as
out of scope, each group with its reason. Eight of those compared disagreed, all for one reason, which
is explained in the ledger ([conformance report](../../formats/xml/docs/conformance.md),
[ledger 0031](../../formats/xml/ledger/0031.md)).

A suite often leaves cases open as well. JSONTestSuite has 35 files that a parser may accept or
reject. Record your answer for each, so that a later change to one is noticed.

## Compare with independent parsers

Choose several that do not share code. Then:

- **Pin each version**, so that a result can be repeated.
- **Compare what was read, not only the verdict.** Convert every result to one common form. That
  form must lose nothing: if numbers pass through floating point, real differences disappear.
- **Turn off what is not under test**, such as validation and network access.
- **Compare limits apart from verdicts.** A parser that gives up on a large input has not said that
  the input is wrong.

## Fuzz all of them together

Across its formats, Pruvo uses three kinds of input, because they find different things:

| Kind | Good at |
|---|---|
| Every short text over a small alphabet | The edges of the grammar, with no gaps |
| Random documents built from the grammar | Combinations of features, such as entities inside attributes |
| Mutations of the suite's files, guided by code coverage | Inputs nobody would think to write |

The harness reduces each disagreement to a small input and groups the ones that look alike. In the
first XML run, 61 of 2,000 documents disagreed somewhere, and they came down to 38 groups. One of them was the
fault that opens [chapter 1](01-the-specification-is-the-weak-point.md).

Check that the fuzzer itself can fail. Three faults were put into the JSON parser on purpose and four
into TOML's. Each was found and reduced ([JSON fuzzing](../../formats/json/fuzz/README.md),
[TOML fuzzing](../../formats/toml/fuzz/README.md)).

**In a binary format, build the inputs as trees.** Random bytes mostly end too early or claim a length that isn't there. CBOR's
fuzzer makes trees of items, with a choice of encoding for each, and turns them into bytes. It explains a
difference the same way: it reads the input as a tree, takes the suspected cause out, and checks that the two then agree
([CBOR fuzzing](../../formats/cbor/fuzz/README.md)).

One of four faults planted in CBOR's checker was missed at first: it took two tags with different numbers for the same map key. Random
keys were never that close to each other. The generator now makes keys that differ in one place, and finds the fault. Wherever
a rule compares two things, generate pairs that are equal, and pairs that are almost equal.

If a parser with proofs of its own exists, compare with it too. A difference then means that two specifications
disagree. CBOR had two, and they differ from Pruvo's only in what they leave out.

## What testing did not find

The XML ledger has 22 entries for faults in Pruvo's own specification. Grouped by how each was found:

| How | Entries |
|---|---|
| Review, design work, and tracing known gaps | 13 |
| Writing a checker, or trying to finish a proof | 5 |
| The suite, or comparing parsers | 4 |

The grouping is a reading of each entry's "Found by" line, listed [below](#how-the-entries-were-grouped).
It favors review, because many of these faults were fixed before the larger test runs began. It does
not show that testing is weak.

The later entries are more telling. The mutation campaigns ended on December 10 after about 70 CPU-hours,
and none of their disagreements was a fault in the specification. Five more faults were found after
that, all by review. Each was something a comparison of verdicts could not show:

- Two were in the limit on expansion, which is Pruvo's own and which the other parsers don't have
  ([0061](../../formats/xml/ledger/0061.md), [0062](../../formats/xml/ledger/0062.md)).
- One was shared by all three parsers ([0063](../../formats/xml/ledger/0063.md)).
- One gave the right verdict with the wrong rule ([0066](../../formats/xml/ledger/0066.md)).
- One called unsupported documents malformed ([0067](../../formats/xml/ledger/0067.md)).

So a quiet fuzzer is evidence about the things it compares, and about nothing else.

## What to do

- Get the specification running early, and run the official suite first.
- Pick at least two independent parsers, pin them, and compare full results in a lossless form.
- Generate inputs in more than one way.
- Plant a few faults and confirm that the harness finds them.
- Write down what your comparison cannot see, and give those parts to a reviewer.

### How the entries were grouped

- **Review, design and known gaps:** 0009, 0013, 0014, 0015, 0016, 0021, 0022, 0025, 0061, 0062, 0063,
  0066, 0067.
- **Checkers and proofs:** 0010, 0012, 0028, 0029, 0030.
- **Suite and comparison:** 0011, 0026, 0027, 0042.

Next: [Explain every disagreement](05-explain-every-disagreement.md)
