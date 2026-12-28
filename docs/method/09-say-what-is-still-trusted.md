# 9. Say what is still trusted

"Formally verified" invites people to believe more than was proven. Publish a list of everything the claim
depends on, next to the claim.

## Pruvo's list

This is the trusted base of the XML parser
([decision 0017](../../formats/xml/docs/0017-phase3-theorems.md)). JSON's and TOML's are the same in kind, without the
parts for other programs.

| Trusted | Why it isn't proven | What supports it |
|---|---|---|
| The specification | Nothing formal exists to compare it with | Review, the test suites, other parsers, the ledger |
| The definition of "the same result" | It connects the parser's data to the specification's | It is short, and a person reviews it |
| Verus and the Z3 solver | They do the checking | Pinned versions, and the planted mistakes of [chapter 7](07-make-proofs-able-to-fail.md) |
| The Rust compiler, its library and Verus's model of it | The proofs are about source code, not the binary | Wide use, and tests on the compiled parser |
| That every loop counts its steps | The step count is a note in the code, which the proof takes at its word | Review |
| The memory allocator | It is outside the proofs | Wide use |
| The C interface, lxml library and command line | They handle raw memory, or were left unproven | Tests, fuzzing, memory checkers |
| The test harness | It is ordinary code | Planted faults |

## The gap at the edge

Users rarely call the proven function directly. They call it from C or Python, or on the command line, and
that code can be wrong while the parser is right. Pruvo's [C interface](../../formats/xml/ffi/README.md) turns the
parser's result into libxml2's data structures in memory, and no proof covers that step.

- Keep that layer thin, and make it take its answer from the proven parser.
- Allow unsafe code in one named module of each such library, and nowhere else.
- Fuzz it with a memory checker on.
- Check the proof's conditions in ordinary code. XML's theorem holds for inputs up to 16 MiB, so the layer
  refuses larger ones before it calls the parser.

## Correct is not the same as compatible

A proven parser can still be hard to adopt. Pruvo runs the test suite of lxml, a widely used Python library,
on its parser. Of 2,047 tests, 274 pass with libxml2 and fail with Pruvo. Most ask for something out of
scope, such as external DTDs. Two of the 278 failures counted in them are real disagreements between the
parsers, each with a ledger entry ([lxml report](../../formats/xml/docs/lxml.md)).

Publish that kind of number as well. For someone deciding whether to use the parser, it matters as much as
the theorems.

## Word the claim so that it can be checked

| Avoid | Say |
|---|---|
| "A verified XML parser" | "A parser proven to give the outcome of this specification for every input up to 16 MiB" |
| "Correct" | "Proven equal to the specification, which was tested against the W3C suite and three parsers" |
| "Secure" | "No unsafe code, no panics and bounded work in the parser. The C interface is tested, not proven" |

## What to do

- Write the list of what is trusted when you write the theorems, and update it when a part changes.
- Say what supports each item, even if it is only review.
- Mark the line between proven and unproven code in the layout of the project.
- Check the theorem's conditions at the point of use.
- Never say "verified" without saying against what.

Next: [What it cost](10-what-it-cost.md)
