# 2. Fix the scope first

Before writing any definition, decide which standard you are specifying and what happens to every
input outside it. Write both down in a short scope record.

## Pin the standard

"XML" is not precise enough to specify. Pruvo's target is XML 1.0, Fifth Edition, with Namespaces in
XML 1.0, Third Edition. The edition changes answers: 310 tests in the W3C suite are set aside because
their expected result does not apply to the Fifth Edition
([conformance report](../../formats/xml/docs/conformance.md)).

Look for errata as well, and check their status. JSON's scope record first treated an erratum to
RFC 8259 as verified when it had only been reported. Following it would have made a bare `/` in a
string illegal, which the published grammar allows and the test suite requires
([JSON ledger 0001](../../formats/json/ledger/0001.md)).

## Give every input an outcome

Go through the inputs that the standard leaves open or that you will not support, and decide each
one. This is part of [JSON's table](../../formats/json/docs/0001-scope.md):

| Input | Outcome |
|---|---|
| Ill-formed UTF-8 | Rejected, `JSON-ILLEGAL-BYTE-SEQUENCE` |
| A leading byte order mark | Rejected, `JSON-BYTE-ORDER-MARK` |
| Nested deeper than the caller's limit | A limit. It says nothing about whether the text is JSON |
| Duplicate names | Accepted. Every member is kept, in order |
| Any number of the grammar | Accepted. Its text is kept, and no floating point is used |

Two habits help here:

- **Follow the standard, then add a stricter profile.** RFC 8259 says that names in an object
  *should* be unique, not that they must be. Rejecting duplicates as "not JSON" would misstate it. Pruvo
  accepts them and offers a separate strict check, taken from RFC 7493.
- **Settle the order of the checks.** An input can break several rules. If the order is fixed, there
  is one right answer, and a parser can be proven to give it.

## Keep "no" apart from "I can't tell"

There are at least four different outcomes, and they should not share a name:

| Outcome | What it claims |
|---|---|
| Accepted, with a value | The input follows the standard, and this is what it means |
| Rejected, with a rule | The input breaks this rule of the standard |
| A limit was reached | Nothing about the input. The caller's limit stopped the work |
| Unsupported | Nothing about the input. It uses something out of scope |

Pruvo got the last one wrong at first. A document in an encoding it does not read was reported as not
well-formed, which was false for a perfectly good document. Correcting it late meant changing the
outcome type and the statements that the parser was proven against
([ledger 0067](../../formats/xml/ledger/0067.md), [decision 0031](../../formats/xml/docs/0031-unsupported-outcome.md)).

## What to do

- Name the exact version of the standard, and list the errata you checked with their status.
- Write a table of the open and unsupported inputs, with one outcome for each.
- Give the four outcomes above separate names from the first day.
- Record what is out of scope, so that adding it later is a decision and not a drift.
- Say what must be true for the first milestone to count as reached.

Template: [scope record](templates/scope-record.md)

Next: [Write it in the standard's own shape](03-write-it-in-the-standards-shape.md)
