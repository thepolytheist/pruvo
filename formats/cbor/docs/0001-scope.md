# CBOR 0001: Scope of the specification

- **Status:** Accepted 2027-01-01 (#337). Carries out [decision 0016](../../../docs/decisions/0016-format-roadmap.md), which asks
  each format for a scope record. CBOR was not in that record's order; accepting this one added it as the sixth format.
  It covers the specification and its validation. **Whether to build a parser is left open** (section 10).
  The milestone of section 9 was reached the same day ([effort](0003-effort.md)).
- **Date:** 2027-01-01

## Context

CBOR (RFC 8949) is a binary relative of JSON. Signed messages (COSE), passkeys (WebAuthn) and device attestation
use it. It would be Pruvo's first binary format, so it tests whether the method holds away from text.

**A proven CBOR parser is not new.** Four projects were found, and the closest uses Verus, as Pruvo does:

| | Floats | Indefinite lengths | Duplicate keys rejected | Deterministic form checked |
|---|---|---|---|---|
| [EverCBOR](https://arxiv.org/abs/2505.17335) (F\*, gives C and Rust) | no | no | yes | yes |
| [Vest](https://github.com/secure-foundations/vest)'s `cbor` module 0.2.4 (Verus) | yes | yes | no | not key order, not shortest floats |
| [formalize-everything](https://github.com/derekblair/formalize-everything/tree/main/software/cbor-rfc8949) (Lean) | yes | yes | yes | yes |
| [cbor_ada](https://github.com/b-erdem/cbor_ada) (SPARK) | yes | yes | not stated | refuses longer arguments; rest not stated |

This comes from their papers, documentation and, for Vest, its source. Nobody's proofs were run again. EverCBOR has a
[second parser](https://github.com/project-everest/everparse#evercbor), newer than its paper, that takes
definite-length CBOR that is not deterministic. cbor_ada proves the
absence of run-time errors and a round trip. formalize-everything was read only through a summary of its README and a
search of its source.

**What a specification from Pruvo adds.** Much of it repeats the work above, and that is accepted. As far as these
sources show, none of them has:

1. **The rule each malformed or invalid input breaks.** They prove whether an input is CBOR, not which
   rule it breaks.
2. **A ledger** of where the widely used parsers depart from the RFC, and a check for outside parsers.

It also gives the method two tests it has not had: a binary format, and formal specifications written by others to
compare Pruvo's with.

A proven bound on the work is missing from them too, above all for finding duplicate keys. EverCBOR's paper describes
two nested loops over the keys, and in 2026 .NET fixed a
[vulnerability](https://advisories.gitlab.com/nuget/system.formats.cbor/CVE-2026-118747/) where chosen keys made its
duplicate check slow. But such a bound is about a parser, so it is no reason for the specification.

## Decision

### 1. The standard

RFC 8949 (December 2020) with its one verified erratum,
[8589](https://www.rfc-editor.org/errata/eid8589): two NaN keys are equal only if their signs are equal too.

Four more errata were reported in December 2026 and are not verified. 9435 and 9409 would make the integer 5 and the
bignum 5 (tag 2) the same key. The published §5.6.1 says they are distinct, and this spec follows it. That is the
first ledger entry, `STD-AMBIGUITY`. If an erratum is verified, a pull request of its own brings it in.

### 2. Three levels

The RFC separates them (§1.2, §4.2.1), and so does the spec:

| Level | Question | Section |
|---|---|---|
| Well-formed | Do the bytes encode exactly one data item? | §3, Appendix C |
| Valid | Is every text string UTF-8, and does no map have two equal keys? | §5.3.1, §5.6.1 |
| Deterministic | Is this the one encoding that the core requirements allow? | §4.2.1 |

The outcome for a well-formed item is its tree, as written: the width of each argument, the chunks of a string and
the order of a map's entries are kept, and so are duplicate keys and ill-formed text. The other two levels are checks
of that tree.

### 3. Well-formed items

| Rule | When (Appendix F's words) |
|---|---|
| `CBOR-TRUNCATED` | Too little data |
| `CBOR-TRAILING-DATA` | Too much data |
| `CBOR-RESERVED-INFO` | Additional information 28, 29 or 30 |
| `CBOR-SIMPLE-VALUE` | `f8` and then a byte below 32 |
| `CBOR-STRING-CHUNK` | A chunk that is not a definite-length string of the same type |
| `CBOR-BREAK` | A "break" where none may be |
| `CBOR-INDEFINITE-LENGTH` | Additional information 31 with an integer or a tag |
| `LIMIT-NESTING-DEPTH` | The caller's limit: it says nothing about whether the input is CBOR |

The rule is the one broken first, reading from the left. So `5f 1c` breaks `CBOR-RESERVED-INFO`, and `5f 81` breaks
`CBOR-STRING-CHUNK` although it is cut short too. The depth limit applies only to an item that is well-formed, as for
JSON.

Appendix F says that only "too little data" can be remedied by adding bytes at the end. That becomes a
theorem of the spec: **the rule is `CBOR-TRUNCATED` exactly when some bytes added at the end give a well-formed
item.** So a parser that follows the spec can take it to mean "wait for more".

### 4. Validity

| Rule | When |
|---|---|
| `CBOR-UTF8` | A text string, or one chunk of it, is not UTF-8. A character split between chunks is invalid (§3.2.3) |
| `CBOR-DUPLICATE-KEY` | Two keys of a map are equal by §5.6.1 |

Equality ignores how a key is written: `00` and `18 00` are the same key, and so are 1.0 in two widths, 0.0 and −0.0,
and two maps whose entries are in another order. The integer 1 and the float 1.0 are different keys.

Floats are compared as bits. Widening 16 or 32 bits to 64 is integer arithmetic, so the spec needs no theory of
floating point. Floats are also where EverCBOR stops.

**Tags are kept and not interpreted.** §3.4 makes understanding them optional. So tag 0 (a date) on `"yesterday"`
passes, as an unknown tag does, and the documentation says so.

### 5. The deterministic form

| Rule | When |
|---|---|
| `CBOR-DET-ARGUMENT` | An argument is longer than needed |
| `CBOR-DET-FLOAT` | A shorter float holds the same value; for a NaN, the same bits |
| `CBOR-DET-LENGTH` | An indefinite length |
| `CBOR-DET-KEY-ORDER` | A map's keys are not in the bytewise order of their encodings |

This is the RFC's core form and adds none of §4.2.2's options. **Deterministic does not imply valid:** in
`a2 f90000 01 f98000 02` the keys 0.0 and −0.0 are in order, but equal. The check is therefore made on a valid item.

### 6. The specification and what is proven

**The spec** is a type of trees and one short function that writes a tree as bytes, following §3 with one case per
major type. An input is well-formed when some tree writes it. The RFC also gives an algorithm, Appendix C's pseudocode.
That is transcribed on its own, and the two are proven to accept the same inputs, so a slip in one shows.

**Proven of the spec**, with no parser:

- an input has at most one tree, and no well-formed item starts with another;
- every input has exactly one outcome at each level: the tree, one rule, or the limit;
- the truncation theorem of section 3;
- a value has at most one deterministic encoding, floats included.

**The checker.** To compare the spec with parsers it has to run. So it gets a checker, as XML's spec has: a small
program in `formats/cbor/spec/src/interp/`, proven to give the spec's outcome for every input and depth limit, at all
three levels. It is written to be easy to prove. It has no work bound, compares every two keys of a map, and is
not offered as a parser.

**The core needs no change.** Its combinators describe text, where what follows does not depend on a length read before.
The tree's writing function does not use them. UTF-8 decoding (`core/src/utf8.rs`) is reused.

The layout is that of the other formats without `parser/`: `formats/cbor/spec/` (`pruvo-cbor-spec`), `fuzz/`, `docs/`
and `ledger/`.

### 7. The trial

The rules were tried as a script before they were written down.

| Check | Result |
|---|---|
| Appendix A's 81 examples | All well-formed and valid |
| Appendix F.1's 94 malformed examples | All rejected, each by the rule of its heading |
| Every input of 1 or 2 bytes, and of 3 or 4 bytes from 23 chosen ones (357,800) | The tree and the pseudocode agree on every one |
| The truncation rule, every input of up to 3 of those bytes | Each of the 2,427 truncated ones can be completed. For the others, no addition of up to 3 bytes tried does it |
| 10,159 valid items with 4,633 values | No value has two deterministic forms |

Then nine libraries read the same 12,541 random inputs, half of them well-formed, and a few chosen ones. All had their
default settings, except that cbor-x gave maps as maps and not as objects:

| Decoder | Accepts malformed input | Keeps one of two equal keys | Also |
|---|---|---|---|
| Vest 0.2.4 | no | no, gives both | |
| fxamacker/cbor 2.10.0 (Go) | no | yes | Refuses maps and bignums as keys |
| cbor2 6.4.0 (Python) | `loads` ignores trailing bytes | yes | Takes the keys 1 and 1.0 for one |
| ciborium 0.2.2 (Rust) | `f8 17`, `5f 5f 41 00 ff ff` | no, gives both | Refuses most simple values |
| serde_cbor 0.11.2 (Rust) | no | yes | Accepts a character split between chunks |
| minicbor 2.3.1 (Rust), `skip` | `ff`, `bf 00 ff`, `f8 18` | gives no value | |
| cbor-x 1.6.12 (JavaScript) | `f8 17` | yes | Accepts text that is not UTF-8; takes 1 and 1.0 for one |
| cborg 7.0.2 (JavaScript) | no | yes | Accepts text that is not UTF-8 |
| cbor 11.0.1 (JavaScript) | no | yes | Takes 1 and 1.0 for one |

fxamacker/cbor was run twice, as a check and as a decoder. **None of them reports a duplicate key by default**, though
§5.6 warns that keeping one entry is unsafe when the data can be attacked. Some have an option for it. EverCBOR was not
run.

### 8. How it is tested

1. **The RFC's own examples**, Appendices A and F.1. No larger shared suite was found.
2. **Every short input**, as in the trial, against the script.
3. **Differential fuzzing**: the checker and at least four of the parsers above read the same inputs, and each
   difference in verdict, value or duplicate keys goes in the ledger. Vest is among them, and so is EverCBOR on inputs
   without floats: a difference from a proven parser means that two formal specifications disagree. Each parser is
   pinned by the pull request that first uses it.
4. **Mutation checks**: each proof is seen to fail on a checker broken on purpose, and a changed line of the spec is
   seen to fail a proof or a test.

### 9. The milestone is reached when

- its proofs pass in CI, with no `assume`, `admit` or `external_body`;
- the RFC's examples agree;
- one fuzzing campaign ends with no untriaged disagreement;
- every rule ID has a test that names it;
- `scripts/check-outside-parser.py` takes CBOR, with the checker as Pruvo's side;
- its effort is recorded, and the method guide says what a binary format changed.

### 10. The parser, left open

Nothing above needs a parser. Whether to build one is decided after this milestone, by a record of its own.

| A parser would add | The specification alone does not give |
|---|---|
| A proven work bound: linear for reading, and about `n · (lg n + 1)²` for duplicate keys. In a trial on five shapes of up to 65,533 items, a sort-based check took at most 0.78 · n · lg n steps | Any bound. The checker may be slow on large maps |
| Something to call from Rust, with releases and a claims file | Only a tool for checking others |
| An effort to set beside the other formats' parsers | Only the effort of the spec |

It would be the fifth proven CBOR decoder found. What should decide is whether someone needs the work bound or the
exact rules in production, and what the ledger shows.

## Out of scope

- **What tags mean**: dates, bignums, embedded CBOR (tag 24).
- **Sequences of items** (RFC 8742), and input that arrives in pieces.
- **Writing CBOR**, conversion to JSON, and diagnostic notation.
- **CDDL and COSE.** EverCBOR's authors have proven tools for both.
- **Other deterministic profiles**: §4.2.3's length-first order, and the IETF's
  [draft](https://datatracker.ietf.org/doc/draft-ietf-cbor-serialization/), which is not final.
- **A C interface, a command line and speed targets.**

Each needs its own record.

## Alternatives considered

- **No CBOR, since others have specified it.** What is missing is the part Pruvo is about: the exact rules, and the
  ledger of what real parsers do.
- **Spec and parser in one milestone**, as for JSON. The spec and its validation are of use without the parser.
- **Run the spec without a proven checker**, by translating it into a script. It is less work, and the trial's
  script is a start. But then a wrong translation could look like a parser's fault, and the check of outside parsers
  would have no proven side.
- **A binary format nobody has proven**, such as MessagePack. It would be newer. But it has a looser
  specification, and no other formal one to compare with.
- **Use Vest's spec and prove only what it lacks.** Less work, and both use Verus. But the spec would no longer be
  written and reviewed by the method being tested.
- **Reject duplicate keys as malformed.** Safer by default. But such an item is well-formed by the RFC, and a tool
  that inspects it needs the tree.
- **Only the deterministic form.** It is the smallest and is what signatures need. But general decoders
  must accept the rest, and the disagreements are there.

## Consequences

- CBOR has a checker and no parser, where decision 0016 (section 3, item 11) gives a format after XML a parser and no
  checker. If a parser is built, its record says whether the checker stays.
- CBOR's ledger is `formats/cbor/ledger/`, numbered from 0001, with the classes of `formats/xml/ledger/`.
- `AGENTS.md`'s rule "one `spec fn` per numbered production" becomes, for CBOR, one case per major type and one
  predicate per rule.
- The RFC and the parsers are pinned in `PINS.md` by the pull requests that first use them.
