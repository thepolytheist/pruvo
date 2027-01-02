# MessagePack 0001: Scope and first milestone

- **Status:** Proposed. Carries out [decision 0016](../../../docs/decisions/0016-format-roadmap.md), which asks each
  format for a scope record. MessagePack was not in that record's order; accepting this one adds it as the seventh format.
- **Date:** 2027-01-02

## Context

MessagePack is a binary relative of JSON, used in RPC, caches and databases. Its
[specification](https://github.com/msgpack/msgpack/blob/master/spec.md) is one page of byte layouts. It says exactly
how a value is laid out, and little about what a decoder must do with a strange one.

**Proven MessagePack code is not new.** These are the closest projects found:

| | Covers | Proven |
|---|---|---|
| [msgpack-ocaml](https://github.com/msgpack/msgpack-ocaml/tree/master/proof) (Coq, by the format's own organization) | An older version: no binary, extension, timestamp or `str 8` | Valid bytes are read as the object they stand for, and stand for only one |
| [Proven-Commons/messagepack](https://github.com/Proven-Commons/messagepack) (Lean) | The whole format, timestamps left as bytes | Reading what its printer wrote gives the value back. Its README says that accepting every valid input and rejecting every other is **not** proven |
| [Tarn](https://github.com/cstheorist/tarn/blob/main/crates/tarn-verified/src/mp.rs) (Verus, in a database) | Integers, floats and headers, one at a time; skipping a whole value | Each reader, and the skip, gives exactly what its specification says |
| [rattle-msgpack](https://github.com/telotonet/rattle-msgpack) (Rattle) | One token at a time, without floats and extensions | The same, and a round trip |
| [dstack](https://github.com/Dstack-TEE/dstack/blob/master/formal/DstackFormal/Gateway/MsgpackSkip.lean) (Lean) | Skipping a value, on a model of the Rust code | It ends exactly where the value does |

This comes from their sources and documentation, found by searching GitHub and the web. Nobody's proofs were run again.
msgpack-ocaml's `Pow.v` leaves two lemmas unproven (`Admitted`), and one of them, `n < n + n`, is false for 0.

**What Pruvo would add.** None of these has:

1. **A parser of the whole format proven exact**: it accepts the valid inputs, all of them, and nothing else.
2. **The rule each rejected input breaks.**
3. **A proven bound on its work and allocation.** This is where MessagePack decoders fail in practice. Five bytes can
   announce four billion elements, and decoders that reserve room for them run out of memory. There are advisories or
   public reports for [Java](https://github.com/advisories/GHSA-cw39-r4h6-8j3x),
   [Ruby on the JVM](https://github.com/msgpack/msgpack-ruby/security/advisories/GHSA-73v3-wf97-vpgj) and
   [Go](https://github.com/vmihailenco/msgpack/issues/401).
4. **A ledger** of where widely used parsers depart from the specification.

## Decision

### 1. The standard

`spec.md` of [msgpack/msgpack](https://github.com/msgpack/msgpack) at commit
`8aa09e2a6a9180a49fc62ecfefe149f063cc5e4b`. It has no version number. Its last line dates it to 2017-08-09, and the
repository's last commit is from 2021. The older `spec-old.md`, without binary, extensions and `str 8`, is out of scope.

### 2. Reading

The input is bytes, and must hold exactly one value.

| Rule | When |
|---|---|
| `MSGPACK-TRUNCATED` | The input ends inside a value, or is empty |
| `MSGPACK-NEVER-USED` | A value starts with `c1`, which the format table calls "never used" |
| `MSGPACK-TRAILING-DATA` | Bytes follow the value |
| `LIMIT-NESTING-DEPTH` | The caller's limit: it says nothing about whether the input is MessagePack |

The rule is the one broken first, reading from the left. The depth limit applies only to an input that breaks none of
the others, as for JSON and CBOR. That is the whole syntax: every other byte starts a value.

**`MSGPACK-TRUNCATED` is given exactly when some bytes added at the end give a value.** So a caller can take it to mean
"wait for more". This is a theorem of the spec, as for CBOR.

The specification never mentions bytes after a value. Streams of values are common, so for them a parser that stops
after one value is right. This one reads a whole input, and says so (ledger, `STD-AMBIGUITY`).

### 3. The value

The value is a tree that keeps what was written: the format of each number and length, all entries of a map in
order, the bits of a float, the bytes of a string, and an extension's type and data. So a tree has one encoding and an
input has one tree.

| Input | Outcome |
|---|---|
| A string that is not UTF-8 | Accepted. The specification says a String object may contain an invalid byte sequence, and that the original bytes should be available |
| Equal keys in a map | Accepted, all kept. The specification does not mention them |
| Any type of key | Accepted |
| A longer format than needed (`cc 01` for 1) | Accepted. Using the smallest is a SHOULD for writers |
| An extension of any type, reserved ones included | Accepted, with its data as bytes |

### 4. The check of a value

A second function, for callers who need every string and timestamp to mean something. It names the first rule broken:

| Rule | When |
|---|---|
| `MSGPACK-UTF8` | A string is not UTF-8. The type system calls it "a UTF-8 string", so this is a check and not a reason to reject the bytes |
| `MSGPACK-TIMESTAMP-LENGTH` | An extension of type −1 whose data is not 4, 8 or 12 bytes |
| `MSGPACK-TIMESTAMP-NANOSECONDS` | A timestamp of 8 or 12 bytes with more than 999,999,999 nanoseconds, which "must not" be |

For a timestamp, `seconds_nanos` gives its exact seconds and nanoseconds. A timestamp of 4 bytes may also be written
as `c7 04 ff`, with the length as a number. The diagrams show only `d6 ff`, but the pseudocode for reading looks only at
the length. The check follows the pseudocode (ledger, `STD-AMBIGUITY`).

### 5. What is proven

**Of the spec:** the truncation theorem; a tree has one encoding and an input at most one tree; every input has exactly
one outcome; no value's encoding starts with another's.

**Of the parser**, one implementation under the crate checks of `scripts/check-parser.sh`:

- T1 to T3: memory safety, no panics, termination.
- T5 to T7, exact: for every input and depth limit, the outcome is the spec's, with the same tree, rule or limit.
- T4b: the steps, which count what is allocated, are linear in the length of the input. So a header that announces more
  than the input holds cannot make the parser reserve it.
- The check of section 4 names exactly the spec's rule, with work linear in the size of the value.

The statements get a record of their own, and are reviewed and frozen before the proofs.

**How the spec is written:** as CBOR's, a type of trees and one short function that writes a tree as bytes, with one case
per row of the format table. There is no separate checker (decision 0016, section 3, item 11): the parser, proven equal
to the spec, is what runs it. `core/` needs no change; its UTF-8 decoding is reused.

The layout is JSON's: `formats/msgpack/spec/` (`pruvo-msgpack-spec`), `parser/` (`pruvo-msgpack`), `fuzz/`, `docs/` and
`ledger/`.

### 6. The trial

The rules were tried as a script before they were written down.

| Check | Result |
|---|---|
| Every input of up to 2 bytes, and of 3 or 4 bytes from 24 chosen ones (411,393) | The recursive reader and a second one, which counts the values still owed, give the same verdict on all. Writing each of the 20,326 trees gives the input back |
| The truncation rule, every input of up to 3 of those bytes | Each of the 5,478 truncated ones can be completed. For the others, no addition tried does it |

Then eight libraries read 4,476 random inputs, 2,733 of them valid, and a few chosen ones. The Go one did not finish:
it ran out of memory on input 1,972. Settings are the defaults, except that a map may have any type of key where there is a
setting for it.

| Decoder | Accepts malformed input | Keeps the last of two equal keys | Timestamp with 10⁹ ns | Also |
|---|---|---|---|---|
| msgpack 1.2.4 (Python) | no | yes | refuses | Refuses strings that are not UTF-8, and reserved extension types |
| ormsgpack 1.13.1 (Python) | [ignores trailing bytes](https://github.com/ormsgpack/ormsgpack/issues/705) | yes | needs a hook | Refuses strings that are not UTF-8, and every extension without a hook |
| msgspec 0.23.0 (Python) | no | yes | refuses | Refuses strings that are not UTF-8 |
| u-msgpack 2.9.0 (Python) | no | no, refuses | carries into the seconds | Refuses strings that are not UTF-8 |
| rmpv 1.3.1 (Rust) | [`c1`, as nil](https://github.com/3Hren/msgpack-rust/issues/392) | no, gives both | gives the bytes | |
| vmihailenco/msgpack 5.4.1 (Go) | no | yes | carries into the seconds | Five bytes [exhaust the memory](https://github.com/vmihailenco/msgpack/issues/411) |
| @msgpack/msgpack 3.1.3 (JavaScript) | no | yes | carries into the seconds | Reads the string `a1 ff` as "ÿ"; rounds integers above 2⁵³ |
| msgpackr 2.1.6 (JavaScript) | `c1`, as an object | yes | carries into the seconds | Reads `a1 ff` as U+FFFD; gives an invalid date for a timestamp of 5 bytes |

The Python, Go and JavaScript decoders build the language's own maps, which explains the keys. None of the proven
projects above was run.

**The smallest format is not unique.** The integer 1000 takes three bytes as `uint 16` and as `int 16`. So following the
SHOULD does not give one encoding per value, and a signature over MessagePack needs a further agreement.

### 7. How it is tested

1. **Every short input**, as in the trial, against the script.
2. **Differential fuzzing** against at least four of the parsers above, and against Proven-Commons' and Tarn's: a
   difference from a proven one means that two formal specifications disagree. Each difference goes in the ledger.
3. **A shared suite:** [msgpack-test-suite](https://github.com/kawanet/msgpack-test-suite) exists, outside the format's
   organization. It is used if its examples hold up against the specification.
4. **Mutation checks**: each proof is seen to fail on code broken on purpose.

Everything outside is pinned in `PINS.md` by the pull request that first uses it.

### 8. The milestone is reached when

- the proofs pass in CI, with an empty allowlist;
- one fuzzing campaign ends with no untriaged disagreement;
- every rule ID has a test that names it;
- `scripts/check-outside-parser.py` takes MessagePack;
- its effort is recorded beside CBOR's and JSON's: it is the first binary format with a proven parser here.

### 9. Left for a second milestone: equal keys

Seven of the eight decoders hide an equal key or refuse it, so a check for them is worth having. But the specification
does not say when two keys are equal. Pruvo would have to decide, for example, whether 1 and 1.0 are, and the decoders above
differ on that too. It also needs the one bound that is not linear. So it gets its own record after this milestone.

## Out of scope

- **Writing MessagePack**, a smallest-format check, and a deterministic form.
- **Streams**: several values in one input, and input that arrives in pieces.
- **What extensions mean**, other than timestamps, and dates computed from a timestamp.
- **The older specification** and its "compatibility mode".
- **Mapping to Rust types** (serde), a C interface, a command line and speed targets.

Each needs its own record.

## Alternatives considered

- **Specification and checker first, parser later**, as for CBOR. There, proven parsers of nearly the whole format
  existed. Here, no exact one was found, and the syntax is small enough that a separate checker would be most of a parser.
- **Specification only.** It gives the ledger, and not the bound on allocation, which is where decoders fail.
- **No MessagePack, since others have proven parts.** What is missing is the part Pruvo is about.
- **Reject strings that are not UTF-8**, as four of the eight decoders do. Safer, but the specification allows them. The check gives those callers the same answer.
- **Report equal keys in the first milestone.** It would put a definition of Pruvo's own beside rules of the standard.
- **Accept trailing bytes and return where the value ends.** Useful for streams, but it hides leftover data from
  callers who expect one value.

## Consequences

- MessagePack's ledger is `formats/msgpack/ledger/`, numbered from 0001, with the classes of `formats/xml/ledger/`.
- `AGENTS.md`'s rule "one `spec fn` per numbered production" becomes, as for CBOR, one case per format and one predicate
  per rule.
