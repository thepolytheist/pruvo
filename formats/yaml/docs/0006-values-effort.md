# YAML 0006: The effort of the values

- **Status:** Record of what was measured, for the last item of YAML's [second milestone](0004-values-scope.md)
- **Date:** 2026-12-28

This stands beside [record 0003](0003-effort.md), which counts the first milestone. [JSON's
record](../../json/docs/0003-effort.md) says how the lines are counted.

## The numbers

The second column is what the values added, at the loader's commit in #311, to the first.

| | Reading | Values |
|---|---|---|
| Pull requests, spec and its validation | 2 (#298; the fuzzing) | 2 (#310; the fuzzing) |
| Pull requests, parser or loader | 1 (#307) | 1 (#311) |
| From the spec's opened to the proofs' | 4.5 hours | 1 hour 50 minutes, 40 of them until the spec's merge |
| Rule and limit IDs | 7 | 5 |
| Trusted spec, lines | 1,980 | 625 |
| Everything else in the verified crates, lines | 29,190 | 10,750 |
| of these, in `proof fn`s | 16,657 | 5,025 |
| `proof fn`s | 722 | 269 |
| **Verified lines per trusted spec line** | **15** | **17** |

There is no count per grammar rule: the values have ten small regular expressions and no grammar to parse.

## What it shows

- **The ratio is that of reading.** Values need other proofs than a grammar, on graphs, numbers and sorting, but a line of spec
  took about as many lines to follow.
- **Work bounds cost the most design.** Aliases, tags with
  a long shared prefix, and keys inside keys each make a plain comparison of keys quadratic or worse, and numbering the nodes is the
  answer to all three.
- **The first milestone's proof was used again.** How large the values are for each byte (`measure.rs`) is
  proven production by production, the largest new module that is not run.

## What it does not show

- **The hours are of agents' work**, and leave out the scope record (#309), whose trial with four parsers settled most
  questions before the spec was written.
- **There is one implementation**, as for the rest of YAML.
