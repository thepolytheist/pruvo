# [Format]: checklist

The order matters most where a step says **stop**. A person decides there, and work that depends on the
answer waits.

## 1. Scope

- [ ] The standard, its version and its errata are pinned, each erratum with its status
- [ ] The rules that no grammar states are listed. They are likely to cost the most
- [ ] Every open or unsupported input has an outcome
- [ ] Accepted, rejected, limit reached and unsupported are four different outcomes
- [ ] The official suite and at least two independent parsers are chosen and pinned
- [ ] The first milestone is defined
- [ ] The start date is noted, and how hours and cost will be recorded
- [ ] **Stop:** a person accepts the [scope record](scope-record.md)

## 2. Specification and theorem statements

- [ ] One definition per rule, named after it, citing its section
- [ ] Each constraint has a stable ID, and each interpretation of prose has a ledger entry
- [ ] The [traceability table](traceability.md) has a row for every rule
- [ ] Proven examples show accepted and rejected inputs
- [ ] The specification, or a translation of it, has run on the official suite
- [ ] Definitions broken on purpose are noticed
- [ ] The [theorem record](theorem-record.md) is written
- [ ] **Stop:** a person reviews the definitions against the standard, and the statements. Then they are frozen

## 3. Implementation and proofs

- [ ] CI rejects the proof tool's shortcuts, unsafe code and calls that can panic
- [ ] The proofs of every frozen statement pass in CI
- [ ] Code broken on purpose is rejected, and the attempts are recorded
- [ ] The official suite runs in CI, with every exception in the ledger
- [ ] Every rule ID has a test that names it

## 4. Comparison

- [ ] The parsers are compared on full results, in a form that loses nothing
- [ ] Inputs come from all short texts, from the grammar and from mutations
- [ ] Faults planted in the parser are found by the fuzzer
- [ ] One campaign has ended with every disagreement explained
- [ ] What the comparison can't see is written down and given to a reviewer
- [ ] **Stop:** a person approves the [ledger entries](ledger-entry.md)

## 5. Publication

- [ ] The list of what is still trusted is next to the claim
- [ ] What is proven, trusted and limited is also in a form that programs can read, and CI compares it with the statements
- [ ] The effort is recorded, with the reasons it may mislead
- [ ] Any speed is measured on more than one kind of machine
- [ ] There is a decision on how faults in other projects are reported, with security faults reported privately
