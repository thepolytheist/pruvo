# Rules for agents

Put these in the file that your agents read at the start of every task. Keep the whole file short.

## The specification

- The trusted definitions are in [path]. Proofs about them are in [other path]. Never mix the two.
- Write one definition per rule of the standard, in its order, notation and names. Cite the section.
- Transcribe the standard. If another form is easier to work with, write both and prove them equal.
- Give each constraint a stable ID. Never rename, renumber or reuse one.
- **Never change a definition to make a proof pass.** If a definition is wrong, stop and write a ledger entry
  that argues from the standard's text.
- A change to an existing definition links its ledger entry and changes nothing else except the proofs that
  must follow and the docs that describe it.
- Update [traceability table] in the same change.

## The theorems

- The statements in [path] are frozen. Changing one needs a decision record that a person has accepted.
- A placeholder constant is set once, by the first proof.

## Proofs

- A proof counts only if [the full check command] accepts it.
- Don't use [the proof tool's shortcuts, such as `assume` and `admit`]. [Script] rejects them in CI.
- After a proof passes, break the code in a few realistic ways and check that the proof fails. List what you
  tried in the pull request, then undo it.
- If a planted mistake survives, explain why or add what was missing.
- Every loop and recursive call counts its steps.

## The ledger

- Write an entry for every disagreement between the specification, the suite and other parsers.
- The text decides, not the majority.
- Leave "Reviewer: pending". Only a person marks an entry as reviewed.

## Asking for review

- A person must approve the scope, new or changed definitions, theorem statements and ledger entries. Say so
  in the pull request, with the files to read and what to check.
- Never say that something was reviewed unless the person said so.
- Report what you did not run, and what failed.

## Commands

```text
[fast check of one part]
[full check, as CI runs it]
[tests and the official suite]
```
