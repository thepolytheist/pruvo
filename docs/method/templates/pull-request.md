# The pull request template, and the check behind it

## The template

```markdown
## What and why

<!-- What changes, and why? Link ledger entries and decisions. -->

## Kind of change

- [ ] Change to an existing definition: links a ledger entry, and changes nothing else but what must follow
- [ ] New definitions or theorem statements: changes no existing one
- [ ] Code and proofs: changes no definition
- [ ] Tools, tests or docs

## Checklist

- [ ] The full proof check passes
- [ ] The tests and the official suite pass
- [ ] Mistakes made on purpose were rejected: <!-- list them -->
- [ ] No new proof shortcuts, or each is listed and justified
- [ ] The traceability table and the docs are up to date
- [ ] Definitions and statements were reviewed by a human against the standard: <!-- Always finish this item: "no change to them", or "needs your review" with the files and what to check. Only the reviewer ticks it. -->
```

## The check

The last item is the one that matters, and an author can leave it out. A script in CI should fail when:

1. the item is missing, or appears twice;
2. it says neither "no change to them" nor "needs your review";
3. it doesn't say "needs your review", but the pull request touches a file of trusted definitions or
   theorem statements.

Pruvo's is [check-pr-review.py](../../../scripts/check-pr-review.py), run by
[pr-review.yml](../../../.github/workflows/pr-review.yml). To reuse it, change `TRUSTED`, the pattern for your
trusted files, and make the template's words match the ones it looks for. The template above words the item
more generally than Pruvo's does.

- **Run it when the description is edited**, and not only when code is pushed.
- **Make it a required check**, or a failure will show without blocking the merge. Pruvo's isn't required.
- **It can't tell whether anyone read the definitions.** It only makes sure that they were asked to.
