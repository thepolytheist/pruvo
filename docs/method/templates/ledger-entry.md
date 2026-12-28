# [NNNN]: [the disagreement in one line]

- **Class:** [SPEC-BUG | IMPL-BUG:parser | STD-AMBIGUITY | SUITE-BUG | CONFIG | OUT-OF-SCOPE]
- **Rule IDs:** [...]
- **Section of the standard:** [document, section, rule]
- **Found by:** [review | proof | test ID | fuzzer and seed]
- **Reviewer:** pending
- **Date:** [YYYY-MM-DD]
- **Fix or report:** [link, or none and why]

## Smallest input

Hex:

```text
[bytes]
```

Escaped:

```text
[text]
```

## Results

| Implementation | Result |
|---|---|
| Our specification, before | [...] |
| Our specification, after | [...] |
| [Parser and version] | [...] |
| The suite expects | [...] |

## Rationale

[Which sentence of the standard decides this, and why it leads to this class. For an ambiguity, give each
reading, the one you chose and the reason.]

---

*Delete this part from your copies.*

**The classes:**

| Class | Meaning |
|---|---|
| `SPEC-BUG` | Our specification is wrong |
| `IMPL-BUG` | Another parser is wrong by the text |
| `STD-AMBIGUITY` | The text supports more than one reading |
| `SUITE-BUG` | The test's expectation is wrong |
| `CONFIG` | An option or default, not a difference in meaning |
| `OUT-OF-SCOPE` | It involves something the scope record leaves out |

**The rules:** the text decides, not the majority. Only a person replaces "pending" with their name and the
date. If a later entry replaces this one, link both ways and keep this one.
