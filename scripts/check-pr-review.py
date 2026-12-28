#!/usr/bin/env python3
"""Check that a pull request says, once and without contradiction, whether it needs human review.

Usage: scripts/check-pr-review.py PR.json FILES.txt

PR.json is the pull request from GitHub's API, and FILES.txt names the files it changes, one per
line, both names of a moved file included. `.github/workflows/pr-review.yml` fetches both.

The rules (AGENTS.md, "Pull requests"):

1. The checklist has one item "Spec changes were reviewed by a human against the W3C text:", or
   against another standard, such as "the RFC". It goes on to say "needs your review", or starts
   with "no spec change". The reviewer ticks its box, so the box itself is not checked here.
2. It says "needs your review" if the pull request touches a file of trusted definitions or theorem
   statements. A change to a statement kept in another file, such as `interp/`, is not noticed here.
3. No other checklist item speaks of human review, so none can say something else.

Dependabot writes its own descriptions, so its pull requests need no item, but they may not touch
those files.
"""

import json
import re
import sys

TRUSTED = re.compile(
    r"spec/src/[^/]+\.rs"
    r"|formats/[^/]+/spec/src/(?!interp/).+\.rs"
    r"|core/src/(grammar|utf8|context)\.rs"
    r"|parser/src/theorems\.rs"
    r"|formats/[^/]+/parser/src/(theorems|result)\.rs"
)
BOX = re.compile(r"^\s*[-*+] \[[ xX]\] (.*)$", re.M)
ITEM = re.compile(r"Spec changes were reviewed by a human against ([^:]+):(.*)")


def problems(author, body, files):
    """What is wrong with the description, one message for each problem."""
    trusted = sorted(f for f in files if TRUSTED.fullmatch(f))
    if author == "dependabot[bot]":
        return [f"Dependabot changes a trusted file: {f}" for f in trusted]

    text = re.sub(r"<!--.*?-->", "", body.replace("\r\n", "\n"), flags=re.S)
    text = re.sub(r"^```.*?^```", "", text, flags=re.S | re.M)
    items = [label.replace("*", "").strip() for label in BOX.findall(text)]
    found = [m for m in map(ITEM.fullmatch, items) if m]
    out = [
        f"Another checklist item speaks of human review; reword or remove it: {i!r}"
        for i in items
        if re.search(r"human", i, re.I) and not ITEM.fullmatch(i)
    ]
    if len(found) != 1:
        out.append(
            f"The checklist has {len(found)} items `Spec changes were reviewed by a human against "
            "the W3C text: ...` (or the RFC); it must have one."
        )
        return out
    status = found[0][2].strip()
    needed = re.search(r"\bneeds? your review\b", status, re.I)
    if not needed and not re.match(r"no spec changes?\b", status, re.I):
        out.append(
            'The human review item must go on with "no spec change", or say what "needs your '
            f'review"; it says {status!r}.'
        )
    elif trusted and not needed:
        out.append(
            'The human review item does not say "needs your review", but these files hold trusted '
            "definitions or theorem statements: " + ", ".join(repr(f) for f in trusted)
        )
    return out


def main():
    with open(sys.argv[1], encoding="utf-8") as f:
        pr = json.load(f)
    with open(sys.argv[2], encoding="utf-8") as f:
        files = f.read().splitlines()
    found = problems(pr["user"]["login"], pr["body"] or "", files)
    for p in found:
        # Indented: a line of the log that starts with `::` is a runner command.
        print(f"  - {p}")
    if found:
        sys.exit("The pull request's description must be fixed; editing it runs this check again.")
    print("The description says whether human review is needed, without contradiction.")


if __name__ == "__main__":
    main()
