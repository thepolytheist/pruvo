#!/usr/bin/env python3
"""Check that a pull request says, once and without contradiction, whether it needs human review.

Usage: scripts/check-pr-review.py PR.json FILES.txt

PR.json is the pull request from GitHub's API, and FILES.txt names the files it changes, one per
line, both names of a moved file included. `.github/workflows/pr-review.yml` fetches both.

The rules (AGENTS.md, "Pull requests"):

1. The description opens, before its first heading, with one line `**Needs human review: yes.**` or
   `**Needs human review: no.**` and the reason.
2. The checklist's box "Human review is needed before merging" is ticked exactly when it says yes.
3. The box "Human review is done", which the reviewer ticks, is there, and unticked when it says no.
4. It says yes if the pull request touches a file of trusted definitions or theorem statements.
   A change to a statement kept in another file, such as `interp/`, is not noticed here.
5. No other checkbox speaks of human review, so none can say something else.

Dependabot writes its own descriptions, so only rule 4 applies to its pull requests, as if they said
no.
"""

import json
import re
import sys

TRUSTED = re.compile(
    r"spec/src/[^/]+\.rs"
    r"|formats/[^/]+/spec/src/(?!interp/).+\.rs"
    r"|core/src/(grammar|utf8)\.rs"
    r"|parser/src/theorems\.rs"
    r"|formats/[^/]+/parser/src/(theorems|result)\.rs"
)
LINE = re.compile(r"^\*\*Needs human review: (yes|no)\.\*\*(.*)$", re.M)
BOX = re.compile(r"^\s*[-*+] \[([ xX])\] (.*)$", re.M)
NEEDED = "Human review is needed before merging"
DONE = "Human review is done"


def problems(author, body, files):
    """What is wrong with the description, one message for each problem."""
    out = []
    trusted = sorted(f for f in files if TRUSTED.fullmatch(f))
    if author == "dependabot[bot]":
        return [f"Dependabot changes a trusted file: {f}" for f in trusted]

    text = re.sub(r"<!--.*?-->", "", body.replace("\r\n", "\n"), flags=re.S)
    text = re.sub(r"^```.*?^```", "", text, flags=re.S | re.M)
    found = LINE.findall(text)
    if len(found) != 1:
        return [
            f"The description has {len(found)} lines `**Needs human review: yes.**` or `no.`; "
            "it must have one."
        ]
    needed = found[0][0] == "yes"
    if not found[0][1].strip():
        out.append("The `Needs human review` line gives no reason.")
    if not LINE.search(re.split(r"^#", text, maxsplit=1, flags=re.M)[0]):
        out.append("The `Needs human review` line must come before the first heading.")

    boxes = [(mark != " ", label.replace("*", "")) for mark, label in BOX.findall(text)]
    for name, wrong in ((NEEDED, lambda t: t != needed), (DONE, lambda t: t and not needed)):
        ticks = [t for t, label in boxes if label.startswith(name)]
        if len(ticks) != 1:
            out.append(f'The checklist has {len(ticks)} boxes "{name}"; it must have one.')
        elif wrong(ticks[0]):
            state = "ticked" if ticks[0] else "not ticked"
            out.append(f'The box "{name}" is {state}, but the first line says {found[0][0]}.')
    for _, label in boxes:
        if re.search(r"human", label, re.I) and not label.startswith((NEEDED, DONE)):
            out.append(f"Another checkbox speaks of human review; remove it: {label!r}")

    if trusted and not needed:
        out.append(
            "The first line says no, but these files hold trusted definitions or theorem "
            "statements: " + ", ".join(repr(f) for f in trusted)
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
