#!/usr/bin/env python3
"""Write formats/xml/docs/lxml.md from the two runs of lxml's test suite (decision 0024, item 6).

scripts/lxml-demo.sh runs lxml's `test.py -vv` once plainly (the baseline) and once with
libpruvo_preload preloaded, and calls this with both logs. Every test that passes in the baseline
and fails with the preload gets the category and reason of the first rule in formats/xml/docs/lxml-triage.tsv
that matches it. A rule matches the test's id or the last line of its failure. Tests no rule
matches are listed as untriaged, and the script exits with status 1, so a new failure is never
counted silently.

Standard library only; run with `python3 -I`.
"""

import argparse
import re
import sys
from collections import Counter, defaultdict

CATEGORIES = {
    "out-of-scope": "Out of scope",
    "model": "Model",
    "shim-gap": "Shim gap",
    "disagreement": "Disagreement",
}

SEP = re.compile(r"^(?:=){60,}$", re.M)
DASHES = re.compile(r"^(?:-){60,}$", re.M)
HEAD = re.compile(r"^(FAIL|ERROR): (.+)$")
FOOTER = re.compile(r"^(?:-){60,}\n+Ran \d+ tests? in ", re.M)
RAN = re.compile(r"^Ran (\d+) tests? in ([\d.]+)s$", re.M)


def test_id(raw):
    """A test's id as unittest prints it, with a doctest file's path cut to lxml's tree."""
    raw = raw.strip()
    m = re.match(r"\S+ \((\S+)\)$", raw)
    if m:
        return m.group(1)
    i = raw.rfind("/doc/")
    return raw[i + 1 :] if i >= 0 else raw


def failures(log):
    """The failing tests of one run: id -> (number of failures, last line of the first)."""
    out = {}
    blocks = SEP.split(log)
    for block in blocks[1:]:
        head, _, rest = block.strip("\n").partition("\n")
        m = HEAD.match(head)
        if not m:
            continue
        # The traceback follows the dashes under the header. After the last failure come the
        # runner's footer, dashes then `Ran N tests` and `FAILED (...)`, cut off here; a
        # doctest's report has dashes of its own, so only the footer's are a boundary.
        body = DASHES.split(rest, 1)[-1]
        body = FOOTER.split(body, 1)[0]
        lines = [line.strip() for line in body.splitlines() if line.strip()]
        last = lines[-1] if lines else ""
        tid = test_id(m.group(2))
        count, first = out.get(tid, (0, last))
        out[tid] = (count + 1, first)
    return out


def ran(log):
    m = RAN.search(log)
    return (int(m.group(1)), float(m.group(2))) if m else (0, 0.0)


def read_triage(path):
    """The rules, in order: (kind, compiled pattern, category, reason)."""
    rules = []
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) != 4:
                sys.exit(f"{path}:{n}: expected 4 tab-separated fields")
            kind, pattern, category, reason = parts
            if kind not in ("test", "message"):
                sys.exit(f"{path}:{n}: kind must be test or message, not {kind!r}")
            if category not in CATEGORIES:
                sys.exit(f"{path}:{n}: unknown category {category!r}")
            rules.append((kind, re.compile(pattern), category, reason))
    return rules


def classify(rules, tid, message):
    for kind, pattern, category, reason in rules:
        subject = tid if kind == "test" else message
        if pattern.search(subject):
            return category, reason
    return None


def md(text):
    return text.replace("|", "\\|")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--baseline", required=True)
    ap.add_argument("--preload", required=True)
    ap.add_argument("--triage", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--versions", required=True)
    args = ap.parse_args()

    base_log = open(args.baseline, encoding="utf-8", errors="replace").read()
    pre_log = open(args.preload, encoding="utf-8", errors="replace").read()
    base_n, base_s = ran(base_log)
    pre_n, pre_s = ran(pre_log)
    if base_n == 0 or pre_n == 0:
        sys.exit("a run did not finish: no 'Ran N tests' line")
    base_f = failures(base_log)
    pre_f = failures(pre_log)
    rules = read_triage(args.triage)

    new = {t: v for t, v in pre_f.items() if t not in base_f}
    fixed = sorted(t for t in base_f if t not in pre_f)
    triaged = defaultdict(lambda: defaultdict(list))
    untriaged = []
    counts = Counter()
    for tid in sorted(new):
        n, message = new[tid]
        hit = classify(rules, tid, message)
        if hit is None:
            untriaged.append((tid, n, message))
            continue
        category, reason = hit
        triaged[category][reason].append((tid, n))
        counts[category] += n
    new_total = sum(n for n, _ in new.values())

    w = []
    w.append("# lxml on the verified parser")
    w.append("")
    w.append(
        "Generated by `scripts/lxml-demo.sh` (decision 0024, item 6) from two runs of lxml's own"
        " test suite: once plainly, the baseline, and once with `libpruvo_preload` preloaded, so"
        " that every XML document lxml parses is parsed by the verified parser. Do not edit by"
        " hand: change `formats/xml/docs/lxml-triage.tsv` and run the script again."
    )
    w.append("")
    w.append(f"Built from: {args.versions}.")
    w.append("")
    w.append("## Summary")
    w.append("")
    w.append("| | Tests run | Failures and errors | Time |")
    w.append("|---|---|---|---|")
    w.append(f"| Baseline | {base_n} | {sum(n for n, _ in base_f.values())} | {base_s:.0f} s |")
    w.append(f"| Preloaded | {pre_n} | {sum(n for n, _ in pre_f.values())} | {pre_s:.0f} s |")
    w.append("")
    w.append(
        f"{new_total} failures and errors, in {len(new)} tests, pass in the baseline and fail with"
        " the preload. Each has one category, with its reason, from `formats/xml/docs/lxml-triage.tsv`:"
    )
    w.append("")
    w.append("| Category | Failures and errors |")
    w.append("|---|---|")
    for key, title in CATEGORIES.items():
        w.append(f"| {title} | {counts[key]} |")
    if untriaged:
        w.append(f"| **Untriaged** | **{sum(n for _, n, _ in untriaged)}** |")
    w.append("")
    html = [t for t in new if "html" in t.lower()]
    w.append(
        "Tests that fail in the baseline are not counted. lxml's HTML tests run on libxml2's"
        " HTML parser, which the preload passes through, so they do not exercise the verified"
        " parser"
        + ("; none of them fails with the preload." if not html else
           f"; {len(html)} of them fail with the preload, triaged below.")
    )
    if fixed:
        w.append("")
        w.append("Tests that fail in the baseline and pass with the preload: " + ", ".join(
            f"`{t}`" for t in fixed) + ".")
    w.append("")
    w.append(
        "The categories, as decision 0024, item 6 defines them, with decision 0022's input limit"
        " added to the first and libxml2's error messages to the second:"
    )
    w.append("")
    w.append(
        "- **Out of scope:** what v1 leaves out: the DTD loaded or validated, external entities,"
        " encodings other than UTF-8 and UTF-16 given as bytes, `recover`, `remove_blank_text`,"
        " and inputs over decision 0022's limits. The preload refuses these with a defined"
        " error; it never falls back to libxml2's parser."
    )
    w.append(
        "- **Model:** what the verified parser's model leaves out of the tree or the events:"
        " entity reference nodes, CDATA nodes, the DTD node and the `docinfo` fields read from it,"
        " line numbers, libxml2's error messages, and events before the input ends (the push"
        " parser parses the whole document at its end)."
    )
    w.append("- **Shim gap:** something the preload could do and does not yet.")
    w.append(
        "- **Disagreement:** the verified parser decides differently from libxml2; each has a"
        " ledger entry."
    )
    for key, title in CATEGORIES.items():
        reasons = triaged.get(key)
        if not reasons:
            continue
        w.append("")
        w.append(f"## {title}")
        for reason, tests in sorted(reasons.items(), key=lambda kv: -sum(n for _, n in kv[1])):
            total = sum(n for _, n in tests)
            w.append("")
            w.append(f"### {md(reason)} ({total})")
            w.append("")
            for tid, n in tests:
                w.append(f"- `{tid}`" + (f" ({n} failures)" if n > 1 else ""))
    if untriaged:
        w.append("")
        w.append("## Untriaged")
        w.append("")
        for tid, n, message in untriaged:
            w.append(f"- `{tid}`: {md(message)}")
    with open(args.out, "w", encoding="utf-8") as f:
        f.write("\n".join(w) + "\n")
    if untriaged:
        print(f"{len(untriaged)} new failures are untriaged; see {args.out}", file=sys.stderr)
        return 1
    print(f"{new_total} new failures in {len(new)} tests, all triaged; wrote {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
