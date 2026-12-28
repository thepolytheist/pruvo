#!/usr/bin/env python3
"""Differential fuzzing of the spec against libxml2, expat and Xerces-C (plan §5.2, steps 2–4).

Generates documents (`gen.py`, from a seed), or reads them from a directory (`--corpus`: the
corpus of the mutation fuzzer, `formats/xml/fuzz/mutation/`, or any set of files), gives each to the four
tools (`workers.py`), and for every disagreement:

1. minimizes the document (delta debugging over characters) while the disagreement keeps its
   pattern: which tools reject, which accepted forms are equal (`workers.pattern`);
2. clusters it by (pattern, the spec's verdict, the minimized document's markup skeleton);
3. writes each cluster as a candidate ledger entry, in the shape of `formats/xml/ledger/TEMPLATE.md`, under
   the output directory, for a person to triage. Nothing is filed in `formats/xml/ledger/` automatically.

A timeout or crash of any tool is reported, not minimized, whatever the spec's verdict. Otherwise
a document over the spec's expansion budget (`L`), or one the spec does not support (`U`,
decision 0031), is counted apart: the spec gives no verdict, so it is not a disagreement.

Prerequisites: the three images (`formats/xml/oracle/docker/`) and `cargo build --release -p pruvo-xml-oracle
--example suite_check`.
Usage: python3 formats/xml/fuzz/grammar/run.py [--seed N] [--count N] [--corpus DIR] [--timeout S] [--out DIR]

Documents are bytes, which need not be UTF-8 (a mutated corpus is not): minimizing works on them
decoded with `surrogateescape`, which gives the same bytes back.
"""
import argparse, collections, json, pathlib, re, shutil, sys, tempfile, time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import gen  # noqa: E402
from workers import Panel, TOOLS, agree, pattern  # noqa: E402

MAX_ASKS = 600  # per minimization


# Markup units the first pass tries to remove whole, largest first: an element with its
# content, a declaration, a comment, a PI, CDATA, an attribute, a reference, a run of spaces.
UNITS = [
    re.compile(r"<([^\s/>!?]+)[^<>]*>[^<]*</\1>", re.S),
    re.compile(r"<!(ENTITY|ATTLIST|ELEMENT|NOTATION)\b[^>]*>", re.S),
    re.compile(r"<!--.*?-->", re.S),
    re.compile(r"<\?.*?\?>", re.S),
    re.compile(r"<!\[CDATA\[.*?\]\]>", re.S),
    re.compile(r"<[^\s/>!?]+[^<>]*/>", re.S),
    re.compile(r"\s+[^\s=<>]+\s*=\s*(\"[^\"]*\"|'[^']*')", re.S),
    re.compile(r"[&%][^;&%<\s]+;"),
    re.compile(r"\s+"),
]


def signature(results):
    """What a minimized document must keep: the disagreement pattern and the spec's verdict
    (its rule ID when it rejects), so the small document shows the same thing."""
    v, x = results[0]
    return pattern(results), (x if v == "reject" else v)


def minimize(panel, doc, target):
    """A smaller document with the same `signature`: whole markup units first (`UNITS`, until
    none can go), then ddmin over characters."""
    s = doc.decode("utf-8", "surrogateescape")
    asks = 0

    def same(t):
        nonlocal asks
        asks += 1
        r = panel.ask(t.encode("utf-8", "surrogateescape"))
        return not agree(r) and signature(r) == target

    changed = True
    while changed and asks < MAX_ASKS:
        changed = False
        for unit in UNITS:
            for m in reversed(list(unit.finditer(s))):
                t = s[:m.start()] + s[m.end():]
                if t and asks < MAX_ASKS and same(t):
                    s, changed = t, True
                    break
            if changed:
                break
    n = 2
    while len(s) >= 2 and asks < MAX_ASKS:
        chunk = max(1, len(s) // n)
        reduced = False
        for i in range(0, len(s), chunk):
            t = s[:i] + s[i + chunk:]
            if t and same(t):
                s, n, reduced = t, max(n - 1, 2), True
                break
            if asks >= MAX_ASKS:
                break
        if not reduced:
            if chunk == 1:
                break
            n = min(len(s), n * 2)
    return s.encode("utf-8", "surrogateescape")


def skeleton(doc):
    """The markup shape of a document, for clustering: tags, declarations and references by
    kind, text and names dropped."""
    s = doc.decode("utf-8", "replace")
    s = re.sub(r"<!--.*?-->", "<!---->", s, flags=re.S)
    s = re.sub(r"<!\[CDATA\[.*?\]\]>", "<![CDATA[]]>", s, flags=re.S)
    s = re.sub(r"<\?(\S+).*?\?>", lambda m: "<?" + ("xml" if m.group(1) == "xml" else "pi") + "?>", s, flags=re.S)
    s = re.sub(r"<!(ENTITY|ATTLIST|ELEMENT|NOTATION|DOCTYPE)[^>\[]*", r"<!\1", s)
    s = re.sub(r"&#x?[0-9a-fA-F]+;", "&#;", s)
    s = re.sub(r"&[^;&<\s]+;", "&e;", s)
    s = re.sub(r"%[^;%<\s]+;", "%p;", s)
    s = re.sub(r"<(/?)[^\s/>!?]+", r"<\1n", s)
    s = re.sub(r"\s+[^\s=<>]+\s*=\s*(\"[^\"]*\"|'[^']*')", " a", s)
    return re.sub(r">[^<]+<", "><", s)[:200]


def candidate(cid, rows):
    """A candidate ledger entry for one cluster, from its smallest example."""
    doc, results, seed_index = min(rows, key=lambda r: len(r[0]))
    text = doc.decode("utf-8", "backslashreplace")
    table = "\n".join(f"| {t} | {v}{': ' + repr(x)[:200] if x else ''} |"
                      for t, (v, x) in zip(TOOLS, results))
    return f"""# Candidate {cid}: {pattern(results)} (spec {results[0][0]} {results[0][1] if results[0][0] != 'ok' else ''})

- **Classification:** untriaged (SPEC-BUG, IMPL-BUG:<lib>, STD-AMBIGUITY, SUITE-BUG, CONFIG or OUT-OF-SCOPE)
- **Found by:** `formats/xml/fuzz/grammar/run.py`, {len(rows)} document(s) in this cluster; first at {seed_index}
- **Reviewer:** pending

## Minimized input

Hex:

```text
{' '.join(f'{b:02x}' for b in doc)}
```

Escaped:

```text
{repr(text)[1:-1]}
```

## Results

| Tool | Result |
|---|---|
{table}

## Rationale

To be written at triage, with the W3C citation, or the existing ledger entry this repeats.
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=1000)
    ap.add_argument("--timeout", type=float, default=10.0)
    ap.add_argument("--corpus", help="a directory of documents to replay instead of generating")
    ap.add_argument("--out", default="formats/xml/fuzz/out")
    a = ap.parse_args()
    if a.corpus:
        corpus, dest = pathlib.Path(a.corpus).resolve(), pathlib.Path(a.out).resolve()
        if dest == corpus or dest in corpus.parents:
            sys.exit(f"--out {a.out} holds the corpus, and the results replace it: choose another")
        # Regular files only, not links: a link could send a file from elsewhere to the panel.
        files = sorted(p for p in corpus.iterdir() if p.is_file() and not p.is_symlink())
        source = ((p.name, p.read_bytes()) for p in files)
        label, total = "corpus", len(files)
    else:
        source = ((f"{a.seed}:{i}", d) for i, d in enumerate(gen.documents(a.seed, a.count)))
        label, total = f"seed {a.seed}", a.count
    # The output directory holds one run's results and nothing else: they are written to a
    # staging directory of this run's own beside it, which replaces it only once complete.
    # Resolving the path first makes a symlinked output directory work.
    out = pathlib.Path(a.out).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    stage = pathlib.Path(tempfile.mkdtemp(prefix=out.name + ".partial-", dir=out.parent))
    stage.chmod(0o755)  # mkdtemp makes it private; the published directory is not
    (stage / "candidates").mkdir()
    panel = Panel(a.timeout)
    tally = collections.Counter()
    clusters = collections.defaultdict(list)
    started = time.monotonic()
    try:
        for where, doc in source:
            results = panel.ask(doc)
            if agree(results):
                tally["agree"] += 1
                continue
            pat = pattern(results)
            # A worker's failure is recorded whatever the spec's outcome, a limit or an
            # unsupported document included: those exempt only the comparison of verdicts.
            if any(v in ("timeout", "crash") for v, _ in results):
                tally["timeout or crash"] += 1
                clusters[("TC", pat, "")].append((doc, results, where))
                continue
            if "L" in pat.split():
                tally["over the spec's budget"] += 1
                continue
            if "U" in pat.split():
                tally["unsupported by the spec"] += 1
                continue
            tally["disagree"] += 1
            sig = signature(results)
            small = minimize(panel, doc, sig)
            small_results = panel.ask(small)
            if signature(small_results) != sig:  # a flaky tool: keep the original document
                small, small_results = doc, results
            clusters[(sig[0], sig[1], skeleton(small))].append((small, small_results, where))
    finally:
        panel.close()
    with open(stage / "findings.jsonl", "w") as f:
        for k, (key, rows) in enumerate(sorted(clusters.items(), key=lambda kv: -len(kv[1]))):
            cid = f"{'c' if a.corpus else a.seed}-{k:03d}"
            (stage / "candidates" / f"{cid}.md").write_text(candidate(cid, rows))
            f.write(json.dumps({"id": cid, "pattern": key[0], "spec": key[1],
                                "skeleton": key[2], "count": len(rows),
                                "example": min(rows, key=lambda r: len(r[0]))[0].hex()}) + "\n")
    if out.exists():
        shutil.rmtree(out)
    stage.rename(out)
    print(f"{label}: {total} documents in {time.monotonic() - started:.0f} s")
    for k, v in tally.most_common():
        print(f"  {k:24} {v}")
    print(f"clusters: {len(clusters)} (candidates in {out / 'candidates'})")
    for k, (key, rows) in enumerate(sorted(clusters.items(), key=lambda kv: -len(kv[1]))[:40]):
        small = min(rows, key=lambda r: len(r[0]))[0]
        print(f"  {'c' if a.corpus else a.seed}-{k:03d} {key[0]:9} spec={key[1]:28} n={len(rows):4} "
              f"{small.decode('utf-8', 'replace')[:90]!r}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
