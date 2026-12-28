#!/usr/bin/env python3
"""Differential check of production [5] Name: verified checker vs libxml2 and expat.

For every BMP code point c (surrogates excluded) it builds two documents, `<c/>` and
`<acb/>` (the trailing `b` stops whitespace from ending the name early), runs them through the reference images (built from formats/xml/oracle/docker/, run with
--network none) and compares accept/reject with `cargo run --example name_classes`.
Spike evidence for docs/decisions/0001-proof-stack.md; Phase 2 replaces it.

Usage: python3 formats/xml/oracle/spike/name_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import collections, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]

def rejected(image, docs, script):
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-v", f"{docs}:/d:ro", image, "sh", "-c", script],
        check=True, capture_output=True, text=True).stdout
    return set(out.split())

def main():
    classes = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "name_classes"],
        cwd=ROOT, check=True, capture_output=True, text=True).stdout.split("\n")
    pruvo = {}
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for line in filter(None, classes):
            c, start, middle = line.split()
            ch = chr(int(c, 16))
            for kind, ok, name in (("s", start, ch), ("n", middle, "a" + ch + "b")):
                f = f"{kind}{c}.xml"
                (docs / f).write_bytes(f"<{name}/>".encode())
                pruvo[f] = ok == "1"
        # Rejected = non-zero exit OR an error diagnostic: libxml2 prints namespace errors
        # but still exits 0 (ledger 0001), and prints warnings that are not rejections
        # (ledger 0002).
        per_file = 'cd /d && for f in *.xml; do o=$({} "$f" 2>&1) || {{ echo "$f"; continue; }}; case "$o" in *error*) echo "$f";; esac; done'
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", docs, per_file.format("xmllint --noout --nonet")),
            "expat": rejected("pruvo-oracle-expat", docs, per_file.format("xmlwf")),
        }
    disagreements = []
    for f, ok in sorted(pruvo.items()):
        res = {"pruvo": ok, **{k: f not in v for k, v in bad.items()}}
        if len(set(res.values())) > 1:
            disagreements.append((f, res))
    print(f"documents: {len(pruvo)}  disagreements: {len(disagreements)}")
    for f, res in disagreements:
        print(f, " ".join(f"{k}={'accept' if v else 'reject'}" for k, v in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
