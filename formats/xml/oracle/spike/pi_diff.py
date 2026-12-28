#!/usr/bin/env python3
"""Differential check of [16] PI / [17] PITarget: verified checker vs libxml2 and expat.

Every body over `x M l a ? > space tab` up to length 5 is wrapped as `<r><?body?></r>`.
The document is well-formed exactly when the PI is, except when the body contains `?>`:
the PI then ends early and the rest is ordinary character data. Those bodies are skipped
(the spec rejects them, since PI content may not contain `?>`) and counted.

Rejected means a non-zero exit status or an error diagnostic. libxml2 reports some errors
with exit status 0 (ledger 0001) and prints warnings that are not rejections (ledger 0002).
Usage: python3 formats/xml/oracle/spike/pi_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
ALPHABET = ["x", "M", "l", "a", "?", ">", " ", "\t"]
MAX_LEN = 5

def bodies():
    for length in range(MAX_LEN + 1):
        for n in range(8 ** length):
            yield "".join(ALPHABET[(n // 8 ** i) % 8] for i in range(length))

def rejected(image, docs, tool):
    script = f'cd /d && for f in *.xml; do o=$({tool} "$f" 2>&1) || {{ echo "$f"; continue; }}; case "$o" in *error*) echo "$f";; esac; done'
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-v", f"{docs}:/d:ro", image, "sh", "-c", script],
        check=True, capture_output=True, text=True).stdout
    return set(out.split())

def main():
    lines = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "pi_classes"],
        cwd=ROOT, check=True, capture_output=True, text=True).stdout.split()
    verdicts = dict(zip(lines[0::2], lines[1::2]))
    pruvo, docs_text, skipped = {}, {}, 0
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for index, body in enumerate(bodies()):
            ok = verdicts[str(index)] == "1"
            if "?>" in body:
                assert not ok, body
                skipped += 1
                continue
            f = f"p{index}.xml"
            text = f"<r><?{body}?></r>"
            (docs / f).write_text(text)
            pruvo[f], docs_text[f] = ok, text
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", docs, "xmllint --noout --nonet"),
            "expat": rejected("pruvo-oracle-expat", docs, "xmlwf"),
        }
    disagreements = []
    for f, ok in sorted(pruvo.items(), key=lambda kv: int(kv[0][1:-4])):
        res = {"pruvo": ok, **{k: f not in v for k, v in bad.items()}}
        if len(set(res.values())) > 1:
            disagreements.append((docs_text[f], res))
    print(f"documents: {len(pruvo)}  accepted by pruvo: {sum(pruvo.values())}  "
          f"skipped bodies containing '?>': {skipped}  disagreements: {len(disagreements)}")
    for doc, res in disagreements:
        print(repr(doc), " ".join(f"{k}={'accept' if v else 'reject'}" for k, v in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
