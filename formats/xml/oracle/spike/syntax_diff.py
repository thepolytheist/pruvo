#!/usr/bin/env python3
"""Differential check of [15] Comment and [18] CDSect: verified checkers vs libxml2 and expat.

Every body over `-`, `a`, `>`, `]` up to length 7 is wrapped as `<r><!--body--></r>` and
`<r><![CDATA[body]]></r>`. Each such document is well-formed exactly when its comment or
CDATA section is, so a reference parser's verdict on the document is its verdict on the
production. The one exception is a comment body containing `-->`: the comment then ends
early and the rest is ordinary character data, so the document can be well-formed although
the string is not one Comment. Those bodies are skipped (the spec rejects them by
definition, since they contain `--`) and counted in the output. CDATA needs no exception: a
body containing `]]>` leaves a `]]>` in character data, which is never well-formed. Rejected means a non-zero exit status or an error diagnostic. libxml2 reports some errors
with exit status 0 (ledger 0001) and prints warnings that are not rejections (ledger 0002).

Usage: python3 formats/xml/oracle/spike/syntax_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]

def rejected(image, docs, tool):
    script = f'cd /d && for f in *.xml; do o=$({tool} "$f" 2>&1) || {{ echo "$f"; continue; }}; case "$o" in *error*) echo "$f";; esac; done'
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-v", f"{docs}:/d:ro", image, "sh", "-c", script],
        check=True, capture_output=True, text=True).stdout
    return set(out.split())

def main():
    lines = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "syntax_classes"],
        cwd=ROOT, check=True, capture_output=True, text=True).stdout.split("\n")
    pruvo, bodies, skipped = {}, {}, 0
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for n, line in enumerate(filter(None, lines)):
            body, comment, cdsect = line.split()
            body = "" if body == "." else body
            for kind, ok, doc in (("c", comment, f"<r><!--{body}--></r>"),
                                  ("d", cdsect, f"<r><![CDATA[{body}]]></r>")):
                if kind == "c" and "-->" in body:
                    assert ok == "0", body
                    skipped += 1
                    continue
                f = f"{kind}{n}.xml"
                (docs / f).write_text(doc)
                pruvo[f], bodies[f] = ok == "1", doc
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", docs, "xmllint --noout --nonet"),
            "expat": rejected("pruvo-oracle-expat", docs, "xmlwf"),
        }
    disagreements = []
    for f, ok in sorted(pruvo.items()):
        res = {"pruvo": ok, **{k: f not in v for k, v in bad.items()}}
        if len(set(res.values())) > 1:
            disagreements.append((bodies[f], res))
    print(f"documents: {len(pruvo)}  accepted by pruvo: {sum(pruvo.values())}  "
          f"skipped comment bodies containing '-->': {skipped}  disagreements: {len(disagreements)}")
    for doc, res in disagreements:
        print(repr(doc), " ".join(f"{k}={'accept' if v else 'reject'}" for k, v in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
