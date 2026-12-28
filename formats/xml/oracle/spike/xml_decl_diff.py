#!/usr/bin/env python3
"""Differential check of [23] XMLDecl: verified checker vs libxml2 and expat.

Declarations are `<?xml`, then the version, encoding and standalone parts (each optional,
each with good and bad variants) in every order, then an ending. Each is checked as
`DECL<r/>`. The encoding is always UTF-8 or a syntactically invalid name, so an
"unsupported encoding" error can never decide the outcome. `<?xml` followed by anything
that is not an XMLDecl is a PI with the reserved target `xml`, which is never
well-formed, so the document verdict is the XMLDecl verdict.

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 formats/xml/oracle/spike/xml_decl_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import itertools, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
VERSION = [" version='1.0'", ' version="1.0"', " version = '1.0'", "\tversion=\t'1.0'",
           "version='1.0'", " version='1.0\"", " version='2.0'", " version='1.'", " version=1.0",
           " Version='1.0'", " version=='1.0'"]
ENCODING = [" encoding='UTF-8'", ' encoding="utf-8"', " encoding = 'UTF-8'", "encoding='UTF-8'",
            " encoding='8bit'", " encoding='UTF 8'", " encoding=UTF-8"]
STANDALONE = [" standalone='yes'", ' standalone="no"', " standalone = 'no'", "standalone='yes'",
              " standalone='Yes'", " standalone='true'"]
ENDS = ["?>", " ?>", "\n?>", ">", " ?", "??>"]

def decls():
    for v, e, s in itertools.product([None] + VERSION, [None] + ENCODING, [None] + STANDALONE):
        parts = [p for p in (v, e, s) if p is not None]
        for order in set(itertools.permutations(parts)):
            for end in ENDS:
                yield "<?xml" + "".join(order) + end

def rejected(image, docs, tool):
    script = f'cd /d && for f in *.xml; do o=$({tool} "$f" 2>&1) || {{ echo "$f"; continue; }}; case "$o" in *error*) echo "$f";; esac; done'
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-v", f"{docs}:/d:ro", image, "sh", "-c", script],
        check=True, capture_output=True, text=True).stdout
    return set(out.split())

def main():
    cases = sorted(set(decls()))
    escaped = [c.replace("\t", "\\t").replace("\n", "\\n") for c in cases]
    out = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "xml_decl_check"],
        cwd=ROOT, input="\n".join(escaped) + "\n", check=True, capture_output=True, text=True).stdout.split()
    assert len(out) == len(cases)
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for i, c in enumerate(cases):
            (docs / f"d{i}.xml").write_text(c + "<r/>")
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", docs, "xmllint --noout --nonet"),
            "expat": rejected("pruvo-oracle-expat", docs, "xmlwf"),
        }
    disagreements = []
    for i, c in enumerate(cases):
        f = f"d{i}.xml"
        res = {"pruvo": out[i] == "1", **{k: f not in s for k, s in bad.items()}}
        if len(set(res.values())) > 1:
            disagreements.append((c, res))
    print(f"declarations: {len(cases)}  accepted by pruvo: {sum(x == '1' for x in out)}  "
          f"disagreements: {len(disagreements)}")
    for c, res in disagreements[:60]:
        print(repr(c), " ".join(f"{k}={'accept' if b else 'reject'}" for k, b in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
