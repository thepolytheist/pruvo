#!/usr/bin/env python3
"""Differential check of [70]-[76] entity and [82]-[83] notation declarations: verified
checkers vs libxml2 and expat.

Each candidate declaration is assembled from parts with good and bad variants (whitespace,
names, entity values, external and public IDs, NDATA, the closing `>`), and checked as
`<!DOCTYPE r [DECL]><r/>`. Nothing declared is ever referenced, so the verdict is the
declaration's syntax. Two well-formedness constraints that apply to declarations in the
internal subset, but are not part of the productions, are kept out of the inputs: entity
values never contain `%` (WFC PEs in Internal Subset) and character references in them
always refer to legal characters (WFC Legal Character). Nothing follows the `>`, which the
internal subset would accept as whitespace.

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 formats/xml/oracle/spike/decl_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import itertools, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
S = [" ", "\n\t", ""]
NAMES = ["a", "a:b.c", "1a"]
VALUES = ['"v"', "'v'", '""', '"a&b;c"', '"&#60;&#x41;"', "\"it's\"", "'a\"b'", '"a<b"',
          '"a&b"', '"a&"', '"v', "v"]
EXTERNAL = ['SYSTEM "u"', "SYSTEM 'u'", 'SYSTEM ""', 'PUBLIC "-//p" "u"', "PUBLIC '-//p' 'u'",
            'PUBLIC "p"\t"u"', 'SYSTEM"u"', 'PUBLIC "p"', 'PUBLIC "p""u"', 'PUBLIC "a<" "u"',
            "PUBLIC 'it's' \"u\"", 'system "u"', "SYSTEM u"]
PUBLIC = ['PUBLIC "p"', "PUBLIC '-//p'", 'PUBLIC"p"', "PUBLIC p"]
NDATA = ["", " NDATA n", "\nNDATA\tn", "NDATA n", " NDATA", " ndata n", " NDATA 1n"]
ENDS = [">", " >", "\n>", ""]

def decls():
    defs = VALUES + [e + n for e in EXTERNAL for n in NDATA]
    for s1, name, s2, d, end in itertools.product(S, NAMES, S, defs, ENDS):
        yield f"<!ENTITY{s1}{name}{s2}{d}{end}"
    pedefs = VALUES + EXTERNAL + [e + " NDATA n" for e in EXTERNAL[:2]]
    for s1, s3, name, s2, d, end in itertools.product(S, S, NAMES, S, pedefs, ENDS):
        yield f"<!ENTITY{s1}%{s3}{name}{s2}{d}{end}"
    for s1, name, s2, d, end in itertools.product(S, NAMES, S, EXTERNAL + PUBLIC, ENDS):
        yield f"<!NOTATION{s1}{name}{s2}{d}{end}"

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
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "decl_check"],
        cwd=ROOT, input="\n".join(escaped) + "\n", check=True, capture_output=True, text=True).stdout.split()
    assert len(out) == len(cases)
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for i, c in enumerate(cases):
            (docs / f"d{i}.xml").write_text(f"<!DOCTYPE r [{c}]><r/>")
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
