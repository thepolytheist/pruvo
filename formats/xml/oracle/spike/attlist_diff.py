#!/usr/bin/env python3
"""Differential check of [52]-[60] attribute-list declarations: verified checker vs libxml2
and expat.

Each candidate is `<!ATTLIST` with an element name and zero to two attribute definitions,
assembled from parts with good and bad variants (whitespace, names, attribute types,
defaults, the closing `>`), and checked as `<!DOCTYPE r [DECL]><r/>`. The declarations are
for element `e`, which never occurs, so no default is ever applied. Defaults contain no
entity references, only legal character references: an entity reference in a default must
name a declared entity whose replacement text has no `<` (WFC Entity Declared, No < in
Attribute Values), constraints of the entity layer, not of the productions. Nothing
follows the `>`, which the internal subset would accept as whitespace.

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 formats/xml/oracle/spike/attlist_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import itertools, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
SEPS = [(" ", " ", " "), ("\n", "\t", "  "), ("", " ", " "), (" ", "", " "), (" ", " ", "")]
NAMES = ["a", "p:a", "1a"]
TYPES = ["CDATA", "ID", "IDREF", "IDREFS", "ENTITY", "ENTITIES", "NMTOKEN", "NMTOKENS",
         "(x|y)", "( x | y )", "(x)", "(1|-.)", "NOTATION (n)", "NOTATION ( n | m )",
         "cdata", "IDS", "()", "(x|)", "(x y)", "NOTATION(n)", "NOTATION ()", "NOTATION (1n)",
         "(x,y)"]
DEFAULTS = ["#REQUIRED", "#IMPLIED", "'v'", '"v"', "#FIXED 'v'", '#FIXED\t"v"', "'&#60;'",
            "#FIXED", "#FIXED'v'", "#required", "'a<b'", "'a&b'", "#IMPLIED 'v'", "v"]
S = [" ", "\n\t", ""]
ELEMS = ["e", "1e"]
BODIES = ["", " a CDATA #IMPLIED", " a CDATA #IMPLIED b ID #REQUIRED",
          " a CDATA #IMPLIEDb ID #REQUIRED", "a CDATA #IMPLIED"]
ENDS = [">", " >", "\n>", "", ">>"]

def decls():
    for (s1, s2, s3), name, typ, dflt in itertools.product(SEPS, NAMES, TYPES, DEFAULTS):
        yield f"<!ATTLIST e{s1}{name}{s2}{typ}{s3}{dflt}>"
    for s, elem, body, end in itertools.product(S, ELEMS, BODIES, ENDS):
        yield f"<!ATTLIST{s}{elem}{body}{end}"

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
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "attlist_check"],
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
