#!/usr/bin/env python3
"""Differential check of [66] CharRef + WFC Legal Character: verified checker vs libxml2, expat.

Each candidate reference REF is wrapped as `<r>REF</r>`. A `&` that does not start a
well-formed reference makes the document not well-formed, so the document verdict is the
reference verdict. Candidates: every code point 0-0x2000 and the neighbourhood of every
`Char` range boundary, written in decimal, lowercase hex and uppercase hex digits; values
that overflow 32 and 64 bits; leading zeros; malformed forms.

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 formats/xml/oracle/spike/charref_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]

def candidates():
    values = set(range(0, 0x2001))
    for edge in (0xD7FF, 0xD800, 0xDFFF, 0xE000, 0xFFFD, 0xFFFE, 0xFFFF, 0x10000, 0x10FFFF, 0x110000):
        values.update(range(edge - 0x40, edge + 0x41))
    for v in sorted(values):
        yield f"&#{v};"
        yield f"&#x{v:x};"
        yield f"&#x{v:X};"
    for base in (2**32, 2**64, 10**30):
        for v in (0x41, 0x9, 0x0, 0xD800):
            yield f"&#{base + v};"
            yield f"&#x{base + v:x};"
    yield from ["&#0000065;", "&#x0000000041;", "&#X41;", "&#;", "&#x;", "&#65", "&# 65;",
                "&#x4g;", "&#-65;", "&#+65;", "&#xx41;", "&#6 5;"]

def rejected(image, docs, tool):
    script = f'cd /d && for f in *.xml; do o=$({tool} "$f" 2>&1) || {{ echo "$f"; continue; }}; case "$o" in *error*) echo "$f";; esac; done'
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-v", f"{docs}:/d:ro", image, "sh", "-c", script],
        check=True, capture_output=True, text=True).stdout
    return set(out.split())

def main():
    refs = list(candidates())
    verdicts = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "charref_check"],
        cwd=ROOT, input="\n".join(refs) + "\n", check=True, capture_output=True, text=True).stdout.split()
    assert len(verdicts) == len(refs)
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for i, ref in enumerate(refs):
            (docs / f"c{i}.xml").write_text(f"<r>{ref}</r>")
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", docs, "xmllint --noout --nonet"),
            "expat": rejected("pruvo-oracle-expat", docs, "xmlwf"),
        }
    disagreements = []
    for i, ref in enumerate(refs):
        f = f"c{i}.xml"
        res = {"pruvo": verdicts[i] == "1", **{k: f not in v for k, v in bad.items()}}
        if len(set(res.values())) > 1:
            disagreements.append((ref, res))
    accepted = sum(v == "1" for v in verdicts)
    print(f"references: {len(refs)}  accepted by pruvo: {accepted}  disagreements: {len(disagreements)}")
    for ref, res in disagreements[:60]:
        print(repr(ref), " ".join(f"{k}={'accept' if v else 'reject'}" for k, v in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
