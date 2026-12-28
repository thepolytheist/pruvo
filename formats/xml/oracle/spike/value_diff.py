#!/usr/bin/env python3
"""Differential check of [9] EntityValue and [10] AttValue: verified checkers vs libxml2, expat.

Values are a quote, up to 4 tokens, and a quote (both quote styles). Tokens are the ordinary
characters `- < & ; % " '` and space, and the references `&amp; &lt; &#65; &#x41;`. Every
reference that can arise is either one of those (declared, legal) or malformed, so other
well-formedness rules (Entity Declared, Legal Character) never decide the outcome.

[10] is checked as `<r a=VALUE/>`; [9] as `<!DOCTYPE r [<!ENTITY e VALUE>]><r/>`, where the
entity is never referenced, so only its literal value matters. Valid parameter-entity
references cannot arise from these tokens, so WFC "PEs in Internal Subset" never applies.

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 formats/xml/oracle/spike/value_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import itertools, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
TOKENS = ["-", "<", "&", ";", "%", '"', "'", " ", "&amp;", "&lt;", "&#65;", "&#x41;"]
MAX_TOKENS = 4

def values():
    for n in range(MAX_TOKENS + 1):
        for toks in itertools.product(TOKENS, repeat=n):
            body = "".join(toks)
            for q in ('"', "'"):
                yield q + body + q

def rejected(image, docs, tool):
    script = f'cd /d && for f in *.xml; do o=$({tool} "$f" 2>&1) || {{ echo "$f"; continue; }}; case "$o" in *error*) echo "$f";; esac; done'
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-v", f"{docs}:/d:ro", image, "sh", "-c", script],
        check=True, capture_output=True, text=True).stdout
    return set(out.split())

def main():
    cases = [(kind, v) for v in values() for kind in ("att", "ent")]
    out = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "value_check"],
        cwd=ROOT, input="\n".join(f"{k} {v}" for k, v in cases) + "\n",
        check=True, capture_output=True, text=True).stdout.split()
    assert len(out) == len(cases)
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for i, (kind, v) in enumerate(cases):
            doc = f"<r a={v}/>" if kind == "att" else f"<!DOCTYPE r [<!ENTITY e {v}>]><r/>"
            (docs / f"v{i}.xml").write_text(doc)
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", docs, "xmllint --noout --nonet"),
            "expat": rejected("pruvo-oracle-expat", docs, "xmlwf"),
        }
    disagreements = []
    for i, (kind, v) in enumerate(cases):
        f = f"v{i}.xml"
        res = {"pruvo": out[i] == "1", **{k: f not in s for k, s in bad.items()}}
        if len(set(res.values())) > 1:
            disagreements.append((kind, v, res))
    accepted = sum(x == "1" for x in out)
    print(f"values: {len(cases)}  accepted by pruvo: {accepted}  disagreements: {len(disagreements)}")
    for kind, v, res in disagreements[:60]:
        print(kind, repr(v), " ".join(f"{k}={'accept' if b else 'reject'}" for k, b in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
