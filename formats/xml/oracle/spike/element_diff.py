#!/usr/bin/env python3
"""Differential check of [45]-[51] element type declarations: verified checker vs libxml2
and expat.

Content models are recursive, so three sources of candidates are combined: every string of
up to five tokens from `a ( ) | , * ? +` and a space; random valid content models up to
depth 4 (fixed seed), each also with one token deleted or duplicated; and hand-written
`Mixed`, `EMPTY` and `ANY` variants. Each is checked as `<!DOCTYPE r [<!ELEMENT e MODEL>]><r/>`,
and a few header and ending variants as written. Element `e` never occurs, so no content
model is ever applied. Nothing follows the `>`, which the internal subset would accept as
whitespace.

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 formats/xml/oracle/spike/element_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import itertools, pathlib, random, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
TOKENS = ["a", "(", ")", "|", ",", "*", "?", "+", " "]
MIXED = ["(#PCDATA)", "( #PCDATA )", "(#PCDATA)*", "(#PCDATA|a)*", "(#PCDATA | a | b )*",
         "(#PCDATA|a)", "(#PCDATA)+", "(#PCDATA)?", "(#PCDATA,a)*", "(a|#PCDATA)*",
         "(#PCDATA|a) *", "(#PCDATA|a|a)*", "(#PCDATA|)*", "(#pcdata)", "( #PCDATA|a )*",
         "(#PCDATA|(a))*", "(#PCDATA|a*)*"]
OTHER = ["EMPTY", "ANY", "empty", "Any", "EMPTY*", "(EMPTY)", "ANY ANY", ""]
HEADERS = ["<!ELEMENT e EMPTY>", "<!ELEMENT e EMPTY >", "<!ELEMENT\ne\tEMPTY\n>",
           "<!ELEMENTe EMPTY>", "<!ELEMENT eEMPTY>", "<!ELEMENT e EMPTY", "<!ELEMENT 1e EMPTY>",
           "<!ELEMENT e(a)>", "<!ELEMENT e (a)>", "<!element e EMPTY>", "<!ELEMENT e EMPTY>>",
           "<!ELEMENT a:b (c)>", "<!ELEMENT  e  (a)  >"]

def cp(rng, depth):
    if depth == 0 or rng.random() < 0.4:
        base = rng.choice(["a", "b", "c1", "a.b"])
    else:
        n = rng.randint(1, 3)
        sep = "|" if n > 1 and rng.random() < 0.5 else ","
        sp = lambda: rng.choice(["", "", " ", "\n"])
        base = "(" + sp() + (sp() + sep + sp()).join(cp(rng, depth - 1) for _ in range(n)) + sp() + ")"
    return base + rng.choice(["", "", "?", "*", "+"])

def models():
    for n in range(1, 6):
        for toks in itertools.product(TOKENS, repeat=n):
            yield "".join(toks)
    rng = random.Random(20261129)
    for _ in range(1500):
        m = cp(rng, 4)
        if not m.startswith("("):
            m = "(" + m + ")"
        yield m
        i = rng.randrange(len(m))
        yield m[:i] + m[i + 1:]
        yield m[:i] + m[i] + m[i:]
    yield from MIXED
    yield from OTHER

def decls():
    for m in models():
        yield f"<!ELEMENT e {m}>"
    yield from HEADERS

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
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "element_check"],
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
