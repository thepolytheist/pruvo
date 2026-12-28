#!/usr/bin/env python3
"""Differential check of internal parameter entities (decision 0007): verified checkers vs
libxml2 and expat.

Each document has an internal subset built from a parameter-entity declaration, references
to parameter entities, and a declaration after them. It may carry `standalone='yes'`, and its
element is empty, references `e` in content, or references `e` in an attribute value. The
parameter entities cover the rows of decision 0007's table:
- a general entity declared inside a parameter entity;
- replacement text that is not whole declarations (PE Between Declarations): junk, a split
  declaration, a conditional section;
- a reference to itself (No Recursion), and a chain through another parameter entity;
- a parameter-entity reference or an illegal character reference inside an entity value in
  the replacement text;
- an external or undeclared parameter entity, which is not read (§5.1);
- a parameter entity declared inside another's replacement text;
- doubling chains, small enough for the default budget.

Pruvo's verdict is `formats/xml/oracle/examples/pe_check.rs`: [1] document, PEs in Internal Subset, the
step-1 and step-2 rules, then `check_expansion` with `DEFAULT_BUDGET` (the reading of the
internal subset with the budget, decision 0008; the step-3 constraints). The parsers read
parameter entities: libxml2 `xmllint` (by default; `--noent` turns an undeclared parameter
entity into a non-fatal error, not a well-formedness verdict), expat `xmlwf -p` (expat's default, which does
not read them, is ledger 0008's `CONFIG`). Neither loads anything over the network.

External entities are out of scope for v1. With `-p`, expat tries to load an external
parameter entity it reads and an external general entity referenced in content, and the
missing file makes it reject. So documents that declare an external entity (`SYSTEM`) are
set aside for expat, and only compared with libxml2, which loads nothing with `--nonet`.

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 formats/xml/oracle/spike/pe_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import collections, itertools, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
PES = [
    "",
    "<!ENTITY % p '<!ENTITY e \"x\">'>",
    "<!ENTITY % p '<!ENTITY e \"<b/>\">'>",
    "<!ENTITY % p '<!ENTITY e \"<b>\">'>",
    "<!ENTITY % p 'junk'>",
    "<!ENTITY % p '<!ENTITY e '>",
    "<!ENTITY % p '<![INCLUDE[<!ENTITY e \"x\">]]>'>",
    "<!ENTITY % p '&#37;p;'>",
    "<!ENTITY % q '<!ENTITY e \"x\">'><!ENTITY % p '&#37;q;'>",
    "<!ENTITY % p '<!ENTITY e \"&#37;q;\">'>",
    "<!ENTITY % p '<!ENTITY e \"&#38;#0;\">'>",
    "<!ENTITY % p '<!ENTITY % q \"<!ENTITY e &#39;x&#39;>\">'>",
    "<!ENTITY % p SYSTEM 'p.ent'>",
    "<!ENTITY % p '<!ENTITY e \"&#38;e;\">'>",
    "<!ENTITY % p '<!ENTITY e SYSTEM \"e.ent\">'>",
    "<!ENTITY % p '<!-- c --> <?pi?>'>",
]
REFS = ["", "%p;", "%p;%p;", "%u;", "%p;%q;", "%q;%p;"]
AFTER = ["", "<!ENTITY e '<b>'>", "<!ENTITY e 'y'>", "<!ATTLIST d a CDATA 'v'>"]
PROLOGS = ["", "<?xml version='1.0' standalone='yes'?>"]
BODIES = ["<d/>", "<d>&e;</d>", "<d a='&e;'/>"]

def chain(k):
    """`a{k}` includes `a{k-1}` twice: 2^k inclusions of `a0`."""
    s = "<!ENTITY % a0 '<!ENTITY e \"x\">'>"
    for i in range(1, k + 1):
        s += f"<!ENTITY % a{i} '&#37;a{i-1};&#37;a{i-1};'>"
    return s + f"%a{k};"

def cases():
    for pe, ref, after, prolog, body in itertools.product(PES, REFS, AFTER, PROLOGS, BODIES):
        sub = pe + ref + after
        yield (prolog + f"<!DOCTYPE d [{sub}]>" + body, sub)
    for k in range(1, 7):
        for body in BODIES:
            sub = chain(k)
            yield (f"<!DOCTYPE d [{sub}]>" + body, sub)

def rejected(image, docs, tool):
    script = f'cd /d && for f in *.xml; do o=$({tool} "$f" 2>&1) || {{ echo "$f"; continue; }}; case "$o" in *error*) echo "$f";; esac; done'
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-v", f"{docs}:/d:ro", image, "sh", "-c", script],
        check=True, capture_output=True, text=True).stdout
    return set(out.split())

def main():
    cases_ = sorted(set(cases()))
    esc = lambda s: s.replace("\t", "\\t").replace("\n", "\\n")
    out = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "pe_check"],
        cwd=ROOT, input="\n".join(esc(d) + "\t" + esc(x) for d, x in cases_) + "\n", check=True,
        capture_output=True, text=True).stdout.split()
    assert len(out) == len(cases_)
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for i, (d, _) in enumerate(cases_):
            (docs / f"d{i}.xml").write_text(d)
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", docs, "xmllint --noout --nonet"),
            "expat": rejected("pruvo-oracle-expat", docs, "xmlwf -p"),
        }
    disagreements = []
    for i, (d, _) in enumerate(cases_):
        f = f"d{i}.xml"
        res = {"pruvo": out[i] == "ok", **{k: f not in s for k, s in bad.items()}}
        if "SYSTEM" in d:
            del res["expat"]
        if len(set(res.values())) > 1:
            disagreements.append((d, out[i], res))
    verdicts = collections.Counter(out)
    print(f"documents: {len(cases_)}  pruvo verdicts: {dict(sorted(verdicts.items()))}  "
          f"set aside for expat (external entities): {sum('SYSTEM' in d for d, _ in cases_)}  "
          f"disagreements: {len(disagreements)}")
    shapes = collections.Counter((v, tuple(sorted(r.items()))) for _, v, r in disagreements)
    for (v, r), n in shapes.most_common():
        print(f"{n:5}  pruvo={v}  " + " ".join(f"{k}={'accept' if b else 'reject'}" for k, b in r if k != "pruvo"))
    seen = collections.Counter()
    for d, v, res in disagreements:
        key = (v, tuple(sorted(res.items())))
        seen[key] += 1
        if seen[key] > 6:
            continue
        print(repr(d), v, " ".join(f"{k}={'accept' if b else 'reject'}" for k, b in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
