#!/usr/bin/env python3
"""Differential check of entity references in attribute-list default values (decision 0009):
verified checkers vs libxml2 and expat.

Each document has an internal subset built from:
- a declaration of `e` and one of `f`, which `e` may reference;
- an attribute-list declaration whose default values reference `e` or `u`, or hold a
  character reference;
- an order:
  - the declarations before the `AttlistDecl`;
  - after it;
  - after an unread parameter-entity reference (§5.1);
  - with the `AttlistDecl` inside a parameter entity.

It may carry `standalone='yes'` and an external subset. The rows of decision 0009's table are
among them:
- No `<` (direct and indirect);
- No External Entity References;
- Parsed Entity;
- No Recursion;
- `AttValue` text;
- Legal Character;
- Entity Declared (declared after, never, or after `%u;`);
- the first binding declaration;
- defaults of element types the document does not use.

Pruvo's verdict is `formats/xml/oracle/examples/pe_check.rs`: [1] document, PEs in Internal Subset, the
step-1 and step-2 rules, then `check_expansion` with `DEFAULT_BUDGET` (the step-3 constraints,
over default values too since ledger 0021; the budget, which counts them since ledger 0022).
libxml2 runs `xmllint --noout --nonet`. expat runs `xmlwf -p`, which reads parameter entities
(its default is ledger 0008's `CONFIG`).

External entities are out of scope for v1. With `-p`, expat tries to load the external subset
and external entities, and the missing file makes it reject. So documents with `SYSTEM` are
set aside for expat, as in `pe_diff.py`.

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 formats/xml/oracle/spike/default_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import collections, itertools, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
ES = [
    "",
    "<!ENTITY e 'x'>",
    "<!ENTITY e '&#60;'>",
    "<!ENTITY e '&#38;#60;'>",
    "<!ENTITY e 'a&#38;b'>",
    "<!ENTITY e '&e;'>",
    "<!ENTITY e '&f;'>",
    "<!ENTITY e '<b/>'>",
    "<!ENTITY e 'x'><!ENTITY e '&#60;'>",
    "<!ENTITY e '&#60;'><!ENTITY e 'x'>",
    "<!ENTITY e SYSTEM 'e.ent'>",
    "<!NOTATION n SYSTEM 'n'><!ENTITY e SYSTEM 'e.ent' NDATA n>",
]
FS = ["", "<!ENTITY f 'y'>", "<!ENTITY f '&#60;'>"]
ATTS = [
    "<!ATTLIST d a CDATA '&e;'>",
    "<!ATTLIST x a CDATA '&e;'>",
    "<!ATTLIST d a CDATA #FIXED '&e;'>",
    "<!ATTLIST d b CDATA 'y' a CDATA '&e;'>",
    "<!ATTLIST d a CDATA '&u;'>",
    "<!ATTLIST d a CDATA '&#0;'>",
    "<!ATTLIST d a CDATA '&#60;&lt;'>",
]
PROLOGS = ["", "<?xml version='1.0' standalone='yes'?>"]
EXTS = ["", " SYSTEM 'x.dtd'"]

def in_pe(decl):
    """The declaration as the replacement text of a parameter entity, read in its place."""
    return "<!ENTITY % p \"" + decl.replace("&", "&#38;") + "\">%p;"

def orders(e, f, att):
    yield "before", e + f + att
    yield "after", att + e + f
    yield "cutoff", "%u;" + e + f + att
    yield "pe", e + f + in_pe(att)

def cases():
    for e, f, att, prolog, ext in itertools.product(ES, FS, ATTS, PROLOGS, EXTS):
        for order, sub in orders(e, f, att):
            yield (prolog + f"<!DOCTYPE d{ext} [{sub}]><d/>", sub, order)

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
        cwd=ROOT, input="\n".join(esc(d) + "\t" + esc(x) for d, x, _ in cases_) + "\n", check=True,
        capture_output=True, text=True).stdout.split()
    assert len(out) == len(cases_)
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for i, (d, _, _) in enumerate(cases_):
            (docs / f"d{i}.xml").write_text(d)
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", docs, "xmllint --noout --nonet"),
            "expat": rejected("pruvo-oracle-expat", docs, "xmlwf -p"),
        }
    disagreements = []
    for i, (d, _, order) in enumerate(cases_):
        f = f"d{i}.xml"
        res = {"pruvo": out[i] == "ok", **{k: f not in s for k, s in bad.items()}}
        if "SYSTEM" in d:
            del res["expat"]
        if len(set(res.values())) > 1:
            disagreements.append((d, out[i], res, order))
    verdicts = collections.Counter(out)
    print(f"documents: {len(cases_)}  pruvo verdicts: {dict(sorted(verdicts.items()))}  "
          f"set aside for expat (external entities): {sum('SYSTEM' in d for d, _, _ in cases_)}  "
          f"disagreements: {len(disagreements)}")
    # Each shape by the order of the declarations: before, after, after `%u;` (cutoff), or the
    # `AttlistDecl` inside a parameter entity (pe).
    shapes = collections.Counter((v, tuple(sorted(r.items())), o) for _, v, r, o in disagreements)
    for (v, r, o), n in shapes.most_common():
        print(f"{n:5}  {o:7} pruvo={v}  " + " ".join(f"{k}={'accept' if b else 'reject'}" for k, b in r if k != "pruvo"))
    seen = collections.Counter()
    for d, v, res, _ in disagreements:
        key = (v, tuple(sorted(res.items())))
        seen[key] += 1
        if seen[key] > 6:
            continue
        print(repr(d), v, " ".join(f"{k}={'accept' if b else 'reject'}" for k, b in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
