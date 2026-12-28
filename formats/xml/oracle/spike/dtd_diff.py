#!/usr/bin/env python3
"""Differential check of [22] prolog, [28] doctypedecl, [28a] DeclSep, [28b] intSubset and
[29] markupdecl, with WFC PEs in Internal Subset: verified checkers vs libxml2 and expat.

Each document is a prolog followed by `<r/>`. Prologs combine an XML declaration, comments,
PIs and whitespace before and after a document type declaration, which has one of several
forms with and without an external ID and an internal subset. The internal subsets combine
every kind of markup declaration with `%` in the places where it is data (comments, PIs,
attribute defaults, system literals), parameter-entity references as `DeclSep`, references
inside entity values (WFC PEs in Internal Subset), and grammar errors.

Parameter-entity references as `DeclSep` name either an undeclared entity, which a
non-validating processor skips, or one whose replacement text is empty or a single valid
declaration: WFC PE Between Declarations and the rest of the entity layer are not specified
yet. The external subset is never read (out of scope for v1, and neither parser loads it by
default).

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 formats/xml/oracle/spike/dtd_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import itertools, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
SUBSETS = [
    "", " ", "<!ELEMENT r ANY>", "<!ELEMENT r (#PCDATA|a)*><!ATTLIST r a CDATA #IMPLIED>",
    "\n<!ENTITY a 'v'>\n<!NOTATION n SYSTEM 'u'>\n", "<!-- %p; --><?pi %p;?>",
    "<!ATTLIST r a CDATA '%p;'>", "<!ENTITY a SYSTEM '%p;'>", "<!ENTITY % e ''>%e;",
    "<!ENTITY % d '<!ELEMENT x ANY>'>%d;", "<!ENTITY % e ''> %e; <!ELEMENT r ANY>",
    "<!ENTITY a '&b;'>", "<!ENTITY a '&#60;'>", "<!ELEMENT r ANY><!ELEMENT a EMPTY>",
    "<!ENTITY a '%p;'>", "<!ENTITY % e ''><!ENTITY a '%e;'>", "<!ENTITY % a \"x%p;y\">",
    "<!ELEMENT r ANY><!ENTITY b 'w%p;'>",
    "x", "<!ELEMENT r>", "<!ELEMENT r ANY", "%p", "<!ENTITY a '%p'>", "]",
    "<!ELEMENT r ANY>>", "<![INCLUDE[<!ELEMENT r ANY>]]>", "<!ELEMENT r ANY>x",
]
DOCTYPES = ["<!DOCTYPE r [{}]>", "<!DOCTYPE r[{}]>", "<!DOCTYPE r [{}] >", "<!DOCTYPE r\n[{}]\n>",
            "<!DOCTYPE r SYSTEM 'r.dtd' [{}]>", "<!DOCTYPE r [{}]"]
PLAIN = ["<!DOCTYPE r>", "<!DOCTYPE r >", "<!DOCTYPE r SYSTEM 'r.dtd'>",
         "<!DOCTYPE r PUBLIC '-//x' 'r.dtd'>", "<!DOCTYPEr>", "<!DOCTYPE r SYSTEM>",
         "<!DOCTYPE r 'x'>", "<!doctype r>", None]
XMLDECLS = ["", "<?xml version='1.0'?>", "<?xml version='1.0'?>\n", " <?xml version='1.0'?>"]
MISC = ["", "\n", "<!-- c -->", "<?pi x?>", "<!-- c --> <?pi?>\n", "x", "<!-- -- -->"]

def cases():
    dts = [(d.format(s), s) for d in DOCTYPES for s in SUBSETS] + [(d, None) for d in PLAIN]
    for x, m1, (dt, sub), m2 in itertools.product(XMLDECLS, MISC, dts, MISC):
        if dt is None and m2:
            continue
        yield (x + m1 + (dt or "") + m2, sub)

def rejected(image, docs, tool):
    script = f'cd /d && for f in *.xml; do o=$({tool} "$f" 2>&1) || {{ echo "$f"; continue; }}; case "$o" in *error*) echo "$f";; esac; done'
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-v", f"{docs}:/d:ro", image, "sh", "-c", script],
        check=True, capture_output=True, text=True).stdout
    return set(out.split())

def main():
    cases_ = sorted(set(cases()), key=lambda c: (c[0], c[1] or ""))
    esc = lambda s: s.replace("\t", "\\t").replace("\n", "\\n")
    lines = [esc(c[0]) + "\t" + ("-" if c[1] is None else esc(c[1])) for c in cases_]
    out = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "prolog_check"],
        cwd=ROOT, input="\n".join(lines) + "\n", check=True, capture_output=True, text=True).stdout.split()
    assert len(out) == len(cases_)
    with tempfile.TemporaryDirectory() as tmp:
        docs = pathlib.Path(tmp)
        for i, c in enumerate(cases_):
            (docs / f"d{i}.xml").write_text(c[0] + "<r/>")
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", docs, "xmllint --noout --nonet"),
            "expat": rejected("pruvo-oracle-expat", docs, "xmlwf"),
        }
    disagreements = []
    for i, c in enumerate(cases_):
        f = f"d{i}.xml"
        res = {"pruvo": out[i] == "1", **{k: f not in s for k, s in bad.items()}}
        if len(set(res.values())) > 1:
            disagreements.append((c[0], res))
    print(f"prologs: {len(cases_)}  accepted by pruvo: {sum(x == '1' for x in out)}  "
          f"disagreements: {len(disagreements)}")
    for c, res in disagreements[:60]:
        print(repr(c), " ".join(f"{k}={'accept' if b else 'reject'}" for k, b in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
