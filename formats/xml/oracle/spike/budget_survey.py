#!/usr/bin/env python3
"""Survey of the W3C suite's expansion measures, to choose the default budget (decision 0006).

Reads the XML 1.0 test catalogs (not the XML 1.1 ones) of the pinned suite in `formats/xml/oracle/xmlts/`
(`scripts/fetch-xmlts.sh`), runs every test the suite expects to be well-formed (`valid` and
`invalid`: validity is out of scope) through `formats/xml/oracle/examples/expansion_measures.rs`, and prints
the largest depth, count and size, the documents that reach them, the outcomes the spec
gives, and the documents within budget but over `DEFAULT_BUDGET` (there must be none). The
three Japanese translations of the Recommendation (`pr-xml-*`, over 200 KB) are too large for
the checker's quadratic tables; their measures, estimated by a plain script, are depth 2,
1,182 expansions and 4,634 characters. No Docker needed.

Usage: python3 formats/xml/oracle/spike/budget_survey.py
"""
import pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
XMLTS = ROOT / "formats" / "xml" / "oracle" / "xmlts"
CATALOGS = ["sun/sun-valid.xml", "sun/sun-invalid.xml", "xmltest/xmltest.xml",
            "japanese/japanese.xml", "oasis/oasis.xml", "ibm/ibm_oasis_invalid.xml",
            "ibm/ibm_oasis_valid.xml", "eduni/errata-2e/errata2e.xml",
            "eduni/errata-3e/errata3e.xml", "eduni/errata-4e/errata4e.xml",
            "eduni/namespaces/1.0/rmt-ns10.xml"]

def tests():
    for cat in CATALOGS:
        p = XMLTS / cat
        if not p.exists():
            continue
        text = p.read_text(encoding="utf-8", errors="replace")
        for m in re.finditer(r"<TEST\b([^>]*)>", text, re.S):
            attrs = dict(re.findall(r'(\w+)\s*=\s*"([^"]*)"', m.group(1)))
            if attrs.get("TYPE") not in ("valid", "invalid"):
                continue
            if "1.1" in attrs.get("VERSION", "") or "1.1" in attrs.get("RECOMMENDATION", ""):
                continue
            yield attrs.get("ID", "?"), str((p.parent / attrs["URI"]).resolve())

def main():
    cases = list(tests())
    out = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "expansion_measures"],
        cwd=ROOT, input="\n".join(p for _, p in cases) + "\n", check=True, capture_output=True,
        text=True).stdout.splitlines()
    assert len(out) == len(cases), (len(out), len(cases))
    outcomes, best, over_default = {}, [(0, None), (0, None), (0, None)], []
    for (tid, _), line in zip(cases, out):
        _, outcome, *ms, dflt = line.split("\t")
        outcomes.setdefault(outcome, []).append(tid)
        if outcome == "within" and dflt != "within":
            over_default.append(tid)
        if outcome == "within":
            for k, v in enumerate(ms):
                if int(v) > best[k][0]:
                    best[k] = (int(v), tid)
    print(f"tests expected well-formed (XML 1.0): {len(cases)}")
    for o, ids in sorted(outcomes.items(), key=lambda kv: -len(kv[1])):
        print(f"  {o}: {len(ids)}" + ("" if o == "within" else "  " + " ".join(ids[:12])))
    for name, (v, tid) in zip(["depth", "count", "size"], best):
        print(f"largest {name}: {v} ({tid})")
    print(f"within budget but over DEFAULT_BUDGET: {len(over_default)} {' '.join(over_default)}")
    return 1 if over_default else 0

if __name__ == "__main__":
    sys.exit(main())
