#!/usr/bin/env python3
"""Differential run of the spec against libxml2, expat and Xerces-C, by verdict and canonical form
(plan §5.2, step 1; decision 0013).

Each reference parser runs its `pruvo-canon` program (`formats/xml/oracle/docker/<lib>/canon.c` or
`canon.cpp`) in its pinned image, with no network. All share one contract: one document per line
in, as hexadecimal bytes; one line out, `ok<TAB><canonical form as hexadecimal UTF-8>` or
`reject<TAB><message>`. The spec is `formats/xml/oracle/examples/suite_check.rs` (`document_result`, then
`canonical_x`), given the document's bytes as they are (`bytes_result`, decision 0014).

For each document the four results are compared. They agree when all reject, or all accept with
the same canonical form. Responses are split on LF only. Otherwise the document is a disagreement, grouped by its pattern: which
tools rejected, and which accepted forms are equal. A document the spec does not support (`U`,
decision 0031) or whose expansion is over its budget (`L`) has no verdict from the spec: it is
listed apart, neither an agreement nor a disagreement. Reasons for rejecting are not compared (the
spec names a rule ID, the others a message).

Documents: the W3C suite's tests in scope (`xmlts_run.py`'s rules) by default, or the files and
directories given on the command line.
Usage: python3 formats/xml/oracle/spike/canon_diff.py [--list] [PATH ...]
"""
import collections, pathlib, subprocess, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import xmlts_run as xr  # noqa: E402

ROOT = xr.ROOT
LIBS = ["libxml2", "expat", "xerces-c"]


def run_ref(lib, docs):
    """`lib`'s results for `docs` (bytes): ("ok", form) or ("reject", message) each."""
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-i", f"pruvo-oracle-{lib}", "pruvo-canon"],
        input="".join(d.hex() + "\n" for d in docs), check=True, capture_output=True,
        text=True).stdout.split("\n")[:-1]
    assert len(out) == len(docs), f"{lib}: {len(out)} answers for {len(docs)} documents"
    res = []
    for line in out:
        v, _, x = line.partition("\t")
        res.append(("ok", bytes.fromhex(x).decode("utf-8")) if v == "ok" else ("reject", x))
    return res


def run_spec(docs):
    """The spec's results for `docs` (bytes), through `suite_check`."""
    out = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-xml-oracle", "--example", "suite_check"],
        cwd=ROOT, input="".join(d.hex() + "\n" for d in docs), check=True,
        capture_output=True, text=True).stdout.split("\n")[:-1]
    assert len(out) == len(docs)
    res = [None] * len(docs)
    for k, line in enumerate(out):
        v, _, form = line.partition("\t")
        if v == "ok":
            res[k] = ("ok", "".join(chr(int(h, 16)) for h in form.split()))
        elif v == "limit":
            res[k] = ("limit", v)  # over the expansion budget: no verdict, never an agreement
        elif v == "unsupported":
            res[k] = ("unsupported", form)  # v1 does not read it (decision 0031): no verdict
        else:
            res[k] = ("reject", v)
    return res


def pattern(results):
    """The shape of a disagreement: `R` for a rejection, and a letter per distinct accepted form."""
    forms, shape = {}, []
    for v, x in results:
        if v == "limit":
            shape.append("L")
        elif v == "unsupported":
            shape.append("U")
        elif v == "reject":
            shape.append("R")
        else:
            shape.append(forms.setdefault(x, "ABCD"[len(forms)]))
    return " ".join(shape)


def corpus(paths):
    """(name, bytes) for each document: the given files, or the W3C suite's tests in scope. A
    document in an encoding out of scope (other than UTF-8 and UTF-16) is left out, as
    `xmlts_run.py` leaves it out."""
    def docs():
        if paths:
            for p in paths:
                p = pathlib.Path(p)
                if not p.is_dir():
                    yield str(p), p.read_bytes()  # a file named on the command line
                    continue
                root = p.resolve()
                for f in sorted(p.rglob("*")):
                    # Inside the directory given: a symbolic link out of it is skipped.
                    if f.is_file() and root in f.resolve().parents:
                        yield str(f), f.read_bytes()
            return
        for t, base in xr.catalogs():
            if not xr.out_of_scope(t):
                yield t.get("ID"), xr.inside(base / t.get("URI")).read_bytes()
    yield from docs()


def main():
    args = [a for a in sys.argv[1:] if a != "--list"]
    listing = "--list" in sys.argv
    found = list(corpus(args))
    if not found:
        print("documents: 0 (none in scope)")
        return 0
    names, docs = zip(*found)
    results = [run_spec(docs)] + [run_ref(lib, docs) for lib in LIBS]
    groups = collections.defaultdict(list)
    agree = none = 0
    for k, name in enumerate(names):
        row = [r[k] for r in results]
        if row[0][0] in ("limit", "unsupported"):
            none += 1
            groups[pattern(row)].append((name, row))
        elif all(v == "reject" for v, _ in row) or len({(v, x) for v, x in row}) == 1:
            agree += 1
        else:
            groups[pattern(row)].append((name, row))
    print(f"documents: {len(names)}  agree: {agree}  disagree: {len(names) - agree - none}  "
          f"no verdict from the spec: {none}")
    print("pattern: spec libxml2 expat xerces-c (R = reject; L = over the spec's expansion budget; U = unsupported by the spec; equal letters = equal forms)")
    for pat, rows in sorted(groups.items(), key=lambda g: -len(g[1])):
        print(f"\n{pat}: {len(rows)}")
        for name, row in (rows if listing else rows[:5]):
            print(f"  {name}")
            forms = [x for v, x in row if v == "ok"]
            # Where the accepted forms first differ, so long forms show what matters.
            at = 0
            if len(set(forms)) > 1:
                at = min(next((k for k, (a, b) in enumerate(zip(f, forms[0])) if a != b),
                              min(len(f), len(forms[0]))) for f in forms)
            for tool, (v, x) in zip(["spec"] + LIBS, row):
                shown = x if v in ("reject", "unsupported") else f"at {at}: " + repr(x[max(0, at - 30):at + 50])
                print(f"    {tool:9} {v:11} {shown}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
