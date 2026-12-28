#!/usr/bin/env python3
"""Decide what a pull request's Verus jobs verify, and split the XML parser's proofs between them.

Usage:
  scripts/verus_ci.py plan CHANGED         the crates a change can affect, as GitHub job outputs
  scripts/verus_ci.py package              the XML parser's package name
  scripts/verus_ci.py shard I N            Verus's arguments for shard I (from 0) of N
  scripts/verus_ci.py check REPORT         that the shards cover the modules Verus saw

Pushes to main do not use this: they verify the whole workspace in one run. On a pull request:

- CHANGED is `git diff -z --no-renames --name-only` against the base. A crate is verified if a file
  of it changed, Markdown aside, or if it depends, directly or not, on a crate that is verified. A
  change to anything shared (`SHARED`) verifies every crate. So a crate is left out only when
  nothing Verus reads for it has changed since the base.
- The XML parser is most of the work, so it is split by module. Verus gives each module (and each
  `spinoff_prover` function) a solver of its own whichever modules it is asked for, and makes its
  checks of the whole crate in every shard, so a shard's proofs are the ones of a whole run.
- The modules are read from the parser's lib.rs. `WEIGHTS` only balances the shards: a module that
  is not in it is still verified. `check` compares them with the modules in Verus's own JSON
  report, which names every module of the crate even when only some are verified.
"""

import json
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PARSER = "formats/xml/parser"

# Files outside the crates that decide how, or with what, every crate is verified.
SHARED = re.compile(
    r"Cargo\.toml|Cargo\.lock|(.*/)?\.cargo/.*|(.*/)?rust-toolchain(\.toml)?"
    r"|scripts/install-verus\.sh|scripts/verus_ci\.py|\.github/workflows/ci\.yml"
)

# Seconds of verification of the slowest modules, measured with `--time-expanded` on 2026-12-28.
# Refresh them when the shards' times drift apart.
WEIGHTS = {
    "bindstack": 432, "gerts": 231, "readbm": 127, "anorm": 123, "bind": 109, "attnames": 76,
    "xresult": 70, "wcost": 56, "dents": 52, "dvtab": 48, "pref": 47, "attdefs": 42, "pwalk": 41,
    "pcomp": 37, "tlimits": 35, "rtchecks": 35, "nstree": 34, "nametrace": 32, "oosbtab": 32,
    "cascade": 31, "ptstage": 30, "entdecl": 30, "dntab": 28, "oosb": 27, "document": 26,
    "badnames": 26, "dfltall": 25, "uniqueatt": 24, "nsoos": 24, "element": 22, "entwalk": 22,
    "tags": 21, "nsdtd": 20, "xoutcome": 20, "firstdef": 20, "entexempt": 19, "rgraph": 18,
    "oosbwalk": 18, "xcost": 17, "dfltchecks": 15, "ptag": 15, "nsatt": 15, "nsuniq": 15,
    "measures": 15, "nodtd": 14, "atts": 13, "gebinds": 13, "docresult": 13, "dwalk": 13,
    "dfltmeas": 13, "sizes": 12, "dtree": 12, "dfltdecl": 11, "nswork": 11, "declchecks": 10,
}
DEFAULT_WEIGHT = 4


def fail(message):
    sys.exit(f"verus_ci: {message}")


def toml(path):
    return tomllib.loads((ROOT / path).read_text(encoding="utf-8"))


def crates():
    """The workspace's members by directory: package name, whether Verus verifies it, and the
    directories of the members it depends on."""
    workspace = toml("Cargo.toml")["workspace"]
    manifests = {d: toml(f"{d}/Cargo.toml") for d in workspace["members"]}
    by_name = {m["package"]["name"]: d for d, m in manifests.items()}
    shared = workspace.get("dependencies", {})
    out = {}
    for directory, manifest in manifests.items():
        deps = set()
        for table in [manifest, *manifest.get("target", {}).values()]:
            for kind in ("dependencies", "dev-dependencies", "build-dependencies"):
                for key, spec in table.get(kind, {}).items():
                    spec = spec if isinstance(spec, dict) else {}
                    if spec.get("workspace"):
                        spec = shared[key] if isinstance(shared[key], dict) else {}
                    name = spec.get("package", key)
                    if name in by_name:
                        deps.add(by_name[name])
                    elif "path" in spec:
                        fail(f"{directory} depends on {name}, which is not in the workspace")
        verus = manifest["package"].get("metadata", {}).get("verus", {})
        out[directory] = (manifest["package"]["name"], verus.get("verify", False), deps)
    if PARSER not in out:
        fail(f"{PARSER} is not in the workspace")
    return out


def affected(changed, members):
    if any(SHARED.fullmatch(f) for f in changed):
        return set(members)
    hit = set()
    for f in changed:
        if not f.endswith(".md"):
            # The innermost crate that holds the file, if one does.
            hit.add(max((d for d in members if f.startswith(d + "/")), key=len, default=None))
    hit.discard(None)
    while True:
        more = {d for d, (_, _, deps) in members.items() if deps & hit} - hit
        if not more:
            return hit
        hit |= more


def plan(changed_file):
    changed = [f for f in Path(changed_file).read_bytes().decode("utf-8", "replace").split("\0") if f]
    members = crates()
    hit = {d for d in affected(changed, members) if members[d][1]}
    print("verus_crates=" + " ".join(f"-p {members[d][0]}" for d in sorted(hit - {PARSER})))
    print(f"verus_xml_parser={'true' if PARSER in hit else 'false'}")


def modules():
    text = (ROOT / PARSER / "src/lib.rs").read_text(encoding="utf-8")
    names = re.findall(r"^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+(\w+)\s*[;{]", text, re.M)
    if not names or len(set(names)) != len(names):
        fail("could not read the modules of the XML parser's lib.rs")
    return names


def shard(index, count):
    if not 0 <= index < count:
        fail(f"no shard {index} of {count}")
    bins = [[0, []] for _ in range(count)]
    # Heaviest first, each to the lightest shard so far; ties by name, so every job agrees.
    for name in sorted(modules(), key=lambda m: (-WEIGHTS.get(m, DEFAULT_WEIGHT), m)):
        lightest = min(bins, key=lambda b: b[0])
        lightest[0] += WEIGHTS.get(name, DEFAULT_WEIGHT)
        lightest[1].append(name)
    # `--verify-module` takes a module with those nested in it.
    print(" ".join(f"--verify-module {m}" for m in bins[index][1]))


def check(report):
    text = Path(report).read_text(encoding="utf-8")
    start = text.find("{")
    if start < 0:
        fail("Verus wrote no report")
    data = json.JSONDecoder().raw_decode(text[start:])[0]
    results = data["verification-results"]
    crate = toml(f"{PARSER}/Cargo.toml")["package"]["name"].replace("-", "_")
    paths = [p.split("::") for p in data["func-details"]]
    seen = {p[1] for p in paths if p[0] == crate and len(p) > 2}
    planned = set(modules())
    # Verus refuses `--verify-root` while the root module is empty, so no shard asks for it.
    root = sorted(p[1] for p in paths if p[0] == crate and len(p) == 2)
    if root:
        fail(f"no shard verifies the crate's root module, which has {', '.join(root)}")
    if not seen & planned:
        fail("Verus's report names none of the parser's modules")
    if seen - planned:
        fail(f"no shard verifies {', '.join(sorted(seen - planned))}")
    if results["encountered-error"] or results["encountered-vir-error"] or results["errors"]:
        fail(f"Verus reported errors: {results}")
    if not results["verified"]:
        fail("this shard verified nothing")
    print(f"{results['verified']} verified, 0 errors; the shards cover all {len(seen)} modules Verus saw")


def main(argv):
    match argv:
        case ["plan", changed]:
            plan(changed)
        case ["package"]:
            print(toml(f"{PARSER}/Cargo.toml")["package"]["name"])
        case ["shard", index, count]:
            shard(int(index), int(count))
        case ["check", report]:
            check(report)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
