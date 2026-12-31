#!/usr/bin/env python3
"""Write a format's Bricsen manifest, `block.yaml` (https://github.com/bricsen/bricsen), from its claims file.

Usage: scripts/block.py FORMAT VERSION COMMIT DIGEST

DIGEST is the SHA-256 of the release archive, in hex. `scripts/release.py` calls this for a release. The manifest
names the commit and the archive it is about, so it can be in neither.

Every claim, limit and condition comes from `formats/FORMAT/claims.json`. What a registry needs beside them (what the
block is for, ids of the conditions, what each test ran on) is in `formats/FORMAT/bricsen.json`.
"""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = "https://github.com/thepolytheist/pruvo"
# From the ids of `trusted_base` to Bricsen's spec/trusted-terms.yaml.
TRUSTED = {
    "verus": "verus-z3",
    "rustc": "rustc",
    "vstd": "vstd",
    "spec": "specification",
    "shared-spec": "specification",
    "views": "result-mapping",
    "statements": "formal-statements",
    "step-count": "loop-step-counts",
    "memory": "allocator",
    "size-gate": "unproven-wrapper",
}
KINDS = {
    "memory-safety": "safety",
    "no-panics": "safety",
    "termination": "safety",
    "input-checked": "safety",
    "bounded-work": "resource",
}


def ident(text):
    return text.replace(".", "-")


def yaml(value, indent=0):
    """`value` as YAML's block style, with every string quoted as JSON does, which YAML reads the same way."""
    pad = "  " * indent
    if isinstance(value, dict) and value:
        out = ""
        for k, v in value.items():
            out += f"{pad}{k}:" + (f"\n{yaml(v, indent + 1)}" if isinstance(v, (dict, list)) and v else f" {yaml(v)}\n")
        return out
    if isinstance(value, list) and value:
        out = ""
        for v in value:
            if isinstance(v, (dict, list)) and v:
                out += f"{pad}- {yaml(v, indent + 1).lstrip()}"
            else:
                out += f"{pad}- {yaml(v)}\n"
        return out
    return json.dumps(value, ensure_ascii=False)


def proof(claims, claim):
    tools = claims["toolchain"]
    out = {
        "tool": f"verus {tools['verus']}",
        "libraries": [f"z3 {tools['z3']}", f"vstd {tools['vstd_commit']}", f"rust {tools['rust']}"],
        "platform": claims["reproduce"]["platform"],
        "reproduce": [s["run"] for s in claims["reproduce"]["steps"]],
    }
    if "formal" in claim:
        out["statements"] = sorted({f["file"] for f in claim["formal"]})
    if "checked_by" in claim:
        out["checked_by"] = claim["checked_by"]
    return out


def conditions(functions, ids):
    """What a caller of any of `functions` must make sure of. A claim about several holds under all of them."""
    texts = {p["text"]: p["enforced"] for f in functions for p in f["preconditions"]}
    return [{"id": ids[text], "text": text, "enforced": enforced} for text, enforced in texts.items()]


def manifest(name, version, commit, digest, claims, extra):
    functions = {f["id"]: f for f in claims["interfaces"]}
    condition_ids = {text: i for i, text in extra["conditions"].items()}
    standards = [s["name"] for s in claims["standards"]]
    review = claims["spec_review"]
    out, proofs = [], []
    for c in claims["claims"]:
        about = [functions[i] for i in c["interfaces"]]
        claim = {
            "id": ident(c["id"]),
            "subjects": [f["path"] for f in about],
            "kind": KINDS.get(c["property"], "functional"),
            # Here a condition is a duty of the caller, so what limits a claim otherwise goes into its statement.
            "statement": " ".join([c["statement"], *c["conditions"]]),
            "evidence": c["assurance"],
        }
        if c["assurance"] == "proven":
            this = proof(claims, c)
            same = next((i for i, p in proofs if p == this), None)
            claim["proof"] = {"same_as": same} if same else this
            if not same:
                proofs.append((claim["id"], this))
        if about and (needs := conditions(about, condition_ids)):
            claim["conditions"] = needs
        claim["trusted"] = list(dict.fromkeys(TRUSTED[t] for t in c["trusts"]))
        if "spec" in c["trusts"]:
            claim["review"] = {
                "spec_review": {
                    "status": review["maintainer"],
                    "independent": review["independent"],
                    "by": ["maintainer"],
                    "note": review["text"],
                }
            }
            claim["refs"] = standards
        out.append(claim)
    evidence = {e["id"]: e for e in claims["evidence"]}
    for e in extra["evidence"]:
        out.append(
            {
                "id": ident(e["id"]),
                "subjects": e["subjects"],
                "kind": "compatibility",
                "statement": e.get("statement", evidence[e["id"]]["text"]),
                "evidence": e["level"],
                "trusted": ["test-harness"],
                "refs": [*standards, *evidence[e["id"]]["files"]],
            }
        )
    file = f"pruvo-{name}-{version}"
    release = f"{REPO}/releases/download/{name}-v{version}"
    parser = next(p for p in claims["packages"] if p["role"] == "parser")
    return {
        "schema": "bricsen/manifest/v0",
        "block": {
            "name": f"pruvo-{name}",
            "version": version,
            "maturity": claims["maturity"],
            "kind": "library",
            "summary": extra["summary"],
            "solves": extra["solves"],
            "capabilities": extra["capabilities"],
            "used_for": extra["used_for"],
            "languages": ["rust"],
            "interfaces": [
                {"type": "rust-crate", "name": n} for n in dict.fromkeys(f["crate"] for f in claims["interfaces"])
            ],
            "deployment": {"targets": ["container", "microvm"], "requires": []},
        },
        "source": {"repo": REPO, "commit": commit, "path": parser["path"]},
        "artifacts": [
            {"type": "archive", "url": f"{release}/{file}.tar.gz", "digest": f"sha256:{digest}"},
            {"type": "git", "repo": REPO, "commit": commit},
        ],
        "claims": out,
        "limitations": [{**x, "id": ident(x["id"])} for x in claims["limits"]],
        "pins_ref": "PINS.md",
        "x-pruvo-claims": f"{release}/{file}.claims.json",
    }


def write(name, version, commit, digest, claims, extra):
    head = "# Written by scripts/block.py from Pruvo's claims file. The exact Verus statements are in x-pruvo-claims.\n"
    return head + yaml(manifest(name, version, commit, digest, claims, extra))


def main(name, version, commit, digest):
    read = lambda file: json.loads((ROOT / "formats" / name / file).read_text(encoding="utf-8"))
    print(write(name, version, commit, digest, read("claims.json"), read("bricsen.json")), end="")


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    main(*sys.argv[1:])
