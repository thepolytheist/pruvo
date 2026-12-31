#!/usr/bin/env python3
"""Keep each format's claims file (`formats/<format>/claims.json`) in step with the code.

Usage:
  scripts/claims.py check [FORMAT...]   fail if a claims file is malformed or behind the code
  scripts/claims.py write [FORMAT...]   refill the fields that come from the code

A claims file says for programs what the format's records say for people: what is proven of which
function, under which conditions, what is trusted, and what is not covered. Its shape is
`docs/claims.schema.json`, and decision 0034 gives the reasons.

People write the prose. This script fills the fields that repeat the code, word for word: an
interface's `signature`, a claim's `formal` statements, and the versions in `toolchain`. `check`
fails when one of them differs, so a changed theorem shows up beside its prose, which a reviewer must
then read again. It also checks that

- every statement a claim names is in the `ensures` of the function or lemma that is said to prove it,
  directly or through the statements it is made of;
- every interface, trusted part and file that is named exists, and some claim trusts each trusted part.

It cannot check that the prose says what the statement says. A person does that.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCHEMA = "docs/claims.schema.json"
TYPES = {"object": dict, "array": list, "string": str, "integer": int, "boolean": bool, "null": type(None)}


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def valid(value, schema, defs, where):
    """The errors of `value` against the part of JSON Schema that `SCHEMA` uses."""
    if "$ref" in schema:
        return valid(value, defs[schema["$ref"].removeprefix("#/$defs/")], defs, where)
    out = []
    kind = schema.get("type")
    kinds = kind if isinstance(kind, list) else [kind]
    if kind and not any(isinstance(value, TYPES[k]) and (k == "boolean") == isinstance(value, bool) for k in kinds):
        return [f"{where}: not of type {kind}"]
    if "const" in schema and value != schema["const"]:
        out.append(f"{where}: must be {schema['const']!r}")
    if "enum" in schema and value not in schema["enum"]:
        out.append(f"{where}: {value!r} is not one of {schema['enum']}")
    if isinstance(value, str):
        if len(value) < schema.get("minLength", 0):
            out.append(f"{where}: empty")
        if "pattern" in schema and not re.search(schema["pattern"], value):
            out.append(f"{where}: {value!r} does not match {schema['pattern']}")
    if isinstance(value, list):
        if len(value) < schema.get("minItems", 0):
            out.append(f"{where}: too few items")
        for i, item in enumerate(value):
            out += valid(item, schema.get("items", {}), defs, f"{where}[{i}]")
    if isinstance(value, dict):
        known = schema.get("properties", {})
        out += [f"{where}: {k} is missing" for k in schema.get("required", []) if k not in value]
        for k, item in value.items():
            rest = schema.get("additionalProperties", {})
            if k in known:
                out += valid(item, known[k], defs, f"{where}.{k}")
            elif rest is False:
                out.append(f"{where}: {k} is not a known field")
            else:
                out += valid(item, rest, defs, f"{where}.{k}")
    return out


class Missing(Exception):
    pass


def item(path, name):
    """The source of one item: a `spec fn` or a `const` whole, any other function up to its body."""
    text = read(path)
    found = list(re.finditer(rf"^(?:pub )?(?:open |closed )?(?:spec |proof )?(?:fn|const) {re.escape(name)}\b", text, re.M))
    if len(found) != 1:
        raise Missing(f"{path} has {len(found)} items named {name}, not one")
    start, head = found[0].start(), found[0][0]
    if " const " in f" {head}":
        return text[start : text.index(";", start) + 1]
    body, depth = start, 0
    while text[body] != "{" or depth:
        depth += {"(": 1, ")": -1}.get(text[body], 0)
        body += 1
    if "spec fn" not in head:
        return text[start:body].rstrip()
    end, depth = body, 0
    while True:
        depth += {"{": 1, "}": -1}.get(text[end], 0)
        end += 1
        if not depth:
            return text[start:end]


def ensured(path, name):
    """What the function or lemma `name` ensures, as source text."""
    _, ensures, rest = item(path, name).partition("ensures")
    if not ensures:
        raise Missing(f"{path}: {name} ensures nothing")
    return rest


def toolchain():
    verus = re.search(r"^VERUS_VERSION=(\S+)$", read("scripts/install-verus.sh"), re.M)[1]
    digest = re.search(r"^VERUS_SHA256=(\S+)$", read("scripts/install-verus.sh"), re.M)[1]
    z3 = re.search(r"^\| Z3 [^|]*\| `([^`]+)`", read("PINS.md"), re.M)[1]
    return {
        "verus": verus,
        "verus_archive_sha256": digest,
        "z3": z3,
        "vstd_commit": re.search(r'^vstd = .*rev = "(\w+)"', read("Cargo.toml"), re.M)[1],
        "rust": re.search(r'^channel = "([^"]+)"', read("rust-toolchain.toml"), re.M)[1],
    }


def fill(claims):
    """The same claims with every field that comes from the code taken from it again."""
    claims = json.loads(json.dumps(claims))
    claims["toolchain"] = toolchain()
    for i in claims["interfaces"]:
        i["signature"] = item(i["file"], i["path"].rsplit("::", 1)[1])
    for c in claims["claims"]:
        for f in c.get("formal", []):
            f["text"] = item(f["file"], f["name"])
    return claims


def references(claims):
    """The errors in what the claims name."""
    out = []
    lists = [claims[k] for k in ("packages", "interfaces", "claims", "trusted_base", "limits", "evidence")]
    for ids in [[x["id"] for x in xs] for xs in lists[1:]]:
        out += [f"{i} is used twice" for i in sorted({i for i in ids if ids.count(i) > 1})]
    interfaces = {i["id"]: i for i in claims["interfaces"]}
    crates = {p["crate"]: p for p in claims["packages"]}
    for p in claims["packages"]:
        manifest = ROOT / p["path"] / "Cargo.toml"
        if not manifest.is_file() or f'name = "{p["crate"]}"\n' not in manifest.read_text(encoding="utf-8"):
            out.append(f"{p['path']} is not the crate {p['crate']}")
    for i in claims["interfaces"]:
        package = crates.get(i["crate"])
        if not package or not i["file"].startswith(package["path"] + "/"):
            out.append(f"interface {i['id']}: {i['file']} is not in a package of this file")
    for xs in lists:
        for x in xs:
            for f in x.get("files", []):
                if not any(ROOT.glob(f)):
                    out.append(f"{x.get('id', f)}: nothing is at {f}")
    for x in claims["limits"]:
        if x["kind"] == "hazard" and "caller_must" not in x:
            out.append(f"limit {x['id']}: a hazard must say what the caller must do")
    for step in claims["reproduce"]["steps"]:
        named = re.findall(r"(?<!\S)(?:scripts|formats)/\S+", step["run"])
        out += [f"step {step['id']}: there is no {f}" for f in named if not (ROOT / f).exists()]
    trusted, trusts = {x["id"] for x in claims["trusted_base"]}, {i for c in claims["claims"] for i in c["trusts"]}
    out += [f"no claim trusts {i}, which is in trusted_base" for i in sorted(trusted - trusts)]
    out += [f"a claim trusts {i}, which is not in trusted_base" for i in sorted(trusts - trusted)]
    for c in claims["claims"]:
        where = f"claim {c['id']}"
        if c["property"] == "bounded-work" and "step-count" not in c["trusts"]:
            out.append(f"{where}: a bound on work trusts step-count")
        for i in c["interfaces"]:
            if i not in interfaces:
                out.append(f"{where}: {i} is not an interface of this file")
            elif c["assurance"] == "proven" and interfaces[i]["assurance"] != "proven":
                out.append(f"{where}: it is proven, but its interface {i} is not")
        if c["assurance"] != "proven":
            continue
        if "formal" in c:
            proof = c.get("proved_by")
            if not proof:
                out.append(f"{where}: proved_by is missing")
                continue
            # What is ensured, then the text of each statement it names, until nothing is added.
            reach, left = ensured(proof["file"], proof["name"]), {f["name"]: f for f in c["formal"]}
            while found := [n for n in left if re.search(rf"\b{n}\b", reach)]:
                reach += "".join(item(left[n]["file"], n) for n in found)
                for n in found:
                    del left[n]
            out += [f"{where}: {proof['name']} does not ensure {n}" for n in left]
        elif not c.get("checked_by"):
            out.append(f"{where}: it has neither a formal statement nor a check")
        for f in c.get("checked_by", []):
            if not (ROOT / f).is_file():
                out.append(f"{where}: there is no {f}")
    return out


def dump(claims):
    return json.dumps(claims, indent=2, ensure_ascii=False) + "\n"


def problems(path):
    schema = json.loads(read(SCHEMA))
    text = read(path)
    claims = json.loads(text)
    found = valid(claims, schema, schema["$defs"], "$")
    if found:
        return found
    try:
        found = references(claims)
        if claims["format"] != Path(path).parent.name:
            found.append(f"its format is {claims['format']}")
        if dump(fill(claims)) != text:
            found.append(
                "it is behind the code. Run scripts/claims.py write, and read the prose of every claim "
                "whose signature or statement changed again"
            )
    except Missing as e:
        found.append(str(e))
    return found


def main(argv):
    if not argv or argv[0] not in ("check", "write"):
        sys.exit(__doc__)
    paths = [f"formats/{f}/claims.json" for f in argv[1:]] or sorted(
        str(p.relative_to(ROOT)) for p in ROOT.glob("formats/*/claims.json")
    )
    if not paths:
        sys.exit("claims: no claims files")
    if argv[0] == "write":
        for path in paths:
            try:
                (ROOT / path).write_text(dump(fill(json.loads(read(path)))), encoding="utf-8")
            except Missing as e:
                sys.exit(f"{path}: {e}")
    failed = False
    for path in paths:
        for p in problems(path):
            failed = True
            print(f"{path}: {p}", file=sys.stderr)
    if failed:
        sys.exit(1)
    print(f"claims: {len(paths)} files agree with the code")


if __name__ == "__main__":
    main(sys.argv[1:])
