#!/usr/bin/env python3
"""Build one format's release archive (decision 0034): the source of its verified parser.

Usage: scripts/release.py FORMAT OUTDIR [--commit COMMIT]

Writes four files to OUTDIR, for the workspace's version V:

  pruvo-FORMAT-V.tar.gz        the packages of formats/FORMAT/claims.json, and what they need
  pruvo-FORMAT-V.claims.json   the claims file, as it is in the archive
  block.yaml                   its manifest for the Bricsen registry (scripts/block.py)
  pruvo-FORMAT-V.sha256        the digests of these three, for `sha256sum -c`

The archive holds the files of COMMIT (default HEAD), never those of the working directory, at the
paths they have in the repository. Two files differ from the repository's: `Cargo.toml` lists only the
crates that are in the archive, and `Cargo.lock` only what those need. So the archive is a workspace of
its own, which `cargo build` compiles and `cargo verus verify --workspace --locked` proves again. The
same commit gives the same bytes.
"""

import argparse
import gzip
import hashlib
import io
import json
import re
import subprocess
import sys
import tarfile
import tomllib
from pathlib import Path

import block

ROOT = Path(__file__).resolve().parent.parent
# What every archive holds beside its crates: the license, the toolchain, and how to check the proofs.
ALWAYS = ["LICENSE", "SECURITY.md", "rust-toolchain.toml", "scripts/install-verus.sh", "scripts/check-parser.sh"]


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], check=True, capture_output=True).stdout


def fail(message):
    sys.exit(f"release: {message}")


class Source:
    """The files of one commit."""

    def __init__(self, commit):
        self.commit = git("rev-parse", "--verify", f"{commit}^{{commit}}").decode().strip()
        self.time = int(git("show", "-s", "--format=%ct", self.commit))
        self.files = {}
        with tarfile.open(fileobj=io.BytesIO(git("archive", "--format=tar", self.commit))) as tar:
            for m in tar:
                if m.isfile():
                    self.files[m.name] = (tar.extractfile(m).read(), bool(m.mode & 0o100))
                elif not m.isdir():
                    fail(f"{m.name} is neither a file nor a directory")

    def toml(self, path):
        return tomllib.loads(self.files[path][0].decode("utf-8"))


def members(source, wanted):
    """The directories of the crates in `wanted` and of every workspace crate they use, tests included."""
    workspace = source.toml("Cargo.toml")["workspace"]
    manifests = {d: source.toml(f"{d}/Cargo.toml") for d in workspace["members"]}
    by_name = {m["package"]["name"]: d for d, m in manifests.items()}
    out, left = set(), [by_name[w] for w in wanted]
    while left:
        d = left.pop()
        if d not in out:
            out.add(d)
            for kind in ("dependencies", "dev-dependencies", "build-dependencies"):
                left += [by_name[n] for n in manifests[d].get(kind, {}) if n in by_name]
    used = {n for d in out for k, t in manifests[d].items() if k.endswith("dependencies") for n in t}
    unused = set(workspace["dependencies"]) - used
    return [d for d in workspace["members"] if d in out], {n for n, d in by_name.items() if d in out}, unused


def manifest(text, dirs, unused):
    """The root manifest as a workspace of `dirs` alone, without the dependencies `unused`."""
    text = text[text.index("[workspace]") :]
    listed = "".join(f'    "{d}",\n' for d in dirs)
    text, n = re.subn(r"^members = \[\n.*?^\]\n", lambda _: f"members = [\n{listed}]\n", text, flags=re.S | re.M)
    if n != 1:
        fail("the root Cargo.toml has no list of members in the form this script reads")
    for name in unused:
        # With the comment above it, if it has one.
        text = re.sub(rf"^(#.*\n)*{re.escape(name)} = .*\n", "", text, flags=re.M)
    return text


def lock(text, names):
    """The packages of `Cargo.lock` that the crates `names` need."""
    head, *blocks = re.split(r"^(?=\[\[package\]\]$)", text, flags=re.M)
    packages = [(tomllib.loads(b)["package"][0], b) for b in blocks]

    def needed(spec):
        name, *version = spec.split(" ")
        found = [i for i, (p, _) in enumerate(packages) if p["name"] == name and version[:1] in ([], [p["version"]])]
        if len(found) != 1:
            fail(f"Cargo.lock has {len(found)} packages for {spec!r}")
        return found[0]

    keep, left = set(), [needed(n) for n in names]
    while left:
        i = left.pop()
        if i not in keep:
            keep.add(i)
            left += [needed(d) for d in packages[i][0].get("dependencies", [])]
    return head + "\n".join(b.rstrip("\n") + "\n" for i, (_, b) in enumerate(packages) if i in keep)


def build(source, name):
    """The version, the claims file and the archive's files."""
    path = f"formats/{name}/claims.json"
    if path not in source.files:
        fail(f"{source.commit} has no {path}")
    claims = json.loads(source.files[path][0])
    root = source.toml("Cargo.toml")
    dirs, names, unused = members(source, [p["crate"] for p in claims["packages"]])
    # A crate inside another's directory is in the archive only if it is a member of it.
    others = [d for d in root["workspace"]["members"] if d not in dirs]

    def owner(f):
        return max((d for d in [*dirs, *others] if f.startswith(d + "/")), key=len, default=None)

    docs = (path, f"formats/{name}/docs/", f"formats/{name}/ledger/")
    files = {f: c for f, c in source.files.items() if owner(f) in dirs or f in ALWAYS or f.startswith(docs)}
    files["Cargo.toml"] = (manifest(source.files["Cargo.toml"][0].decode(), dirs, unused).encode(), False)
    files["Cargo.lock"] = (lock(source.files["Cargo.lock"][0].decode(), names).encode(), False)
    return root["workspace"]["package"]["version"], source.files[path][0], files


def pack(files, top, time):
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for path, (content, executable) in sorted(files.items()):
            info = tarfile.TarInfo(f"{top}/{path}")
            info.size, info.mtime, info.mode = len(content), time, 0o755 if executable else 0o644
            tar.addfile(info, io.BytesIO(content))
    out = io.BytesIO()
    with gzip.GzipFile(filename="", fileobj=out, mode="wb", mtime=time) as z:
        z.write(raw.getvalue())
    return out.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("format")
    parser.add_argument("outdir", type=Path)
    parser.add_argument("--commit", default="HEAD")
    args = parser.parse_args()
    source = Source(args.commit)
    version, claims, files = build(source, args.format)
    top = f"pruvo-{args.format}-{version}"
    archive = pack(files, top, source.time)
    extra = json.loads(source.files[f"formats/{args.format}/bricsen.json"][0])
    digest = hashlib.sha256(archive).hexdigest()
    manifest_text = block.write(args.format, version, source.commit, digest, json.loads(claims), extra)
    out = {f"{top}.tar.gz": archive, f"{top}.claims.json": claims, "block.yaml": manifest_text.encode()}
    args.outdir.mkdir(parents=True, exist_ok=True)
    for file, content in out.items():
        (args.outdir / file).write_bytes(content)
    sums = "".join(f"{hashlib.sha256(content).hexdigest()}  {file}\n" for file, content in out.items())
    (args.outdir / f"{top}.sha256").write_text(sums, encoding="utf-8")
    print(f"{top}: {len(files)} files of {source.commit}\n{sums}", end="")


if __name__ == "__main__":
    main()
