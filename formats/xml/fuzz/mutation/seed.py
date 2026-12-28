#!/usr/bin/env python3
"""Seed corpus for the mutation fuzzer (plan §5.2: "seeded with the W3C suite").

Writes the bytes of each W3C suite test in scope (`formats/xml/oracle/spike/xmlts_run.py`'s rules) into the
corpus directory, one file per distinct document, named by its SHA-256. Needs the suite fetched
(`scripts/fetch-xmlts.sh`).

With --limit SECONDS, each document is first timed through the release `suite_check` (build it
with `cargo build --release -p pruvo-xml-oracle --example suite_check`). A document the checker takes
longer than SECONDS on goes to the slow directory (default: corpus/slow next to this script)
instead: libFuzzer stops at the first seed that exceeds its -timeout.

Usage: python3 formats/xml/fuzz/mutation/seed.py [--limit SECONDS] [--slow DIR] [DIR]
       (default DIR: corpus/bytes next to this script)
"""
import argparse, hashlib, pathlib, subprocess, sys, time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1] / "oracle" / "spike"))
import xmlts_run as xr  # noqa: E402

CHECKER = ROOT / "target" / "release" / "examples" / "suite_check"


def too_slow(data, limit):
    """True if suite_check does not finish on `data` within `limit` seconds."""
    start = time.monotonic()
    try:
        subprocess.run([str(CHECKER)], input=data.hex() + "\n", text=True,
                       capture_output=True, timeout=limit, check=True)
    except subprocess.TimeoutExpired:
        return True
    return time.monotonic() - start > limit


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("out", nargs="?", default=str(HERE / "corpus" / "bytes"))
    p.add_argument("--limit", type=float, help="set aside documents slower than this (seconds)")
    p.add_argument("--slow", default=str(HERE / "corpus" / "slow"))
    a = p.parse_args()
    if a.limit is not None and not CHECKER.exists():
        sys.exit(f"{CHECKER} is missing: cargo build --release -p pruvo-xml-oracle --example suite_check")
    out, slow = pathlib.Path(a.out), pathlib.Path(a.slow)
    if a.limit is not None and out.resolve() == slow.resolve():
        sys.exit(f"--slow {a.slow} is the corpus directory: choose another")
    out.mkdir(parents=True, exist_ok=True)
    docs = {}
    for t, base in xr.catalogs():
        if xr.out_of_scope(t):
            continue
        data = xr.inside(base / t.get("URI")).read_bytes()
        docs[hashlib.sha256(data).hexdigest()] = data
    set_aside = 0
    for name, data in sorted(docs.items()):
        is_slow = a.limit is not None and too_slow(data, a.limit)
        dest = slow if is_slow else out
        if is_slow:
            dest.mkdir(parents=True, exist_ok=True)
            set_aside += 1
        (dest / name).write_bytes(data)
        if is_slow:
            (out / name).unlink(missing_ok=True)  # a copy from an earlier run without --limit
    print(f"{len(docs)} distinct documents: {len(docs) - set_aside} in {out}"
          + (f", {set_aside} slower than {a.limit} s in {slow}" if a.limit is not None else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
