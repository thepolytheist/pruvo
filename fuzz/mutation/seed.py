#!/usr/bin/env python3
"""Seed corpus for the mutation fuzzer (plan §5.2: "seeded with the W3C suite").

Writes the bytes of each W3C suite test in scope (`oracle/spike/xmlts_run.py`'s rules) into the
corpus directory, one file per distinct document, named by its SHA-256. Needs the suite fetched
(`scripts/fetch-xmlts.sh`). Usage: python3 fuzz/mutation/seed.py [DIR]   (default: corpus/bytes
next to this script)
"""
import hashlib, pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "oracle" / "spike"))
import xmlts_run as xr  # noqa: E402


def main():
    out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "corpus" / "bytes"
    out.mkdir(parents=True, exist_ok=True)
    seen = 0
    for t, base in xr.catalogs():
        if xr.out_of_scope(t):
            continue
        data = xr.inside(base / t.get("URI")).read_bytes()
        (out / hashlib.sha256(data).hexdigest()).write_bytes(data)
        seen += 1
    print(f"{seen} tests, {len(list(out.iterdir()))} distinct documents in {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
