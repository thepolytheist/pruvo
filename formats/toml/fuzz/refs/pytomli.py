"""The driver for tomli. The contract is in formats/toml/fuzz/README.md. scripts/fetch-toml-refs.sh
puts its source next to the built drivers; it is the library behind Python's tomllib. TOMLI_DIR names
another directory to import it from."""

import datetime
import os
import struct
import sys
from pathlib import Path

PINNED = Path(__file__).resolve().parents[1] / "build" / "tomli" / "src"
sys.path.insert(0, os.environ.get("TOMLI_DIR", str(PINNED)))
import tomli  # noqa: E402

sys.setrecursionlimit(100_000)
sys.set_int_max_str_digits(0)


def string(s):
    return "'" + "".join("<%X>" % ord(c) for c in s) + "'"


def date(d):
    return "D%04d-%02d-%02d" % (d.year, d.month, d.day)


def time(t):
    f = ("%06d" % t.microsecond).rstrip("0")
    return "T%02d:%02d:%02d" % (t.hour, t.minute, t.second) + ("." + f if f else "")


def show(v):
    if isinstance(v, str):
        return string(v)
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, float):
        return "fnan" if v != v else "f" + struct.pack(">d", v).hex().upper()
    if isinstance(v, datetime.datetime):
        if v.tzinfo is None:
            return date(v) + time(v)
        return date(v) + time(v) + "%+d" % (v.utcoffset().total_seconds() // 60)
    if isinstance(v, datetime.date):
        return date(v)
    if isinstance(v, datetime.time):
        return time(v)
    if isinstance(v, dict):
        return "{" + "".join(string(k) + ":" + show(v[k]) + "," for k in sorted(v)) + "}"
    return "[" + "".join(show(x) + "," for x in v) + "]"


def answer(x):
    try:
        return show(tomli.loads(x.decode("utf-8")))
    except ValueError:  # UnicodeDecodeError and TOMLDecodeError included
        return "reject"


if __name__ == "__main__":
    for line in sys.stdin:
        print(answer(bytes.fromhex(line)))
