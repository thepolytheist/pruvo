"""Driver of cbor2 for formats/cbor/fuzz/run.py. See the README.md there for the lines it reads and
writes. `scripts/fetch-cbor-refs.sh` puts cbor2 in `build/cbor2`."""

import io
import struct
import sys
from collections.abc import Mapping
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "build" / "cbor2"))
import cbor2  # noqa: E402


def value(v):
    if v is None:
        return "s22"
    if v is cbor2.undefined:
        return "s23"
    if v is True or v is False:
        return "s21" if v else "s20"
    if type(v) is int:
        return str(v)
    if type(v) is float:
        return "f" + struct.pack(">d", v).hex()
    if type(v) is bytes:
        return "h" + v.hex()
    if type(v) is str:
        return "t" + v.encode("utf-8", "surrogatepass").hex()
    if type(v) is cbor2.CBORSimpleValue:
        return f"s{v.value}"
    if type(v) is cbor2.CBORTag:
        return f"{v.tag}({value(v.value)})"
    if type(v) in (list, tuple):
        return "[" + ",".join(map(value, v)) + "]"
    if isinstance(v, Mapping):
        return "{" + ",".join(sorted(f"{value(k)}:{value(x)}" for k, x in v.items())) + "}"
    return f"<{type(v).__name__}>"  # a tag that the library gives a Python type of its own


def answer(x):
    f = io.BytesIO(x)
    try:
        # By default, the last of two equal keys is taken.
        v = cbor2.CBORDecoder(f, allow_duplicate_keys=False, max_depth=900).decode()
    except cbor2.CBORDecodeError as e:
        return "limit" if "nesting depth" in str(e) else "reject"
    # `loads` leaves bytes after the item, so the driver looks for them, as its user would.
    return "reject" if f.tell() != len(x) else value(v)


sys.setrecursionlimit(5000)
for line in sys.stdin:
    print(answer(bytes.fromhex(line)))
