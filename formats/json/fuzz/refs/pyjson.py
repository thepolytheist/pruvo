"""The driver for Python's json (see contract.h). Its C scanner reads the text; hooks keep every
member and each number's text, and NaN and Infinity are rejected."""

import json
import sys

sys.setrecursionlimit(100_000)


class Number(str):
    pass


class Object(list):
    pass


def constant(_):
    raise ValueError("not JSON")


DECODER = json.JSONDecoder(
    object_pairs_hook=Object, parse_float=Number, parse_int=Number, parse_constant=constant
)


def string(s):
    return "'" + "".join("<%X>" % ord(c) for c in s) + "'"


def show(v):
    if v is None:
        return "null"
    if v is True:
        return "true"
    if v is False:
        return "false"
    if isinstance(v, Number):
        return str(v)
    if isinstance(v, str):
        return string(v)
    if isinstance(v, Object):
        return "{" + "".join(string(k) + ":" + show(x) + "," for k, x in v) + "}"
    return "[" + "".join(show(x) + "," for x in v) + "]"


def answer(x):
    try:
        return show(DECODER.decode(x.decode("utf-8")))
    except ValueError:  # UnicodeDecodeError and JSONDecodeError included
        return "reject"


if __name__ == "__main__":
    for line in sys.stdin:
        print(answer(bytes.fromhex(line)))
