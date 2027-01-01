#!/usr/bin/env python3
"""Differential fuzzing of CBOR's specification, through its proven checker, against Vest, EverCBOR,
fxamacker/cbor, ciborium and cbor2 (formats/cbor/docs/0001-scope.md, section 8). See README.md in this
directory.

Every input goes to all of them. Each parser must take what the specification takes at the level the
parser checks, and read the same value, or differ in a way the ledger explains. Anything else is
minimized and printed, and the run fails.
"""

import argparse
import itertools
import random
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BUILD = HERE / "build"
REFS = {
    "vest": [str(BUILD / "ref-rust"), "vest"],
    "vest-det": [str(BUILD / "ref-rust"), "vest-det"],
    "evercbor": [str(BUILD / "ref-evercbor")],
    "evercbor-det": [str(BUILD / "ref-evercbor-det")],
    "fxamacker": [str(BUILD / "ref-fxamacker")],
    "ciborium": [str(BUILD / "ref-rust"), "ciborium"],
    "cbor2": [sys.executable, str(HERE / "refs" / "pycbor2.py")],
}
DETERMINISTIC = ("vest-det", "evercbor-det")  # the others are compared with basic validity
BATCH = 100_000
DEPTH = "1000"  # the spec's depth limit, which is the caller's: no input here nests as deep

# Every input of up to 2 bytes, and every one of up to 5 of these: a head of each major type and of each
# kind, the break, and bytes that are not UTF-8.
SHORT = bytes.fromhex("00 20 41 5f 61 7f 81 9f a1 bf c6 f4 f8 ff")

sys.setrecursionlimit(5000)


# --- Inputs as trees --------------------------------------------------------------------------------
#
# A node is (major type, additional information, argument, body). The body is the bytes of a string, the
# list of what an array, map, tag or indefinite-length string holds, or None. Additional information 31
# is an indefinite length. This reader is for taking causes out of inputs, not for verdicts: it also
# takes two things that are not well-formed but that some parser takes, a simple value below 32 in two
# bytes and a chunk that has an indefinite length itself.


def head(major, info, arg):
    return bytes([major << 5 | info]) + (arg.to_bytes(1 << info - 24, "big") if 24 <= info <= 27 else b"")


def encode(t):
    major, info, arg, body = t
    if isinstance(body, bytes):
        return head(major, info, arg) + body
    return head(major, info, arg) + b"".join(map(encode, body or ())) + (b"\xff" if info == 31 else b"")


def node(major, arg, body=None):
    """A node whose argument is as short as it can be."""
    info = arg if arg < 24 else next(24 + k for k in range(4) if arg < 1 << (8 << k))
    return (major, info, arg, body)


class Broken(Exception):
    pass


def read_tree(x):
    """The tree of an input, or None."""

    def item(i, within=None):
        if i >= len(x):
            raise Broken
        major, info = x[i] >> 5, x[i] & 31
        i += 1
        arg = info
        if 24 <= info <= 27:
            n = 1 << info - 24
            if i + n > len(x):
                raise Broken
            arg = int.from_bytes(x[i : i + n], "big")
            i += n
        elif 28 <= info <= 30 or info == 31 and major in (0, 1, 6, 7):
            raise Broken
        if within is not None and major != within:
            raise Broken
        if info == 31:
            body = []
            while x[i : i + 1] != b"\xff":
                t, i = item(i, major if major in (2, 3) else None)
                body.append(t)
            if major == 5 and len(body) % 2:
                raise Broken
            return (major, info, 0, body), i + 1
        if major in (2, 3):
            if i + arg > len(x):
                raise Broken
            return (major, info, arg, x[i : i + arg]), i + arg
        if major in (4, 5, 6):
            n = {4: arg, 5: 2 * arg, 6: 1}[major]
            if i + n > len(x):
                raise Broken
            body = []
            for _ in range(n):
                t, i = item(i)
                body.append(t)
            return (major, info, arg, body), i
        return (major, info, arg, None), i

    try:
        t, end = item(0)
    except Broken:
        return None
    return t if end == len(x) else None


def content(t):
    """The bytes of a string, however it is divided."""
    return t[3] if isinstance(t[3], bytes) else b"".join(map(content, t[3]))


def double(t):
    """The binary64 bits of a floating-point node."""
    digits, ones = {25: (10, 31), 26: (23, 255), 27: (52, 2047)}[t[1]]
    sign, e, m = t[2] >> digits + ones.bit_length(), t[2] >> digits & ones, t[2] & (1 << digits) - 1
    if e == ones:
        e = 2047
    elif e or m:
        e += 1023 - (ones >> 1)
        if t[2] >> digits & ones == 0:  # subnormal: move its first 1 to the front, and drop it
            up = digits + 1 - m.bit_length()
            e, m = e + 1 - up, (m << up) & (1 << digits) - 1
    return (sign << 63 | e << 52 | m << 52 - digits) if digits < 52 else t[2]


def is_float(t):
    return t[0] == 7 and 25 <= t[1] <= 27


def key(t):
    """A name that two nodes share if they are the same map key."""
    major, _, arg, body = t
    if major in (2, 3):
        return (major, content(t))
    if major == 5:
        return (5, frozenset((key(k), key(v)) for k, v in zip(body[::2], body[1::2])))
    if major in (4, 6):
        return (major, arg if major == 6 else 0, *map(key, body))
    if is_float(t):
        b = double(t)
        return ("float", 0 if b == 1 << 63 else b)
    return (major, arg)


def change(t, f):
    """`f` of every node, from the leaves up."""
    major, info, arg, body = t
    if isinstance(body, list):
        t = (major, info, arg, [change(u, f) for u in body])
    return f(t)


def change_keys(t, f):
    """`f` of every node that is a map key."""
    return change(t, lambda u: (*u[:3], [f(v) if i % 2 == 0 else v for i, v in enumerate(u[3])]) if u[0] == 5 else u)


# --- What the ledger explains -----------------------------------------------------------------------


def named(t):
    """A byte string with the bytes of a node. It stands for the node where a parser cannot hold it."""
    b = encode(t)
    return node(2, len(b), b)


def no_floats(t):
    return named(t) if is_float(t) else t


def definite(t):
    major, info, _, body = t
    if info != 31:
        return t
    if major in (2, 3):
        b = content(t)
        return node(major, len(b), b)
    return node(major, len(body) // (1 if major == 4 else 2), body)


def no_duplicates(t):
    """Only the first of a map's pairs with one key. The length keeps its width."""
    if t[0] != 5:
        return t
    pairs = {}
    for k, v in zip(t[3][::2], t[3][1::2]):
        pairs.setdefault(key(k), (k, v))
    if 2 * len(pairs) == len(t[3]):
        return t
    body = [u for p in pairs.values() for u in p]
    return (5, 31, 0, body) if t[1] == 31 else node(5, len(pairs), body)


def sorted_keys(t):
    if t[0] != 5:
        return t
    pairs = sorted(zip(t[3][::2], t[3][1::2]), key=lambda p: encode(p[0]))
    return (*t[:3], [u for p in pairs for u in p])


def quiet(t):
    """A signaling NaN made quiet: the first bit of its significand is set."""
    if not is_float(t):
        return t
    digits, ones = {25: (10, 31), 26: (23, 255), 27: (52, 2047)}[t[1]]
    nan = t[2] >> digits & ones == ones and t[2] & (1 << digits) - 1
    return (*t[:2], t[2] | 1 << digits - 1, None) if nan else t


def no_nan_keys(t):
    return change(t, lambda u: named(u) if is_float(u) and double(u) & ~(1 << 63) > 0x7FF0 << 48 else u)


def plain_key(t):
    """A key that is an array, a map, a tag or a negative integer below -2^63 becomes a byte string."""
    return named(t) if t[0] in (4, 5, 6) or t[0] == 1 and t[2] >= 1 << 63 else t


def no_python_numbers(t):
    """In a key, floating-point numbers and simple values become byte strings."""
    return change(t, lambda u: named(u) if u[0] == 7 else u)


def well_formed(t):
    """A simple value below 24 in one byte, and no indefinite length in a chunk."""
    if t[0] == 7 and t[1] == 24 and t[2] < 24:
        return (7, t[2], t[2], None)
    return (*t[:3], [definite(u) for u in t[3]]) if t[0] in (2, 3) and t[1] == 31 else t


def no_meaning(tags):
    """Every tag with one of these numbers gets another number, which has no meaning to any parser here.
    Tags that differ still do."""
    return lambda t: node(6, 70000 + t[2], t[3]) if t[0] == 6 and t[2] in tags else t


def simples(other):
    """Every well-formed simple value for which `other` is true becomes a byte string."""
    return lambda t: named(t) if t[0] == 7 and not is_float(t) and (t[1] < 24 or t[2] > 31) and other(t[2]) else t


def deep(f):
    return lambda t: change(t, f)


# The tags that some parser here interprets, which are cbor2's.
MEANINGS = (0, 1, 2, 3, 4, 5, 25, 28, 29, 30, 35, 36, 37, 52, 54, 100, 256, 258, 260, 261, 1004, 43000, 55799)

# For each entry of the ledger: the parsers it is about, and what takes its cause out of an input.
LEDGER = [
    ("0003", ("evercbor", "evercbor-det"), deep(no_floats)),
    ("0004", ("evercbor",), deep(definite)),
    ("0005", ("vest", "ciborium"), deep(no_duplicates)),
    ("0006", ("vest-det",), lambda t: change(change(change(t, no_floats), no_duplicates), sorted_keys)),
    ("0008", ("fxamacker", "ciborium", "cbor2"), deep(quiet)),
    ("0007", ("fxamacker", "cbor2"), lambda t: change_keys(t, no_nan_keys)),
    ("0009", ("fxamacker",), deep(no_meaning((0, 1, 2, 3, 55799)))),
    ("0009", ("cbor2",), deep(no_meaning(MEANINGS))),
    ("0009", ("ciborium",), deep(no_meaning((2, 3)))),
    ("0011", ("cbor2",), lambda t: change_keys(t, no_python_numbers)),
    ("0012", ("fxamacker",), lambda t: change_keys(t, plain_key)),
    ("0013", ("ciborium",), deep(well_formed)),
    ("0010", ("fxamacker", "ciborium"), deep(simples(lambda n: n == 23))),
    ("0014", ("ciborium",), deep(simples(lambda n: n not in (20, 21, 22, 23)))),
]


def explanations(name, x):
    """What may explain a difference on this input: entries, and the input without their causes. Each
    entry comes alone first, then all of them together, one after the other."""
    t = read_tree(x)
    if t is None:
        return
    together, entries = t, []
    for entry, parsers, fix in LEDGER:
        if name in parsers:
            if (alone := fix(t)) != t:
                yield entry, encode(alone)
            if (fixed := fix(together)) != together:
                together = fixed
                entries.append(entry)
                if len(entries) > 1:
                    yield ", ".join(entries), encode(together)


# --- The comparison ---------------------------------------------------------------------------------


def ask(cmd, inputs):
    """One line of output for each input."""
    if not inputs:
        return []
    data = "".join(x.hex() + "\n" for x in inputs).encode()
    r = subprocess.run(cmd, input=data, stdout=subprocess.PIPE)
    lines = r.stdout.decode().split("\n")[:-1]
    if r.returncode != 0 or len(lines) != len(inputs):
        if len(inputs) == 1:
            return [f"crash {r.returncode}"]
        mid = len(inputs) // 2
        return ask(cmd, inputs[:mid]) + ask(cmd, inputs[mid:])
    return lines


def ours(pruvo, inputs):
    """For each input, the rule for the parsers that check validity and the one for those that check the
    deterministic form, and the value, if the input is well-formed."""
    return [(v, d, value) for _, v, d, value in (line.split(" ") for line in ask(pruvo, inputs))]


def expected(name, answer):
    """What a parser should answer, and the value that the input has even if it is not valid."""
    rule = answer[name in DETERMINISTIC]
    if rule.startswith("LIMIT"):
        return "limit", answer[2]
    return answer[2] if rule == "ok" else "reject", answer[2]


def agree(want, got):
    """An input that is too deep for one of the two shows nothing."""
    return want == got or "limit" in (want, got)


def kind(answer):
    return answer if answer in ("reject", "limit") or answer.startswith("crash") else "accept"


def pattern(name, answer, got):
    want, value = expected(name, answer)
    other = ", another value" if kind(got) == "accept" and got != value != "-" else ""
    rule = answer[name in DETERMINISTIC]
    return f"spec {'accepts' if rule == 'ok' else rule}, {name} {kind(got)}s{other}"


def compare(pruvo, inputs, explain=True):
    """For each input, the specification's answer and the list of differences: (parser, pattern, ledger
    entries or None)."""
    with ThreadPoolExecutor() as pool:
        mine = pool.submit(ours, pruvo, inputs)
        theirs = {name: pool.submit(ask, cmd, inputs) for name, cmd in REFS.items()}
        answers, theirs = mine.result(), {name: f.result() for name, f in theirs.items()}
    found = [[] for _ in inputs]
    for name, cmd in REFS.items():
        differ = [i for i, a in enumerate(answers) if not agree(expected(name, a)[0], theirs[name][i])]
        # An entry explains a difference only if the parser agrees once the cause is gone, so that
        # nothing else the input holds is hidden.
        entry = {}
        tries = {i: explanations(name, inputs[i]) for i in differ} if explain else {}
        while tries:
            now = {i: e for i, more in tries.items() if (e := next(more, None))}
            fixed = [x for _, x in now.values()]
            for i, a, got in zip(now, ours(pruvo, fixed), ask(cmd, fixed)):
                if expected(name, a)[0] == got:
                    entry[i] = now[i][0]
            tries = {i: tries[i] for i in now if i not in entry}
        for i in differ:
            found[i].append((name, pattern(name, answers[i], theirs[name][i]), entry.get(i)))
    return list(zip(answers, found))


def simpler(t):
    """The trees that one step makes simpler: a part in place of the whole, an item or a pair left out, or
    a 0 in place of a part."""
    major, info, arg, body = t
    if t[:3] != (0, 0, 0):
        yield (0, 0, 0, None)
    if not isinstance(body, list):
        return
    yield from body
    step = 2 if major == 5 else 1
    if major != 6:
        for i in range(0, len(body), step):
            rest = body[:i] + body[i + step :]
            yield (major, 31, 0, rest) if info == 31 else node(major, len(rest) // step, rest)
    for i, u in enumerate(body):
        for v in simpler(u):
            yield (major, info, arg, [*body[:i], v, *body[i + 1 :]])


def shorter(x):
    """What may show the same difference as an input in fewer bytes, the shortest first."""
    cut = {x[:i] + x[j:] for i in range(len(x)) for j in range(i + 1, min(len(x), i + 12) + 1)}
    t = read_tree(x)
    parts = {y for u in simpler(t) if len(y := encode(u)) < len(x)} if t is not None else set()
    return sorted(parts, key=lambda y: (len(y), y)) + sorted(cut, key=lambda y: (len(y), y))


def minimize(pruvo, x, ref, pattern):
    """A shorter input with the same unexplained difference."""
    while True:
        ys = shorter(x)
        same = (y for y, (_, found) in zip(ys, compare(pruvo, ys)) if (ref, pattern, None) in found)
        y = next(same, None)
        if y is None:
            return x
        x = y


# --- Inputs -----------------------------------------------------------------------------------------


def short_texts():
    for n in range(3):
        yield from map(bytes, itertools.product(range(256), repeat=n))
    for n in range(3, 6):
        yield from map(bytes, itertools.product(SHORT, repeat=n))


class Generator:
    ARGUMENTS = [0, 1, 2, 3, 10, 23, 24, 31, 32, 255, 256, 65535, 65536, 2**32 - 1, 2**32, 2**53 + 1, 2**63 - 1, 2**63, 2**64 - 1]
    TAGS = [0, 1, 2, 3, 4, 5, 6, 21, 24, 25, 29, 32, 100, 256, 258, 55799, 2**32, 2**64 - 1]
    TEXT = ["", "a", "b", "ab", "é", "€", "\U00010000", "\ud7ff", "\uffff", "\0"]
    NOT_TEXT = [b"\xc2", b"\xa9", b"\xff", b"\xc0\x80", b"\xe0\x80\x80", b"\xed\xa0\x80", b"\xf0\x9f", b"\xf4\x90\x80\x80", b"a\x80"]
    DOUBLES = [0, 1, 1 << 63, 0x3FF0 << 48, 0x4000 << 48, 0x7FF0 << 48, 0xFFF0 << 48, 0x7FF8 << 48, 0xFFF8 << 48, 0x3FF1 << 48]

    def __init__(self, seed):
        self.r = random.Random(seed)

    def argument(self, major, n):
        """A head, nearly always as short as it can be if the tree is meant to be deterministic."""
        t = node(major, n)
        if self.r.random() < self.loose:
            return (major, self.r.randint(max(24, t[1]), 27), n, None) if t[1] < 27 else t
        return t

    def string(self, major):
        r = self.r

        def piece():
            if r.random() < 0.03:
                return r.choice(self.NOT_TEXT)
            return "".join(r.choices(self.TEXT, k=r.choice([0, 1, 1, 2, 12]))).encode()

        def definite(b):
            return (*self.argument(major, len(b))[:3], b)

        if r.random() < self.loose:
            return (major, 31, 0, [definite(piece()) for _ in range(r.randrange(4))])
        return definite(piece())

    def float(self):
        r = self.r
        if r.random() < 0.4:
            info = r.choice([25, 26, 27])
            bits = 8 << info - 24
            digits, top = {25: (10, 31), 26: (23, 255), 27: (52, 2047)}[info]
            e = r.choice([0, 0, 1, top >> 1, top - 1, top, r.randint(0, top)])
            m = r.choice([0, 1, 1 << digits - 1, 1 << r.randrange(digits), r.getrandbits(digits)])
            return (7, info, (r.randrange(2) << bits - 1) | e << digits | m, None)
        b = r.choice(self.DOUBLES)
        narrow = [t for t in ((7, 25, b >> 48 & 0xC000 | b >> 42 & 0x3FFF, None), (7, 26, b >> 32 & 0xC0000000 | b >> 29 & 0x3FFFFFFF, None)) if double(t) == b]
        t = (7, 27, b, None)
        return narrow[0] if narrow and r.random() >= self.loose else r.choice([*narrow, t])

    def leaf(self):
        r = self.r
        k = r.random()
        if k < 0.35:
            n = r.choice(self.ARGUMENTS) if r.random() < 0.9 else r.getrandbits(r.choice([8, 16, 32, 64]))
            return self.argument(r.choice([0, 1]), n)
        if k < 0.65:
            return self.string(r.choice([2, 3]))
        if k < 0.85:
            return self.float()
        n = r.choice([20, 21, 22, 23, 20, 21, 22, 23, 0, 19, 32, 255, r.randrange(256)])
        return (7, 24, n, None) if n > 23 else (7, n, n, None)

    def tree(self, depth):
        r = self.r
        k = r.random()
        if depth <= 0 or k < 0.35:
            return self.leaf()
        depth -= r.randint(1, 3)
        if k < 0.5:
            tag = self.argument(6, r.choice(self.TAGS) if r.random() < 0.3 else r.choice([6, 7, 300]))
            return (*tag[:3], [self.tree(depth)])
        n = r.choice([0, 1, 1, 2, 2, 3, 5])
        if k < 0.7:
            body, major = [self.tree(depth) for _ in range(n)], 4
        else:
            body, major = [], 5
            for _ in range(n):
                if body and (k := r.random()) < 0.15:
                    k = (self.again if k < 0.08 else self.almost)(r.choice(body[::2]))
                else:
                    k = self.tree(r.choice([0, 0, depth]))
                body += [k, self.tree(depth)]
            if r.random() >= self.loose:
                body = sorted_keys((5, 0, 0, body))[3]
        if r.random() < self.loose:
            return (major, 31, 0, body)
        return (*self.argument(major, n)[:3], body)

    def again(self, t):
        """The same value, perhaps with another encoding."""
        if self.r.random() < 0.7 or self.loose == 0:
            return t

        def other(u):
            if u[0] in (0, 1, 6) and u[1] < 27:
                return (u[0], self.r.randint(max(24, node(*u[:1], u[2])[1]), 27), *u[2:])
            return definite(u) if u[1] == 31 else u

        return change(t, other)

    def almost(self, t):
        """Another value that differs in one place."""
        major, info, arg, body = t
        if isinstance(body, list) and body and self.r.random() < 0.6:
            i = self.r.randrange(len(body))
            return (major, info, arg, [*body[:i], self.almost(body[i]), *body[i + 1 :]])
        if major in (0, 1):
            return node(1 - major, arg)
        if major in (2, 3):  # a byte string and a text string are never equal
            return (5 - major, info, arg, body if isinstance(body, bytes) else [(5 - major, *u[1:]) for u in body])
        if major == 6:
            return node(6, 13 - arg if arg in (6, 7) else 6, body)
        if major == 7:
            return (7, info, arg ^ 1, None) if info != 24 or arg > 32 else (7, 0, 0, None)
        return (major, 31, 0, [*body, *[(0, 0, 0, None)] * (major - 3)]) if info == 31 else node(4, 1, [t])

    def mutate(self, x):
        r = self.r
        x = bytearray(x)
        for _ in range(r.choice([1, 1, 2, 4])):
            i = r.randrange(len(x) + 1)
            k = r.random()
            if k < 0.3:
                del x[i : i + r.choice([1, 1, 2, 5])]
            elif k < 0.6:
                x[i:i] = bytes([r.choice(b"\xff\x1c\x1f\x3e\x5f\x7f\x9f\xbf\xdf\xf8\x18\x19\x1a\x1b\x00\x40\x60\x81\xa1\xc2\xf9")])
            elif k < 0.8 and x:
                x[min(i, len(x) - 1)] = r.randrange(256)
            else:
                j = r.randrange(len(x) + 1)
                x[i:i] = x[min(i, j) : max(i, j)][:200]
        return bytes(x)

    def text(self):
        r = self.r
        self.loose = r.choice([0, 0, 0.1, 0.4])
        x = encode(self.tree(r.choice([0, 1, 3, 6, 12])))
        k = r.random()
        if k < 0.02:
            x = r.choice([b"\x81", b"\xc6", b"\xa1\x00", b"\x9f"]) * r.choice([20, 200, 300]) + x
        return self.mutate(x) if k > 0.6 else x


def build():
    """The command that answers for the specification."""
    subprocess.run(
        ["cargo", "build", "-q", "--release", "--locked", "-p", "pruvo-cbor-spec", "--example", "outcomes"], cwd=ROOT, check=True
    )
    meta = subprocess.run(
        ["cargo", "metadata", "--format-version=1", "--no-deps", "--locked"], cwd=ROOT, check=True, stdout=subprocess.PIPE
    ).stdout.decode()
    return [re.search(r'"target_directory":"([^"]+)"', meta).group(1) + "/release/examples/outcomes", DEPTH]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100_000, help="random inputs")
    ap.add_argument("--no-short", action="store_true", help="skip the short inputs")
    args = ap.parse_args()
    if not (BUILD / "cbor2").is_dir():
        sys.exit("run scripts/fetch-cbor-refs.sh first")
    pruvo = build()

    gen = Generator(args.seed)
    inputs = (gen.text() for _ in range(args.count))
    if not args.no_short:
        inputs = itertools.chain(short_texts(), inputs)
    outcomes, known, unknown, total = Counter(), Counter(), {}, 0
    while batch := list(itertools.islice(inputs, BATCH)):
        total += len(batch)
        for x, ((valid, det, _), found) in zip(batch, compare(pruvo, batch)):
            outcomes["valid, deterministic form " + det if valid == "ok" else valid] += 1
            for ref, what, entry in found:
                if entry:
                    known.update((ref, e) for e in entry.split(", "))
                else:
                    unknown.setdefault((ref, what), []).append(x)
    print(f"seed {args.seed}: {total} inputs")
    for k, n in sorted(outcomes.items()):
        print(f"  {n:9} {k}")
    for (ref, entry), n in sorted(known.items()):
        print(f"  {n:9} {ref} differs, explained by ledger {entry}, alone or with others")
    for (ref, what), xs in sorted(unknown.items()):
        print(f"  {len(xs):9} UNEXPLAINED: {what}")
        for x in sorted({minimize(pruvo, x, ref, what) for x in sorted(set(xs), key=lambda x: (len(x), x))[:4]}):
            print(f"            {x.hex()}")
            print(f"              spec {ask(pruvo, [x])[0]}")
            for name, cmd in REFS.items():
                print(f"              {name} {ask(cmd, [x])[0]}")
    sys.exit(1 if unknown else 0)


if __name__ == "__main__":
    main()
