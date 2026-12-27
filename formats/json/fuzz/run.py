#!/usr/bin/env python3
"""Differential fuzzing of the verified JSON parser against yyjson, RapidJSON and Python's json
(formats/json/docs/0001-scope.md, section 5). See README.md in this directory.

Every text goes to all four. The outputs must be the same line, or differ in a way the ledger
explains. Anything else is minimized and printed, and the run fails.
"""

import argparse
import itertools
import random
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SUITE = HERE.parent / "JSONTestSuite" / "test_parsing"
REFS = {
    "yyjson": [str(HERE / "build" / "ref-yyjson")],
    "rapidjson": [str(HERE / "build" / "ref-rapidjson")],
    "python": [sys.executable, str(HERE / "refs" / "pyjson.py")],
}
BATCH = 200_000

# Every text over each alphabet, up to the length.
SHORT = [
    ('[]{},:"1 ', 6),
    ("0123-+.eE ", 5),
    ('"\\u0dDbn/', 6),
    ("truefalsn", 5),
    ("nul []", 6),
    ("\x00\t\n\x0b\r 1[]", 4),
    ("[1,]}\ufeff\u00a0\x7f", 5),
]
# Every string of up to 4 of these bytes: both sides of each edge in the table of well-formed UTF-8.
EDGES = bytes.fromhex("1f 22 41 5c 7f 80 8f 90 9f a0 bf c0 c1 c2 df e0 e1 ec ed ee ef f0 f1 f3 f4 f5 ff")


ESCAPE = re.compile(rb"\\(?:u[dD][89abAB]..(\\u[dD][c-fC-F]..)?|u[dD][c-fC-F]..|u....|.)", re.S)
LONE = re.compile("<D[89A-F]..>")
EXPONENT = re.compile(rb"""("(?:\\.|[^"\\])*"|'[^']*')|[eE]\+?([0-9]+)""", re.S)


def plain_escapes(x):
    """An accepted text with every lone surrogate escape replaced by \\uFFFD."""

    def fix(m):
        lone = m[0][1:3].lower() == b"ud" and m[0][3:4].lower() in b"89abcdef" and not m[1]
        return b"\\uFFFD" if lone else m[0]

    return ESCAPE.sub(fix, x)


def small_exponents(x):
    """An accepted text, or a value, with every exponent above 308 replaced by e0."""
    return EXPONENT.sub(lambda m: m[0] if m[1] or int(m[2]) <= 308 else b"e0", x)


# What the ledger explains: the entry, the parsers that reject such a text, and what takes its cause
# out of an accepted text and out of the value.
LEDGER = [
    ("0002", ("yyjson", "rapidjson"), plain_escapes, lambda v: LONE.sub("<FFFD>", v)),
    ("0003", ("rapidjson",), small_exponents, lambda v: small_exponents(v.encode()).decode()),
]


def explained(name, text, value):
    """The entries that may explain why a parser rejects an accepted text, with the text and the
    value once their causes are gone."""
    entries = []
    for entry, parsers, fix_text, fix_value in LEDGER:
        if name in parsers and fix_value(value) != value:
            entries.append(entry)
            text, value = fix_text(text), fix_value(value)
    return ", ".join(entries), text, value


def strict_rule(value):
    """The strict profile of a value, as pruvo's driver writes it, read off the line again."""
    names, unique, sur, non = [], True, False, False
    i = 0
    while i < len(value):
        c = value[i]
        if c == "{":
            names.append(set())
        elif c == "}":
            names.pop()
        elif c == "'":
            j = value.index("'", i + 1)
            text = value[i : j + 1]
            for cp in re.findall(r"<([0-9A-F]+)>", text):
                n = int(cp, 16)
                sur |= 0xD800 <= n <= 0xDFFF
                non |= 0xFDD0 <= n <= 0xFDEF or n & 0xFFFE == 0xFFFE
            if value[j + 1 : j + 2] == ":":
                unique &= text not in names[-1]
                names[-1].add(text)
            i = j
        i += 1
    if not unique:
        return "IJSON-UNIQUE-NAMES"
    if sur:
        return "IJSON-NO-SURROGATES"
    return "IJSON-NO-NONCHARACTERS" if non else "ok"


def ask(cmd, texts):
    """One line of output for each text."""
    data = "".join(x.hex() + "\n" for x in texts).encode()
    r = subprocess.run(cmd, input=data, stdout=subprocess.PIPE)
    lines = r.stdout.decode().split("\n")[:-1]
    if r.returncode != 0 or len(lines) != len(texts):
        if len(texts) == 1:
            return [f"crash {r.returncode}"]
        mid = len(texts) // 2
        return ask(cmd, texts[:mid]) + ask(cmd, texts[mid:])
    return lines


def compare(pruvo, texts):
    """For each text, pruvo's verdict or value, its rule, and the list of differences: (parser,
    pattern, ledger entry or None)."""
    ours = [line.rpartition(" ")[::2] for line in ask(pruvo, texts)]
    theirs = {name: ask(cmd, texts) for name, cmd in REFS.items()}
    found = [[] for _ in texts]
    for i, (verdict, rule) in enumerate(ours):
        if verdict not in ("reject", "limit") and strict_rule(verdict) != rule:
            found[i].append(("strict", f"strict profile {rule}, expected {strict_rule(verdict)}", None))
    for name in REFS:
        differ = [i for i, (verdict, _) in enumerate(ours) if theirs[name][i] != verdict]
        # The ledger explains a rejection only if the parser reads the right value once the cause is
        # gone, so that nothing else the text holds is hidden.
        maybe = {}
        for i in differ:
            if theirs[name][i] == "reject" and ours[i][0] != "limit":
                entries, text, value = explained(name, texts[i], ours[i][0])
                if entries:
                    maybe[i] = entries, text, value
        reread = dict(zip(maybe, ask(REFS[name], [text for _, text, _ in maybe.values()])))
        for i in differ:
            entry = maybe[i][0] if i in maybe and reread[i] == maybe[i][2] else None
            found[i].append((name, f"pruvo {kind(ours[i][0])}, {name} {kind(theirs[name][i])}", entry))
    for (verdict, rule), differences in zip(ours, found):
        yield verdict, rule, differences


def kind(answer):
    return answer if answer in ("reject", "limit") or answer.startswith("crash") else "accept"


def minimize(pruvo, x, ref, pattern):
    """A shorter text with the same unexplained difference."""

    def same(y):
        _, _, found = next(compare(pruvo, [y]))
        return (ref, pattern, None) in found

    size = max(1, len(x) // 2)
    while True:
        i, smaller = 0, False
        while i < len(x):
            y = x[:i] + x[i + size :]
            if y != x and same(y):
                x, smaller = y, True
            else:
                i += size
        if size > 1:
            size //= 2
        elif not smaller:
            return x


# --- Texts ----------------------------------------------------------------------------------------


def short_texts():
    for alphabet, longest in SHORT:
        for n in range(longest + 1):
            for t in itertools.product(alphabet, repeat=n):
                yield "".join(t).encode()
    for n in range(5):
        for t in itertools.product(EDGES, repeat=n):
            yield b'"' + bytes(t) + b'"'


class Generator:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.suite = [p.read_bytes() for p in sorted(SUITE.iterdir()) if p.stat().st_size < 5000]

    def ws(self):
        return "".join(self.r.choices(" \t\n\r", k=self.r.choice([0, 0, 0, 1, 2])))

    def number(self):
        r = self.r

        def digits(lo, hi):
            return "".join(r.choices("0123456789", k=r.randint(lo, hi)))

        s = r.choice(["", "-"]) + r.choice(["0", r.choice("123456789") + digits(0, r.choice([1, 3, 25]))])
        if r.random() < 0.4:
            s += "." + digits(1, r.choice([2, 20]))
        if r.random() < 0.4:
            s += r.choice("eE") + r.choice(["", "+", "-"]) + digits(1, 4)
        return s

    def string(self):
        r = self.r
        s = ""
        for _ in range(r.choice([0, 1, 1, 2, 3, 8, 40])):
            k = r.random()
            if k < 0.5:
                s += r.choice("abc /'<\x7f")
            elif k < 0.6:
                s += "\\" + r.choice('"\\/bfnrt')
            elif k < 0.7:
                s += chr(r.choice([0x80, 0xE9, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFEFF, 0xFDD0, 0xFFFF, 0x10000, 0x10FFFF]))
            elif k < 0.8:
                c = 0x10000 + r.randrange(0x100000)
                hi, lo = 0xD800 + ((c - 0x10000) >> 10), 0xDC00 + ((c - 0x10000) & 0x3FF)
                s += f"\\u{hi:04x}\\u{lo:04X}"
            elif k < 0.85:
                s += f"\\u{r.choice([0xD800, 0xDBFF, 0xDC00, 0xDFFF]):04X}"
            else:
                s += f"\\u{r.choice([0, 0x1F, 0x22, 0x5C, 0x61, 0xFFFE, r.randrange(0xD800)]):04x}"
        return f'"{s}"'

    def value(self, depth):
        r = self.r
        k = r.random()
        if depth <= 0 or k < 0.5:
            return r.choice([self.number, self.string, lambda: r.choice(["true", "false", "null"])])()
        parts = [self.value(depth - r.randint(1, 3)) for _ in range(r.choice([0, 1, 2, 3, 5]))]
        if k < 0.75:
            return "[" + self.ws() + ",".join(self.ws() + p + self.ws() for p in parts) + "]"
        names = [r.choice(['"a"', '"\\u0061"', '"b"', '""', self.string()]) for _ in parts]
        return "{" + self.ws() + ",".join(
            self.ws() + n + self.ws() + ":" + self.ws() + p + self.ws() for n, p in zip(names, parts)
        ) + "}"

    def mutate(self, x):
        r = self.r
        x = bytearray(x)
        for _ in range(r.choice([1, 1, 2, 4])):
            i = r.randrange(len(x) + 1)
            k = r.random()
            if k < 0.3:
                del x[i : i + r.choice([1, 1, 2, 5])]
            elif k < 0.6:
                x[i:i] = r.choice([b"[", b"]", b"{", b"}", b",", b":", b'"', b"\\", b"0", b"-", b".", b"e", b" ", b"\0", b"\xef\xbb\xbf", b"\xff", b"\\u", b"//"])
            elif k < 0.8 and x:
                x[min(i, len(x) - 1)] = r.randrange(256)
            else:
                j = r.randrange(len(x) + 1)
                x[i:i] = x[min(i, j) : max(i, j)][:200]
        return bytes(x)

    def text(self):
        r = self.r
        k = r.random()
        if k < 0.15:
            return self.mutate(r.choice(self.suite))
        x = (self.ws() + self.value(r.choice([0, 1, 3, 6, 12])) + self.ws()).encode()
        if k < 0.2:
            n = r.randint(1, 300)
            x = b"[" * n + x + b"]" * n
        return self.mutate(x) if k > 0.6 else x


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100_000, help="random texts")
    ap.add_argument("--no-short", action="store_true", help="skip the short texts")
    args = ap.parse_args()
    if not SUITE.is_dir():
        sys.exit("run scripts/fetch-jsontestsuite.sh first")
    if not (HERE / "build" / "ref-rapidjson").exists():
        sys.exit("run scripts/fetch-json-refs.sh first")
    subprocess.run(
        ["cargo", "build", "-q", "--release", "--locked", "-p", "pruvo-json", "--example", "dump"], cwd=ROOT, check=True
    )
    meta = subprocess.run(
        ["cargo", "metadata", "--format-version=1", "--no-deps", "--locked"], cwd=ROOT, check=True, stdout=subprocess.PIPE
    ).stdout.decode()
    target = re.search(r'"target_directory":"([^"]+)"', meta).group(1)
    pruvo = [f"{target}/release/examples/dump"]

    gen = Generator(args.seed)
    texts = (gen.text() for _ in range(args.count))
    if not args.no_short:
        texts = itertools.chain(short_texts(), texts)
    outcomes, known, unknown, total = Counter(), Counter(), {}, 0
    while batch := list(itertools.islice(texts, BATCH)):
        total += len(batch)
        for x, (verdict, rule, found) in zip(batch, compare(pruvo, batch)):
            accepted = verdict not in ("reject", "limit")
            outcomes[("accepted, strict profile " if accepted else "") + rule] += 1
            for ref, pattern, entry in found:
                if entry:
                    known[(entry, pattern)] += 1
                else:
                    unknown.setdefault((ref, pattern), []).append(x)
    print(f"seed {args.seed}: {total} texts, Python {sys.version.split()[0]}")
    for k, n in sorted(outcomes.items()):
        print(f"  {n:9} {k}")
    for (entry, pattern), n in sorted(known.items()):
        print(f"  {n:9} explained by ledger {entry}: {pattern}")
    for (ref, pattern), xs in sorted(unknown.items()):
        print(f"  {len(xs):9} UNEXPLAINED: {pattern}")
        shortest = sorted(set(xs), key=len)[:4]
        for x in sorted({minimize(pruvo, x, ref, pattern) for x in shortest}):
            print(f"            {x!r}")
            print(f"              pruvo {ask(pruvo, [x])[0]}")
            for name, cmd in REFS.items():
                print(f"              {name} {ask(cmd, [x])[0]}")
    sys.exit(1 if unknown else 0)


if __name__ == "__main__":
    main()
