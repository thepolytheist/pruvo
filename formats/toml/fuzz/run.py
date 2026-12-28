#!/usr/bin/env python3
"""Differential fuzzing of the verified TOML parser against tomli, toml-rs, toml++ and BurntSushi/toml
(formats/toml/docs/0001-scope.md, section 5). See README.md in this directory.

Every text goes to all five. The outputs must be the same line once what TOML leaves to the parser is
taken out, or differ in a way the ledger explains. Anything else is minimized and printed, and the run
fails.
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
SUITE = HERE.parent / "toml-test" / "tests"
BUILD = HERE / "build"
REFS = {
    "tomli": [sys.executable, str(HERE / "refs" / "pytomli.py")],
    "toml-rs": [str(BUILD / "ref-toml-rs")],
    "toml++": [str(BUILD / "ref-tomlplusplus")],
    "BurntSushi": [str(BUILD / "ref-burntsushi")],
}
BATCH = 100_000

# Every text that is one of these prefixes, then up to so many of these pieces, then the suffix.
SHORT = [
    ("", list("a1.\"'= \n#[]"), 5, ""),
    ("a=", list("019_+-.exobna"), 4, ""),
    ("a=", list("[]{},1 \n#b="), 5, ""),
    ("a=", list("\"'\\\nx \t"), 6, ""),
    ('a="""', ["\\", '"', "\n", "\r\n", "\r", " ", "x"], 5, '"""'),
    ("a='''", ["\\", "'", "\n", "\r\n", "\r", "x"], 5, "'''"),
    ('a="\\', list("uUxebD0189Ff"), 5, '"'),
    ("a=07:3", list("0125:.Zz+- "), 5, ""),
    ("a=1979-05-27", ["T", "t", " ", "07", ":", "32", ".5", "Z", "-", "+", "24"], 5, ""),
    ("", ["\x00", "\x08", "\t", "\x0b", "\r", "\n", "#", "a=1", "\x7f", "\x80", "\ufeff"], 5, ""),
]
# Every document of up to 4 of these lines: headers, dotted keys and inline tables that meet.
LINES = (
    "[a]|[b]|[a.b]|[a.b.c]|[a.c]|[b.a]|[[a]]|[[a.b]]|[[a.b.c]]|[[b]]|a=1|b=1|a.b=1|a.b.c=1|b.c=1"
    "|a={}|a={b.c=1}|b=[{c=1}]|a.b={c=1}|b.a.c=1"
).split("|")
# Every string of up to 3 of these bytes, and of 4 that start with one above 0xDF: both sides of each
# edge in the table of well-formed UTF-8.
EDGES = bytes.fromhex("1f 22 41 5c 7f 80 8f 90 9f a0 bf c0 c1 c2 df e0 e1 ec ed ee ef f0 f1 f3 f4 f5 ff")


# --- What TOML leaves to the parser -----------------------------------------------------------------


def cut_fractions(digits):
    """A value with every fraction of a second cut to so many digits."""
    pattern = re.compile(r"(T..:..:..\.\d{%d})\d+" % digits)
    zeros = re.compile(r"(T..:..:..(?:\.\d*[1-9])?)\.?0+(?!\d|:)")
    return lambda v: zeros.sub(r"\1", pattern.sub(r"\1", v))


def line_ends(v):
    """A value with every CRLF in it written as LF, and any more CRs before it left out."""
    return re.sub("(?:<D>)+<A>", "<A>", v)


# How each parser's value may differ from the exact one, as a function that takes both to the same line.
ALLOWED = {
    "tomli": lambda v: line_ends(cut_fractions(6)(v)),
    "toml-rs": cut_fractions(9),
    "toml++": lambda v: line_ends(cut_fractions(9)(v)),
    "BurntSushi": lambda v: line_ends(cut_fractions(9)(v)),
}


# --- What the ledger explains -----------------------------------------------------------------------

TOKEN = re.compile(
    r'(?P<string>"""(?:\\.|[^\\])*?"{3,5}(?!")|\'\'\'.*?\'{3,5}(?!\')|"(?:\\.|[^"\\\n])*"|\'[^\'\n]*\')'
    r"|(?P<comment>#[^\n]*)|(?P<space>[ \t\r]+)|(?P<mark>[\n\[\]{},=])"
    r"|(?P<bare>\d{4}-\d\d-\d\d [0-9][^\s#\[\]{},=\x22\x27]*|[^\s#\[\]{},=\x22\x27]+)|(?P<other>.)",
    re.S,
)


def fix_tokens(on_value=None, on_key=None, inline_ends=False):
    """Applies `on_value` to each number, date and time of a text, and `on_key` to each quoted key part.
    With `inline_ends`, the newlines and comments around the `=` of an inline table's keys are left out."""

    def on_text(x):
        try:
            s = x.decode()
        except UnicodeDecodeError:
            return x
        out, nest, key = [], [], True
        for m in TOKEN.finditer(s):
            t = m[0]
            if m.lastgroup == "bare" and not key and on_value:
                t = on_value(t)
            elif m.lastgroup == "string" and key and on_key:
                t = on_key(t)
            elif m.lastgroup == "mark":
                if t == "=":
                    key = False
                elif t == "\n":
                    key = key or not nest
                elif t in "[{" and not key:
                    nest.append(t)
                    key = t == "{"
                elif t == "," and nest:
                    key = nest[-1] == "{"
                elif t in "]}" and nest:
                    nest.pop()
                    key = False
            if inline_ends and nest and nest[-1] == "{":
                blank = m.lastgroup in ("space", "comment") or t == "\n"
                if blank and out and out[-1] == "=":
                    continue
                if t == "=":
                    while out and (out[-1].isspace() or out[-1].startswith("#")):
                        out.pop()
            out.append(t)
        return "".join(out).encode()

    return on_text


def number(t):
    try:
        return int(t, 0) if re.fullmatch("0[xob].*", t) else int(t)
    except ValueError:
        return None


def small_integer(t):
    n = number(t)
    return t if n is None or -(2**63) <= n < 2**63 else "0"


def finite(t):
    if not re.fullmatch(r"[+-]?\d[\d_]*(\.[\d_]+)?([eE][+-]?[\d_]+)?", t) or number(t) is not None:
        return t
    return "1.0" if abs(float(t)) == float("inf") else t


def close_offset(t):
    """An offset that does not exist, as one that does."""
    m = re.fullmatch(r"(.{10}[Tt ].*[+-])(\d\d):(\d\d)", t)
    return m[1] + "00:00" if m and (m[2] > "23" or m[3] > "59") else t


# The entry, the parsers it is about, whether pruvo and they accept such a text, and what takes its
# cause out of the text. The entry explains a difference only if, once it has, they agree.
NOT_TOMLI = ("toml-rs", "toml++", "BurntSushi")
LEDGER = [
    ("0002", NOT_TOMLI, False, True, lambda x: x.removeprefix(b"\xef\xbb\xbf")),
    ("0003", ("tomli", "toml++", "BurntSushi"), True, False,
     fix_tokens(lambda t: re.sub(r"^((?:.{10}[Tt ])?\d\d:\d\d:)60", r"\g<1>59", t))),
    ("0004", NOT_TOMLI, True, False, fix_tokens(small_integer)),
    ("0005", NOT_TOMLI, True, False, fix_tokens(finite)),
    ("0006", ("tomli",), True, False, fix_tokens(lambda t: re.sub(r"^0000-", "0004-", t))),
    ("0007", ("BurntSushi",), False, True, fix_tokens(close_offset)),
    ("0010", ("toml-rs",), False, True, fix_tokens(inline_ends=True)),
    ("0011", ("BurntSushi",), True, True, fix_tokens(on_key=lambda t: '"empty"' if t in ('""', "''") else t)),
    ("0013", ("BurntSushi",), False, True, lambda x: re.sub(rb'(?:\\\\)+(?="{6})', b"x", x)),
]

# Where a parser takes documents that break the table rule: the entry explains that only if tomli and
# toml++ both reject the document, with every number, date and time in it replaced by 1.
TABLE_RULE = {"toml-rs": "0009", "BurntSushi": "0008"}
ONES = fix_tokens(lambda t: "1")


def mixed_paths(value):
    """Whether some path of keys, an array's elements not told apart, holds an array in one place of the
    value and a table in another. BurntSushi/toml records what a path holds once (entry 0012), and that
    explains a difference only if the other three parsers read pruvo's value."""
    kinds, path = {}, []
    for t in re.findall(r"'[^']*':?|[\[\]{},]", value):
        if t[-1] == ":":
            path.append(t)
        elif t in "[{":
            if kinds.setdefault("".join(path), t) != t:
                return True
            path.append(t if t == "{" else "")
        elif t in "]}":
            path.pop()
        elif t == "," and path and path[-1][-1:] == ":":
            path.pop()
    return False


def ask(cmd, texts):
    """One line of output for each text."""
    data = "".join(x.hex() + "\n" for x in texts).encode()
    r = subprocess.run(cmd, input=data, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    lines = r.stdout.decode().split("\n")[:-1]
    if r.returncode != 0 or len(lines) != len(texts):
        if len(texts) == 1:
            return [f"crash {r.returncode}"]
        mid = len(texts) // 2
        return ask(cmd, texts[:mid]) + ask(cmd, texts[mid:])
    return lines


def kind(answer):
    return answer if answer in ("reject", "limit") or answer.startswith("crash") else "accept"


def explain(pruvo, name, texts, ours, theirs):
    """The ledger entries that explain each difference between pruvo and the parser `name`, or None.
    Takes one cause out at a time, until the two agree or no entry is about what is left."""
    entries = [[] for _ in texts]
    done = [None] * len(texts)
    left = list(range(len(texts)))
    texts, ours, theirs = list(texts), list(ours), list(theirs)
    while left:
        again = []
        for i in left:
            for entry, parsers, we, they, fix in LEDGER:
                verdicts = kind(ours[i]), kind(theirs[i])
                if name not in parsers or verdicts != ("accept" if we else "reject", "accept" if they else "reject"):
                    continue
                y = fix(texts[i])
                if y != texts[i]:
                    entries[i].append(entry)
                    texts[i] = y
                    again.append(i)
                    break
        if not again:
            break
        new = [texts[i] for i in again]
        ours_new = [line.rpartition(" ")[0] for line in ask(pruvo, new)]
        left = []
        for i, a, b in zip(again, ours_new, ask(REFS[name], new)):
            ours[i], theirs[i] = a, b
            if ALLOWED[name](a) == ALLOWED[name](b):
                done[i] = ", ".join(sorted(set(entries[i])))
            else:
                left.append(i)
    if name in TABLE_RULE:
        maybe = [i for i, d in enumerate(done) if d is None and ours[i] == "reject" and kind(theirs[i]) == "accept"]
        ones = [ONES(texts[i]) for i in maybe]
        for i, a, b, c in zip(maybe, ask(pruvo, ones), ask(REFS["tomli"], ones), ask(REFS["toml++"], ones)):
            if a in ("reject TOML-KEY", "reject TOML-TABLE") and b == c == "reject":
                done[i] = ", ".join(sorted({*entries[i], TABLE_RULE[name]}))
    return done


def compare(pruvo, texts):
    """For each text, pruvo's verdict or value, its rule, and the list of differences: (parser,
    pattern, ledger entries or None)."""
    with ThreadPoolExecutor(4) as pool:
        ours, *theirs = pool.map(lambda cmd: ask(cmd, texts), [pruvo, *REFS.values()])
    ours = [line.rpartition(" ")[::2] for line in ours]
    theirs = dict(zip(REFS, theirs))
    found = [[] for _ in texts]
    for name, lines in theirs.items():
        same = ALLOWED[name]
        differ = [i for i, (v, _) in enumerate(ours) if lines[i] != v and same(lines[i]) != same(v)]
        entries = explain(
            pruvo, name, [texts[i] for i in differ], [ours[i][0] for i in differ], [lines[i] for i in differ]
        )
        for i, entry in zip(differ, entries):
            verdict, rule = ours[i]
            if name == "BurntSushi" and entry is None and mixed_paths(verdict):
                if all(ALLOWED[n](theirs[n][i]) == ALLOWED[n](verdict) for n in REFS if n != name):
                    entry = "0012"
            how = rule if verdict == "reject" else kind(verdict)
            found[i].append((name, f"pruvo {how}, {name} {kind(lines[i])}", entry))
    for (verdict, rule), differences in zip(ours, found):
        yield verdict, rule, differences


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
    for prefix, pieces, longest, suffix in SHORT:
        for n in range(longest + 1):
            for t in itertools.product(pieces, repeat=n):
                yield (prefix + "".join(t) + suffix).encode()
    for n in range(1, 5):
        for t in itertools.product(LINES, repeat=n):
            yield "\n".join(t).encode()
    for n in range(5):
        for t in itertools.product(EDGES, repeat=n):
            if n < 4 or t[0] >= 0xE0:
                yield b"a='" + bytes(t) + b"'"


class Generator:
    def __init__(self, seed):
        self.r = random.Random(seed)
        names = (SUITE / "files-toml-1.1.0").read_text().split()
        files = [SUITE / n for n in names if n.endswith(".toml")]
        self.suite = [p.read_bytes() for p in files if p.stat().st_size < 3000]

    def ws(self):
        return self.r.choice(["", "", "", " ", "\t", "  "])

    def gap(self):
        """White space where newlines and comments may stand."""
        return self.ws() + self.r.choice(["", "", "", "\n", "\r\n", "# ]}\n", "\n\n "])

    def digits(self, lo, hi):
        s = "".join(self.r.choices("0123456789", k=self.r.randint(lo, hi)))
        if len(s) > 2 and self.r.random() < 0.2:
            i = self.r.randrange(1, len(s))
            s = s[:i] + "_" + s[i:]
        return s

    def number(self):
        r = self.r
        k = r.random()
        if k < 0.1:
            return r.choice(["", "+", "-"]) + r.choice(["inf", "nan"])
        if k < 0.3:
            p, d = r.choice([("0x", "0123456789abcdefABCDEF"), ("0o", "01234567"), ("0b", "01")])
            return p + "".join(r.choices(d, k=r.choice([1, 2, 5, 16, 21, 64])))
        if k < 0.35:
            return r.choice(["", "-", "+"]) + str(2**63 + r.randint(-2, 2))
        s = r.choice(["", "-", "+"]) + r.choice(["0", r.choice("123456789") + self.digits(0, r.choice([1, 3, 25]))])
        if r.random() < 0.4:
            s += "." + self.digits(1, r.choice([2, 20]))
        if r.random() < 0.4:
            s += r.choice("eE") + r.choice(["", "+", "-"]) + self.digits(1, r.choice([1, 2, 3, 3, 4]))
        return s

    def date_time(self):
        r = self.r
        y = r.choice([0, 1, 4, 1900, 1970, 2000, 2023, 2024, 9999])
        date = f"{y:04}-{r.choice([0, 1, 2, 2, 2, 4, 12, 13]):02}-{r.choice([0, 1, 28, 29, 30, 31, 32]):02}"
        time = f"{r.choice([0, 7, 12, 23, 23, 24]):02}:{r.choice([0, 32, 59, 59, 60]):02}"
        if r.random() < 0.7:
            time += f":{r.choice([0, 9, 59, 60, 60, 61]):02}"
        if r.random() < 0.4:
            time += "." + "".join(r.choices("0059", k=r.choice([1, 3, 6, 7, 9, 10, 20])))
        k = r.random()
        if k < 0.2:
            return date
        if k < 0.4:
            return time
        s = date + r.choice("TTt ") + time
        if k < 0.6:
            return s
        return s + r.choice(["Z", "z", "+00:00", "-00:00", f"{r.choice('+-')}{r.choice([0, 7, 23, 24]):02}:{r.choice([0, 30, 59, 60]):02}"])

    def string(self, multi=True):
        r = self.r
        q = r.choice(['"', "'", '"""', "'''"] if multi else ['"', "'"])
        s = ""
        for _ in range(r.choice([0, 1, 1, 2, 3, 8, 30])):
            k = r.random()
            if k < 0.5:
                s += r.choice("abc /#[]{}=,<\t")
            elif k < 0.6:
                s += chr(r.choice([0x7F, 0x80, 0xE9, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFEFF, 0xFFFF, 0x10000, 0x10FFFF]))
            elif len(q) == 3 and k < 0.8:
                s += r.choice(["\n", "\r\n", "\\\n", "\\  \n\n  ", "\\ \r\n ", q[0], q[0] * 2, "\r"])
            elif q[0] == '"':
                n = r.choice([0, 0x1F, 0x22, 0x5C, 0x61, 0x7F, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, 0xFFFFFFFF])
                s += r.choice(
                    ["\\" + r.choice('"\\bfnrte'), f"\\x{n & 255:02x}", f"\\u{n & 0xFFFF:04X}", f"\\U{n:08x}", "\\" + r.choice("asv/' ")]
                )
        return q + s + q

    def key(self, longest=3):
        r = self.r
        return (self.ws() + "." + self.ws()).join(
            r.choice(["a", "a", "a", "b", "b", "c", '"a"', "'b'", '"\\u0061"', "1", "-", '""', self.string(False)])
            for _ in range(r.randint(1, longest))
        )

    def value(self, depth):
        r = self.r
        k = r.random()
        if depth <= 0 or k < 0.5:
            return r.choice([self.number, self.string, self.date_time, lambda: r.choice(["true", "false"])])()
        parts = range(r.choice([0, 1, 1, 2, 3]))
        table = k >= 0.75
        s = "{" if table else "["
        for _ in parts:
            s += self.gap()
            if table:
                s += self.key(2) + self.ws() + "=" + self.ws()
            s += self.value(depth - r.randint(1, 3)) + self.gap() + ","
        if parts and r.random() < 0.7:
            s = s[:-1]
        return s + self.gap() + ("}" if table else "]")

    def line(self):
        r = self.r
        k = r.random()
        if k < 0.25:
            s = "[" + self.ws() + self.key() + self.ws() + "]"
        elif k < 0.4:
            s = "[[" + self.ws() + self.key() + self.ws() + "]]"
        elif k < 0.95:
            s = self.key() + self.ws() + "=" + self.ws() + self.value(r.choice([0, 0, 1, 3, 6]))
        else:
            s = ""
        return self.ws() + s + self.ws() + r.choice(["", "", "", '# "é'])

    def mutate(self, x):
        r = self.r
        x = bytearray(x)
        for _ in range(r.choice([1, 1, 2, 4])):
            i = r.randrange(len(x) + 1)
            k = r.random()
            if k < 0.3:
                del x[i : i + r.choice([1, 1, 2, 5])]
            elif k < 0.6:
                x[i:i] = r.choice(
                    [b"[", b"]", b"{", b"}", b",", b"=", b'"', b"'", b"\\", b"0", b"-", b"_", b".", b"e", b" ", b"\n", b"\r", b"#", b"\0", b"\x7f", b"\xef\xbb\xbf", b"\xff", b'"""', b"'''"]
                )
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
        if k < 0.35:
            return "\n".join(r.choices(LINES, k=r.randint(4, 8))).encode()
        x = r.choice(["\n", "\n", "\r\n"]).join(self.line() for _ in range(r.choice([1, 1, 2, 3, 6]))).encode()
        if k < 0.37:
            n = r.randint(1, 60)
            x = b"a=" + b"[" * n + b"1" + b"]" * n + b"\n" + x
        return self.mutate(x) if k > 0.75 else x


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100_000, help="random texts")
    ap.add_argument("--no-short", action="store_true", help="skip the short texts")
    args = ap.parse_args()
    if not SUITE.is_dir():
        sys.exit("run scripts/fetch-toml-test.sh first")
    if not (BUILD / "ref-burntsushi").exists():
        sys.exit("run scripts/fetch-toml-refs.sh first")
    subprocess.run(
        ["cargo", "build", "-q", "--release", "--locked", "-p", "pruvo-toml", "--example", "toml_dump"],
        cwd=ROOT,
        check=True,
    )
    meta = subprocess.run(
        ["cargo", "metadata", "--format-version=1", "--no-deps", "--locked"], cwd=ROOT, check=True, stdout=subprocess.PIPE
    ).stdout.decode()
    target = re.search(r'"target_directory":"([^"]+)"', meta).group(1)
    pruvo = [f"{target}/release/examples/toml_dump"]

    gen = Generator(args.seed)
    texts = (gen.text() for _ in range(args.count))
    if not args.no_short:
        texts = itertools.chain(short_texts(), texts)
    outcomes, known, unknown, total = Counter(), Counter(), {}, 0
    while batch := list(itertools.islice(texts, BATCH)):
        total += len(batch)
        for x, (verdict, rule, found) in zip(batch, compare(pruvo, batch)):
            outcomes["accepted" if rule == "ok" else rule] += 1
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
