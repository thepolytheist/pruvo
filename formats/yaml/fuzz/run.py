#!/usr/bin/env python3
"""Differential fuzzing of the verified YAML parser against libfyaml, saphyr, eemeli/yaml, snakeyaml-engine
and libyaml (formats/yaml/docs/0001-scope.md, section 7). See README.md in this directory.

Every text goes to all six. Pruvo's answer must be that of at least three of the other five, or the ledger
must explain why it is not. Anything else is minimized and printed, and the run fails.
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
SUITE = HERE.parent / "yaml-test-suite"
BUILD = HERE / "build"
JAVA = ["java", "-XX:+UseSerialGC", "-Xss8m", "-cp", f"{BUILD}/snakeyaml-engine.jar:{BUILD}/snakeyaml"]
REFS = {
    "libfyaml": [str(BUILD / "ref-libfyaml")],
    "saphyr": [str(BUILD / "ref-saphyr")],
    "eemeli": ["node", str(BUILD / "eemeli" / "index.js")],
    "snakeyaml": [*JAVA, "SnakeYaml"],
    "libyaml": [str(BUILD / "ref-libyaml")],
}
# How many of them must give Pruvo's answer. Three of five include one that is not of libyaml's family,
# as snakeyaml-engine is.
MAJORITY = 3
BATCH = 100_000

# Every text that is one of these prefixes, then up to so many of these pieces, then the suffix.
SHORT = [
    ("", ["a", " ", "\n", "-", "?", ":", "#", "|", '"', "[", "]", ","], 5, "\n"),
    ("", ["a", "- ", "? ", ": ", "\n", "\n ", "\n  ", "&a ", "*a ", "!t ", "|", "'"], 5, "\n"),
    ("", ["a", ": ", "\n", " ", "[", "]", "{", "}", ",", "? "], 6, "\n"),
    ("", ["a", " ", "\n", "\t", "- ", ": ", "|\n", "#"], 6, "\n"),
    ("|", ["a", " ", "\n", "-", "+", "1", "2", "#", "\t"], 6, "\n"),
    ("- >", ["a", " ", "\n", "-", "+", "2", "#", "\t"], 6, "\n"),
    (">\n", ["a", " ", "\n", "\t", "...", "- "], 7, ""),
    ('"', ["a", " ", "\n", "\\", "\t", '"', "\r"], 6, '"\n'),
    ("- '", ["a", " ", "\n", "'", "\t", ": "], 6, "'\n"),
    ('"\\', list("xuU0123dDF89aefnN_LP/ \t"), 4, '"\n'),
    ("", ["---", "...", "\n", " ", "a", "%YAML 1.2", "%TAG ! !b", "#", "\ufeff", "- "], 6, "\n"),
    ("%", ["YAML", "TAG", " ", "1.2", "1.3", "2", ".", "!", "!e!", "\n%", "#", "a:"], 4, "\n---\na\n"),
    ("%TAG !e! a:\n---\n", ["!", "e", "<", ">", "a:", "%21", "%", " ", "{", ","], 5, "\n"),
    ("a", ["\x01", "\x07", "\x7f", "\x80", "\x85", "\xa0", "\u2028", "\ufeff", "\uffff", "\U0010ffff", "\n", ":"], 4, "\n"),
]


# --- Asking -----------------------------------------------------------------------------------------


def ask(cmd, texts):
    """One line of output for each text, which is bytes."""
    data = "".join(x.hex() + "\n" for x in texts).encode()
    r = subprocess.run(cmd, input=data, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    lines = r.stdout.decode().split("\n")[:-1]
    if r.returncode != 0 or len(lines) != len(texts):
        if len(texts) == 1:
            return [f"crash {r.returncode}"]
        mid = len(texts) // 2
        return ask(cmd, texts[:mid]) + ask(cmd, texts[mid:])
    return lines


def driver(example):
    """Build an example of pruvo-yaml, and give the command that runs it."""
    subprocess.run(
        ["cargo", "build", "-q", "--release", "--locked", "-p", "pruvo-yaml", "--example", example], cwd=ROOT, check=True
    )
    meta = subprocess.run(
        ["cargo", "metadata", "--format-version=1", "--no-deps", "--locked"], cwd=ROOT, check=True, stdout=subprocess.PIPE
    ).stdout.decode()
    target = re.search(r'"target_directory":"([^"]+)"', meta).group(1)
    return [f"{target}/release/examples/{example}"]


NAME = re.compile(r"([&*])'([^']*)'")


def numbered(events):
    """The events with the number of each anchor in the stream in place of its name, as saphyr writes them."""
    if "&" not in events and "*" not in events:
        return events
    numbers = {}
    count = itertools.count(1)

    def number(m):
        if m[1] == "&":
            numbers[m[2]] = next(count)
        return f"{m[1]}'{numbers.get(m[2])}'"

    return NAME.sub(number, events)


def aliases_checked(events):
    """`reject` if an alias has no anchor before it in its document. saphyr looks. The others leave it to
    the step after the events, so it is done for them here."""
    if "*" in events:
        for doc in events.split(" +D"):
            seen = set()
            for mark, name in NAME.findall(doc):
                if mark == "&":
                    seen.add(name)
                elif name not in seen:
                    return "reject"
    return events


class Answers:
    """What Pruvo and each of the others say of some texts, which are strings."""

    def __init__(self, pruvo, texts):
        data = [t.encode() for t in texts]
        with ThreadPoolExecutor(len(REFS) + 1) as pool:
            ours, *theirs = pool.map(lambda cmd: ask(cmd, data), [pruvo, *REFS.values()])
        self.ours, self.rules = zip(*(line.rpartition(" ")[::2] for line in ours)) if ours else ((), ())
        self.theirs = dict(zip(REFS, theirs))
        for name, lines in self.theirs.items():
            if name != "saphyr":
                self.theirs[name] = [aliases_checked(x) for x in lines]

    def differ(self, i):
        """The parsers that do not give Pruvo's answer to text `i`."""
        v = self.ours[i]
        return [n for n, lines in self.theirs.items() if lines[i] != (numbered(v) if n == "saphyr" else v)]

    def settled(self, i):
        return len(REFS) - len(self.differ(i)) >= MAJORITY


# --- What the ledger explains -----------------------------------------------------------------------

QUOTED = re.compile(r"(?<![0-9A-Za-z\"'])(?<![0-9A-Za-z]:)(?:\"(?:\\.|[^\"\\])*\"|'(?:''|[^'])*')", re.S)
BREAK = r"(?:\r\n|\r|\n)"


def in_quotes(fix):
    return lambda t: QUOTED.sub(lambda m: fix(m[0]), t)


def without_plain_quotes(t):
    """The quotation marks that are part of a plain scalar become letters."""
    word = r"[^\s\[\]{},\"'][^\s\[\]{},\"']*(?<!:)"
    parts = rf"({QUOTED.pattern}|[&!]\S*|[-?:](?=\s))|(?<!\S)#[^\n]*|({word}\s*)[\"']"
    return re.sub(parts, lambda m: m[2] + "x" if m[2] else m[0], t, flags=re.S)


# What a node at the top or in a block collection may follow.
NODE_START = re.compile(r"(?:\A|\n|[-?:][ \t]|\s[&!]\S*[ \t])[ \t]*\Z")


def indent_flow(t, join=False):
    """The lines inside brackets and quotes, each far enough in for any parent. With `join`, those inside
    brackets are one line, without the comments."""
    out, depth, end = [], 0, 0
    for m in re.finditer(QUOTED.pattern + r"|(?<!\S)#[^\n]*|\r\n?|\n|[^\r\n]", t, re.S):
        x = m[0]
        if x[0] in "\"'" and len(x) > 1:
            x = re.sub(BREAK, " ", x) if join and depth > 0 else re.sub(rf"({BREAK})(?!{BREAK})", r"\1" + 12 * " ", x)
        elif x in ("[", "{") and (depth or NODE_START.search(t, max(0, m.start() - 40), m.start())):
            depth += 1
        elif x in ("]", "}"):
            depth = max(0, depth - 1)
        elif x[0] in "\r\n" and depth > 0:
            x = " " if join else x + 12 * " "
        elif x[0] == "#" and join and depth > 0:
            x = ""
        out += [t[end : m.start()], x]
        end = m.end()
    return "".join(out) + t[end:]


TOP_SCALAR = re.compile(r"\ufeff*(---)?[ \t]*([&!]\S*[ \t]+)*[|>][-+0-9]*[ \t]*([ \t]#.*)?")


def indent_top_scalar(t, first=False):
    """The lines after the header of a block scalar at the top level, each a space further in. With `first`,
    its indentation indicator is left out, and a line stands before the others so that none is needed."""
    out, inside = [], False
    for line in t.split("\n"):
        if re.match(r"(---|\.\.\.)(\s|$)", line):
            inside = False
        header = not inside and TOP_SCALAR.fullmatch(line)
        if inside and line.strip(" "):
            line = " " + line
        if header and first and re.search(r"[|>][-+]?[0-9]", line):
            line = re.sub(r"([|>][-+]?)[0-9]", r"\1", line) + "\n x"
        out.append(line)
        inside = inside or bool(header)
    return "\n".join(out)


def without_empty_documents(t):
    """No `...` before the first document, or after another `...`."""
    out, document = [], False
    for line in t.split("\n"):
        end = re.match(r"\ufeff?\.\.\.(\s|$)", line)
        if end and not document:
            continue
        document = not end and (document or not re.fullmatch(r"[ \t\ufeff]*(#.*)?", line))
        out.append(line)
    return "\n".join(out)


def each(pattern, by, flags=0):
    return lambda t: re.sub(pattern, by, t, flags=flags)


# An entry, the parsers that it is about, and what takes its cause out of a text, in one way or another. It explains
# a text only if, with the cause gone, Pruvo accepts the text and the majority gives its answer.
LEDGER = [
    ("0026", "eemeli", each("\r\n?", "\n")),
    ("0005", "libfyaml saphyr eemeli snakeyaml", lambda t: t if t.endswith(("\n", "\r")) else t + "\n"),
    ("0006", "*", lambda t: indent_top_scalar(t, True)),
    ("0009", "libfyaml eemeli snakeyaml libyaml", lambda t: t[:1] + t[1:].replace("\ufeff", "x"), lambda t: t[:1] + t[1:].replace("\ufeff", "")),
    ("0010", "*", lambda t: t.replace("\t", " "), lambda t: t.replace("\t", "x"), each(r"(?<=\n) *\t[ \t]*(?=#|\n|\Z)", ""),
     each(r"(^|\S)[ \t]*\t[ \t]*(?=\S)", r"\1 ", re.M), each(r"\n\t", "\n x")),
    ("0011", "*", in_quotes(each(rf"({BREAK}[ \t]*)(?=\\{BREAK})", r"\1x"))),
    ("0022", "eemeli snakeyaml libyaml", without_empty_documents),
    ("0023", "libfyaml snakeyaml libyaml", indent_top_scalar),
    ("0033", "libfyaml eemeli snakeyaml", each(r"^ +$", "", re.M)),
    ("0024", "libfyaml", each(r"(?<=[-?:])[ \t]*(?=\n\.\.\.(\s|$))", " x")),
    ("0017", "libfyaml snakeyaml libyaml", lambda t: indent_flow(t, True), lambda t: indent_flow(without_plain_quotes(t), True)),
    ("0020", "libfyaml saphyr eemeli", each(r"(?<=:)([ \t]+[-?:](?=\s))+", ""), each(r"(?<=:)[ \t]+(?:[&!]\S*[ \t]+)*(?:\"[^\"\n]*\"|'[^'\n]*'|[^\n\"'#]|(?<=\S)#)*?:(?=\s)", ""),
     each(r"(?<=:)([ \t]+\S[^\n]*):[ \t]*$", r"\1", re.M)),
    ("0029", "libfyaml eemeli snakeyaml libyaml", each(r"(^ *|[-?:] +)(?=:(\s|$))", r"\1a", re.M),
     each(r"((?:[-?:] +|[\[{,] *)(?:[&!]\S+ +)*)(?=:([\s\]},]|$))", r"\1a", re.M),
     each(r"(\?[ \t]*(?:#.*)?\n(?:[ \t]*(?:#.*)?\n)* +)(?=:\s)", r"\1a"),
     each(r"^( *)(?=:(\s|$))", r"\1? a\n\1", re.M)),
    ("0027", "snakeyaml libyaml", each(r"(?<=[\s\[{,])\?(?=\S)", "x")),
    ("0027", "snakeyaml libyaml", each(r"^%(?!(?:YAML|TAG)\s).*\n", "", re.M)),
    ("0027", "snakeyaml libyaml", each(r"(\n\.\.\.[^\n]*\n(?:[ \t]*(?:#[^\n]*)?\n)*)(?!(?:---|\.\.\.)(?:\s|$)|%|[ \t]*#|\s*\Z)", r"\1---\n")),
    ("0026", "eemeli", each(r"\n\s*\n(?= *[\[{])", "\n"), each(r"(?:\[[^\[\]{}]*\]|\{[^\[\]{}]*\})(?= *:)", "x")),
    ("0031", "libfyaml saphyr snakeyaml libyaml", each(r"([\"'\]}]|[\"'\]}]\s*:)#", r"\1 #")),
    ("0030", "saphyr eemeli libyaml", each(r"\?(?=\s+(?:#[^\n]*\s+)*[,\]}])", "? x")),
    ("0027", "snakeyaml libyaml", each(r"([!&](?!<)[^\s\[\]{},]*)(?=[\]},])", r"\1 "), each(r":(?=[\]},])", ": ")),
    ("0032", "libfyaml saphyr libyaml", each(rf"\\u[dD][89abAB]..(\\{BREAK}[ \t]*)?\\u[dD][c-fC-F]..", "x")),
    ("0018", "libfyaml snakeyaml libyaml", each(r"(?<=[\s\[{,]):(?=[^\s\[\]{},])", "x"), each(r"([&*!][^\s,]*\s+):(?=\S)", r"\1: "),
     each(r"([\"'\]}]:)(?=:)", r"\1 x")),
    ("0014", "libfyaml eemeli snakeyaml libyaml", each(r":(?=[\[{])", ": ")),
    ("0027", "snakeyaml libyaml", each(r"(?<=[&*!])[^\s\[\]{},!<]+", lambda m: re.sub("[^0-9A-Za-z]", "x", m[0]))),
    ("0026", "eemeli", each(r"(^|(?<!%TAG)\s)!(?=\s|$)", r"\1")),
    ("0015", "libfyaml saphyr eemeli", each(r"([&!][^\s\[\]{},]+)(?=[\[{])", r"\1 ")),
    ("0021", "libfyaml saphyr eemeli", each("[^\t\n\r\x20-\x7e\x85\xa0-\ud7ff\ue000-\ufffd\U00010000-\U0010ffff]", "x")),
    ("0024", "libfyaml", each(r"\\\\(?=[ \t]+\n)", "x"), each(r"^%TAG[ \t]+![ \t].*\n", "", re.M)),
    ("0016", "*", each(r"(!<[^>\s]*>)(?=:)", r"\1 ")),
    ("0013", "libfyaml snakeyaml libyaml", each(r"(![^\s!]*!)[^\s\[\]{},]*![^\s\[\]{},]*", r"\1x")),
    ("0026", "eemeli", in_quotes(each(r"\\\n(?:[ \t]*\n)+", "\\\\\n"))),
    ("0026", "eemeli", each(r"((?:^|[\s\[{,])[&!][^\s\[\]{},]*)\s+(?:#[^\n]*\s+)*(?=,)", r"\1 x", re.M)),
    ("0025", "saphyr", each(r"(?<=[\[{,])([ \n]*)\?(?=\s)", r"\1"), each(r"(?<=[\[{,])([ \n]*)(?=:(\s|,))", r"\1a")),
    ("0026", "eemeli", each(r"%[2-7][0-9A-Fa-f]", "x")),
    ("0028", "*", indent_flow, lambda t: indent_flow(without_plain_quotes(t)),
     lambda t: indent_flow(re.sub(r"(?<=\w,)[\"']", "x", t)), each(r"^ *(?=[|>])", 12 * " ", re.M),
     each(r"((?:^|\s)[-?:][ \t]*\n) *(?=[|>])", r"\1  ")),
    ("0019", "*", each(r"[-?](?=[\[\]{},])", "x")),
    ("0012", "*", each(r"!<[^>]*>|%[89A-Fa-f][0-9A-Fa-f]", lambda m: "!<a:b>" if m[0][0] == "!" else "x"),
     each(r"^(%TAG[ \t]+\S+[ \t]+)\S+", r"\1tag:x", re.M)),
]


FIXES = [(entry, REFS.keys() if who == "*" else set(who.split()), fix) for entry, who, *fixes in LEDGER for fix in fixes]


def explain(pruvo, texts, steps=8, width=16):
    """The ledger entries that explain each text, or None. Takes out one cause, then one more, and so on, each
    way at most once, going on from the few texts on which the fewest parsers differ from Pruvo. A parser that no longer differs
    must be one that the entry is about: otherwise the fix has hidden something else."""
    done = [None] * len(texts)
    first = Answers(pruvo, texts)
    beam = {i: [((), t, set(first.differ(i)))] for i, t in enumerate(texts)}
    seen = [set() for _ in texts]
    for _ in range(steps):
        new = []
        for i, states in beam.items():
            for used, t, differ in states:
                for f in set(range(len(FIXES))) - set(used):
                    _, who, fix = FIXES[f]
                    y, must = fix(t), frozenset(differ - who)
                    if y != t and (y, must) not in seen[i]:
                        seen[i].add((y, must))
                        new.append((i, (*used, f), y, must))
        found = {}
        for start in range(0, len(new), BATCH):
            part = new[start : start + BATCH]
            a = Answers(pruvo, [y for _, _, y, _ in part])
            for k, (i, used, y, must) in enumerate(part):
                differ = set(a.differ(k))
                if not must <= differ:
                    continue
                if a.rules[k] == "ok" and a.settled(k):
                    done[i] = done[i] or tuple(sorted({FIXES[f][0] for f in used}))
                else:
                    order = a.rules[k] != "ok", len(differ), len(found.get(i, ()))
                    found.setdefault(i, []).append((order, (used, y, differ)))
        beam = {i: [state for _, state in sorted(states)[:width]] for i, states in found.items() if not done[i]}
    return done


def minimize(pruvo, t):
    """A shorter text that is not settled either, and is not explained."""

    def smaller(size):
        cuts = {t[:i] + t[i + size :] for i in range(0, len(t), max(1, size // 2))} - {t}
        cuts = sorted(cuts, key=lambda y: (len(y), y))
        a = Answers(pruvo, cuts)
        open_ = [y for i, y in enumerate(cuts) if not a.settled(i)]
        return next((y for y, why in zip(open_, explain(pruvo, open_, 2)) if why is None), None) if open_ else None

    size = max(1, len(t) // 2)
    while True:
        y = smaller(size)
        if y is not None:
            t = y
        elif size > 1:
            size //= 2
        else:
            return t


# --- The encodings ----------------------------------------------------------------------------------

BOMS = [(b"\0\0\xfe\xff", "utf-32-be"), (b"\xff\xfe\0\0", "utf-32-le"), (b"\xfe\xff", "utf-16-be"), (b"\xff\xfe", "utf-16-le")]
ENCODINGS = ["utf-8", "utf-16-le", "utf-16-be", "utf-32-le", "utf-32-be"]


def encoding(x):
    """What the table of §5.2 makes of the first bytes."""
    for mark, name in BOMS:
        if x.startswith(mark):
            return name
    if x[:3] == b"\0\0\0" and len(x) > 3:
        return "utf-32-be"
    if x[1:4] == b"\0\0\0":
        return "utf-32-le"
    if x[:1] == b"\0" and len(x) > 1:
        return "utf-16-be"
    if x[1:2] == b"\0":
        return "utf-16-le"
    return "utf-8"


def encoding_faults(pruvo, texts):
    """The byte strings that Pruvo does not read as the text that Python's codec makes of them."""
    plain = []
    for x in texts:
        try:
            plain.append(x.decode(encoding(x)))
        except UnicodeDecodeError:
            plain.append(None)
    with ThreadPoolExecutor(2) as pool:
        one, two = pool.map(lambda xs: ask(pruvo, xs), [texts, [(t or "").encode() for t in plain]])
    for x, t, a, b in zip(texts, plain, one, two):
        if t is None:
            b = "reject YAML-ILLEGAL-BYTE-SEQUENCE"
        elif "\0" in t:
            # Written in UTF-8, it may be taken for another encoding. It is not YAML in any.
            b = "reject YAML-STREAM"
        if a != b:
            yield x, a, b


# --- Texts ----------------------------------------------------------------------------------------


def short_texts():
    for prefix, pieces, longest, suffix in SHORT:
        for n in range(longest + 1):
            for t in itertools.product(pieces, repeat=n):
                yield prefix + "".join(t) + suffix


class Generator:
    # Pieces to put after one another, by what they are for.
    PIECES = [
        "a|b|- |-|? |?|: |:|\n|\n|\n |\n  |\n   | |  |\"|'|#| #|[|]|{|}|,|, |&a |*a|!|!!str |&a|*a |\t|\n\n|\n- |\n  - |a: |b:|\\".split("|")
        + ["|", ">", "|-", ">+", "|1"],
        ["a", "b", "\n", "\n", "\n ", "\n  ", "\n   ", "\n\n", " ", "  ", "\t", "#", "- ", ":", ": "],
        ["a", "\n", "\n---", "\n...", "---", "...", " ", "\n%YAML 1.2\n---", "%TAG !e! !b\n", "%YAML 1.2\n", "%b\n", "!e!a "]
        + ["--- ", "\n--- ", "\n", "# b", "\ufeff", "- ", '"', "[", "]", "a: ", "|", "\n "],
        ["a", "\n", "\r", "\r\n", '"', "'", "\\", "\n ", " ", "  ", "\t", "\\n", "- "],
    ]
    HEADERS = ["|", ">", "|+", ">+", "|-", "a: |", "- >", "- |+", "a: >2", " ", "- - |"]

    def __init__(self, seed):
        self.r = random.Random(seed)
        files = sorted(p for p in SUITE.rglob("in.yaml") if ".git" not in p.parts)
        self.suite = [t for p in files if len(t := p.read_bytes().decode()) < 2000]

    def pieces(self):
        r = self.r
        k = r.choice([0, 0, 0, 1, 2, 3])
        t = "".join(r.choices(self.PIECES[k], k=r.randint(1, 11)))
        return r.choice(self.HEADERS) + "\n" + t if k == 1 else t

    def props(self):
        r = self.r
        if r.random() < 0.8:
            return ""
        tag = r.choice(["!t", "!!str", "!<tag:a,b:c>", "!", "!t%21"])
        anchor = r.choice(["&a", "&b", "&a1"])
        return r.choice([tag, anchor, f"{tag} {anchor}", f"{anchor} {tag}"]) + " "

    def plain(self):
        return " ".join(self.r.choices(["a", "b", "1", "a:b", "a#", "-a", "?a", ":a", "é", "x,y", "[", "\U0001f600"], [6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 0.1, 1], k=self.r.choice([1, 1, 1, 2, 3])))

    def quoted(self, n, lines=True):
        r = self.r
        q = r.choice("\"'")
        s = ""
        for _ in range(r.choice([0, 1, 2, 3, 6])):
            s += r.choice(["a", "b", " ", ": ", " #", "- ", ",", "]", "é"] + (["\\n", "\\\\", '\\"', "\\x41", "\\u00e9", "\\uD83D\\uDE00", "\\/", "\\t"] if q == '"' else ["''", "\\"]))
            if lines and r.random() < 0.2:
                s += r.choice(["\n", "\n", "\n\n", " \n"] + (["\\\n", " \\\n"] if q == '"' else [])) + (n + r.randint(0, 2)) * " " + "c"
        return q + s + q

    def flow(self, n, depth):
        """A flow node whose later lines have at least `n` spaces."""
        r = self.r
        k = r.random()
        if k < 0.1:
            return r.choice(["*a", "*b"]) + " "
        p = self.props()
        if depth <= 0 or k < 0.6:
            return p + (self.plain() if r.random() < 0.6 else self.quoted(n))
        gap = lambda: r.choice(["", "", "", " ", "\n" + n * " ", " # c\n" + n * " "])
        curly = r.random() < 0.5
        items = []
        for _ in range(r.choice([0, 1, 1, 2, 3])):
            x = self.flow(n, depth - 1)
            j = r.random()
            if j < (0.6 if curly else 0.25):
                x = r.choice(["", "", "", "? "]) + x + r.choice([": ", ": ", ":", " : "]) + r.choice([self.flow(n, depth - 1), ""])
            items.append(gap() + x + gap())
        s = ",".join(items) + (r.choice(["", ",", ""]) if items else "")
        return p + ("{" + s + "}" if curly else "[" + s + "]")

    def literal(self, n):
        """A block scalar whose content has more than `n` spaces, with its header."""
        r = self.r
        m = r.randint(1, 3)
        indicator = r.choice(["", "", "", str(m)])
        header = r.choice("|>") + r.choice([indicator + "-", indicator + "+", indicator, "+" + indicator]) + r.choice(["", "", " # c"])
        lines = []
        for _ in range(r.choice([0, 1, 2, 3, 5])):
            k = r.random()
            if k < 0.25:
                lines.append(r.choice(["", "", (n + m) * " ", max(0, n) * " "]))
            else:
                lines.append((max(0, n) + m) * " " + r.choice(["", "", "", " ", "\t"] if lines else [""]) + r.choice(["a", "b c", "- d", "# e", "a: b", "---", "é"]))
        return header + "".join("\n" + x for x in lines)

    def block(self, n, depth):
        """A block node to stand after `- `, `: ` or `---`, in a parent with `n` spaces."""
        r = self.r
        k = r.random()
        if depth <= 0 or k < 0.45:
            j = r.random()
            if j < 0.12:
                return " " + self.props() + self.literal(n)
            return r.choice(["", " " + self.flow(max(n + 1, 0) + r.randint(0, 1), depth)]) if j < 0.25 else " " + self.flow(n + 1, depth)
        m = n + r.choice([1, 2, 2, 3])
        p = self.props()
        gap = r.choice(["", "", "", " # c", "\n", "\n # c"])
        start = (" " + p if p else "") + gap + "\n" + m * " "
        return start + self.collection(m, depth)

    def collection(self, m, depth):
        r = self.r
        kind = r.random()
        items = []
        for _ in range(r.choice([1, 1, 2, 3])):
            if kind < 0.4:
                if r.random() < 0.3:
                    inner = r.randint(1, 3)
                    items.append("-" + inner * " " + self.collection(m + 1 + inner, depth - 1))
                else:
                    items.append("-" + self.block(m, depth - 1))
            elif r.random() < 0.25:
                items.append("?" + self.block(m, depth - 1) + (r.choice(["\n" + m * " " + ":" + self.block(m, depth - 1), ""])))
            else:
                key = r.choice([self.plain, self.plain, lambda: self.quoted(0, False), lambda: "[a]", lambda: "{b: c}", lambda: "*a ", lambda: ""])()
                items.append((self.props() if key and key[0] != "*" else "") + key + r.choice(["", "", " "]) + ":" + self.block(m, depth - 1))
        gap = lambda: r.choice(["\n", "\n", "\n", "\n\n", "\n# c\n", "\n   # c\n"]) + m * " "
        s = items[0]
        for x in items[1:]:
            s += gap() + x
        return s

    def document(self):
        r = self.r
        k = r.random()
        if k < 0.4:
            return self.collection(0, r.choice([1, 2, 3]))
        s = "---" + self.block(-1, r.choice([0, 1, 2]))
        if k < 0.6:
            s = r.choice(["%YAML 1.2\n", "%TAG !t tag:x,1:\n", "%TAG ! tag:y:\n", "%YAML 1.1 # c\n", "%FOO a b\n", "%TAG !t! !u\n"]) + s
        return s

    def stream(self):
        r = self.r
        s = self.document()
        while r.random() < 0.2:
            s += r.choice(["\n...\n", "\n", "\n... # c\n", "\n...\n# c\n"]) + self.document()
        return s + r.choice(["\n", "\n", "\n", "\n...\n", "\n\n", "\n# c\n"])

    def mutate(self, t):
        r = self.r
        for _ in range(r.choice([1, 1, 2, 3])):
            i = r.randrange(len(t) + 1)
            k = r.random()
            if k < 0.35:
                t = t[:i] + t[i + r.choice([1, 1, 2, 5]) :]
            elif k < 0.85:
                t = t[:i] + r.choice(self.PIECES[r.choice([0, 0, 0, 1, 2, 3])]) + t[i:]
            else:
                j = r.randrange(len(t) + 1)
                t = t[:i] + t[min(i, j) : max(i, j)][:200] + t[i:]
        return t

    def text(self):
        k = self.r.random()
        if k < 0.35:
            return self.pieces()
        if k < 0.6:
            return self.stream()
        return self.mutate(self.stream() if k < 0.85 else self.r.choice(self.suite))

    def data(self):
        """Bytes in one of the encodings, perhaps with some of them changed."""
        r = self.r
        if r.random() < 0.2:
            return bytes(r.choices([0, 0, 0, 0xEF, 0xBB, 0xBF, 0xFE, 0xFF, 0x61, 0x0A, 0xD8, 0xDC, 0xED, 0xA0, 0xF4, 0x90, 0xC1, 0x10, 0x11], k=r.randint(0, 9)))
        t = r.choice(["", "", "\ufeff"]) + self.text()
        x = bytearray(t.encode(r.choice(ENCODINGS)))
        for _ in range(r.choice([0, 0, 1, 2])):
            i = r.randrange(len(x) + 1)
            if r.random() < 0.3:
                del x[i : i + 1]
            else:
                x[i : i + r.randint(0, 1)] = bytes([r.choice([0, 0x0A, 0x7F, 0x80, 0xC0, 0xD8, 0xDC, 0xDF, 0xE0, 0xED, 0xF0, 0xF4, 0xFF, 0x11])])
        return bytes(x)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100_000, help="random texts")
    ap.add_argument("--no-short", action="store_true", help="skip the short texts")
    args = ap.parse_args()
    if not SUITE.is_dir():
        sys.exit("run scripts/fetch-yaml-test-suite.sh first")
    if not (BUILD / "snakeyaml").is_dir():
        sys.exit("run scripts/fetch-yaml-refs.sh first")
    pruvo = driver("yaml_dump")

    gen = Generator(args.seed)
    texts = (gen.text() for _ in range(args.count))
    if not args.no_short:
        texts = itertools.chain(short_texts(), texts)
    outcomes, alone, known, explained, unknown, total = Counter(), Counter(), Counter(), 0, [], 0
    while batch := list(itertools.islice(texts, BATCH)):
        batch = list(dict.fromkeys(batch))
        total += len(batch)
        a = Answers(pruvo, batch)
        outcomes.update("accepted" if rule == "ok" else rule for rule in a.rules)
        left = []
        for i, t in enumerate(batch):
            others = a.differ(i)
            if len(REFS) - len(others) >= MAJORITY:
                alone.update(others)
            else:
                left.append(t)
        # Most are explained at once. The search is wider for the few that are not.
        for steps, width in (8, 16), (20, 64):
            entries = explain(pruvo, left, steps, width)
            explained += sum(e is not None for e in entries)
            known.update(entry for e in entries for entry in e or ())
            left = [t for t, e in zip(left, entries) if e is None]
        unknown += left
    encoded = [gen.data() for _ in range(args.count // 5)]
    faults = list(encoding_faults(pruvo, encoded))

    print(f"seed {args.seed}: {total} texts, and {len(encoded)} byte strings for the encodings, Python {sys.version.split()[0]}")
    for k, n in sorted(outcomes.items()):
        print(f"  {n:9} {k}")
    for name in REFS:
        print(f"  {alone[name]:9} {name} differs, and the majority gives Pruvo's answer")
    print(f"  {explained:9} explained by the ledger, by one entry or several:")
    for entry, n in sorted(known.items()):
        print(f"  {n:9}   {entry}")
    for x, a, b in faults[:10]:
        print(f"  ENCODING: {x!r}\n    pruvo {a}\n    expected {b}")
    print(f"  {len(unknown):9} UNEXPLAINED")
    for t in sorted({minimize(pruvo, t) for t in sorted(unknown, key=len)[:4]}, key=len):
        print(f"            {t!r}")
        for name, cmd in {"pruvo": pruvo, **REFS}.items():
            print(f"              {name} {ask(cmd, [t.encode()])[0]}")
    sys.exit(1 if unknown or faults else 0)


if __name__ == "__main__":
    main()
