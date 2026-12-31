#!/usr/bin/env python3
"""Differential fuzzing of the verified HTML tokenizer against lexbor, html5ever, validator.nu and
parse5 (formats/html/docs/0001-scope.md, section 8). See README.md in this directory.

Every text goes to all five. The tokens must be the same, and the errors too where a tokenizer gives them
the standard's names, or differ in a way the ledger explains. Anything else is minimized and printed, and
the run fails.
"""

import argparse
import itertools
import json
import random
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SUITE = HERE.parent / "html5lib-tests" / "tokenizer"
BUILD = HERE / "build"
REFS = {
    "lexbor": [str(BUILD / "ref-lexbor")],
    "html5ever": [str(BUILD / "ref-html5ever")],
    "validator.nu": ["java", "-cp", str(BUILD / "validator-nu" / "out"), "ValidatorNu"],
    "parse5": ["node", str(BUILD / "parse5" / "index.js")],
}
BATCH = 100_000

# A case is a start and a text. A start is what the text is, the last start tag's name, and whether the
# text is in SVG or MathML.
DATA, SVG, CDATA, PLAINTEXT = "data - 0", "data - 1", "cdata - 1", "plaintext plaintext 0"
TITLE, STYLE, SCRIPT = "rcdata title 0", "rawtext style 0", "script script 0"

# Every text that is one of these prefixes and then up to so many of these pieces.
SHORT = [
    (DATA, "", list("<>/aB =\"'&!?-"), 5),
    (DATA, "<a", list("\0\r\n\f />=b\"'<"), 5),
    (DATA, "<!--", ["-", "!", ">", "<", "a", "\0"], 7),
    (DATA, "<!doctype", [" ", "a", "B", ">", '"', "'", "public", "SYSTEM", "\0"], 6),
    (DATA, "<?", ["a", "-", "?", ">", " ", "xml", "XML-stylesheet", "\0", "\n"], 5),
    (DATA, "", ["&", "#", "x", "X", "0", "9", "a", "F", ";", "="], 5),
    (DATA, "<a b=", ["&", "amp", "not", "in", ";", "=", "#38", "x", '"', ">"], 5),
    (DATA, "", ["<![CDATA[", "<!", "]", "]]>", ">", "a", "\0"], 5),
    (SVG, "", ["<![CDATA[", "<!", "]", "]]>", ">", "a", "\0", "&amp"], 5),
    (CDATA, "", ["]", ">", "a", "\0", "&amp;", "\r", "<b>"], 5),
    (TITLE, "", ["<", "/", "title", "titl", "TITLE", " ", ">", "a", "&amp", "\0"], 5),
    (STYLE, "", ["<", "/", "style", "styl", "STYLE", " ", ">", "a", "&amp", "\0"], 5),
    (SCRIPT, "", ["<", "!", "-", "/", "script", "SCRIPT", ">", " ", "\0"], 6),
    (PLAINTEXT, "", ["<", "/", "plaintext", ">", "&amp", "\0", "\r\n"], 4),
]
SHORT += [(SCRIPT, "<!--<script>", ["<", "-", "/", "script", ">", "a"], 6)]
# Every number of a character reference beside an edge of the rules for them.
NUMBERS = [
    n + d
    for n in (0, 0x9, 0xA, 0xC, 0xD, 0x20, 0x7F, 0x80, 0x9F, 0xA0, 0xD800, 0xDC00, 0xE000, 0xFDD0, 0xFDEF, 0xFFFE,
              0x1FFFE, 0xFFFFE, 0x10FFFE, 0x110000, 2**31, 2**32, 2**32 + 65, 2**63, 2**64, 2**64 + 65, 2**65)
    for d in (-1, 0, 1)
    if n + d >= 0
] + list(range(0x80, 0xA0))


# --- What a tokenizer may do its own way -------------------------------------------------------------

STREAM = {"control-character-in-input-stream", "noncharacter-in-input-stream", "surrogate-in-input-stream"}


def normal(answer):
    """An answer's tokens, and its errors with those of single characters first, since the standard does not
    say when they are reported (ledger 0001). The errors are `None` for a tokenizer that does not name them."""
    tokens, _, errors = answer.partition(" ")
    if errors == "?":
        return tokens, None
    errors = [] if errors in ("", "-") else errors.replace(" ", "-").split(",")
    return tokens, sorted(errors, key=lambda e: e not in STREAM)


# --- What the ledger explains -----------------------------------------------------------------------

# The entry, the tokenizers it is about, and what takes its cause out of the text. The entry explains a
# difference only if, once it has, they agree.
LEDGER = [
    ("0003", ("parse5",), lambda start, x: x.replace("<?", "<!?")),
    ("0005", ("validator.nu",), lambda start, x: re.sub(r"&#$", "&#z", x)),
    ("0006", ("validator.nu",), lambda start, x: re.sub(r"(<!\[C?D?A?T?A?)$", r"\1x", x)),
    ("0008", ("lexbor",), lambda start, x: re.sub(r"(?i)(<!doctype\s*)(?:public|system)", r"\1x", x)),
    ("0009", ("validator.nu",), lambda start, x: re.sub(r"<\?[^>]*", lambda m: m[0].replace("\0", ""), x)),
]


# An error that a tokenizer reports later, or not at all, and the entry about that.
OTHER_ERRORS = {"lexbor": ("duplicate-attribute", "0004"), "parse5": ("unknown-named-character-reference", "0007")}


def other_errors(name, ours, theirs):
    """The entry that explains why pruvo and `name` give the same tokens but not the same errors, if they do.
    lexbor reports `duplicate-attribute` when the tag is emitted, and never if the input ends first. parse5 does
    not report `unknown-named-character-reference` in an attribute."""
    if name not in OTHER_ERRORS or theirs.startswith("crash"):
        return None
    (t, e), (u, f) = normal(ours), normal(theirs)
    word, entry = OTHER_ERRORS[name]
    fewer = e.count(word) - f.count(word)
    may = fewer == 0 or e[-1:] == ["eof-in-tag"] if name == "lexbor" else fewer > 0
    rest = [x for x in e if x != word] == [x for x in f if x != word]
    return entry if t == u and fewer >= 0 and may and rest else None


def ask(cmd, cases):
    """One line of output for each case."""
    data = "".join(f"{start} {x.encode().hex()}\n" for start, x in cases).encode()
    r = subprocess.run(cmd, input=data, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    lines = r.stdout.decode().split("\n")[:-1]
    if r.returncode != 0 or len(lines) != len(cases):
        if len(cases) == 1:
            return [f"crash {r.returncode}"]
        mid = len(cases) // 2
        return ask(cmd, cases[:mid]) + ask(cmd, cases[mid:])
    return lines


def same(name, ours, theirs):
    (t, e), (u, f) = normal(ours), normal(theirs)
    return t == u and (f is None or e == f)


def pattern(name, ours, theirs):
    """What kind of difference this is: which tokens and errors only one of the two has."""
    if theirs.startswith("crash"):
        return theirs
    (t, e), (u, f) = normal(ours), normal(theirs)

    def only(a, b):
        return " ".join(sorted((Counter(a) - Counter(b)).keys())) or "-"

    if t != u:
        a, b = [[x[0] for x in s.split(",") if x] for s in (t, u)]
        return f"tokens: pruvo {only(a, b)}, {name} {only(b, a)}"
    return f"errors: pruvo {only(e, f)}, {name} {only(f, e)}"


def explain(pruvo, name, cases, ours, theirs):
    """The ledger entries that explain each difference between pruvo and the tokenizer `name`, or None.
    Takes one cause out at a time, until the two agree or no entry is about what is left."""
    entries = [[] for _ in cases]
    done = [None] * len(cases)
    for i, (a, b) in enumerate(zip(ours, theirs)):
        done[i] = other_errors(name, a, b)
    cases, left = list(cases), [i for i, d in enumerate(done) if d is None]
    for entry, names, fix in LEDGER:
        again = []
        for i in left if name in names else []:
            start, x = cases[i]
            y = fix(start, x)
            if y != x:
                cases[i] = start, y
                entries[i].append(entry)
                again.append(i)
        if not again:
            continue
        new = [cases[i] for i in again]
        for i, a, b in zip(again, ask(pruvo, new), ask(REFS[name], new)):
            other = other_errors(name, a, b)
            if same(name, a, b) or other:
                done[i] = ", ".join(entries[i] + [other] * bool(other))
        left = [i for i in left if done[i] is None]
    return done


def compare(pruvo, cases, refs=tuple(REFS)):
    """For each case, pruvo's answer and the list of differences: (tokenizer, pattern, entries or None)."""
    with ThreadPoolExecutor(5) as pool:
        ours, *theirs = pool.map(lambda cmd: ask(cmd, cases), [pruvo, *(REFS[n] for n in refs)])
    found = [[] for _ in cases]
    for name, lines in zip(refs, theirs):
        differ = [i for i, a in enumerate(ours) if not same(name, a, lines[i])]
        some = [[s[i] for i in differ] for s in (cases, ours, lines)]
        for i, entry in zip(differ, explain(pruvo, name, *some)):
            found[i].append((name, pattern(name, ours[i], lines[i]), entry))
    return zip(ours, found)


def minimize(pruvo, case, name, kind):
    """A shorter text with the same unexplained difference."""
    start, x = case
    size = max(1, len(x) // 2)
    while True:
        ways = [x[:i] + x[i + size :] for i in range(0, len(x), size)]
        answers = compare(pruvo, [(start, y) for y in ways], [name])
        good = [y for y, (_, found) in zip(ways, answers) if (name, kind, None) in found]
        if good:
            x = good[0]
        elif size > 1:
            size //= 2
        else:
            return start, x


# --- Texts ----------------------------------------------------------------------------------------


def names():
    """The names of the named character references, read from the suite's test of all of them."""
    tests = json.loads((SUITE / "namedEntities.test").read_text())["tests"]
    return sorted({m[1] for t in tests if (m := re.match(r"Named entity: (\w+;?) with", t["description"]))})


def short_texts():
    for start, prefix, pieces, longest in SHORT:
        for n in range(longest + 1):
            for t in itertools.product(pieces, repeat=n):
                yield start, prefix + "".join(t)
    for n in NUMBERS:
        for s in (f"&#{n}", f"&#x{n:x}", f"&#X{n:X}", f"&#000{n}"):
            for end in ("", ";", "a", "z", "="):
                yield DATA, s + end
                yield DATA, f"<a b={s}{end}>"
                yield TITLE, s + end
    for name in names():
        for s in (name, name.rstrip(";"), name.rstrip(";")[:-1], name.swapcase()):
            for end in ("", ";", "=", "a", "1", "&", " "):
                yield DATA, f"&{s}{end}"
                yield DATA, f"<a b='&{s}{end}'>"


class Generator:
    WORDS = (
        "< </ <a <b </a </b <A <br <svg <title </title <script </script <style </style </TITLE </Script </sTYLE <!-- --> --!> -- - ! <! <!> "
        "<!- <!--> <!---> <!--< <!<!-- <? ?> <?a <?xml <?xml-stylesheet <?a-b <![CDATA[ ]]> ]] ] [CDATA[ <!doctype "
        "<!DOCTYPE doctype public PUBLIC system SYSTEM html > /> / = == \" ' ` \"\" '' a b c A Z x é \U0001f600 & "
        "&amp &amp; &lt; &gt; &not &notin; &noti &# &#x &#38; &#x26 &#0; &#128; &#xD800; &#x110000; &#1 ; # 0 9"
    ).split() + [" ", "\t", "\n", "\f", "\r", "\r\n", "\0", "\x01", "\x7f", "\x80", "\ufeff", "\ufffd", "\ufffe", "\U0010ffff"]
    STARTS = [DATA] * 12 + [SVG, SVG, CDATA, PLAINTEXT, TITLE, TITLE, STYLE, SCRIPT, SCRIPT, SCRIPT] + [
        "rcdata textarea 0", "rawtext xmp 0", "rawtext iframe 1", "script script 1"]

    def __init__(self, seed):
        self.r = random.Random(seed)
        self.names = names()
        self.suite = []
        for p in sorted(SUITE.glob("*.test")):
            for t in json.loads(p.read_text()).get("tests", []):
                x = t["input"]
                if t.get("doubleEscaped"):
                    x = re.sub(r"\\u([0-9a-fA-F]{4})", lambda m: chr(int(m[1], 16)), x)
                x = x.encode("utf-16", "surrogatepass").decode("utf-16", "replace")
                self.suite.append(x)

    def attribute(self):
        r = self.r
        value = "".join(r.choices(self.WORDS, k=r.randint(0, 3)))
        name = r.choice(["a", "a", "b", "c", "A", "id", "xlink:href", "é", "\0", '"', "<"])
        gap = r.choice(["", "", "", " ", "\n"])
        return name + r.choice(["", f"{gap}={gap}{value}", f'{gap}={gap}"{value}"', f"{gap}={gap}'{value}'"])

    def piece(self):
        r = self.r
        k = r.random()
        if k < 0.6:
            return r.choice(self.WORDS)
        if k < 0.7:
            attributes = " ".join(self.attribute() for _ in range(r.choice([0, 1, 2, 3, 12])))
            return r.choice(["<a ", "<b/", "</a ", "<title ", "</script "]) + attributes + r.choice([">", "/>", " / >", ""])
        if k < 0.75:
            return "<!--" + "".join(r.choices("-!<> a", k=r.randint(0, 8))) + r.choice(["-->", "--!>", "", ">"])
        if k < 0.8:
            keep = r.choice(["PUBLIC", "system", "publi", ""])
            ids = "".join(r.choice([" ", "", '"a"', "'b'", '"', "c"]) for _ in range(r.randint(0, 5)))
            return f"<!DOCTYPE{r.choice([' ', '', '  '])}{r.choice(['html', 'A', ''])} {keep}{ids}>"
        if k < 0.9:
            return "&" + r.choice(self.names)[: r.choice([None, None, -1, -2])] + r.choice(["", ";", "=", "a"])
        if k < 0.95:
            n = r.choice([r.choice(NUMBERS), r.randrange(0x110100)])
            return r.choice([f"&#{n}", f"&#x{n:x}"]) + r.choice(["", ";", "g"])
        return chr(r.choice([r.randrange(0x100), r.randrange(0xD800), r.randrange(0xE000, 0x110000)]))

    def mutate(self, x):
        r = self.r
        for _ in range(r.choice([1, 1, 2, 4])):
            i, j = sorted((r.randrange(len(x) + 1), r.randrange(len(x) + 1)))
            k = r.random()
            if k < 0.3:
                x = x[:i] + x[min(j, i + 3) :]
            elif k < 0.8:
                x = x[:i] + r.choice(self.WORDS) + x[i:]
            else:
                x = x[:j] + x[i : min(j, i + 200)] + x[j:]
        return x

    def case(self):
        r = self.r
        start = r.choice(self.STARTS)
        if r.random() < 0.2:
            return start, self.mutate(r.choice(self.suite))
        x = "".join(self.piece() for _ in range(r.choice([1, 2, 3, 5, 8, 20])))
        return start, self.mutate(x) if r.random() < 0.2 else x


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100_000, help="random texts")
    ap.add_argument("--no-short", action="store_true", help="skip the short texts")
    args = ap.parse_args()
    if not SUITE.is_dir():
        sys.exit("run scripts/fetch-html5lib-tests.sh first")
    if not (BUILD / "parse5" / "node_modules").exists():
        sys.exit("run scripts/fetch-html-refs.sh first")
    subprocess.run(
        ["cargo", "build", "-q", "--release", "--locked", "-p", "pruvo-html", "--example", "html_dump"],
        cwd=ROOT,
        check=True,
    )
    meta = subprocess.run(
        ["cargo", "metadata", "--format-version=1", "--no-deps", "--locked"], cwd=ROOT, check=True, stdout=subprocess.PIPE
    ).stdout.decode()
    target = re.search(r'"target_directory":"([^"]+)"', meta).group(1)
    pruvo = [f"{target}/release/examples/html_dump"]

    gen = Generator(args.seed)
    cases = (gen.case() for _ in range(args.count))
    if not args.no_short:
        cases = itertools.chain(short_texts(), cases)
    tokens, errors, known, unknown, total = Counter(), Counter(), Counter(), {}, 0
    while batch := list(itertools.islice(cases, BATCH)):
        total += len(batch)
        for case, (ours, found) in zip(batch, compare(pruvo, batch)):
            t, e = normal(ours)
            tokens.update({x[0] for x in t.split(",")})
            errors.update(set(e))
            for name, kind, entry in found:
                if entry:
                    known[(entry, name)] += 1
                else:
                    unknown.setdefault((name, kind), []).append(case)
    print(f"seed {args.seed}: {total} texts, Python {sys.version.split()[0]}")
    print("texts with each kind of token: " + ", ".join(f"{k} {n}" for k, n in sorted(tokens.items())))
    print(f"{len(errors)} errors seen; the rarest: " + ", ".join(f"{e} {n}" for e, n in errors.most_common()[:-6:-1]))
    for (entry, name), n in sorted(known.items()):
        print(f"  {n:9} {name}: explained by ledger {entry}")
    for n, ((name, kind), cs) in enumerate(sorted(unknown.items(), key=lambda kv: -len(kv[1]))):
        print(f"  {len(cs):9} UNEXPLAINED {name}, {kind}")
        shortest = sorted(set(cs), key=lambda c: len(c[1]))[: 3 if n < 10 else 0]
        for case in sorted({minimize(pruvo, c, name, kind) for c in shortest}):
            print(f"            {case}")
            print(f"              pruvo {ask(pruvo, [case])[0]}")
            print(f"              {name} {ask(REFS[name], [case])[0]}")
    sys.exit(1 if unknown else 0)


if __name__ == "__main__":
    main()
