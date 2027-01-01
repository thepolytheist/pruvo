#!/usr/bin/env python3
"""Check a parser from outside this repository against one of Pruvo's proven parsers, and write a
draft report. The process, and what a driver must do, are in docs/parser-checks/README.md.

    python3 scripts/check-outside-parser.py toml --name tomli --version 2.5.0 \\
        --source https://github.com/hukkin/tomli --claim "100% spec compliant" \\
        --out docs/parser-checks/tomli-2.5.0.md -- python3 driver.py

It uses the texts and the ledger of formats/<format>/fuzz/run.py. In order, it:

1. asks the parser about the example text of every ledger entry, and about what the standard leaves
   open, to learn which known differences it has;
2. reads the format's official suite;
3. reads the fuzzer's texts. A difference is explained only by one of step 1, and only if the two
   agree once its cause is taken out of the text. Anything else is minimized and left for a person;
4. does the same with faults put in front of the parser on purpose, and each must be found.

It exits with 1 if a fault was missed, since the run then shows nothing.
"""

import argparse
import datetime
import importlib.util
import itertools
import multiprocessing
import re
import shlex
import struct
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BATCH = 25_000
OWN_LIMIT = "a limit of the parser's own"
SAMPLES = 8  # differences of one kind that are minimized


def load(fmt):
    spec = importlib.util.spec_from_file_location("run", ROOT / "formats" / fmt / "fuzz" / "run.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sub(pattern, new):
    return lambda x: re.sub(pattern, new, x)


# --- What each format adds --------------------------------------------------------------------------
#
# binary: whether inputs are shown in hexadecimal. proven: what Pruvo's side is. listed: where the suite is.
# CASES: known questions that have no ledger entry of their own: a title, a class, an input, and what
# takes the cause out of a text (or None).
# FAULTS: mistakes real parsers make, each as a change to the text before the parser sees it.
# views(ask): how this parser's values may differ from the exact ones, found by asking it: notes for
# the report, and a function that takes both values to the same line.


class Toml:
    binary, proven, listed = False, "parser", "at the commit in [PINS.md](../../PINS.md)"
    args = ()
    example, package, suite = "toml_dump", "pruvo-toml", "toml-test"
    standard = "TOML 1.1.0"
    tests = ROOT / "formats/toml/toml-test/tests"
    CASES = [
        ("A CRLF in a multi-line string, read as LF", "allowed", b'a="""x\r\ny"""', sub(rb"\r\n", b"\n")),
        ("A real leap second, the example of RFC 3339 §5.8", "bug", b"a=1990-12-31T23:59:60Z", None),
    ]
    FAULTS = [
        ("takes `1__0` as a number", sub(rb"(?<=\d)__+(?=\d)", b"_")),
        ("takes February 30 as February 28", sub(rb"-02-30", b"-02-28")),
        ("reads `-0.0` as `0.0`", sub(rb"-0\.0", b"0.0")),
        ("takes a header given twice in a row", sub(rb"(?m)^(\[[a-z.]+\])\n\1$", rb"\1")),
    ]

    def __init__(self, run):
        self.fixes = {e[0]: e[4] for e in run.LEDGER}
        self.cut = run.cut_fractions

    def views(self, ask):
        got = ask([b"a=00:00:00.123456789123"])[0]
        m = re.search(r"T00:00:00\.(\d+)", got)
        digits = len(m[1]) if m else 0
        # The text asks for milliseconds at least, and for the rest to be cut, not rounded.
        if 3 <= digits < 12 and "123456789123".startswith(m[1]):
            return [f"Fractions of a second are cut to {digits} digits. TOML asks for at least 3."], self.cut(digits)
        return [], lambda v: v

    def files(self):
        """Each file of the suite: its name, whether it is valid (None: either way), and its text."""
        for name in (self.tests / "files-toml-1.1.0").read_text().split():
            if name.endswith(".toml"):
                yield name, name.startswith("valid/"), (self.tests / name).read_bytes()


class Json:
    binary, proven, listed = False, "parser", "at the commit in [PINS.md](../../PINS.md)"
    args = ()
    example, package, suite = "dump", "pruvo-json", "JSONTestSuite"
    standard = "JSON, RFC 8259"
    tests = ROOT / "formats/json/JSONTestSuite/test_parsing"
    CASES = []
    FAULTS = [
        ("takes a comma before `]`", sub(rb",\]", b"]")),
        ("takes `01` as a number", sub(rb"([\[:,])0(\d)", rb"\1\2")),
        ("drops `\\u0000`", sub(rb"\\u0000", b"")),
    ]
    TOKEN = re.compile(r"'[^']*':|'[^']*'|[\[\]{},]|[^',\[\]{}]+")

    def __init__(self, run):
        self.fixes = {e[0]: e[2] for e in run.LEDGER}

    def views(self, ask):
        """The driver may give numbers as binary64, and objects without repeated names or sorted."""
        notes = []
        floats = bool(re.fullmatch("f[0-9A-F]{16}", ask([b"1.10"])[0]))
        if floats:
            notes.append("Numbers were compared as binary64, with `-0` the same as `0`, not as they are written.")
        got = ask([b'{"b":"1","a":"2","a":"3"}'])[0]
        two, three = "'<61>':'<32>'," in got, "'<61>':'<33>'," in got
        keep = {(True, False): "first", (False, True): "last"}.get((two, three))
        if keep:
            notes.append(f"Only the {keep} of an object's members with one name was compared, in any order.")
        if not floats and not keep:
            return notes, lambda v: v
        return notes, lambda v: self.view(v, floats, keep)

    def view(self, v, floats, keep):
        if v in ("reject", "limit") or v.startswith("crash"):
            return v
        stack = [[]]  # what is in each open array or object
        for t in self.TOKEN.findall(v):
            if t in "[{":
                stack.append([])
            elif t in "]}":
                parts = stack.pop()
                if t == "}" and keep:
                    members = {}
                    for name, value in zip(parts[::2], parts[1::2]):
                        if keep == "last" or name not in members:
                            members[name] = value
                    parts = [p for m in sorted(members.items()) for p in m]
                ends = ",".join(parts) if t == "]" else ",".join(a + b for a, b in zip(parts[::2], parts[1::2]))
                stack[-1].append(("[" if t == "]" else "{") + ends + t)
            elif t != ",":
                if floats and (t[0] in "-0123456789" or re.fullmatch("f[0-9A-F]{16}", t)):
                    x = struct.unpack(">d", bytes.fromhex(t[1:]))[0] if t[0] == "f" else float(t)
                    t = "f" + struct.pack(">d", x or 0.0).hex()
                stack[-1].append(t)
        return stack[0][0]

    def files(self):
        for p in sorted(self.tests.iterdir()):
            yield p.name, {"y": True, "n": False, "i": None}[p.name[0]], p.read_bytes()


class Cbor:
    """Basic validity, with tags left alone. Pruvo's side is the checker that is proven to say what the
    specification says: CBOR has no parser here. Causes are taken out of the input read as a tree."""

    example, package, suite = "outcomes", "pruvo-cbor-spec", "The examples of RFC 8949"
    standard = "CBOR, RFC 8949"
    tests = ROOT / "formats/cbor/spec/tests"
    binary, proven, listed = True, "checker", "from Appendices A and F"
    args = ("1000",)  # the depth limit: no input here nests as deep
    CASES = []

    def __init__(self, run):
        self.run = run
        self.fixes = {}
        for entry, _, fix in run.LEDGER:
            self.fixes[entry] = self.on_tree(fix)
        self.fixes["0009"] = self.on_tree(run.deep(run.no_meaning(run.MEANINGS)))
        self.fixes["0001"] = self.fixes["0002"] = self.on_tree(run.deep(run.no_meaning((2, 3))))
        del self.fixes["0006"]  # about the deterministic form
        self.FAULTS = [
            ("takes `f8 14` as `false`, and a chunk of indefinite length", self.on_tree(run.deep(run.well_formed))),
            ("drops a tag and gives its content", self.on_tree(run.deep(lambda t: t[3][0] if t[0] == 6 else t))),
            ("reads `undefined` as `null`", self.on_tree(run.deep(lambda t: (7, 22, 22, None) if t[:2] == (7, 23) else t))),
            ("reads -0.0 as 0.0", self.on_tree(run.deep(lambda t: (7, t[1], 0, None) if run.is_float(t) and run.double(t) == 1 << 63 else t))),
        ]

    def on_tree(self, fix):
        def text(x):
            t = self.run.read_tree(x)
            return x if t is None else self.run.encode(fix(t))

        return text

    def ours(self, pruvo, texts):
        return [(value if rule == "ok" else self.run.expected("", (rule, rule, value))[0], rule) for rule, _, value in self.run.ours(pruvo, texts)]

    def views(self, ask):
        """Which of the three ways of RFC 8949 §5.6 the parser takes with duplicate keys."""
        ways = {
            "reject": "It rejects a map with duplicate keys, which RFC 8949 §5.6 allows and §5.4 asks of a decoder that checks validity.",
            "{0:0,0:1}": "It gives every pair of a map with duplicate keys, which RFC 8949 §5.6 allows: the application must check them.",
            "{0:0}": "It gives only the first pair with a duplicate key, which RFC 8949 §5.6 allows, with a warning about attacks.",
            "{0:1}": "It gives only the last pair with a duplicate key, which RFC 8949 §5.6 allows, with a warning about attacks.",
        }
        note = ways.get(ask([bytes.fromhex("a200000001")])[0])
        return [note] if note else [], lambda v: v

    def files(self):
        """The examples of Appendices A and F, as the spec's own tests list them."""
        text = (self.tests / "rfc8949.rs").read_text()
        for name, valid in ("appendix_a", True), ("appendix_f", False):
            body = re.search(rf"fn {name}\(\) \{{(.*?)let mut n", text, re.S)[1]
            for h in " ".join(re.findall(r'"([^"]*)"', re.sub(r"//.*", "", body))).replace("\\", " ").split():
                yield h, valid, bytes.fromhex(h)


FORMATS = {"toml": Toml, "json": Json, "cbor": Cbor}


# --- The comparison --------------------------------------------------------------------------------


class Check:
    """The parser under test, `cmd`, beside Pruvo's. `causes` is what may explain a difference: a
    title, the two verdicts it is about (None: any), and what takes it out of a text."""

    def __init__(self, fmt, cmd):
        self.run = load(fmt)
        self.format = FORMATS[fmt](self.run)
        self.cmd = cmd
        subprocess.run(
            ["cargo", "build", "-q", "--release", "--locked", "-p", self.format.package, "--example", self.format.example],
            cwd=ROOT,
            check=True,
        )
        meta = subprocess.run(
            ["cargo", "metadata", "--format-version=1", "--no-deps", "--locked"], cwd=ROOT, check=True, stdout=subprocess.PIPE
        ).stdout.decode()
        target = re.search(r'"target_directory":"([^"]+)"', meta).group(1)
        self.pruvo = [f"{target}/release/examples/{self.format.example}", *self.format.args]
        self.causes = []
        self.notes, self.view = [], lambda v: v

    def ours(self, texts):
        """Pruvo's answer to each text, and the rule it names."""
        if hasattr(self.format, "ours"):
            return self.format.ours(self.pruvo, texts)
        return [line.rpartition(" ")[::2] for line in self.run.ask(self.pruvo, texts)]

    def theirs(self, texts, fault=None):
        return self.run.ask(self.cmd, [fault(x) for x in texts] if fault else texts)

    def same(self, a, b):
        return a == b or self.view(a) == self.view(b)

    def compare(self, texts, fault=None):
        """For each text, whether Pruvo accepts it, and None if the two agree or else what the
        difference looks like and the causes that explain it (None if they do not)."""
        ours, theirs = self.ours(texts), self.theirs(texts, fault)
        out = [[self.run.kind(a) == "accept", None] for a, _ in ours]
        left = []
        for i, ((a, rule), b) in enumerate(zip(ours, theirs)):
            if b == "limit":
                out[i][1] = ["", (OWN_LIMIT,)]
            elif not self.same(a, b):
                kinds = self.run.kind(a), self.run.kind(b)
                shown = "Pruvo accepts" if kinds[0] == "accept" else f"Pruvo rejects (`{rule}`)"
                other = {"accept": "accepts", "reject": "rejects"}.get(kinds[1], kinds[1])
                out[i][1] = [f"{shown}, the parser {other}" + (", another value" if kinds == ("accept",) * 2 else ""), None]
                left.append((i, texts[i], kinds, []))
        # Take one cause out at a time, until the two agree or no cause is about what is left.
        while left:
            again = []
            for i, x, kinds, used in left:
                for title, verdicts, fix in self.causes:
                    if verdicts in (kinds, None) and fix and (y := fix(x)) != x:
                        again.append((i, y, [*used, title]))
                        break
            left = []
            new = [x for _, x, _ in again]
            for (i, x, used), (a, _), b in zip(again, self.ours(new), self.theirs(new, fault)):
                if b == "limit" or self.same(a, b):
                    out[i][1][1] = tuple(sorted(set(used)))
                else:
                    left.append((i, x, (self.run.kind(a), self.run.kind(b)), used))
        return out

    def minimize(self, x, pattern, fault=None):
        """A shorter text with the same unexplained difference: the shortest that leaving out one piece
        gives, again and again. Each round asks about every piece at once, so it starts each parser once."""
        while True:
            sizes = {n for n in (*range(1, 9), *(2**k for k in range(4, 20))) if n <= len(x)}
            pieces = ((i, n) for n in sorted(sizes, reverse=True) for i in range(0, len(x) - n + 1, max(1, n // 4)))
            shorter = list(dict.fromkeys(x[:i] + x[i + n :] for i, n in pieces))
            if self.format.binary:
                shorter = self.run.shorter(x) + shorter
            same = (y for y, (_, found) in zip(shorter, self.compare(shorter, fault)) if found == [pattern, None])
            y = next(same, None)
            if y is None:
                return x
            x = y

    def probe(self, fmt):
        """Which known differences the parser has: (title, class, link, input, both answers)."""
        self.notes, self.view = self.format.views(self.theirs)
        known = []
        for path in sorted((ROOT / "formats" / fmt / "ledger").glob("0*.md")):
            text = path.read_text()
            title = re.match(r"# \d+: (.*)", text)[1]
            kind = re.search(r"\*\*Classification:\*\* ([A-Z-]+)", text)[1]
            x = bytes.fromhex(re.search(r"Hex:\n\n```text\n(.*?)```", text, re.S)[1])
            kind = {"IMPL-BUG": "bug", "STD-AMBIGUITY": "ambiguity", "CONFIG": "allowed", "OUT-OF-SCOPE": "allowed"}.get(kind, kind)
            known.append((title, kind, path, x, self.format.fixes.get(path.stem)))
        known += [(title, kind, None, x, fix) for title, kind, x, fix in self.format.CASES]
        found = []
        for title, kind, path, x, fix in known:
            a, b = self.ours([x])[0][0], self.theirs([x])[0]
            if not self.same(a, b):
                found.append((title, kind, path, x, a, b))
                # In a binary format one cause can show as a rejection or as another value.
                kinds = None if self.format.binary else (self.run.kind(a), self.run.kind(b))
                self.causes.append((title, kinds, fix))
        return found, len(known)

    def suite(self):
        """The official suite: how many files of each sort, and those with a wrong answer. Pruvo's
        answers are the expected ones: its own tests check them against the suite in CI."""
        files = list(self.format.files())
        counts, wrong = Counter(), []
        answers = self.compare([x for _, _, x in files])
        for (name, valid, x), (_, found) in zip(files, answers):
            sort = {True: "valid", False: "invalid", None: "open"}[valid]
            counts[sort] += 1
            allowed = {OWN_LIMIT, *(t for t, kind, *_ in self.found if kind == "allowed")}
            if found and valid is not None and not (found[1] and set(found[1]) <= allowed):
                wrong.append((name, found[0]))
        return counts, wrong


# --- The runs --------------------------------------------------------------------------------------

CHECK = None  # set before the worker processes are forked


def texts(shard, shards, seed, count, every=1):
    gen = CHECK.run.Generator(seed + shard)
    short = itertools.islice(CHECK.run.short_texts(), shard * every, None, shards * every)
    return itertools.chain(short, (gen.text() for _ in range(count // shards)))


def fuzz(args):
    shard, shards, seed, count = args
    outcomes, explained, unsorted = Counter(), Counter(), {}
    stream = texts(shard, shards, seed, count)
    while batch := list(itertools.islice(stream, BATCH)):
        for x, (accepted, found) in zip(batch, CHECK.compare(batch)):
            outcomes["accepted" if accepted else "rejected"] += 1
            if found and found[1]:
                explained[found[1]] += 1
            elif found:
                n, xs = unsorted.get(found[0], (0, []))
                unsorted[found[0]] = n + 1, sorted({*xs, x}, key=lambda y: (len(y), y))[:SAMPLES]
    return outcomes, explained, unsorted


def plant(args):
    """The shortest text found that shows a fault: one the parser itself reads without an unexplained
    difference, and reads wrong once the fault is in front of it. Or "own" if there is none because the
    parser makes that mistake itself (its answers are wrong, and the fault changes none of them), and None if the run cannot see the fault."""
    fault, seed, count = args
    title, fix = CHECK.format.FAULTS[fault]
    stream = (x for x in texts(0, 1, seed, count, every=10) if fix(x) != x)
    own, shown, changes, wrong = False, [], False, False
    while batch := list(itertools.islice(stream, BATCH)):
        clean, broken = CHECK.compare(batch), CHECK.compare(batch, fix)
        changes = changes or CHECK.theirs(batch) != CHECK.theirs(batch, fix)
        wrong = wrong or any(a for _, a in clean)
        for x, (_, a), (_, b) in zip(batch, clean, broken):
            if not b or b[1]:
                continue
            if a and not a[1]:
                own = True
            else:
                shown = sorted([*shown, (x, b[0])], key=lambda s: (len(s[0]), s[0]))[:1]
    return title, CHECK.minimize(*shown[0], fix) if shown else "own" if own or wrong and not changes else None


def code(x):
    """An input as it can be shown in a table."""
    if CHECK.format.binary:
        return f"`{x.hex() if len(x) <= 40 else x[:38].hex() + '...'}`"
    s = x.decode("utf-8", "backslashreplace")
    s = "".join(c if c.isascii() and c.isprintable() else c.encode("unicode_escape").decode() for c in s)
    s = s if len(s) <= 80 else s[:77] + "..."
    ticks = "``" if "`" in s else "`"
    return f"{ticks}{' ' if ticks != '`' else ''}{s}{' ' if ticks != '`' else ''}{ticks}".replace("|", "\\|")


def answer(a):
    a = a if len(a) <= 60 else a[:57] + "..."
    return a if a in ("reject", "limit") else f"`{a}`"


def shown(x):
    if x is None:
        return "**MISSED**"
    return "not tried, since the parser makes this mistake itself" if x == "own" else f"found, {code(x)}"


def report(args, found, asked, suite, counts, planted, out):
    fmt = CHECK.format
    outcomes, explained, unsorted = counts
    total = sum(outcomes.values())
    lines = [
        f"# {args.name} {args.version} against {fmt.standard}",
        "",
        "- **Verdict:** TODO: one sentence, written after the differences below are sorted",
        f"- **Claim:** {args.claim or 'none given'}",
        f"- **Source:** {args.source or 'not given'}",
        f"- **Checked:** {datetime.date.today()}, with `scripts/check-outside-parser.py {args.format}`, "
        f"seed {args.seed}, {args.count:,} random texts",
        "",
        "## Differences",
        "",
        "| Input | Class | Pruvo | The parser | What it is |",
        "|---|---|---|---|---|",
    ]
    order = {"bug": 0, "ambiguity": 1, "allowed": 2}
    for title, kind, path, x, a, b in sorted(found, key=lambda f: order.get(f[1], 3)):
        link = title
        if path:
            here = "../../" if out and out.resolve().is_relative_to(ROOT / "docs/parser-checks") else f"{ROOT}/"
            link = f"As in [ledger {path.stem}]({here}{path.relative_to(ROOT)}): {title}"
        lines.append(f"| {code(x)} | {kind} | {answer(a)} | {answer(b)} | {link} |")
    for pattern, (n, xs) in sorted(unsorted.items()):
        for x in xs:
            a, b = CHECK.ours([x])[0][0], CHECK.theirs([x])[0]
            lines.append(f"| {code(x)} | TODO | {answer(a)} | {answer(b)} | {pattern}. One of {n:,} such texts |")
    if not found and not unsorted:
        lines.append("| none | | | | |")
    lines += ["", *(f"- {n}" for n in CHECK.notes)] if CHECK.notes else []
    files, wrong = suite
    limited = sum(n for causes, n in explained.items() if OWN_LIMIT in causes)
    lines += [
        "",
        "## What was run",
        "",
        f"- **{fmt.suite}**, {fmt.listed}: {files['valid']} valid and {files['invalid']} invalid "
        f"inputs" + (f" (and {files['open']} that may go either way)" if files["open"] else "") + f". {len(wrong)} wrong.",
        *(f"  - `{name}`: {what}" for name, what in wrong[:20]),
        f"- **Known differences:** the {asked} inputs of the ledger and the script. {len(found)} differ, listed above.",
        f"- **Fuzzing:** {total:,} texts, of which Pruvo accepts {outcomes['accepted']:,}. "
        f"{sum(explained.values()) - limited:,} differ only for the reasons above, and "
        f"{sum(n for n, _ in unsorted.values()):,} for others."
        + (f" In {limited:,} the parser stopped at a limit of its own." if limited else ""),
        "- **Faults put in front of the parser**, to show that this run finds them:",
        *(f"  - {t}: {shown(x)}" for t, x in planted),
        "",
        "## Limits",
        "",
        "TODO: the parser's own limits (nesting, size of numbers) that its driver raises or never meets.",
        "",
        f"This is evidence from tests, not a proof: Pruvo's {fmt.proven} is proven, and this one was compared with it.",
        "",
    ]
    return "\n".join(lines)


def main():
    global CHECK
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("format", choices=sorted(FORMATS))
    ap.add_argument("--name", required=True)
    ap.add_argument("--version", required=True)
    ap.add_argument("--claim", help="what the parser says about itself, in its own words")
    ap.add_argument("--source", help="where the parser and its claim are")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=1_000_000, help="random texts, beside every short text")
    ap.add_argument("--jobs", type=int, default=min(4, multiprocessing.cpu_count()))
    ap.add_argument("--out", type=Path, help="write the report here, which must not exist yet")
    ap.add_argument("driver", nargs="+", help="after --, the command that runs the parser's driver")
    args = ap.parse_args()
    if args.out and args.out.exists():
        sys.exit(f"{args.out} exists: a report is finished by hand, so it is not overwritten")
    if not FORMATS[args.format].tests.is_dir():
        sys.exit(f"fetch the suite first: scripts/fetch-{FORMATS[args.format].suite.lower()}.sh")

    CHECK = Check(args.format, args.driver)
    if len(CHECK.run.ask(args.driver, [b"", b"a", b"1"])) != 3 or CHECK.theirs([b"\xff"])[0] != "reject":
        sys.exit(f"the driver does not follow the contract: {shlex.join(args.driver)}")
    CHECK.found, asked = CHECK.probe(args.format)
    suite = CHECK.suite()
    with multiprocessing.get_context("fork").Pool(args.jobs) as pool:
        faults = pool.map_async(plant, [(i, args.seed, 100_000) for i in range(len(CHECK.format.FAULTS))], chunksize=1)
        shards = pool.map(fuzz, [(k, args.jobs, args.seed, args.count) for k in range(args.jobs)], chunksize=1)
        planted = faults.get()
    outcomes, explained, unsorted = Counter(), Counter(), {}
    for o, e, u in shards:
        outcomes += o
        explained += e
        for pattern, (n, xs) in u.items():
            m, ys = unsorted.get(pattern, (0, []))
            unsorted[pattern] = m + n, sorted({*xs, *ys}, key=lambda y: (len(y), y))[:SAMPLES]
    for pattern, (n, xs) in unsorted.items():
        unsorted[pattern] = n, sorted({CHECK.minimize(x, pattern) for x in xs})[:4]
    text = report(args, CHECK.found, asked, suite, (outcomes, explained, unsorted), planted, args.out)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
        print(f"wrote {args.out}: {len(unsorted)} kinds of difference to sort by hand")
    else:
        print(text)
    if missed := [t for t, x in planted if x is None]:
        sys.exit(f"faults not found, so this run shows nothing: {missed}")


if __name__ == "__main__":
    main()
