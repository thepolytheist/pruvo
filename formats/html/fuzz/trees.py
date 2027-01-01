#!/usr/bin/env python3
"""Differential fuzzing of the verified HTML parser against lexbor, html5ever, validator.nu and parse5
(formats/html/docs/0001-scope.md, section 8). See README.md in this directory. `run.py` does the same for
the tokenizer alone.

Every page and fragment goes to all five. The trees and the documents' modes must be the same, or differ in a
way the ledger explains. Anything else is minimized and printed, and the run fails.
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

from run import BUILD, REFS, ROOT, ask

HTML = Path(__file__).resolve().parents[1]
SUITE = HTML / "wpt"
BATCH = 50_000

# A case is a start and a text. A start is `tree`, the element that the text is given to (or `-` for a whole
# document), and whether scripting is on.
PAGE = "tree - 0"

VOID = "area base br col embed hr img input link meta param source track wbr".split()
# Every element that the tree builder names, one that it did, and one that it never did.
ELEMENTS = """a address annotation-xml applet area article aside b base basefont bgsound big blockquote body br
button caption center code col colgroup dd desc details dialog dir div dl dt em embed fieldset figcaption figure
font footer foreignObject form frame frameset h1 h2 h6 head header hgroup hr html i iframe image img input isindex keygen
li
link listing main malignmark marquee math menu meta mglyph mi mn mo ms mtext nav nobr noembed noframes noscript
object ol optgroup option p param plaintext pre rb rp rt rtc ruby s script search section select selectedcontent small source span
strike strong style sub summary sup svg table tbody td template textarea tfoot th thead title tr track tt u ul
var wbr xmp sarcasm""".split()
CONTEXTS = [f"html:{x}" for x in ELEMENTS if x not in ("desc", "foreignObject", "mi", "mo", "mn", "ms", "mtext")] + [
    "svg:svg", "svg:desc", "svg:title", "svg:foreignObject", "svg:g", "svg:p",
    "math:math", "math:mi", "math:mo", "math:mn", "math:ms", "math:mtext", "math:annotation-xml", "math:p"]
# Elements that act on each other. Every page of up to so many of their tags is tried.
GROUPS = [
    ("a b p div", 5),
    ("b p", 7),
    ("table td a p", 5),
    ("table tr td caption", 5),
    ("table colgroup col template", 5),
    ("table tbody tr select", 5),
    ("template tr td div", 5),
    ("form input table template", 5),
    ("select option optgroup hr", 5),
    ("select option button p", 5),
    ("select option button selectedcontent", 5),
    ("html head body p", 5),
    ("head title script template", 5),
    ("frameset frame noframes html", 5),
    ("svg desc p title", 5),
    ("math mi annotation-xml svg", 5),
    ("svg foreignObject table td", 5),
    ("math b font p", 5),
    ("ruby rt rtc rb", 5),
    ("ul li dd p", 5),
    ("nobr b table td", 5),
    ("button p div b", 5),
    ("marquee b table p", 5),
    ("h1 h2 p div", 5),
]
DOCTYPES = """<!DOCTYPE html>|<!DOCTYPE x>|<!DOCTYPE>|<!DOCTYPE html SYSTEM "about:legacy-compat">|<!DOCTYPE html PUBLIC "HTML">
<!DOCTYPE html PUBLIC "-//W3C//DTD HTML 4.01//EN">|<!DOCTYPE html PUBLIC "-//w3c//dtd html 3.2//en" "x">
<!DOCTYPE html PUBLIC "-//W3C//DTD HTML 4.01 Transitional//EN" "x">
<!DOCTYPE html PUBLIC "-//W3C//DTD HTML 4.01 Transitional//EN">
<!DOCTYPE html PUBLIC "-//W3C//DTD HTML 4.01 Frameset//EN" "">
<!DOCTYPE html PUBLIC "-//W3C//DTD XHTML 1.0 Frameset//EN">|<!DOCTYPE html PUBLIC "-//W3C//DTD XHTML 1.0 Strict//EN" "x">
<!DOCTYPE html SYSTEM "http://www.ibm.com/data/dtd/v11/ibmxhtml1-transitional.dtd">|<!DOCTYPE html PUBLIC "-//IETF//DTD HTML//EN//3.0">
<!DOCTYPE html PUBLIC "-/W3C/DTD HTML 4.0 Transitional/EN" "x">|<!DOCTYPE HTML PUBLIC "" "">""".replace("\n", "|").split("|")


# --- What is compared -------------------------------------------------------------------------------


def normal(case, answer):
    """An answer's tree and, for a document, its mode. A fragment's mode is its context's."""
    tree, _, rest = answer.partition(" ")
    if rest and tree != "crash":
        tree = bytes.fromhex(tree).replace(b"\n| ", b"\n").removeprefix(b"| ")
    return tree, rest.split(" ")[0] if case[0].startswith("tree - ") else ""


def outside(ours):
    """Whether the page needs something that is out of scope, so that pruvo gives an outcome's ID."""
    return " " not in ours and not ours.startswith("crash")


def shown(case, answer):
    tree, mode = normal(case, answer)
    return f"{mode} {tree.decode().split(chr(10)) if isinstance(tree, bytes) else tree}"


# --- What the ledger explains -----------------------------------------------------------------------

def without(names, instead=""):
    """Takes the tags with these names out of the text, or gives them the name `instead`."""
    tag = re.compile(rf"(?i)<(/?)(?:{names})(?=[\s/>]|$)([^>]*>?)")
    return lambda start, x: (start, tag.sub(rf"<\1{instead}\2" if instead else "", x))


def to_div(names, fix=lambda start, x: (start, x)):
    """After `fix`, gives the text to a <div> instead of to one of these elements."""
    return lambda start, x: (re.sub(rf"^tree html:(?:{names}) ", "tree html:div ", start), fix(start, x)[1])


def only_in(context, fix):
    return lambda start, x: fix(start, x) if start.startswith(f"tree {context} ") else (start, x)


def text(pattern, new):
    return lambda start, x: (start, re.sub(pattern, new, x))


def in_fragment(pattern, fix):
    """Only for a fragment whose text has the pattern."""
    return lambda start, x: fix(start, x) if not start.startswith("tree - ") and re.search(pattern, x) else (start, x)


def without_copies(answer):
    """The lines of an answer's tree, but for what is in a <selectedcontent>."""
    tree = answer.partition(" ")[0]
    lines, inside = [], None
    for line in bytes.fromhex(tree).split(b"\n| ") if tree != "crash" else [answer]:
        depth = len(line) - len(line.lstrip(b" ")) if lines else 0
        if inside is not None and depth > inside:
            continue
        inside = depth if line.strip(b" |") == b"<selectedcontent>" else None
        lines.append(line)
    return lines


# The entry, the parsers it is about, and what takes its cause out of the case. The entry explains a
# difference only if, once it has, they agree.
LEDGER = [
    ("0003", ("parse5",), text(r"<\?", "<!?")),
    ("0005", ("validator.nu",), text(r"&#$", "&#z")),
    ("0006", ("validator.nu",), text(r"(<!\[C?D?A?T?A?)$", r"\1x")),
    ("0008", ("lexbor",), text(r"(?i)(<!doctype\s*)(?:public|system)", r"\1x")),
    ("0009", ("validator.nu",), text(r"<\?[^>]*", lambda m: m[0].replace("\0", ""))),
    ("0012", ("html5ever", "validator.nu", "parse5"), text(r"(?i)(<!doctype[^>]*)HTML 4.01", r"\1x")),
    ("0013", ("lexbor",), without("sup", "sub")),
    ("0014", ("lexbor",), without("html|body")),
    ("0015", ("lexbor",), text(r"(?i)<!doctype[^>]*>?", "")),
    ("0034", ("lexbor", "validator.nu"), without("optgroup|option|rb|rp|rt|rtc", "x-y")),
    ("0036", ("lexbor",), text(r"(?i)\btype", "x")),
    ("0017", ("html5ever",), only_in("html:select", without("input"))),
    ("0018", ("html5ever", "validator.nu", "parse5"), without("form")),
    ("0019", ("html5ever",), without("annotation-xml|mi|mo|mn|ms|mtext|desc|title|foreignObject", "x-y")),
    ("0020", ("html5ever",), text(r"(?i)[\r\n]|&#(?:x0*a|0*10)(?![0-9a-f]);?", "")),
    ("0021", ("html5ever", "parse5"), without("frameset")),
    ("0024", ("validator.nu",), without("dialog", "sarcasm")),
    ("0025", ("validator.nu",), to_div("form")),
    ("0026", ("parse5",), to_div("noscript")),
    ("0027", ("parse5",), to_div("select|option|optgroup", without("select"))),
    ("0028", ("parse5",), without("search", "section")),
    ("0040", ("parse5",), without("fedropshadow", "x-y")),
    ("0029", ("parse5",), text(r"<!\[", "<!x")),
    ("0030", ("validator.nu",), text(r"(?i)</([pb]r?)(?=[\s/>])", r"</x-\1")),
    ("0022", ("validator.nu",), text("\0", "")),
    ("0023", ("parse5",), text("\0", "")),
    ("0016", ("html5ever", "validator.nu"), text(r"(?i)<!doctype[^>]*>?", "")),
    ("0031", ("html5ever", "validator.nu", "parse5"), without("template")),
    ("0033", ("validator.nu",), without("html|body")),
    ("0035", ("parse5",), text(r"(?i)</(tbody|thead|tfoot)", r"</x-\1")),
    ("0042", ("validator.nu",), text(r"(?i)</(tbody|thead|tfoot)", r"</x-\1")),
    ("0041", ("html5ever",), without("isindex", "x-y")),
    ("0037", ("html5ever", "validator.nu"), lambda start, x: (re.sub("^tree (?:svg|math):[^ ]*", "tree html:div", start), x)),
    ("0038", ("validator.nu",), without("math|svg", "x-y")),
    ("0032", ("validator.nu",), text(r"(?<=>)[^<]*", lambda m: re.sub(r"[ \t\n\f\r]", "", m[0]))),
    ("0046", ("html5ever", "validator.nu", "parse5"), without("selectedcontent", "x-y")),
    ("0048", ("lexbor",), in_fragment(r"(?i)<selectedcontent", lambda start, x: (start, x + "</option></select>"))),
    ("0047", ("lexbor",), text(r"(?is)<selectedcontent(?=.*<selectedcontent)", "<x-y")),
    ("0047", ("lexbor",), without("script|frame|iframe|embed|object", "x-y")),
    ("0039", ("validator.nu",), without("a|b|big|code|em|font|i|nobr|s|small|strike|strong|tt|u", "x-y")),
]
# End tags at the end could hide other differences. So these entries also need the trees to be the same but for
# the copies, before their fix.
ONLY_COPIES = {"0048"}


def explain(pruvo, name, cases):
    """The ledger entries that explain each difference between pruvo and the parser `name`, or None. Tries each
    entry alone, and then takes one cause out after the other, until the two agree or no entry is left."""
    done = [None] * len(cases)
    for alone in (True, False):
        now, entries = list(cases), [[] for _ in cases]
        for entry, names, fix in LEDGER:
            again, new = [], []
            for i in range(len(cases)) if name in names else []:
                if done[i] is None and (case := fix(*now[i])) != now[i]:
                    again.append(i)
                    new.append(case)
            if again and entry in ONLY_COPIES:
                before = [now[i] for i in again]
                same = [without_copies(a) == without_copies(b) for a, b in zip(ask(pruvo, before), ask(REFS[name], before))]
                again, new = ([x for x, s in zip(xs, same) if s] for xs in (again, new))
            if not again:
                continue
            for i, c, a, b in zip(again, new, ask(pruvo, new), ask(REFS[name], new)):
                if not alone:
                    now[i] = c
                    entries[i].append(entry)
                if not outside(a) and normal(c, a) == normal(c, b):
                    done[i] = entry if alone else ", ".join(entries[i])
    return done


def compare(pruvo, cases, refs=tuple(REFS)):
    """For each case, pruvo's answer and the list of differences: (parser, entries or None)."""
    with ThreadPoolExecutor(5) as pool:
        ours, *theirs = pool.map(lambda cmd: ask(cmd, cases), [pruvo, *(REFS[n] for n in refs)])
    found = [[] for _ in cases]
    for name, lines in zip(refs, theirs):
        differ = [i for i, (c, a, b) in enumerate(zip(cases, ours, lines)) if not outside(a) and normal(c, a) != normal(c, b)]
        for i, entry in zip(differ, explain(pruvo, name, [cases[i] for i in differ])):
            found[i].append((name, entry))
    return list(zip(ours, found))


PIECE = re.compile(r"<[^<>]*>?|[^<]", re.S)


def minimize(pruvo, case, name):
    """A shorter text with an unexplained difference: first without whole tags, then without characters."""
    start, x = case
    for split in (PIECE.findall, list):
        size = max(1, len(split(x)) // 2)
        while True:
            x_ = split(x)
            ways = ["".join(x_[:i] + x_[i + size :]) for i in range(0, len(x_), size)]
            good = [y for y, (_, found) in zip(ways, compare(pruvo, [(start, y) for y in ways], [name])) if (name, None) in found]
            if good:
                x = good[0]
            elif size > 1:
                size //= 2
            else:
                break
    for other in (PAGE, "tree html:div 0", start.rpartition(" ")[0] + " 0"):
        if (name, None) in compare(pruvo, [(other, x)], [name])[0][1]:
            return other, x
    return start, x


# --- Texts ------------------------------------------------------------------------------------------


def suite():
    """The Web Platform Tests' tree tests: the texts and what they are given to."""
    for p in sorted(SUITE.glob("*.dat")):
        for t in re.split(r"(?:^|\n\n)(?=#data\n)", p.read_text(encoding="utf8", errors="replace")):
            m = re.match(r"#data\n(.*?)\n?#errors\n(.*)", t, re.S)
            if m:
                c = re.search(r"^#document-fragment\n(.*)$", m[2], re.M)
                c = "-" if c is None else c[1].replace(" ", ":") if " " in c[1] else f"html:{c[1]}"
                for scripting in (0, 1):
                    yield f"tree {c} {scripting}", m[1]


def spec_strings(file):
    """The strings in a file of the spec."""
    return re.findall(r'"([^"\\]+)"', (HTML / "spec" / "src" / file).read_text())


def short_texts():
    for names, longest in GROUPS:
        tags = [t for n in names.split() for t in ([f"<{n}>"] if n in VOID else [f"<{n}>", f"</{n}>"])] + ["x"]
        for n in range(longest + 1):
            for t in itertools.product(tags, repeat=n):
                yield PAGE, "".join(t)
    for a, b in itertools.product(ELEMENTS, repeat=2):
        for x in (f"<{a}><{b}>x</{a}>y</{b}>z", f"<b><{a}>x</{b}>y<p>z", f"<table><{a}><{b}>x</table>y",
                  f"<svg><{a}><{b}>x", f"<math><{a}/></{b}>x", f"<select><{a}>x</{b}>y", f"<template><{a}></{b}><tr>x"):
            yield PAGE, x
    # Blocks inside formatting elements, up to more than the adoption agency algorithm's eight rounds.
    for names in itertools.chain.from_iterable(itertools.product("abi", repeat=n) for n in (1, 2, 3, 4)):
        for blocks in range(11):
            for a, out in itertools.product("abi", ("", "</div>", "</div></div>")):
                yield PAGE, "".join(f"<{n}>" for n in names) + "<div>" * blocks + f"</{a}>{out}x"
    for c in CONTEXTS:
        for a in ELEMENTS:
            for s in (0, 1):
                yield f"tree {c} {s}", f"<{a}>x</{a}>y"
                yield f"tree {c} {s}", f"</{a}>x<td>"
    for d in DOCTYPES:
        for x in ("<p><table>", "x<p><table>", "<!--x-->" + d):
            yield PAGE, d + x
    # The names that SVG and MathML spell in their own way, and the public identifiers of old pages.
    for name in spec_strings("foreign_names.rs"):
        for x in (name, name.lower(), name.upper(), name[:-1], name + "x"):
            for t in ("svg", "math"):
                yield PAGE, f"<{t}><{x} {x}=1><p {x}=2>"
    for name in spec_strings("quirks.rs"):
        for x in (name, name.lower(), name[:-1], name + "x", "x" + name):
            for system in ("", ' ""', ' "x"', f' "{x}"'):
                yield PAGE, f'<!DOCTYPE html PUBLIC "{x}"{system}><p><table>'
            yield PAGE, f'<!DOCTYPE html SYSTEM "{x}"><p><table>'


class Generator:
    ATTRIBUTES = """a=1 a=2 b=2 a type=hidden type=HIDDEN type=text class="x" color=red face=x size=1 encoding=text/html
        encoding=application/xhtml+xml encoding=TEXT/HTML definitionurl=q viewbox=0 id=1 name=a xlink:href=x xlink:type=x
        xlink:actuate=x xlink:arcrole=x xlink:role=x xlink:show=x xlink:title=x xml:lang=x xml:space=x xmlns=x
        xmlns=http://www.w3.org/2000/svg xmlns:xlink=x xmlns:xlink=http://www.w3.org/1999/xlink x=&amp;y x="&not="
        x=&notit; é \0 A=3 action=x prompt=y""".split() + ["a=1 a=2"]
    TEXTS = ["x", "x", "x", " ", "\n", "y z", "&amp;", "&notin", "&#0;", "&#13;", "&#128;", "<", "</", "<!", "&", "\0", "]]>", "\r\n", "\x01",
             " \0 x", "\ufeff", "\f\t"]
    MARKS = ["<!--c-->", "<!-->", "<!--a--!>", "<![CDATA[x]]>", "<![CDATA[ ]]>", "<![CDATA[\0]]>", "</>", "<!x>", "</ x>", "<!--",
             "<?x y>", "<?x?>", "<?xml a?>", "<?1>"]
    PLAIN = ("plaintext", "frameset", "frame", "html", "script", "style", "textarea", "xmp", "iframe", "noframes", "noembed", "title")

    def __init__(self, seed):
        self.r = random.Random(seed)
        self.suite = list(suite())
        self.groups = [g.split() for g, _ in GROUPS]

    def names(self):
        r = self.r
        if r.random() < 0.5:
            return r.choice(self.groups) + r.choice(self.groups) * (r.random() < 0.5)
        return r.choices(ELEMENTS, [1 if e in self.PLAIN else 5 for e in ELEMENTS], k=r.randint(2, 7))

    def piece(self, names):
        r = self.r
        k = r.random()
        t = r.choice(names) if r.random() < 0.85 else r.choice(ELEMENTS)
        if r.random() < 0.03:
            t = t.upper()
        if k < 0.52:
            a = "".join(" " + r.choice(self.ATTRIBUTES) for _ in range(r.choice([0, 0, 0, 1, 1, 2])))
            return f"<{t}{a}{'/' if r.random() < 0.07 else ''}>"
        if k < 0.82:
            return f"</{t}>"
        if k < 0.95:
            return r.choice(self.TEXTS)
        return r.choice(self.MARKS if r.random() < 0.85 else DOCTYPES)

    def mutate(self, x):
        r = self.r
        for _ in range(r.choice([1, 1, 2, 4])):
            p = PIECE.findall(x)
            i, j = sorted((r.randrange(len(p) + 1), r.randrange(len(p) + 1)))
            k = r.random()
            if k < 0.3:
                p[i : min(j, i + 3)] = []
            elif k < 0.8:
                p.insert(i, self.piece(ELEMENTS))
            else:
                p[j:j] = p[i : min(j, i + 40)]
            x = "".join(p)
        return x

    def case(self):
        r = self.r
        if r.random() < 0.2:
            start, x = r.choice(self.suite)
            return start, self.mutate(x)
        context = r.choice(CONTEXTS) if r.random() < 0.4 else "-"
        names = self.names()
        x = r.choice(DOCTYPES) if r.random() < 0.1 else ""
        x += "".join(self.piece(names) for _ in range(r.choice([2, 4, 6, 9, 14, 30])))
        return f"tree {context} {r.randrange(2)}", x


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100_000, help="random texts")
    ap.add_argument("--no-short", action="store_true", help="skip the short texts and the suite's")
    ap.add_argument("--show", type=int, default=10, help="how many unexplained texts to minimize for each parser")
    args = ap.parse_args()
    if not SUITE.is_dir():
        sys.exit("run scripts/fetch-wpt.sh first")
    if not (BUILD / "parse5" / "node_modules").exists():
        sys.exit("run scripts/fetch-html-refs.sh first")
    subprocess.run(
        ["cargo", "build", "-q", "--release", "--locked", "-p", "pruvo-html", "--example", "html_tree"], cwd=ROOT, check=True
    )
    meta = subprocess.run(
        ["cargo", "metadata", "--format-version=1", "--no-deps", "--locked"], cwd=ROOT, check=True, stdout=subprocess.PIPE
    ).stdout.decode()
    pruvo = [re.search(r'"target_directory":"([^"]+)"', meta).group(1) + "/release/examples/html_tree"]

    gen = Generator(args.seed)
    cases = (gen.case() for _ in range(args.count))
    if not args.no_short:
        cases = itertools.chain(suite(), short_texts(), cases)
    errors, out, known, unknown, total = Counter(), Counter(), Counter(), {}, 0
    while batch := list(itertools.islice(cases, BATCH)):
        total += len(batch)
        for case, (ours, found) in zip(batch, compare(pruvo, batch)):
            if outside(ours):
                out[ours] += 1
            else:
                errors.update(set(ours.split(" ")[2].split(",")) - {""} if ours.count(" ") == 2 else ["crash"])
            for name, entry in found:
                if entry:
                    known[("several entries" if "," in entry else entry, name)] += 1
                else:
                    unknown.setdefault(name, []).append(case)
    print(f"seed {args.seed}: {total} texts, Python {sys.version.split()[0]}")
    print("out of scope: " + (", ".join(f"{k} {n}" for k, n in sorted(out.items())) or "none"))
    print(f"{len(errors)} errors seen; the rarest: " + ", ".join(f"{e} {n}" for e, n in errors.most_common()[:-6:-1]))
    for (entry, name), n in sorted(known.items()):
        print(f"  {n:9} {name}: explained by {entry if ' ' in entry else f'ledger {entry}'}")
    for name, cs in unknown.items():
        print(f"  {len(cs):9} UNEXPLAINED {name}")
        some = random.Random(0).sample(cs, min(args.show, len(cs)))
        with ThreadPoolExecutor(8) as pool:
            small = Counter(pool.map(lambda c: minimize(pruvo, c, name), some))
        for case, n in sorted(small.items(), key=lambda kv: (len(kv[0][1]), kv[0])):
            a, b = ask(pruvo, [case])[0], ask(REFS[name], [case])[0]
            print(f"            {n} {case}")
            print(f"              pruvo {shown(case, a)}")
            print(f"              {name} {shown(case, b)}")
    sys.exit(1 if unknown else 0)


if __name__ == "__main__":
    main()
