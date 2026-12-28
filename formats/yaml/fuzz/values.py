#!/usr/bin/env python3
"""Differential fuzzing of the verified YAML loader against saphyr, eemeli/yaml, snakeyaml-engine and js-yaml
(formats/yaml/docs/0004-values-scope.md, section 9). See README.md in this directory.

run.py compares how a text is read. This compares what it stands for: types, tags, equal keys and aliases. The
texts are made from trees, whose syntax every parser reads alike. Each parser must give the values of Pruvo, or
the ledger must say what in the tree it takes in another way. Without that, it must give them. Anything else is
minimized and printed, and the run fails.
"""

import argparse
import itertools
import random
import re
import struct
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
from functools import partial

from run import BUILD, ask, driver

CORE = "tag:yaml.org,2002:"
JAVA = ["java", "-XX:+UseSerialGC", "-Xss8m", "-cp", f"{BUILD}/snakeyaml-engine.jar:{BUILD}/snakeyaml"]
REFS = {
    "saphyr": [str(BUILD / "load-saphyr")],
    "eemeli": ["node", str(BUILD / "eemeli" / "load.js")],
    "snakeyaml": [*JAVA, "LoadSnakeYaml"],
    "js-yaml": ["node", str(BUILD / "js-yaml" / "load.js")],
}
BATCH = 50_000

# --- Trees and their texts ----------------------------------------------------------------------------
#
# A stream is a tuple of documents. A node is one of
#   ("scalar", anchor, tag, quoted, text)   ("seq", anchor, tag, block, items)
#   ("alias", name)                         ("map", anchor, tag, block, ((key, value), ...))
# where the anchor and the tag may be "", and `block` asks for block style where it can stand.


def flow(n):
    if n[0] == "alias":
        return "*" + n[1]
    kind, anchor, tag, style, body = n
    props = "".join(p + " " for p in ("&" + anchor if anchor else "", tag) if p)
    if kind == "scalar":
        return props + ('"' + body + '"' if style else body)
    if kind == "seq":
        return props + "[" + ", ".join(map(flow, body)) + "]"
    return props + "{" + ", ".join(f"? {flow(k)} : {flow(v)}" for k, v in body) + "}"


def block(n, indent):
    """The node after `- `, `? `, `: ` or `--- `, in a parent with `indent` spaces."""
    if n[0] in ("alias", "scalar") or not n[3] or not n[4]:
        return flow(n)
    kind, anchor, tag, _, body = n
    props = " ".join(p for p in ("&" + anchor if anchor else "", tag) if p)
    start = "\n" + (indent + 2) * " "
    if kind == "seq":
        items = ["- " + block(x, indent + 2) for x in body]
    else:
        items = [f"? {block(k, indent + 2)}{start}: {block(v, indent + 2)}" for k, v in body]
    return props + start + start.join(items)


def text(docs):
    return "".join(f"--- {block(d, -2)}\n" for d in docs)


def scalar(t, tag="", quoted=False, anchor=""):
    return ("scalar", anchor, tag, quoted, t)


def children(n):
    if n[0] == "seq":
        return n[4]
    if n[0] == "map":
        return tuple(itertools.chain.from_iterable(n[4]))
    return ()


def nodes(n):
    yield n
    for c in children(n):
        yield from nodes(c)


def rebuild(n, by):
    """The node with `by` applied to each of its nodes, the innermost first."""
    if n[0] == "seq":
        n = (*n[:4], tuple(rebuild(x, by) for x in n[4]))
    elif n[0] == "map":
        n = (*n[:4], tuple((rebuild(k, by), rebuild(v, by)) for k, v in n[4]))
    return by(n)


# --- Values ---------------------------------------------------------------------------------------------
#
# What a driver's line says, in a form that can be compared: None, True, False, ("int", x), ("float", x), ("num", x),
# ("str", t), ("tag", t, value), ("seq", ...) and ("map", frozenset of pairs), or a word such as "cycle". `x` is
# the binary64 of a number.

TOKEN = re.compile(r"(null|true|false|int|float|num|str|cycle|bad|ok|[-+][SM]|(?=!))(?:!'([^']*)')?(?:=?'([^']*)')?")


def points(s):
    return "".join(chr(int(x, 16)) for x in re.findall(r"<([0-9A-F]+)>", s))


def binary64(t):
    """The binary64 of a number as YAML writes it."""
    low = t.lower()
    if low[-4:] in (".inf", ".nan"):
        return float(low.replace(".", ""))
    x = int(t, 0) if t[:2] in ("0x", "0o") else None
    try:
        return float(t) if x is None else float(x)
    except OverflowError:
        return float("inf")


def key(x):
    """A float that can be compared: `nan` is itself, and the zeros differ."""
    return "nan" if x != x else (x, str(x)[0] == "-")


def read(line):
    """The values of a stream, or `reject`."""
    if not line.endswith("ok"):
        return "reject"
    stack = [[]]
    opened = []
    tag = None
    for m in TOKEN.finditer(line):
        k, t, x = m.groups()
        if k == "ok":
            break
        if t is not None:
            tag = points(t)
        if k == "":
            continue  # saphyr's tag, before the value
        if k in ("+S", "+M"):
            opened.append((k, tag))
            tag = None
            stack.append([])
            continue
        if k in ("-S", "-M"):
            items = stack.pop()
            k, tag = opened.pop()
            v = ("seq", *items) if k == "+S" else ("map", frozenset(Counter(zip(items[::2], items[1::2])).items()))
        elif k in ("null", "true", "false"):
            v = {"null": None, "true": True, "false": False}[k]
        elif k in ("int", "float", "num"):
            v = (k, key(binary64(points(x)) if "<" in x else struct.unpack(">d", bytes.fromhex(x))[0]))
        elif k == "str":
            v = ("str", points(x))
        else:
            v = k
        stack[-1].append(v if tag is None else ("tag", tag, v))
        tag = None
    return tuple(stack[0])


def js_text(v):
    """A scalar as the key of a JavaScript object, or None for a collection."""
    if v is None or v is True or v is False:
        return str(v).lower().replace("none", "null")
    if v[0] == "str":
        return v[1]
    if v[0] not in ("int", "float"):
        return None
    if v[1] == "nan":
        return "NaN"
    x = v[1][0]
    if abs(x) == float("inf"):
        return "Infinity" if x > 0 else "-Infinity"
    if x and not 1e-6 <= abs(x) < 1e21:
        return re.sub(r"e([-+])0*", r"e\1", repr(x))
    t = f"{Decimal(repr(x)):f}"
    return "0" if x == 0 else t.rstrip("0").rstrip(".") if "." in t else t


def shown_by(name, v):
    """Pruvo's value as the parser's driver would show it. Where a parser has no way to tell two values apart, such
    as JavaScript with `1` and `1.0`, that is not a difference."""
    if not isinstance(v, tuple) or not v:
        return v
    js = name in ("eemeli", "js-yaml")
    if v[0] in ("int", "float"):
        x = v[1]
        if x != "nan" and (js or v[0] == "int") and x[0] == 0:
            x = (0.0, False)
        if js:
            return ("num", x)
        # saphyr's integers have 64 bits. A larger one is a float.
        return ("float" if name == "saphyr" and x != "nan" and not -(2.0**63) <= x[0] < 2.0**63 else v[0], x)
    if v[0] == "tag":
        return ("tag", v[1], shown_by(name, v[2])) if name == "saphyr" else shown_by(name, v[2])
    if v[0] == "seq":
        return ("seq", *(shown_by(name, x) for x in v[1:]))
    if v[0] == "map":
        pairs = Counter()
        for (a, b), n in v[1]:
            t = js_text(a) if name == "js-yaml" else None
            pairs[("str", t) if t is not None else shown_by(name, a), shown_by(name, b)] += n
        return ("map", frozenset(pairs.items()))
    return v


def zeros(v):
    """The driver's value with one zero, for JavaScript, where `-0` is not an integer."""
    if isinstance(v, tuple):
        if v[:1] == ("num",) and v[1] != "nan" and v[1][0] == 0:
            return ("num", (0.0, False))
        if v[:1] == ("map",):
            return ("map", frozenset(((zeros(a), zeros(b)), n) for (a, b), n in v[1]))
        return tuple(map(zeros, v))
    return v


class Answers:
    """What Pruvo and some of the others say of some streams."""

    def __init__(self, pruvo, streams, names=tuple(REFS)):
        data = [text(s).encode() for s in streams]
        # snakeyaml-engine can take forever to hash a value that holds itself, so it is only asked about the
        # stream without its cycles, by `explain`.
        cyclic = [without_cycles("", s) != s for s in streams] if "snakeyaml" in names else []

        def answers(name):
            if name != "snakeyaml":
                return ask(REFS[name], data)
            lines = iter(ask(REFS[name], [x for x, c in zip(data, cyclic) if not c]))
            return ["not asked" if c else next(lines) for c in cyclic]

        with ThreadPoolExecutor(len(names) + 1) as pool:
            ours, *theirs = pool.map(lambda f: f(), [lambda: ask(pruvo, data), *(partial(answers, n) for n in names)])
        self.lines = {"pruvo": ours, **dict(zip(names, theirs))}
        self.rules = [line.rpartition(" ")[2] for line in ours]

    def agrees(self, name, i):
        ours = read(self.lines["pruvo"][i])
        theirs = read(self.lines[name][i])
        if self.lines[name][i] == "not asked":
            return False
        if ours == "reject" or theirs == "reject":
            return ours == theirs
        if name in ("eemeli", "js-yaml"):
            theirs = zeros(theirs)
        return tuple(shown_by(name, v) for v in ours) == theirs


# --- What the ledger explains -------------------------------------------------------------------------
#
# Each entry says what one parser takes in another way, as a change to the tree that takes the cause out. A
# difference is explained if the parser agrees once the causes of its own are out, and not otherwise. What is
# equal, and which texts a tag allows, are written down here once more, independently of Pruvo.

INT = re.compile(r"[-+]?[0-9]+|0o[0-7]+|0x[0-9a-fA-F]+")
FLOAT = re.compile(r"[-+]?(\.[0-9]+|[0-9]+(\.[0-9]*)?)([eE][-+]?[0-9]+)?|[-+]?\.(inf|Inf|INF)|\.(nan|NaN|NAN)")
KINDS = [
    ("null", re.compile(r"null|Null|NULL|~|")),
    ("bool", re.compile(r"true|True|TRUE|false|False|FALSE")),
    ("int", INT),
    ("float", FLOAT),
    ("str", re.compile(r"[\s\S]*")),
    ("seq", None),
    ("map", None),
]


def full(tag):
    return CORE + tag[2:] if tag.startswith("!!") else tag[2:-1] if tag.startswith("!<") else tag


def kind_of(n):
    """The type of a node, `other` if its tag is not one of the Core schema's, or None if the tag does not fit."""
    tag = full(n[2])
    if n[0] != "scalar":
        return n[0] if tag in ("", "!", CORE + n[0]) else None if tag in (CORE + k for k, _ in KINDS) else "other"
    if tag == "!" or not tag and n[3]:
        return "str"
    if not tag:
        return next(k for k, r in KINDS if r.fullmatch(n[4]))
    for k, r in KINDS:
        if tag == CORE + k:
            return k if r and r.fullmatch(n[4]) else None
    return "other"


def exact(t):
    """A float without rounding: its sign, digits and power of ten. All zeros are one."""
    low = t.lower()
    if low[-4:] in (".inf", ".nan"):
        return low.lstrip("+")
    mantissa, _, power = low.partition("e")
    whole, _, part = mantissa.lstrip("+-").partition(".")
    digits = (whole + part).lstrip("0")
    zeros_ = len(digits) - len(digits.rstrip("0"))
    return (low[0] == "-", digits.rstrip("0"), int(power or 0) - len(part) + zeros_) if digits else 0


def walk(docs, change):
    """The stream with `change(node, env)` in the place of each node, in the order of the text, where `env` has the
    node that each anchor names so far, or None for one that is still open."""

    def go(n, env):
        n = change(n, env)
        if n[0] == "alias":
            return n
        if n[1]:
            env[n[1]] = mine = [None]
        if n[0] == "seq":
            n = (*n[:4], tuple([go(x, env) for x in n[4]]))
        elif n[0] == "map":
            n = (*n[:4], tuple([(go(k, env), go(v, env)) for k, v in n[4]]))
        if n[1]:
            mine[0] = n
        return n

    return tuple(go(d, {}) for d in docs)


def copied(docs):
    """The stream with what each alias names in its place, but for one inside what it names."""

    def go(n, env):
        if n[0] == "alias":
            return env[n[1]][0] or n
        mine = [None]
        if n[1]:
            env[n[1]] = mine
        if n[0] == "seq":
            n = (*n[:4], tuple([go(x, env) for x in n[4]]))
        elif n[0] == "map":
            n = (*n[:4], tuple([(go(k, env), go(v, env)) for k, v in n[4]]))
        mine[0] = n
        return n

    return tuple(go(d, {}) for d in docs)


def same(n):
    """What two nodes without aliases have in common when they are equal, by §3.2.1.3."""
    k = kind_of(n)
    if k in ("null", "bool"):
        return k, n[4].lower() if k == "bool" else ""
    if k == "int":
        t = n[4]
        return k, int(t, 0) if t[:2] in ("0x", "0o") else int(t)
    if k == "float":
        return k, exact(n[4])
    if k in ("str", "other") and n[0] == "scalar":
        return full(n[2]) if k == "other" else k, n[4]
    if n[0] == "seq":
        return full(n[2]) if k == "other" else k, tuple(map(same, n[4]))
    return full(n[2]) if k == "other" else k, frozenset((same(a), same(b)) for a, b in n[4])


def same_to(name, n):
    """The same as that parser compares keys, or None for one that is equal to nothing."""
    k = kind_of(n)
    if n[0] == "scalar" and k in ("int", "float"):
        x = binary64(n[4])
        if name == "eemeli":
            return None if x != x else ("num", x + 0.0)
        if name == "js-yaml":
            return "str", js_text((k, key(x)))
        if k == "int":
            return ("float", x) if name == "saphyr" and not -(2**63) <= same(n)[1] < 2**63 else same(n)
        return k, key(x) if name == "snakeyaml" else "nan" if x != x else x + 0.0
    if n[0] == "scalar":
        return ("str", n[4] if k in ("str", "other") else "null" if k == "null" else n[4].lower()) if name == "js-yaml" else same(n)
    if name in ("eemeli", "js-yaml"):
        return None
    if n[0] == "seq":
        return k, tuple(same_to(name, x) for x in n[4])
    pairs = [(same_to(name, a), same_to(name, b)) for a, b in n[4]]
    return k, tuple(pairs) if name == "saphyr" else frozenset(pairs)


def moved(count, k, v):
    """The entry with its key inside its value, so that nothing compares it and every anchor stays in place."""
    return scalar(f"key {next(count)}"), ("seq", "", "", False, (k, v))


def compared_alike(name, docs):
    """No two keys that the parser finds equal and the standard does not, or the other way round."""
    count = itertools.count()

    def go(n, v):
        if n[0] == "seq":
            return (*n[:4], tuple([go(a, b) for a, b in zip(n[4], v[4])]))
        if n[0] != "map":
            return n
        pairs, before = [], []
        for (k, x), (kv, xv) in zip(n[4], v[4]):
            mine, theirs = same(kv), same_to(name, kv)
            # eemeli/yaml does not look at a key that is an alias. The map that it makes has equal ones once.
            alias = name == "eemeli" and k[0] == "alias"
            if any(
                (mine == a or theirs == b) if alias or other else (mine == a) != (b is not None and theirs == b)
                for a, b, other in before
            ):
                pairs.append(moved(count, go(k, kv), go(x, xv)))
            else:
                before.append((mine, theirs, alias))
                pairs.append((go(k, kv), go(x, xv)))
        return (*n[:4], tuple(pairs))

    return tuple(go(d, v) for d, v in zip(docs, copied(docs)))


def without_cycles(name, docs):
    return walk(docs, lambda n, env: scalar("cycle") if n[0] == "alias" and env.get(n[1], [0])[0] is None else n)


def without_other_tags(name, docs):
    """saphyr keeps a tag that is not of `tag:yaml.org,2002:`, but reads a plain scalar as if it had none."""

    def change(n, _):
        if n[0] == "alias" or kind_of(n) != "other":
            return n
        if name == "saphyr" and not full(n[2]).startswith(CORE):
            return (*n[:3], True, n[4]) if n[0] == "scalar" else n
        return (*n[:2], "", *n[3:])

    return walk(docs, change)


def without_wrong_tags(name, docs):
    return walk(docs, lambda n, _: (*n[:2], "", *n[3:]) if n[0] != "alias" and kind_of(n) is None else n)


def without_tags_of_quoted(name, docs):
    """`!!int "3"`, and what saphyr makes of `!` and of a tag of the schema that is written in full."""

    def change(n, _):
        if n[0] == "alias" or not n[2]:
            return n
        if n[2] == "!" and n[0] == "scalar":
            return (*n[:2], "", True, n[4])
        k = kind_of(n)
        if n[2] == "!" or n[0] == "scalar" and n[3] and k == "str" or n[2].startswith("!<") and k == n[0]:
            return (*n[:2], "", *n[3:])
        return (*n[:2], "!!" + k, False, n[4]) if k not in (None, "other", n[0]) else n

    return walk(docs, change)


def without_collections_as_keys(name, docs):
    count = itertools.count()

    def go(n, v):
        if n[0] == "seq":
            return (*n[:4], tuple([go(a, b) for a, b in zip(n[4], v[4])]))
        if n[0] != "map":
            return n
        pairs = []
        for (k, x), (kv, xv) in zip(n[4], v[4]):
            pair = go(k, kv), go(x, xv)
            pairs.append(pair if kv[0] == "scalar" else moved(count, *pair))
        return (*n[:4], tuple(pairs))

    return tuple(go(d, v) for d, v in zip(docs, copied(docs)))


def scalars(change):
    return lambda name, docs: walk(docs, lambda n, _: change(n) if n[0] == "scalar" else n)


def is_float(n):
    return kind_of(n) == "float"


# In the order in which they are applied. An alias to nothing is not here: run.py has it.
LEDGER = [
    ("0034", "*", without_cycles),
    ("0035", "*", without_other_tags),
    ("0037", "*", without_wrong_tags),
    ("0038", "saphyr", without_tags_of_quoted),
    ("0038", "saphyr", scalars(lambda n: (*n[:2], "", *n[3:]) if kind_of(n) == "int" and not -(2**63) <= same(n)[1] < 2**63 else n)),
    ("0038", "saphyr", scalars(lambda n: (*n[:4], str(int(n[4], 0))) if kind_of(n) == "int" and n[4][:2] in ("0x", "0o") and int(n[4], 0) >= 2**63 else n)),
    # `!!float 1` is a text to eemeli/yaml, unless it has a point or a power.
    ("0039", "eemeli", scalars(lambda n: (*n[:4], n[4] + ".0") if n[2] and is_float(n) and re.fullmatch("[-+]?[0-9]+", n[4]) else n)),
    ("0040", "snakeyaml", without_collections_as_keys),
    ("0040", "snakeyaml", scalars(lambda n: (*n[:3], True, "merge") if n[4] == "<<" and not n[3] else n)),
    ("0040", "snakeyaml", scalars(lambda n: (*n[:4], n[4][1:]) if is_float(n) and n[4].lower() == "+.inf" else n)),
    ("0041", "js-yaml", scalars(lambda n: (*n[:4], "-.inf" if n[4][0] == "-" else ".inf") if is_float(n) and abs(binary64(n[4])) == float("inf") else n)),
    ("0041", "js-yaml", without_collections_as_keys),
    ("0036", "*", compared_alike),
]


def explain(pruvo, name, streams):
    """The ledger entries that explain why the parser differs on each stream, or None."""
    fixed, used = [], []
    for docs in streams:
        entries = []
        for entry, who, fix in LEDGER:
            if who in ("*", name) and (y := fix(name, docs)) != docs:
                docs = y
                entries.append(entry)
        fixed.append(docs)
        used.append(tuple(sorted(set(entries))))
    a = Answers(pruvo, fixed, (name,))
    return [u if u and a.agrees(name, i) and a.rules[i] != "YAML-ALIAS" else None for i, u in enumerate(used)]


def minimize(pruvo, name, docs):
    """A smaller stream on which the parser differs, without an explanation."""

    def less(n):
        if n[0] == "alias":
            yield scalar("x")
            return
        if n[1]:
            yield (n[0], "", *n[2:])
        if n[2]:
            yield (*n[:2], "", *n[3:])
        if n[0] == "scalar":
            if len(n[4]) > 1:
                yield from ((*n[:4], n[4][:i] + n[4][i + 1 :]) for i in range(len(n[4])))
            return
        yield from children(n)
        if n[3]:
            yield (*n[:3], False, n[4])
        for i, x in enumerate(n[4]):
            yield (*n[:4], n[4][:i] + n[4][i + 1 :])
            if n[0] == "seq":
                yield from ((*n[:4], (*n[4][:i], y, *n[4][i + 1 :])) for y in less(x))
            else:
                yield from ((*n[:4], (*n[4][:i], (y, x[1]), *n[4][i + 1 :])) for y in less(x[0]))
                yield from ((*n[:4], (*n[4][:i], (x[0], y), *n[4][i + 1 :])) for y in less(x[1]))

    while True:
        smaller = [docs[:i] + docs[i + 1 :] for i in range(len(docs)) if len(docs) > 1]
        smaller += [(*docs[:i], y, *docs[i + 1 :]) for i, d in enumerate(docs) for y in less(d)]
        a = Answers(pruvo, smaller, (name,))
        # An alias to nothing, or an empty plain scalar in a flow collection, would be another matter.
        left = [y for i, y in enumerate(smaller) if not a.agrees(name, i) and a.rules[i] not in ("YAML-ALIAS", "YAML-STREAM")]
        left = [y for y, why in zip(left, explain(pruvo, name, left)) if why is None]
        if not left:
            return docs
        docs = min(left, key=lambda y: len(text(y)))


# --- Streams ------------------------------------------------------------------------------------------

WORDS = ["null", "~", "true", "false", ".inf", "+.inf", "-.inf", ".nan", "-.nan", "yes", "off", "n"]
NUMBERS = ["1", "01", "0x1", "0o1", "+1", "1.0", "1e0", "10e-1", ".1e1", "0", "-0", "0x0", "0.0", "-0.0", "0e9", "1.5", "15e-1", "31", "0x1F", "0x1f"]
NUMBERS += ["1e400", "9007199254740993", "9007199254740992", "0x20000000000001", "123456789012345678901234567890", "-1", "1e1", "10", "0.1", "1e-1"]
OTHERS = [".nan", ".NaN", ".inf", "+.Inf", "-.inf", "~", "null", "true", "True", "a", "b", "<<", "yes", "2026-12-28", "1_0", "0b1", "1:30"]
QUOTED = ["1", "", "a", "null", "NaN", "1.5", "-0", "<<", "true"]
TAGS = ["!", "!x", "!y", "!<tag:e,2000:x>", "!!foo", "!!set", "!!omap", "!!pairs", "!!binary", "!!timestamp", "!!merge", "!!value"]
TAGS += ["!!" + k for k, _ in KINDS] + ["!<" + CORE + k + ">" for k, _ in KINDS]


def seq(*items, tag="", anchor=""):
    return "seq", anchor, tag, False, items


def mapping(*pairs, tag="", anchor=""):
    return "map", anchor, tag, False, pairs


def short_streams():
    """Every plain scalar of up to five characters of an alphabet and every word in each mix of cases, every tag on
    each of some nodes, every mapping with two of some keys, and every short text of anchors, aliases and brackets."""
    for n in range(1, 6):
        for t in itertools.product("01.e+-xo", repeat=n):
            yield (scalar("".join(t)),)
    for w in WORDS:
        for t in sorted(set(map("".join, itertools.product(*((c, c.upper()) for c in w))))):
            yield (scalar(t),)
    keys = [scalar(t) for t in NUMBERS + OTHERS] + [scalar(t, "", True) for t in QUOTED]
    a, b = scalar("a"), scalar("b")
    groups = [seq(), mapping(), seq(scalar("1")), seq(scalar("0x1")), seq(a, b), seq(b, a), mapping((a, b))]
    groups += [mapping((a, scalar("1")), (b, scalar("2"))), mapping((b, scalar("2")), (a, scalar("0x1")))]
    for n in keys + groups:
        for t in TAGS:
            yield ((*n[:2], t, *n[3:]),)
    keys += groups + [scalar("a", "!x"), scalar("a", "!y"), scalar("1", "!!float"), seq(a, b, tag="!x"), scalar("1", "!!str")]
    for k in keys:
        for m in keys:
            yield (mapping((k, scalar("p")), (m, scalar("q"))),)
            yield (seq((k[0], "z", *k[2:]), mapping((m, scalar("p")), (("alias", "z"), scalar("q")))),)
    pieces = ["&a x", "&b x", "*a", "*b", "x", "&a [", "&b [", "[", "]"]
    for n in range(1, 7):
        for ts in itertools.product(pieces, repeat=n):
            if (docs := bracketed(ts)) and (n < 6 or any(t[0] == "*" for t in ts)):
                yield docs


def bracketed(pieces):
    """The sequence with these pieces, or None if a bracket is open or an alias has no anchor before it."""
    stack, anchors, seen = [[]], [""], set()
    for t in pieces:
        if t == "]":
            if len(stack) == 1:
                return None
            n = seq(*stack.pop(), anchor=anchors.pop())
        elif t[0] == "*":
            if t[1] not in seen:
                return None
            n = ("alias", t[1])
        else:
            anchor = t[1] if t[0] == "&" else ""
            seen.add(anchor)
            if t[-1] == "[":
                stack.append([])
                anchors.append(anchor)
                continue
            n = scalar("x", anchor=anchor)
        stack[-1].append(n)
    return (seq(*stack[0]),) if len(stack) == 1 else None


class Generator:
    def __init__(self, seed):
        self.r = random.Random(seed)

    def number(self):
        """A number, often equal to another one that is written otherwise."""
        r = self.r
        n = r.choice([r.randrange(3), r.randrange(100), r.getrandbits(r.choice([20, 54, 64, 80]))])
        sign = r.choice(["", "", "", "-", "+"])
        k = r.randrange(5)
        if k < 2:
            return sign + r.choice(["", "", "0"]) + str(n)
        if k == 2:
            return r.choice([hex(n), "0x" + hex(n)[2:].upper(), oct(n)])
        if k == 3:
            return sign + str(n) + r.choice([".", ".0", "e0", "0e-1", ".5", "E+2"])
        return sign + "." + str(n) + r.choice(["", "e1", f"e{len(str(n))}", "e-3"])

    def scalar(self, anchor):
        r = self.r
        tag = r.choice(TAGS) if r.random() < 0.12 else ""
        if r.random() < 0.2:
            return scalar(r.choice([*QUOTED, self.number()]), tag, True, anchor)
        return scalar(r.choice([self.number, lambda: r.choice(NUMBERS), lambda: r.choice(OTHERS), lambda: r.choice("abc")])(), tag, False, anchor)

    def node(self, depth, names):
        """A node, which may use the anchors before it."""
        r = self.r
        if names and r.random() < 0.2:
            return ("alias", r.choice(names))
        anchor = r.choice("abc") if r.random() < 0.2 else ""
        if anchor and (depth == 0 or r.random() < 0.95):
            # Mostly the name is known once the node has ended. Before that, an alias to it would be a cycle.
            n = self.body(depth, names, anchor)
            names.append(anchor)
            return n
        if anchor:
            names.append(anchor)
        return self.body(depth, names, anchor)

    def body(self, depth, names, anchor):
        r = self.r
        if depth == 0 or r.random() < 0.4:
            return self.scalar(anchor)
        tag = r.choice(TAGS) if r.random() < 0.08 else ""
        size = r.choice([0, 1, 2, 2, 3, 4])
        style = r.random() < 0.5
        if r.random() < 0.4:
            return ("seq", anchor, tag, style, tuple([self.node(depth - 1, names) for _ in range(size)]))
        pairs = []
        for _ in range(size):
            k = self.node(r.choice([0, 0, 0, depth - 1]), names)
            pairs.append((k, self.node(depth - 1, names)))
        return ("map", anchor, tag, style, tuple(pairs))

    def stream(self):
        r = self.r
        return tuple([self.node(r.choice([1, 2, 2, 3]), []) for _ in range(r.choice([1, 1, 1, 2]))])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100_000, help="random texts")
    ap.add_argument("--no-short", action="store_true", help="skip the short texts")
    args = ap.parse_args()
    if not (BUILD / "load-saphyr").is_file():
        sys.exit("run scripts/fetch-yaml-refs.sh first")
    pruvo = driver("yaml_load")

    gen = Generator(args.seed)
    streams = (gen.stream() for _ in range(args.count))
    if not args.no_short:
        streams = itertools.chain(short_streams(), streams)
    outcomes, differ, alone, unknown, total = Counter(), {n: Counter() for n in REFS}, 0, [], 0
    while batch := list(itertools.islice(streams, BATCH)):
        batch = list(dict.fromkeys(batch))
        total += len(batch)
        a = Answers(pruvo, batch)
        outcomes.update("accepted" if rule == "ok" else rule for rule in a.rules)
        against = Counter()
        for name in REFS:
            left = [i for i in range(len(batch)) if not a.agrees(name, i)]
            against.update(left)
            for i, entries in zip(left, explain(pruvo, name, [batch[i] for i in left])):
                if entries is None:
                    unknown.append((name, batch[i]))
                else:
                    differ[name].update(["any", *entries])
        alone += sum(n == len(REFS) for n in against.values())

    print(f"seed {args.seed}: {total} texts")
    for k, n in sorted(outcomes.items()):
        print(f"  {n:9} {k}")
    for name, why in differ.items():
        print(f"  {why.pop('any', 0):9} {name} differs, and the ledger explains why:")
        for entry, n in sorted(why.items()):
            print(f"  {n:9}   {entry}")
    print(f"  {alone:9} no parser gives Pruvo's answer")
    print(f"  {len(unknown):9} UNEXPLAINED")
    for name in REFS:
        mine = sorted((d for n, d in unknown if n == name), key=lambda d: len(text(d)))[:4]
        for docs in dict.fromkeys(minimize(pruvo, name, d) for d in mine):
            line = text(docs).encode()
            print(f"            {name}: {text(docs)!r}")
            print(f"              pruvo {ask(pruvo, [line])[0]}")
            print(f"              {name} {ask(REFS[name], [line])[0]}")
    sys.exit(1 if unknown else 0)


if __name__ == "__main__":
    main()
