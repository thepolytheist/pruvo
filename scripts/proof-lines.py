#!/usr/bin/env python3
"""Count the lines of spec, proof and executable code in each verified part of the repository, for
the effort records (formats/json/docs/0003-effort.md). Give it a checkout's root; default: this one.

A line counts for the `spec fn` or `proof fn` it is in, and otherwise as `other`: executable code with
its contracts, invariants and inline proof, types and imports. Comments, blank lines and
`#[cfg(test)]` modules are left out. It relies on rustfmt's layout: an item ends at the first line that
closes it at its own indentation.
"""

import re
import sys
from pathlib import Path

PARTS = [
    (
        "core, trusted",
        ["core/src/grammar.rs", "core/src/utf8.rs", "core/src/context.rs", "core/src/machine.rs"],
    ),
    ("core, interp", ["core/src/interp/*.rs"]),
    ("XML spec, trusted", ["formats/xml/spec/src/*.rs"]),
    ("XML spec, interp", ["formats/xml/spec/src/interp/**/*.rs"]),
    ("XML parser", ["formats/xml/parser/src/**/*.rs"]),
    ("JSON spec, trusted", ["formats/json/spec/src/*.rs"]),
    ("JSON spec, interp", ["formats/json/spec/src/interp/**/*.rs"]),
    ("JSON parser", ["formats/json/parser/src/**/*.rs"]),
    ("TOML spec, trusted", ["formats/toml/spec/src/*.rs"]),
    ("TOML spec, interp", ["formats/toml/spec/src/interp/**/*.rs"]),
    ("TOML parser", ["formats/toml/parser/src/**/*.rs"]),
    ("YAML spec, trusted", ["formats/yaml/spec/src/*.rs"]),
    ("YAML spec, interp", ["formats/yaml/spec/src/interp/**/*.rs"]),
    ("YAML parser", ["formats/yaml/parser/src/**/*.rs"]),
    ("HTML spec, trusted", ["formats/html/spec/src/*.rs"]),
    ("HTML spec, interp", ["formats/html/spec/src/interp/**/*.rs"]),
    ("HTML parser", ["formats/html/parser/src/**/*.rs"]),
    ("CBOR spec, trusted", ["formats/cbor/spec/src/[!a]*.rs"]),
    ("CBOR spec, Appendix C's pseudocode", ["formats/cbor/spec/src/appendix_c.rs"]),
    ("CBOR spec, interp", ["formats/cbor/spec/src/interp/**/*.rs"]),
]
ITEM = re.compile(
    r"^( *)(?:(?:pub(?:\([a-z]+\))?|open|closed|broadcast|uninterp|#\[[^\]]*\])\s+)*(spec|proof)(?:\(checked\))?\s+fn\b",
    re.M,
)
TOKEN = re.compile(r"""//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|'(?:\\[^']+|[^'\\])'""", re.S)


def strip(source):
    """The source without its comments and the contents of its literals, line by line."""
    return TOKEN.sub(lambda m: ("" if m[0][0] == "/" else '""') + "\n" * m[0].count("\n"), source)


def count(files):
    lines, items = {"spec": 0, "proof": 0, "other": 0}, {"spec": 0, "proof": 0}
    for f in files:
        source = strip(f.read_text()).split("#[cfg(test)]")[0]
        kinds, done = {}, 0
        for m in ITEM.finditer(source):
            if m.start() < done:
                continue
            indent = len(m[1])
            first_end = source.index("\n", m.start())
            one_line = source[m.start() : first_end].rstrip().endswith(("}", ";"))
            closing = re.compile(r"^ {%d}(\}|\S.*[;}]) *$" % indent, re.M)
            done = first_end if one_line else closing.search(source, first_end).end()
            for i in range(source.count("\n", 0, m.start()), source.count("\n", 0, done) + 1):
                kinds[i] = m[2]
            items[m[2]] += 1
        for i, line in enumerate(source.split("\n")):
            if line.strip():
                lines[kinds.get(i, "other")] += 1
    return lines, items


def main():
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    print("| Part | `spec fn` | Its lines | `proof fn` | Its lines | Other lines |\n|---|---|---|---|---|---|")
    for name, patterns in PARTS:
        files = sorted(f for p in patterns for f in root.glob(p))
        if files:
            n, k = count(files)
            print(f"| {name} | {k['spec']:,} | {n['spec']:,} | {k['proof']:,} | {n['proof']:,} | {n['other']:,} |")


if __name__ == "__main__":
    main()
