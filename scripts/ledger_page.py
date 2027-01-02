#!/usr/bin/env python3
"""Write every format's ledger as one web page.

    python3 scripts/ledger_page.py out/index.html

The page is made only from formats/*/ledger/. An entry's words are never edited here: to change what the
page says about an entry, change the entry. It fails, and writes nothing, if an entry has no class this
script knows, if a ledger's README lists other entries or classes than its files, or if a link to an
entry has no entry. .github/workflows/ledger.yml builds it and publishes it from `main`.

Needs markdown-it-py, at the version in PINS.md.
"""

import html
import posixpath
import re
import subprocess
import sys
from pathlib import Path

from markdown_it import MarkdownIt

ROOT = Path(__file__).resolve().parent.parent
REPO = "https://github.com/thepolytheist/pruvo"

# Directory, short name, the standard.
FORMATS = [
    ("xml", "XML", "XML 1.0 (Fifth Edition) and Namespaces in XML 1.0"),
    ("json", "JSON", "RFC 8259"),
    ("toml", "TOML", "TOML 1.1.0"),
    ("yaml", "YAML", "YAML 1.2.2"),
    ("html", "HTML", "The WHATWG HTML Standard"),
    ("cbor", "CBOR", "RFC 8949"),
]

# The classes of formats/xml/ledger/README.md, in the order of the page's table.
CLASSES = {
    "IMPL-BUG": "Another implementation departs from the standard",
    "STD-AMBIGUITY": "The standard can be read in more than one way",
    "SPEC-BUG": "Pruvo’s spec was wrong",
    "CONFIG": "An option or a default, not a disagreement",
    "OUT-OF-SCOPE": "A feature that one side leaves out",
    "SUITE-BUG": "The test suite expects the wrong result",
    "SUPERSEDED": "A part of the spec was replaced by a fuller one",
}

# Names that the ledger's classes shorten.
NAMES = {
    "xerces-c": "Xerces-C",
    "rapidjson": "RapidJSON",
    "burntsushi": "BurntSushi/toml",
    "fxamacker": "fxamacker/cbor",
}

md = MarkdownIt("commonmark", {"html": False}).enable("table")
errors = []


def classes_of(text):
    """`IMPL-BUG:a, IMPL-BUG:b` or `IMPL-BUG:a, b`, with any remark after it, as (class, [names])."""
    m = re.match(r"([A-Z]+(?:-[A-Z]+)*)(.*)", text, re.S)
    if not m or m[1] not in CLASSES:
        return None, []
    if not m[2].startswith(":"):
        return m[1], []
    names = [n.strip().removeprefix("IMPL-BUG:") for n in m[2][1:].split("(")[0].split(",")]
    return m[1], [NAMES.get(n, n) for n in names]


def target(href, here):
    """A link in the file `here` of the repository, as the page needs it."""
    if re.match(r"[a-z]+:", href):
        return href
    path, _, anchor = href.partition("#")
    path = posixpath.normpath(posixpath.join(posixpath.dirname(here), path)) if path else here
    if m := re.fullmatch(r"formats/(\w+)/ledger/(\d{4})\.md", path):
        if not (ROOT / path).is_file():
            errors.append(f"{here}: no entry {href}")
        return f"#{m[1]}-{m[2]}"
    if not (ROOT / path).exists():
        errors.append(f"{here}: no file {href}")
    return f"{REPO}/blob/main/{path}" + (f"#{anchor}" if anchor else "")


def render(text, here, inline=False):
    tokens = md.parseInline(text) if inline else md.parse(text)
    for t in tokens:
        if t.type == "heading_open" or t.type == "heading_close":
            t.tag = "h" + str(min(6, int(t.tag[1]) + 2))
        for c in t.children or []:
            if c.type == "link_open":
                c.attrSet("href", target(c.attrGet("href"), here))
    out = md.renderer.render(tokens, md.options, {})
    return out.replace("<table>", '<div class="wide"><table>').replace("</table>", "</table></div>")


def entry(fmt, path):
    here = path.relative_to(ROOT).as_posix()
    head, _, body = path.read_text(encoding="utf-8").partition("\n")
    m = re.fullmatch(r"# (\d{4}): (.+)", head.strip())
    c = re.search(r"^- \*\*Classification:\*\* (.+(?:\n  .+)*)", body, re.M)
    cls, names = classes_of(c[1]) if c else (None, [])
    if not m or m[1] != path.stem or not cls:
        sys.exit(f"{here}: no title with its number, or no class this script knows")
    eid = f"{fmt}-{m[1]}"
    who = f"<span>{html.escape(', '.join(names))}</span>" if names else ""
    return {
        "number": m[1],
        "class": cls,
        "names": names,
        "html": f'<details id="{eid}" data-class="{cls}" data-names="{html.escape('|'.join(names))}"><summary><span class="n">{m[1]}</span>'
        f'<span class="t">{render(m[2], here, inline=True)}</span>'
        f'<span class="c">{cls}{who}</span></summary>\n'
        f'<div class="body">{render(body, here)}'
        f'<p class="src"><a href="#{eid}">Link to this entry</a> '
        f'<a href="{REPO}/blob/main/{here}">Source</a></p></div></details>\n',
    }


def check_index(fmt, entries):
    """The ledger's README lists the same entries, with the same classes."""
    rows = re.findall(
        r"^\| \[(\d{4})\]\(\d{4}\.md\) \|.*\| ([^|]+) \|$",
        (ROOT / f"formats/{fmt}/ledger/README.md").read_text(encoding="utf-8"),
        re.M,
    )
    listed = {n: classes_of(c) for n, c in rows}
    found = {e["number"]: (e["class"], e["names"]) for e in entries}
    for n in sorted(listed.keys() | found.keys()):
        if listed.get(n) != found.get(n):
            errors.append(f"formats/{fmt}/ledger/{n}.md: {found.get(n)}, but its README has {listed.get(n)}")


def page():
    on_disk = {p.parent.name for p in (ROOT / "formats").glob("*/ledger")}
    if on_disk != {f for f, _, _ in FORMATS}:
        sys.exit(f"FORMATS does not name exactly the ledgers in formats/: {sorted(on_disk)}")

    ledgers = {}
    for fmt, _, _ in FORMATS:
        files = sorted((ROOT / f"formats/{fmt}/ledger").glob("[0-9][0-9][0-9][0-9].md"))
        ledgers[fmt] = [entry(fmt, p) for p in files]
        check_index(fmt, ledgers[fmt])
    if errors:
        sys.exit("\n".join(errors))

    def count(fmt, cls):
        return sum(
            1 for f, es in ledgers.items() for e in es if fmt in ("", f) and cls in ("", e["class"])
        )

    def cell(fmt, cls, tag="td"):
        n = count(fmt, cls)
        return f'<{tag} data-f="{fmt}" data-c="{cls}">{n or "–"}</{tag}>'

    cols = [f for f, _, _ in FORMATS] + [""]
    rows = "".join(
        f'<tr><th scope="row"><b>{c}</b><span>{text}</span></th>{"".join(cell(f, c) for f in cols)}</tr>\n'
        for c, text in CLASSES.items()
    )
    table = (
        "<thead><tr><td></td>"
        + "".join(f'<th scope="col">{name}</th>' for _, name, _ in FORMATS)
        + f'<th scope="col">All</th></tr></thead>\n<tbody>{rows}</tbody>\n<tfoot><tr><th scope="row"><b>All</b></th>'
        + "".join(cell(f, "") for f in cols)
        + "</tr></tfoot>"
    )
    sections = "".join(
        f'<section data-format="{fmt}"><h2 id="{fmt}">{name} <span>{standard}</span></h2>\n'
        f'{"".join(e["html"] for e in ledgers[fmt])}</section>\n'
        for fmt, name, standard in FORMATS
    )
    names = sorted({n for es in ledgers.values() for e in es for n in e["names"]}, key=str.lower)
    commit = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True, check=True
    ).stdout.strip()
    values = {
        "TOTAL": str(count("", "")),
        "OURS": str(count("", "SPEC-BUG")),
        "TABLE": table,
        "NAMES": "".join(f"<option>{html.escape(n)}</option>" for n in names),
        "SECTIONS": sections,
        "REPO": REPO,
        "COMMIT": commit,
        "SHORT": commit[:7],
    }
    template = (ROOT / "scripts/ledger_page.html").read_text(encoding="utf-8")
    return re.sub(r"\{\{(\w+)\}\}", lambda m: values[m[1]], template)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    text = page()
    out = Path(sys.argv[1])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
