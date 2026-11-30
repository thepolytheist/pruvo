#!/usr/bin/env python3
"""Differential check of [39]-[44] elements, tags, attributes and content, through [1]
document: verified checker vs libxml2 and expat.

Each candidate is checked as a whole [1] document; most are one element, and the token
strings also put comments and PIs around it. Three sources are combined:
every string of up to four tokens from a set of tags, text, references, comments, PIs, CDATA
sections and stray markup characters; random well-formed elements up to depth 4 (fixed
seed), each also with one character deleted or duplicated; and hand-written tag and
attribute variants.

The parsers also apply well-formedness constraints that the element grammar does not
include yet: Element Type Match, Unique Att Spec, Entity Declared (only the five predefined
entities are declared here) and Legal Character in references. The generated inputs keep to
them and names have no colons (namespaces), but deletions and duplications can break them.
A document the grammar accepts that breaks one of them is set aside, counted separately, by
a plain check (`wfc_filter`, not verified) until the constraints are specified for content.

Rejected means a non-zero exit status or an error diagnostic (ledgers 0001, 0002).
Usage: python3 oracle/spike/content_diff.py   (needs Docker and the pruvo-oracle-* images)
"""
import itertools, pathlib, random, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOKENS = ["<a>", "</a>", "<a/>", "<b>", "</b>", "x", "&lt;", "&#65;", "<!--c-->",
          "<![CDATA[<]]>", "<?p?>", "<", "&", "]]>"]
TAGS = ["<a b='1'>", "<a b='1' c=\"2\">", "<a b = '1' >", "<a\nb='1'\t>", "<a b=''>",
        "<a b>", "<a b='1'c='2'>", "<a b='<'>", "<a b='1' b='2'>", "< a>", "<a b='&lt;'>",
        "<a b='&#60;'>", "<a b=\"'\">", "<a b='&'>", "<a b=1>"]
ENDS = ["</a>", "</a >", "</a\n>", "</ a>", "</a b='1'>", "</a/>"]
EMPTIES = ["<a/>", "<a />", "<a b='1'/>", "<a b='1' />", "<a/ >", "<a / >", "<a b/>"]

def element(rng, depth):
    name = rng.choice(["a", "b", "c1", "d.e", "f-g"])
    atts = "".join(f" {n}='{rng.choice(['', 'v', '&lt;', '&#65;'])}'"
                   for n in rng.sample(["x", "y", "z"], rng.randint(0, 2)))
    if depth == 0 or rng.random() < 0.3:
        return f"<{name}{atts}{rng.choice(['', ' '])}/>"
    parts = []
    for _ in range(rng.randint(0, 3)):
        parts.append(rng.choice([lambda: element(rng, depth - 1), lambda: "t",
                                 lambda: "&amp;", lambda: "<!-- c -->", lambda: "<?pi x?>",
                                 lambda: "<![CDATA[<&]]>", lambda: "\n"])())
    return f"<{name}{atts}>{''.join(parts)}</{name}{rng.choice(['', ' '])}>"

def docs():
    for n in range(1, 5):
        for toks in itertools.product(TOKENS, repeat=n):
            yield "".join(toks)
    for t in TAGS:
        for e in ENDS:
            for body in ["", "x", "<a/>"]:
                yield t + body + e
    yield from EMPTIES
    rng = random.Random(20261130)
    for _ in range(2000):
        d = element(rng, 4)
        yield d
        i = rng.randrange(len(d))
        yield d[:i] + d[i + 1:]
        yield d[:i] + d[i] + d[i:]

PREDEFINED = {"lt", "gt", "amp", "apos", "quot"}

def legal_char(v):
    return v in (0x9, 0xA, 0xD) or 0x20 <= v <= 0xD7FF or 0xE000 <= v <= 0xFFFD or 0x10000 <= v <= 0x10FFFF

def wfc_filter(doc):
    """True if the document breaks Element Type Match, Unique Att Spec, Entity Declared or
    Legal Character, by a plain check. Only applied to documents the grammar accepts."""
    body = re.sub(r"<!--.*?-->|<\?.*?\?>|<!\[CDATA\[.*?\]\]>", "", doc, flags=re.S)
    for m in re.finditer(r"&(#x[0-9a-fA-F]+|#[0-9]+|[^;&\s]+);", body):
        r = m.group(1)
        if r.startswith("#x"):
            if not legal_char(int(r[2:], 16)):
                return True
        elif r.startswith("#"):
            if not legal_char(int(r[1:])):
                return True
        elif r not in PREDEFINED:
            return True
    stack = []
    for m in re.finditer(r"<(/?)([^\s/>=]+)((?:\s+[^\s=]+\s*=\s*(?:'[^']*'|\"[^\"]*\"))*)\s*(/?)>", body):
        close, name, atts, empty = m.groups()
        names = re.findall(r"([^\s=]+)\s*=", atts)
        if len(names) != len(set(names)):
            return True
        if close:
            if not stack or stack.pop() != name:
                return True
        elif not empty:
            stack.append(name)
    return False

def rejected(image, docs, tool):
    script = f'cd /d && for f in *.xml; do o=$({tool} "$f" 2>&1) || {{ echo "$f"; continue; }}; case "$o" in *error*) echo "$f";; esac; done'
    out = subprocess.run(
        ["docker", "run", "--rm", "--network", "none", "-v", f"{docs}:/d:ro", image, "sh", "-c", script],
        check=True, capture_output=True, text=True).stdout
    return set(out.split())

def main():
    cases = sorted(set(docs()))
    esc = lambda s: s.replace("\t", "\\t").replace("\n", "\\n")
    out = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-oracle", "--example", "document_check"],
        cwd=ROOT, input="\n".join(esc(c) for c in cases) + "\n", check=True, capture_output=True,
        text=True).stdout.split()
    assert len(out) == len(cases)
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        for i, c in enumerate(cases):
            (d / f"d{i}.xml").write_text(c)
        bad = {
            "libxml2": rejected("pruvo-oracle-libxml2", d, "xmllint --noout --nonet"),
            "expat": rejected("pruvo-oracle-expat", d, "xmlwf"),
        }
    disagreements, set_aside = [], 0
    for i, c in enumerate(cases):
        f = f"d{i}.xml"
        grammar = out[i] == "1"
        if grammar and wfc_filter(c):
            set_aside += 1
            continue
        res = {"pruvo": grammar, **{k: f not in s for k, s in bad.items()}}
        if len(set(res.values())) > 1:
            disagreements.append((c, res))
    print(f"documents: {len(cases)}  accepted by the grammar: {sum(x == '1' for x in out)}  "
          f"set aside (constraints not in the grammar): {set_aside}  "
          f"disagreements: {len(disagreements)}")
    for c, res in disagreements[:60]:
        print(repr(c), " ".join(f"{k}={'accept' if b else 'reject'}" for k, b in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
