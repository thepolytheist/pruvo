#!/usr/bin/env python3
"""Differential check of [39]-[44] elements, tags, attributes and content, through [1]
document: verified checker vs libxml2 and expat.

Each candidate is checked as a whole [1] document; most are one element, and the token
strings also put comments and PIs around it. Three sources are combined:
every string of up to four tokens from a set of tags, text, references, comments, PIs, CDATA
sections and stray markup characters; random well-formed elements up to depth 4 (fixed
seed), each also with one character deleted or duplicated; hand-written tag and attribute
variants; and entity references under internal and external DTDs, including entities whose
replacement text has markup, references other entities or itself.

Pruvo accepts a document when the verified checker accepts it as a [1] document and it
satisfies WFC Element Type Match, Unique Att Spec, Entity Declared, Parsed Entity, No
External Entity References and No < in Attribute Values, and the step-3 constraints on the
entities it references (decision 0006: No Recursion, Legal Character, `content`, No <,
attribute value text), all verified, and Entity Declared, Parsed Entity and No External
Entity References on the references reached through replacement texts too (decision 0006,
PR 4). External entities are referenced only from attribute values here: in content, an
external fetch (out of scope) would decide.

The parsers also apply a well-formedness constraint that is not specified for content yet:
Legal Character in references. The generated inputs keep to them and names have no colons
(namespaces), but deletions and duplications can break them. A document Pruvo accepts that
breaks one of them is set aside, counted separately, by a plain check (`wfc_filter`, not
verified) until the constraints are specified.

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
DTDS = ["", "<!DOCTYPE a>", "<!DOCTYPE a []>", "<!DOCTYPE a [<!ENTITY e 'x'>]>",
        "<!DOCTYPE a [<!ENTITY f 'y'>]>", "<!DOCTYPE a [<!ENTITY % e 'x'>]>",
        "<!DOCTYPE a [<!ENTITY ee 'x'><!ENTITY e \"&amp;\">]>", "<!DOCTYPE a [<!-- <!ENTITY e 'x'> -->]>",
        "<!DOCTYPE a SYSTEM 'x.dtd'>", "<!DOCTYPE a PUBLIC 'p' 'x.dtd' [<!ENTITY f 'y'>]>",
        "<!DOCTYPE a [<!ENTITY % p ''> %p;]>", "<?xml version='1.0' standalone='yes'?><!DOCTYPE a SYSTEM 'x.dtd'>",
        "<?xml version='1.0' standalone='no'?><!DOCTYPE a SYSTEM 'x.dtd'>",
        "<?xml version='1.0' standalone='yes'?><!DOCTYPE a SYSTEM 'x.dtd' [<!ENTITY e 'x'>]>",
        "<?xml version='1.0' standalone='yes'?>",
        "<!DOCTYPE a [<!NOTATION n SYSTEM 'n'><!ENTITY e SYSTEM 'u' NDATA n>]>"]
BODIES = ["<a/>", "<a>&e;</a>", "<a x='&e;'/>", "<a>&f;&e;</a>", "<a><b>&e;</b></a>", "<a>&ee;</a>",
          "<a x='&amp;'>&lt;</a>"]
ATT_DTDS = ["<!DOCTYPE a [<!NOTATION n SYSTEM 'n'><!ENTITY e SYSTEM 'u' NDATA n>]>",
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'e.ent'>]>", "<!DOCTYPE a [<!ENTITY e PUBLIC 'p' 'e.ent'>]>",
            "<!DOCTYPE a [<!ENTITY e '<'>]>", "<!DOCTYPE a [<!ENTITY e '&#60;'>]>",
            "<!DOCTYPE a [<!ENTITY e '&#x3C;'>]>", "<!DOCTYPE a [<!ENTITY e 'a&#38;#60;b'>]>",
            "<!DOCTYPE a [<!ENTITY e 'x'><!ENTITY e '<'>]>", "<!DOCTYPE a [<!ENTITY e '<'><!ENTITY e 'x'>]>",
            "<!DOCTYPE a [<!ENTITY e 'x'><!ENTITY e SYSTEM 'e.ent'>]>",
            "<!DOCTYPE a [<!ENTITY e SYSTEM 'e.ent'><!ENTITY e 'x'>]>",
            "<!DOCTYPE a [<!ENTITY % p ''> %p; <!ENTITY e '<'>]>",
            "<!DOCTYPE a SYSTEM 'x.dtd' [<!ENTITY e '<'>]>"]
ATT_BODIES = ["<a x='&e;'/>", "<a><b x=\"y&e;z\"/></a>", "<a x='&amp;'/>"]
STEP3_DTDS = ["<!DOCTYPE a [<!ENTITY e '<b/>'>]>", "<!DOCTYPE a [<!ENTITY e '<b>'>]>",
              "<!DOCTYPE a [<!ENTITY e '</a>'>]>", "<!DOCTYPE a [<!ENTITY e 'x</b>'>]>",
              "<!DOCTYPE a [<!ENTITY e '&#38;'>]>", "<!DOCTYPE a [<!ENTITY e '&#38;#38;'>]>",
              "<!DOCTYPE a [<!ENTITY e '&#38;lt;'>]>", "<!DOCTYPE a [<!ENTITY e '&#38;amp'>]>",
              "<!DOCTYPE a [<!ENTITY e '&lt;'>]>", "<!DOCTYPE a [<!ENTITY e '&#60;b/>'>]>",
              "<!DOCTYPE a [<!ENTITY e '&e;'>]>", "<!DOCTYPE a [<!ENTITY e '&f;'><!ENTITY f '&e;'>]>",
              "<!DOCTYPE a [<!ENTITY e '<b>&f;</b>'><!ENTITY f 'x&e;'>]>",
              "<!DOCTYPE a [<!ENTITY e '&f;&f;'><!ENTITY f '<b>x</b>'>]>",
              "<!DOCTYPE a [<!ENTITY e 'x&f;y'><!ENTITY f '\"'>]>",
              "<!DOCTYPE a [<!ENTITY e '&f;'><!ENTITY f '<'>]>",
              "<!DOCTYPE a [<!ENTITY e '&f;'><!ENTITY f '&#38;'>]>",
              "<!DOCTYPE a [<!ENTITY e '<b>'><!ENTITY f '</b>'>]>",
              "<!DOCTYPE a [<!ENTITY e '<![CDATA[<&#38;]]>'>]>", "<!DOCTYPE a [<!ENTITY e '<!--c-->&f;'><!ENTITY f 'y'>]>",
              "<!DOCTYPE a [<!ENTITY e '<?p x?>'>]>", "<!DOCTYPE a [<!ENTITY e '&#0;'>]>",
              "<!DOCTYPE a [<!ENTITY e '&f;'><!ENTITY f 'x&#xFFFE;'>]>",
              "<!DOCTYPE a [<!ENTITY e 'x'><!ENTITY e '&e;'>]>", "<!DOCTYPE a [<!ENTITY e '&e;'><!ENTITY e 'x'>]>",
              "<!DOCTYPE a [<!ENTITY e 'x'><!ENTITY e '&#0;'>]>", "<!DOCTYPE a [<!ENTITY % p '&#0;'>]>",
              "<!DOCTYPE a [<!-- <!ENTITY e '&#0;'> -->]>"]
STEP4_DTDS = ["<!DOCTYPE a [<!ENTITY e '&u;'>]>", "<!DOCTYPE a [<!ENTITY e '<b>&u;</b>'>]>",
              "<!DOCTYPE a [<!ENTITY e '&f;'><!ENTITY f 'x&u;'>]>", "<!DOCTYPE a [<!ENTITY e '&f;'><!ENTITY f 'x'>]>",
              "<!DOCTYPE a SYSTEM 'x.dtd' [<!ENTITY e '&u;'>]>",
              "<?xml version='1.0' standalone='yes'?><!DOCTYPE a SYSTEM 'x.dtd' [<!ENTITY e '&u;'>]>",
              "<!DOCTYPE a [<!ENTITY % p ''> %p; <!ENTITY e '&u;'>]>",
              "<!DOCTYPE a [<!NOTATION n SYSTEM 'n'><!ENTITY u SYSTEM 'u' NDATA n><!ENTITY e '&u;'>]>",
              "<!DOCTYPE a [<!NOTATION n SYSTEM 'n'><!ENTITY u SYSTEM 'u' NDATA n><!ENTITY e '&f;'><!ENTITY f '&u;'>]>",
              "<!DOCTYPE a [<!ENTITY u SYSTEM 'u.ent'><!ENTITY e 'x&u;'>]>",
              "<!DOCTYPE a [<!ENTITY u SYSTEM 'u.ent'><!ENTITY e '&f;'><!ENTITY f '&u;'>]>",
              "<!DOCTYPE a [<!ENTITY e '&lt;&amp;'>]>", "<!DOCTYPE a [<!ENTITY lt '&#38;#60;'><!ENTITY e '&lt;'>]>"]
STEP4_BODIES = ["<a/>", "<a x='&e;'/>", "<a><b x=\"y&e;\"/></a>"]
STEP3_BODIES = ["<a/>", "<a>&e;</a>", "<a x='&e;'/>", "<a>&e;&e;</a>", "<a><b x=\"&e;\">&e;</b></a>",
                "<a>&e;&f;</a>"]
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
    for dtd in DTDS:
        for body in BODIES:
            yield dtd + body
    for dtd in ATT_DTDS:
        for body in ATT_BODIES:
            yield dtd + body
    for dtd in STEP3_DTDS:
        for body in STEP3_BODIES:
            yield dtd + body
    for dtd in STEP4_DTDS:
        for body in STEP4_BODIES:
            yield dtd + body
        if "u.ent" not in dtd:  # in content, an external fetch would decide
            yield dtd + "<a>&e;</a>"
            yield dtd + "<a><b>x&e;</b>&e;</a>"
    rng = random.Random(20261130)
    for _ in range(2000):
        d = element(rng, 4)
        yield d
        i = rng.randrange(len(d))
        yield d[:i] + d[i + 1:]
        yield d[:i] + d[i] + d[i:]


def legal_char(v):
    return v in (0x9, 0xA, 0xD) or 0x20 <= v <= 0xD7FF or 0xE000 <= v <= 0xFFFD or 0x10000 <= v <= 0x10FFFF

def wfc_filter(doc):
    """True if the document element breaks Legal Character, by a plain check. Only applied
    to documents Pruvo accepts. The internal subset is not looked at: Legal Character in the
    entity values of referenced entities is specified and checked (step 3, ledger 0010)."""
    body = re.sub(r"<!--.*?-->|<\?.*?\?>|<!\[CDATA\[.*?\]\]>", "", doc, flags=re.S)
    body = re.sub(r"^.*?<!DOCTYPE[^\[>]*(\[.*\])?[^>]*>", "", body, count=1, flags=re.S)
    for m in re.finditer(r"&(#x[0-9a-fA-F]+|#[0-9]+|[^;&\s]+);", body):
        r = m.group(1)
        if r.startswith("#x"):
            if not legal_char(int(r[2:], 16)):
                return True
        elif r.startswith("#"):
            if not legal_char(int(r[1:])):
                return True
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
    disagreements, set_aside, stopped = [], 0, 0
    for i, c in enumerate(cases):
        f = f"d{i}.xml"
        if "2" in out[i]:
            # The reading of the DTD stopped at a limit of the budget: the last two checks did
            # not run (decision 0008), so there is no verdict to compare.
            stopped += 1
            continue
        accepted = out[i] == "111111111"
        if accepted and wfc_filter(c):
            set_aside += 1
            continue
        res = {"pruvo": accepted, **{k: f not in s for k, s in bad.items()}}
        if len(set(res.values())) > 1:
            disagreements.append((c, res))
    print(f"documents: {len(cases)}  accepted by the grammar: {sum(x[0] == '1' for x in out)}  "
          f"also by Element Type Match: {sum(x[:2] == '11' for x in out)}  "
          f"and Unique Att Spec: {sum(x[:3] == '111' for x in out)}  "
          f"and Entity Declared: {sum(x[:4] == '1111' for x in out)}  "
          f"and the step-2 entity rules: {sum(x[:7] == '1111111' for x in out)}  "
          f"and the step-3 entity rules: {sum(x[:8] == '11111111' for x in out)}  "
          f"and indirect references: {sum(x == '111111111' for x in out)}  "
          f"set aside (constraints not specified yet): {set_aside}  "
          f"stopped at the budget: {stopped}  "
          f"disagreements: {len(disagreements)}")
    for c, res in disagreements[:60]:
        print(repr(c), " ".join(f"{k}={'accept' if b else 'reject'}" for k, b in res.items()))
    return 0

if __name__ == "__main__":
    sys.exit(main())
