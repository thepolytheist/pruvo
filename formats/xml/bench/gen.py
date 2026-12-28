#!/usr/bin/env python3
"""The benchmark corpus of decision 0026, item 2, generated from a fixed seed.

Writes into DIR (default target/bench/corpus):
  large-{100k,1m,10m}.xml   records with attributes, text, escapes and non-ASCII characters
  entity-{...}.xml          an internal subset of general entities, some nested, referenced in
                            content and attribute values; at most 100,000 references are read,
                            the default budget's count (formats/xml/spec/src/expansion.rs, DEFAULT_BUDGET)
  ns-{...}.xml              prefixed elements and attributes, declarations on many elements,
                            default namespaces and shadowing
  small/NNN.xml             generated documents under 1 KB

The same seed and sizes give the same bytes on every run, so the corpus needs no pin.
"""
import os
import random
import sys

SEED = 20261223
SIZES = {"100k": 100_000, "1m": 1_000_000, "10m": 10_000_000}
SMALL = 200


def large(r: random.Random, n: int) -> str:
    out = ['<?xml version="1.0" encoding="UTF-8"?>\n<db>\n']
    size, i = len(out[0]), 0
    while size < n:
        rec = (
            f'<rec id="r{i}" kind="k{i % 7}" score="{r.random():.4f}">'
            f"<name>Item &amp; thing {i}</name><v>{r.randrange(10**6)}</v>"
            f"<note>caf\u00e9 \u00fcber {i} &lt;ok&gt; \u65e5\u672c</note></rec>\n"
        )
        out.append(rec)
        size += len(rec.encode())
        i += 1
    out.append("</db>\n")
    return "".join(out)


def entity(r: random.Random, n: int) -> str:
    # e0..e99 are text; e100..e199 refer to one of e0..e99, so each of their references reads two.
    decls = [f'<!ENTITY e{i} "text {i} &#38;amp; more">' for i in range(100)]
    decls += [f'<!ENTITY e{i} "nested &e{i - 100}; {i}">' for i in range(100, 200)]
    head = f'<?xml version="1.0"?>\n<!DOCTYPE doc [\n{chr(10).join(decls)}\n]>\n<doc>\n'
    out, size, refs, i = [head], len(head), 0, 0
    filler = "lorem ipsum dolor sit amet " * 8
    while size < n:
        k = r.randrange(200)
        cost = 2 if k >= 100 else 1
        if refs + 2 * cost > 99_000:
            p = f"<p>{filler}{i}</p>\n"
        else:
            a = r.randrange(100)
            p = f'<p title="&e{a};">{filler}&e{k}; {i}</p>\n'
            refs += cost + 1
        out.append(p)
        size += len(p.encode())
        i += 1
    out.append("</doc>\n")
    return "".join(out)


def ns(r: random.Random, n: int) -> str:
    head = '<?xml version="1.0"?>\n<a:root xmlns:a="urn:a" xmlns="urn:default">\n'
    out, size, i = [head], len(head), 0
    while size < n:
        b = i % 50
        e = (
            f'<a:item xmlns:b="urn:b{b}" b:x="{i}" a:y="z{r.randrange(100)}">'
            f'<b:c>t{i}</b:c><d xmlns="urn:d">u</d>'
            f'<a:inner xmlns:a="urn:shadow{b}"><a:leaf a:k="v"/></a:inner></a:item>\n'
        )
        out.append(e)
        size += len(e.encode())
        i += 1
    out.append("</a:root>\n")
    return "".join(out)


def small(r: random.Random, i: int) -> str:
    kind = i % 4
    if kind == 0:
        return f'<?xml version="1.0"?>\n<msg to="a{i}" from="b"><subject>Hi {i}</subject><body>Short &amp; sweet.</body></msg>\n'
    if kind == 1:
        items = "".join(f"<i n='{j}'>{r.randrange(1000)}</i>" for j in range(r.randrange(3, 12)))
        return f"<list>{items}</list>\n"
    if kind == 2:
        return f'<!DOCTYPE c [<!ENTITY n "name{i}">]><c a="&n;">&n; <!-- c --><?pi data?></c>\n'
    return f'<x:e xmlns:x="urn:x{i}"><x:f x:g="1"/><h xmlns="urn:h">caf\u00e9</h></x:e>\n'


def main() -> None:
    d = sys.argv[1] if len(sys.argv) > 1 else "target/bench/corpus"
    os.makedirs(os.path.join(d, "small"), exist_ok=True)
    for kind, f in (("large", large), ("entity", entity), ("ns", ns)):
        for name, n in SIZES.items():
            r = random.Random(f"{SEED}-{kind}-{name}")
            with open(os.path.join(d, f"{kind}-{name}.xml"), "w", encoding="utf-8", newline="\n") as fh:
                fh.write(f(r, n))
    r = random.Random(f"{SEED}-small")
    for i in range(SMALL):
        with open(os.path.join(d, "small", f"{i:03}.xml"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(small(r, i))


if __name__ == "__main__":
    main()
