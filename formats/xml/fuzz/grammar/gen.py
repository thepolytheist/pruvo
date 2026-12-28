"""A grammar-based document generator for differential fuzzing (plan §5.2, step 2).

It writes documents from XML 1.0's productions ([1] document, [22] prolog, [28] doctypedecl and
the markup declarations of an internal subset, [39] element, [43] content, [10] AttValue,
[66]–[68] references) and Namespaces in XML 1.0, weighted toward the places where processors
are known to differ: entity nesting and expansion, attribute types and normalization, default
values, namespace scoping, CDATA and comment boundaries, character references, line ends and
PI targets. Most documents are well-formed by construction; `MUTATE` of them get one small
textual corruption, so the edges of well-formedness are probed too.

Everything comes from one `random.Random(seed)`, so a seed reproduces its documents. Names and
values come from small pools so that declarations and references meet: an entity declared is
likely referenced, an attribute declared is likely written.
"""
import random

MUTATE = 0.3
NAME_START = ["a", "b", "x", "_", "é", "ﬀ", "𐀀", "Ā", "ab"]
LOCALS = ["a", "b", "c", "id", "t", "é"]
PREFIXES = ["p", "q", "xml", "xmlns", "é"]
URIS = ["u", "urn:x", " urn:x ", "http://www.w3.org/XML/1998/namespace",
        "http://www.w3.org/2000/xmlns/", "", "&#x75;", "a&amp;b"]
ENTITIES = ["e", "f", "g", "é"]
PARAMS = ["p", "q"]
TEXT_BITS = ["x", " ", "  ", "\t", "\n", "\r", "\r\n", "&amp;", "&lt;", "&gt;", "&quot;",
             "&apos;", "&#9;", "&#10;", "&#13;", "&#x20;", "&#32;", "]]>", "]]", ">", "'", '"',
             "é", " ", "\u0085", "&#0;", "&#xD800;", "&#x10FFFF;", "&#x1F600;", "😀"]
TYPES = ["CDATA", "ID", "IDREF", "IDREFS", "NMTOKEN", "NMTOKENS", "ENTITY", "ENTITIES",
         "(x|y)", "( x | y )", "NOTATION (n)"]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)

    def pick(self, xs):
        return self.r.choice(xs)

    def chance(self, p):
        return self.r.random() < p

    def name(self):
        if self.chance(0.15):
            return self.pick(PREFIXES) + ":" + self.pick(LOCALS)
        return self.pick(NAME_START) if self.chance(0.5) else self.pick(LOCALS)

    def ws(self):
        return self.pick([" ", "  ", "\t", "\n", "\r\n", " \r "])

    def quote(self, s):
        q = '"' if self.chance(0.7) else "'"
        return q + s.replace(q, "&#34;" if q == '"' else "&#39;") + q

    def text(self, refs=True, n=None):
        out = []
        for _ in range(n if n is not None else self.r.randint(0, 5)):
            if refs and self.chance(0.25):
                out.append("&" + self.pick(ENTITIES) + ";")
            else:
                out.append(self.pick(TEXT_BITS))
        return "".join(out)

    def att_value(self):
        # [10] AttValue: no < (a reference may still bring one in, WFC No < in Attribute Values).
        return self.text().replace("<", "&lt;")

    # --- Markup declarations of the internal subset --------------------------------------------

    def entity_value(self, depth):
        bits = []
        for _ in range(self.r.randint(0, 4)):
            k = self.r.random()
            if k < 0.3:
                bits.append("&" + self.pick(ENTITIES) + ";")
            elif k < 0.45 and depth == 0:
                bits.append("<" + self.pick(LOCALS) + ">" + self.text(n=1) + "</" +
                            self.pick(LOCALS) + ">")
            elif k < 0.55:
                bits.append("<?pi " + self.text(refs=False, n=1) + "?>")
            elif k < 0.6:
                bits.append("%" + self.pick(PARAMS) + ";")
            else:
                bits.append(self.text(refs=False, n=1))
        return "".join(bits).replace("%", "&#37;" if self.chance(0.5) else "%")

    def decl(self):
        k = self.r.random()
        if k < 0.35:
            return f"<!ENTITY {self.pick(ENTITIES)} {self.quote(self.entity_value(0))}>"
        if k < 0.45:
            inner = self.pick([f"<!ENTITY {self.pick(ENTITIES)} 'v'>",
                               f"<!ATTLIST {self.pick(LOCALS)} {self.pick(LOCALS)} CDATA 'd'>",
                               "<!ELEMENT a ANY>", "", "&#60;!ENTITY e 'w'>"])
            return f"<!ENTITY % {self.pick(PARAMS)} {self.quote(inner)}>"
        if k < 0.5:
            return "%" + self.pick(PARAMS) + ";"
        if k < 0.8:
            defs = []
            for _ in range(self.r.randint(1, 3)):
                att = self.name() if self.chance(0.8) else "xmlns" + self.pick(["", ":p", ":q"])
                default = self.pick(["#IMPLIED", "#REQUIRED", "#FIXED " + self.quote("x"),
                                     self.quote(self.att_value())])
                defs.append(f"{att} {self.pick(TYPES)} {default}")
            return f"<!ATTLIST {self.name()}{self.ws()}" + self.ws().join(defs) + ">"
        if k < 0.88:
            return f"<!ELEMENT {self.name()} {self.pick(['ANY', 'EMPTY', '(#PCDATA)', '(a|b)*'])}>"
        if k < 0.92:
            return "<!NOTATION n SYSTEM 's'>"
        if k < 0.96:
            return f"<?{self.pick(['pi', 'xml', 'xml-stylesheet', 'XmL'])} {self.text(refs=False, n=1)}?>"
        return f"<!--{self.text(refs=False, n=2).replace('--', '-')}-->"

    def doctype(self, root):
        subset = "".join(self.decl() + self.pick(["", "\n", " "])
                         for _ in range(self.r.randint(0, 6)))
        return f"<!DOCTYPE {root}{self.ws()}[{subset}]>"

    # --- The document element ------------------------------------------------------------------

    def attributes(self):
        out = []
        for _ in range(self.r.randint(0, 3)):
            if self.chance(0.3):
                prefix = self.pick(["", ":p", ":q", ":xml", ":xmlns", ":é"])
                out.append(f"xmlns{prefix}={self.quote(self.pick(URIS))}")
            else:
                out.append(f"{self.name()}={self.quote(self.att_value())}")
        return "".join(self.pick([" ", "\n", "\t"]) + a for a in out)

    def content(self, depth):
        out = []
        for _ in range(self.r.randint(0, 4)):
            k = self.r.random()
            if k < 0.3 and depth < 4:
                out.append(self.element(depth + 1))
            elif k < 0.45:
                out.append("<![CDATA[" + self.text(refs=False).replace("]]>", "]]") + "]]>")
            elif k < 0.55:
                out.append(f"<?{self.pick(['pi', 'p:i', 'xml', 'xmlfoo'])}{self.pick([' ', ''])}"
                           f"{self.text(refs=False, n=1).replace('?>', '')}?>")
            elif k < 0.6:
                out.append("<!--" + self.text(refs=False, n=1).replace("--", "") + "-->")
            else:
                out.append(self.text().replace("<", "&lt;").replace("]]>", "]]&gt;"))
        return "".join(out)

    def element(self, depth=0, name=None):
        name = name or self.name()
        atts = self.attributes()
        if self.chance(0.3):
            return f"<{name}{atts}{self.pick(['', ' '])}/>"
        return f"<{name}{atts}>{self.content(depth)}</{name}>"

    def document(self):
        root = self.name()
        parts = []
        if self.chance(0.4):
            parts.append(self.pick(['<?xml version="1.0"?>', "<?xml version='1.0' encoding='UTF-8'?>",
                                    '<?xml version="1.0" standalone="yes"?>',
                                    '<?xml version="1.0" standalone="no" ?>']))
        parts.append(self.pick(["", "\n", "<!--c-->", "<?pi?>"]))
        if self.chance(0.6):
            parts.append(self.doctype(root))
        parts.append(self.pick(["", "\n", "<?q d?>"]))
        parts.append(self.element(0, root))
        parts.append(self.pick(["", "\n", "<!--e-->", "<?z?>", " "]))
        doc = "".join(parts)
        if self.chance(MUTATE) and doc:
            doc = self.mutate(doc)
        return doc

    def mutate(self, doc):
        i = self.r.randrange(len(doc))
        k = self.r.random()
        if k < 0.35:
            return doc[:i] + doc[i + 1:]
        if k < 0.6:
            return doc[:i] + doc[i] + doc[i:]
        if k < 0.85:
            return doc[:i] + self.pick(["<", ">", "&", ";", "]", ":", "%", "'", '"', "\x00",
                                        "\x01", "￾", " "]) + doc[i:]
        j = self.r.randrange(len(doc))
        a, b = sorted((i, j))
        return doc[:a] + doc[b:a:-1] + doc[b:] if b > a else doc


def documents(seed, count):
    """`count` documents, as UTF-8 bytes, from `seed`."""
    g = Gen(seed)
    for _ in range(count):
        yield g.document().encode("utf-8", "surrogatepass")
