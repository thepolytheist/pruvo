#!/usr/bin/env python3
"""Run the W3C XML Conformance Test Suite (pinned in PINS.md, fetched by
`scripts/fetch-xmlts.sh`) through the verified checkers, verdicts only (plan §5.1).

For each TEST of `oracle/xmlts/xmlconf.xml` and the catalogs it includes:

- Out of scope, reported and not compared (plan §2, §5.1 step 3):
  - XML 1.1 (`RECOMMENDATION` XML1.1 or NS1.1, or `VERSION` without 1.0);
  - tests for other editions only (`EDITION` without 5);
  - tests that need external entities (`ENTITIES` other than `none`): a processor that does
    not read them may give either verdict;
  - documents in an encoding other than UTF-8 and UTF-16.
- Namespaces in XML 1.0 is not specified yet. Tests from the namespace catalogs
  (`RECOMMENDATION` NS1.0 or NS1.0-errata1e) are compared, but reported apart.
- Expected verdicts for a non-validating processor: `not-wf` must be rejected; `valid` and
  `invalid` must be accepted (validity is out of scope); `error` may go either way and is only
  recorded.

The document is decoded here, not by verified code: a UTF-8 or UTF-16 byte order mark, else
UTF-8. A byte sequence that does not decode is a fatal error (§4.3.3), so a rejection
(`ENCODING`). The byte order mark is dropped (§4.3.3, appendix F). Line ends are not normalized
(§2.11): normalization is not specified yet (plan §4 step 5), and the grammar takes CR as a
`Char` and as white space.

The internal subset, which `check_int_subset` checks for WFC PEs in Internal Subset, is found by
a plain scan (not verified): after `<!DOCTYPE`, the text between `[` and the `]` that closes it,
skipping comments, PIs and the literals of markup declarations. When the scan finds none, the
document has no internal subset to check, or [1] rejects it anyway.

Output (decision 0013, point 6): for an accepted `valid` or `invalid` test with an output file
(`OUTPUT`), the spec's canonical form, which `suite_check.rs` prints after the verdict, must equal
the output file, decoded as UTF-8. Output files in James Clark's second form start with a
document type declaration listing the notations, which the model does not have (decision 0013,
point 4): it is removed wherever it occurs (`<!DOCTYPE` through `]>` and the LF after it), and
those tests are counted apart. Tests whose output cannot match for a reason a ledger entry
records are listed in `KNOWN_OUTPUT` with that difference: the text it removes from the
expected output, once, before the rest is compared exactly. An output file that is missing,
unreadable, not UTF-8 or outside the suite is reported as a fixture error for its test; the
report still prints.

Rule coverage (plan §5.3, gate G2): the report lists every rule ID of `pruvo_spec::rules::Rule`
(from the compiled crate, `oracle/examples/rule_ids.rs`) with the number of tests in scope whose
verdict names it.

Pruvo's verdict is `oracle/examples/suite_check.rs`.
Usage: python3 oracle/spike/xmlts_run.py [--list]   (`--list` prints every disagreement)
"""
import collections, pathlib, re, subprocess, sys, xml.etree.ElementTree as ET

ROOT = pathlib.Path(__file__).resolve().parents[2]
SUITE = ROOT / "oracle" / "xmlts"


def inside(path):
    """`path`, which must resolve inside the suite: the catalogs are data, not trusted."""
    p = path.resolve()
    if SUITE.resolve() not in p.parents:
        raise SystemExit(f"{path} is outside {SUITE}")
    return p


def catalogs():
    """The TEST elements of the suite, each with the directory its URI is relative to."""
    master = (SUITE / "xmlconf.xml").read_text(encoding="utf-8")
    ents = dict(re.findall(r'<!ENTITY\s+(\S+)\s+SYSTEM\s+"([^"]+)"', master))
    for ref in re.findall(r"&([\w.-]+);", master.split("<TESTSUITE", 1)[1]):
        path = inside(SUITE / ents[ref])
        text = path.read_text(encoding="utf-8")
        text = re.sub(r"^\s*<\?xml[^>]*\?>", "", text)
        text = re.sub(r"<!DOCTYPE[^\[>]*(\[.*?\])?\s*>", "", text, flags=re.S)
        root = ET.fromstring("<ROOT>" + text + "</ROOT>")
        yield from tests(root, path.parent)


def tests(node, base):
    for child in node:
        if child.tag == "TESTCASES":
            b = child.get("{http://www.w3.org/XML/1998/namespace}base")
            yield from tests(child, base / b if b else base)
        elif child.tag == "TEST":
            yield child, base


# Output files the canonical form cannot match, each with the ledger entry that says why.
KNOWN_OUTPUT = {
    # A PI in the internal subset: Clark's form writes it, the model has none (Infoset §2.1).
    "ibm-valid-P29-ibm29v01.xml": ("ledger/0033.md", '<?sound "This is a PI" ?>'),
}

# The second form's document type declaration: at the start of the output, or after the PIs that
# come first, never inside a PI's data.
# Each PI ends at its first `?>`, so a run of PIs splits one way only (no backtracking).
SECOND_FORM = re.compile(r"\A((?:<\?(?:(?!\?>).)*\?>)*)<!DOCTYPE[^\[>]*\[.*?\]>\n", re.S)


class OutsideSuite(Exception):
    """An output file path that resolves outside the suite."""


def rule_ids():
    """Every rule ID of `pruvo_spec::rules::Rule`, from the compiled crate
    (`oracle/examples/rule_ids.rs`), or None if that fails: the coverage report is then
    skipped, and the rest of the report still prints."""
    try:
        out = subprocess.run(
            ["cargo", "run", "-q", "--release", "-p", "pruvo-oracle", "--example", "rule_ids"],
            cwd=ROOT, check=True, capture_output=True, text=True).stdout.split()
    except (OSError, subprocess.CalledProcessError) as e:
        print(f"rule coverage skipped: {e}", file=sys.stderr)
        return None
    return out


def expected_output(t, base):
    """The test's output file as text, the second form's document type declaration removed, and
    whether it had one; or None when the test has no output file."""
    out = t.get("OUTPUT")
    if not out:
        return None
    path = (base / out).resolve()
    if SUITE.resolve() not in path.parents:
        raise OutsideSuite(f"{out} is outside {SUITE}")
    text = path.read_bytes().decode("utf-8")
    first = SECOND_FORM.sub(r"\1", text, count=1)
    return first, first != text


def out_of_scope(t):
    rec = t.get("RECOMMENDATION", "XML1.0")
    version = t.get("VERSION")
    edition = t.get("EDITION")
    if rec in ("XML1.1", "NS1.1") or (version and "1.0" not in version.split()):
        return "XML 1.1"
    if edition and "5" not in edition.split():
        return "other editions"
    if t.get("ENTITIES", "none") != "none":
        return "external entities"
    return None


def decode(data):
    """The document's characters, or None for a fatal encoding error, or 'other' for an
    encoding out of scope."""
    if data.startswith(b"\xef\xbb\xbf"):
        data, enc = data[3:], "utf-8"
    elif data.startswith(b"\xfe\xff"):
        data, enc = data[2:], "utf-16-be"
    elif data.startswith(b"\xff\xfe"):
        data, enc = data[2:], "utf-16-le"
    elif data.startswith(b"\x00<\x00?"):
        enc = "utf-16-be"
    elif data.startswith(b"<\x00?\x00"):
        enc = "utf-16-le"
    else:
        enc = "utf-8"
        m = re.match(rb"<\?xml[^>]*encoding\s*=\s*[\"']([A-Za-z0-9._-]+)[\"']", data)
        if m and m.group(1).decode().lower() not in ("utf-8", "utf8", "utf-16", "utf16"):
            return "other"
    try:
        return data.decode(enc, errors="strict")
    except UnicodeDecodeError:
        return None


def internal_subset(doc):
    """The internal subset of the document, by a plain scan, or None. The `<!DOCTYPE` must
    come after the XML declaration and the prolog's white space, comments and PIs, not inside
    one of them."""
    i, n = 0, len(doc)
    while True:
        while i < n and doc[i] in " \t\r\n":
            i += 1
        if doc.startswith("<!--", i):
            j = doc.find("-->", i + 4)
            if j < 0:
                return None
            i = j + 3
        elif doc.startswith("<?", i):
            j = doc.find("?>", i + 2)
            if j < 0:
                return None
            i = j + 2
        else:
            break
    if not doc.startswith("<!DOCTYPE", i):
        return None
    i += len("<!DOCTYPE")
    quote = None
    while i < n:  # the name and the external ID, up to `[` or `>`
        c = doc[i]
        if quote:
            if c == quote:
                quote = None
        elif c in "\"'":
            quote = c
        elif c == ">":
            return None
        elif c == "[":
            break
        i += 1
    else:
        return None
    start = i = i + 1
    while i < n:
        if doc.startswith("<!--", i):
            j = doc.find("-->", i + 4)
            i = n if j < 0 else j + 3
        elif doc.startswith("<?", i):
            j = doc.find("?>", i + 2)
            i = n if j < 0 else j + 2
        elif doc.startswith("<!", i):
            i += 2
            quote = None
            while i < n:
                c = doc[i]
                if quote:
                    if c == quote:
                        quote = None
                elif c in "\"'":
                    quote = c
                elif c == ">":
                    break
                i += 1
            i += 1
        elif doc[i] == "]":
            return doc[start:i]
        else:
            i += 1
    return None


def hexes(s):
    return " ".join(f"{ord(c):x}" for c in s)


def main():
    listing = "--list" in sys.argv
    rows, oos = [], collections.Counter()
    for t, base in catalogs():
        reason = out_of_scope(t)
        if reason:
            oos[reason] += 1
            continue
        path = inside(base / t.get("URI"))
        doc = decode(path.read_bytes())
        if doc == "other":
            oos["other encodings"] += 1
            continue
        rows.append((t, path, doc, base))
    lines = []
    for _, _, doc, _ in rows:
        if doc is None:
            lines.append("-\t-")
        else:
            sub = internal_subset(doc)
            lines.append(hexes(doc) + "\t" + ("-" if sub is None else hexes(sub)))
    todo = [k for k, l in enumerate(lines) if l != "-\t-"]
    out = subprocess.run(
        ["cargo", "run", "-q", "--release", "-p", "pruvo-oracle", "--example", "suite_check"],
        cwd=ROOT, input="\n".join(lines[k] for k in todo) + "\n", check=True, capture_output=True,
        text=True).stdout.splitlines()
    assert len(out) == len(todo)
    verdicts = ["ENCODING"] * len(rows)
    forms = [None] * len(rows)
    for k, line in zip(todo, out):
        verdicts[k], _, form = line.partition("\t")
        if verdicts[k] == "ok":
            forms[k] = "".join(chr(int(h, 16)) for h in form.split())
    tally = collections.Counter()
    wrong = collections.defaultdict(list)
    outputs = collections.Counter()
    wrong_out = []
    for (t, path, _, base), v, form in zip(rows, verdicts, forms):
        kind = t.get("TYPE")
        ns = t.get("RECOMMENDATION", "XML1.0").startswith("NS")
        group = "namespaces" if ns else "xml"
        accepted = v == "ok"
        if kind == "error":
            tally[(group, "error", "accepted" if accepted else "rejected")] += 1
            continue
        want = kind != "not-wf"
        ok = accepted == want
        tally[(group, kind, "agree" if ok else "disagree")] += 1
        exp = None
        if kind in ("valid", "invalid") and form is not None:
            try:
                exp = expected_output(t, base)
            except (OSError, UnicodeDecodeError, OutsideSuite) as e:
                outputs[("fixture", "error")] += 1
                wrong_out.append((t.get("ID"), f"output file unreadable: {e}", path.relative_to(SUITE.resolve())))
        if exp is not None:
            text, second = exp
            how = "second form" if second else "first form"
            tid = t.get("ID")
            known = KNOWN_OUTPUT.get(tid)
            if known is not None:
                ledger, diff = known
                how += f", less {ledger}"
                if diff in text:
                    text = text.replace(diff, "", 1)
                else:
                    text = None
            if text is None:
                outputs[(how, "disagree")] += 1
                wrong_out.append((tid, f"the difference of {ledger} is no longer in the output file", path.relative_to(SUITE.resolve())))
            elif form == text:
                outputs[(how, "agree")] += 1
            else:
                outputs[(how, "disagree")] += 1
                at = next((k for k, (a, b) in enumerate(zip(form, text)) if a != b), min(len(form), len(text)))
                wrong_out.append((tid, f"at {at}: {form[max(0, at - 20):at + 20]!r} vs {text[max(0, at - 20):at + 20]!r}", path.relative_to(SUITE.resolve())))
        if not ok:
            wrong[(group, kind)].append((t.get("ID"), v, path.relative_to(SUITE.resolve()), " ".join((t.text or "").split())))
    print(f"tests compared: {len(rows)}  out of scope: {sum(oos.values())} {dict(oos)}")
    for key in sorted(tally):
        print(f"  {key[0]:10} {key[1]:8} {key[2]:9} {tally[key]}")
    for key in sorted(wrong):
        print(f"\n{key[0]} {key[1]}: {len(wrong[key])} disagreements")
        by_rule = collections.Counter(v for _, v, _, _ in wrong[key])
        print("  verdicts: " + ", ".join(f"{r} {n}" for r, n in by_rule.most_common()))
        for tid, v, p, desc in (wrong[key] if listing else wrong[key][:15]):
            print(f"  {tid:28} {v:28} {p}  {desc[:100]}")
    ids = rule_ids()
    if ids:
        seen = collections.Counter(v for v in verdicts if v in ids)
        print(f"\nrule IDs named by a rejection: {len(seen)} of {len(ids)}")
        for rid in ids:
            print(f"  {rid:44} {seen[rid]}")
    print("\noutputs compared (accepted valid and invalid tests with an output file):")
    for key in sorted(outputs):
        print(f"  {key[0]:12} {key[1]:15} {outputs[key]}")
    if wrong_out:
        print(f"\noutput disagreements: {len(wrong_out)}")
        for tid, what, p in (wrong_out if listing else wrong_out[:15]):
            print(f"  {tid:28} {p}  {what}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
