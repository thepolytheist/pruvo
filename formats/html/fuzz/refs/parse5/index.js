// parse5 as a reference tokenizer and parser (see ../../README.md for the format of a line).

import { createInterface } from "node:readline";
import { Tokenizer, TokenizerMode, defaultTreeAdapter, parse, parseFragment } from "parse5";

const STATES = {
  data: TokenizerMode.DATA,
  rcdata: TokenizerMode.RCDATA,
  rawtext: TokenizerMode.RAWTEXT,
  script: TokenizerMode.SCRIPT_DATA,
  plaintext: TokenizerMode.PLAINTEXT,
  cdata: TokenizerMode.CDATA_SECTION,
};
const hex = (s) => Buffer.from(s, "utf8").toString("hex");
const optional = (s) => (s === null ? "-" : hex(s));

function tokenize(content, last, foreign, input) {
  let out = "";
  let text = "";
  const errors = [];
  const token = (s) => {
    if (text) out += `t:${hex(text)},`;
    text = "";
    out += s;
  };
  const characters = (t) => (text += t.chars);
  const handler = {
    onCharacter: characters,
    onNullCharacter: characters,
    onWhitespaceCharacter: characters,
    onStartTag: (t) =>
      token(
        `s:${hex(t.tagName)}:${t.selfClosing ? 1 : 0}:${t.attrs.map((a) => `${hex(a.name)}=${hex(a.value)};`).join("")},`,
      ),
    onEndTag: (t) => token(`e:${hex(t.tagName)},`),
    onComment: (t) => token(`c:${hex(t.data)},`),
    onDoctype: (t) =>
      token(`d:${optional(t.name)}:${optional(t.publicId)}:${optional(t.systemId)}:${t.forceQuirks ? 1 : 0},`),
    onEof: () => token("."),
    onParseError: (e) => errors.push(e.code),
  };
  const tokenizer = new Tokenizer({ sourceCodeLocationInfo: false }, handler);
  tokenizer.state = STATES[content];
  if (last !== "-") tokenizer.lastStartTagName = last;
  tokenizer.inForeignNode = foreign === "1";
  tokenizer.write(input, true);
  return `${out} ${errors.join(",") || "-"}`;
}

const NAMESPACES = {
  html: "http://www.w3.org/1999/xhtml",
  svg: "http://www.w3.org/2000/svg",
  math: "http://www.w3.org/1998/Math/MathML",
};
const PREFIXES = { [NAMESPACES.html]: "", [NAMESPACES.svg]: "svg ", [NAMESPACES.math]: "math " };
const MODES = { "no-quirks": "no", "limited-quirks": "limited", quirks: "quirks" };

// The node `n` as the Web Platform Tests write it, at the depth `d`.
function dump(n, d, out) {
  const p = `| ${"  ".repeat(d)}`;
  if (n.nodeName === "#documentType") {
    const ids = n.publicId || n.systemId ? ` "${n.publicId}" "${n.systemId}"` : "";
    out.push(`${p}<!DOCTYPE ${n.name}${ids}>`);
  } else if (n.nodeName === "#text") {
    out.push(`${p}"${n.value}"`);
  } else if (n.nodeName === "#comment") {
    out.push(`${p}<!-- ${n.data} -->`);
  } else {
    out.push(`${p}<${PREFIXES[n.namespaceURI]}${n.tagName}>`);
    const attributes = n.attrs.map((a) => [
      a.namespace ? `${a.prefix || "xmlns"} ${a.name}` : a.name,
      a.value,
    ]);
    attributes.sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0));
    for (const [name, value] of attributes) out.push(`${p}  ${name}="${value}"`);
    if (n.content) {
      out.push(`${p}  content`);
      for (const c of n.content.childNodes) dump(c, d + 2, out);
    }
    for (const c of n.childNodes) dump(c, d + 1, out);
  }
}

function tree(context, scripting, input) {
  const options = { scriptingEnabled: scripting === "1" };
  const [namespace, name] = context.split(":");
  const root =
    context === "-"
      ? parse(input, options)
      : parseFragment(defaultTreeAdapter.createElement(name, NAMESPACES[namespace], []), input, options);
  const out = [];
  for (const c of root.childNodes) dump(c, 0, out);
  return `${hex(out.map((l) => `${l}\n`).join(""))} ${context === "-" ? MODES[root.mode] : "no"}`;
}

for await (const line of createInterface({ input: process.stdin })) {
  const [content, last, foreign, data] = line.split(" ");
  const input = Buffer.from(data, "hex").toString("utf8");
  console.log(content === "tree" ? tree(last, foreign, input) : tokenize(content, last, foreign, input));
}
