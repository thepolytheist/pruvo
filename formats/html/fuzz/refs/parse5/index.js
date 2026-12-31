// parse5's tokenizer as a reference tokenizer (see ../../README.md for the format of a line).

import { createInterface } from "node:readline";
import { Tokenizer, TokenizerMode } from "parse5";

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

for await (const line of createInterface({ input: process.stdin })) {
  const [content, last, foreign, data] = line.split(" ");
  console.log(tokenize(content, last, foreign, Buffer.from(data, "hex").toString("utf8")));
}
