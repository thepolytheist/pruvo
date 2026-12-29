// What the two JavaScript drivers of values.py share: how a value is written. The contract is in
// formats/yaml/fuzz/README.md. scripts/fetch-yaml-refs.sh copies it next to each package.
const readline = require('readline');

const string = (s) => ` str='${[...s].map((c) => `<${c.codePointAt(0).toString(16).toUpperCase()}>`).join('')}'`;

const bits = new DataView(new ArrayBuffer(8));

/** A number as the 16 digits of its binary64. JavaScript does not tell integers from floats. */
function number(v) {
  bits.setFloat64(0, Number(v));
  return ` num='${bits.getBigUint64(0).toString(16).toUpperCase().padStart(16, '0')}'`;
}

function show(v, out, open = []) {
  if (v === null || v === undefined) {
    out.push(' null');
  } else if (typeof v === 'boolean') {
    out.push(` ${v}`);
  } else if (typeof v === 'number' || typeof v === 'bigint') {
    out.push(number(v));
  } else if (typeof v === 'string') {
    out.push(string(v));
  } else if (open.includes(v)) {
    out.push(' cycle');
  } else if (Array.isArray(v)) {
    out.push(' +S');
    for (const x of v) show(x, out, [...open, v]);
    out.push(' -S');
  } else {
    // An object's keys are texts, whatever they were.
    out.push(' +M');
    for (const [a, b] of v instanceof Map ? v : Object.entries(v)) {
      show(a, out, [...open, v]);
      show(b, out, [...open, v]);
    }
    out.push(' -M');
  }
}

/** Reads one text per line, in hex, and writes `load`'s values for each, or `reject`. */
exports.main = async (load) => {
  let out = [];
  for await (const line of readline.createInterface({ input: process.stdin })) {
    const one = [];
    try {
      for (const v of load(Buffer.from(line, 'hex').toString('utf8'))) show(v, one);
      one.push(' ok');
    } catch {
      one.splice(0, one.length, 'reject');
    }
    out.push(...one, '\n');
    if (out.length > 10000) {
      process.stdout.write(out.join(''));
      out = [];
    }
  }
  process.stdout.write(out.join(''));
};
