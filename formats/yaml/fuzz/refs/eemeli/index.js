// The driver for eemeli/yaml. The contract is in formats/yaml/fuzz/README.md. scripts/fetch-yaml-refs.sh
// copies it next to the package.
//
// The package has no events, so this writes those of its documents. The failsafe schema keeps every scalar
// as it was written.
const YAML = require('yaml');
const readline = require('readline');

const OPTIONS = { uniqueKeys: false, schema: 'failsafe', logLevel: 'silent', resolveKnownTags: false };

const string = (mark, s) => `${mark}'${[...s].map((c) => `<${c.codePointAt(0).toString(16).toUpperCase()}>`).join('')}'`;
const props = (n) => (n.anchor ? string('&', n.anchor) : '') + (n.tag ? string('!', n.tag) : '');

function node(n, out) {
  if (n == null) {
    out.push(" :=''");
  } else if (YAML.isAlias(n)) {
    out.push(string(' *', n.source));
  } else if (YAML.isPair(n)) {
    // A flow sequence's `[a: b]`.
    out.push(' +M');
    node(n.key, out);
    node(n.value, out);
    out.push(' -M');
  } else if (YAML.isMap(n)) {
    out.push(' +M' + props(n));
    for (const p of n.items) {
      node(p.key, out);
      node(p.value, out);
    }
    out.push(' -M');
  } else if (YAML.isSeq(n)) {
    out.push(' +S' + props(n));
    for (const x of n.items) node(x, out);
    out.push(' -S');
  } else {
    const plain = n.type === undefined || n.type === 'PLAIN';
    out.push((plain ? ' :' : ' "') + props(n) + string('=', n.source ?? String(n.value ?? '')));
  }
}

function events(text) {
  try {
    const docs = YAML.parseAllDocuments(text, OPTIONS);
    const out = [];
    if ((docs.errors ?? []).length > 0) return 'reject';
    for (const doc of docs) {
      if (doc.errors.length > 0) return 'reject';
      out.push(' +D');
      node(doc.contents, out);
      out.push(' -D');
    }
    return out.join('');
  } catch {
    return 'reject';
  }
}

(async () => {
  let out = [];
  for await (const line of readline.createInterface({ input: process.stdin })) {
    // TextDecoder would drop a byte order mark, which is part of the text.
    out.push(events(Buffer.from(line, 'hex').toString('utf8')), '\n');
    if (out.length > 10000) {
      process.stdout.write(out.join(''));
      out = [];
    }
  }
  process.stdout.write(out.join(''));
})();
