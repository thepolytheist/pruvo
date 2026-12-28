// The driver for eemeli/yaml in values.py, with the package's own options but for what it logs.
const YAML = require('yaml');

require('./values.js').main((text) => {
  const docs = YAML.parseAllDocuments(text, { logLevel: 'silent' });
  if ((docs.errors ?? []).length > 0) throw docs.errors[0];
  return [...docs].map((doc) => {
    if (doc.errors.length > 0) throw doc.errors[0];
    return doc.toJS({ mapAsMap: true });
  });
});
