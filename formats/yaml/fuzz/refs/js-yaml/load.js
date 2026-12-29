// The driver for js-yaml in values.py, with the package's own options.
const yaml = require('js-yaml');

require('./values.js').main((text) => yaml.loadAll(text));
