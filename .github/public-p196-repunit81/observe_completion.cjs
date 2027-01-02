'use strict';
// Observe the completion value of exactly three immutable historical IIFEs.
// No source edits, prefix/suffix injection, additional mathematical cases, or imports.
const fs = require('node:fs');
const crypto = require('node:crypto');
const vm = require('node:vm');
const EXPECTED = {
  "03b00598fc05d8ffb4a30c9dcf6d874953526164": {
    "bytes": 3257,
    "git_blob": "03b00598fc05d8ffb4a30c9dcf6d874953526164",
    "sha256": "c34c8cafb6055920242f6ea37151242f23d1d8c95ed6874ce67e8b9dd5fc2efe",
    "result_keys": [
      "stops",
      "roles",
      "edges",
      "maxCoeff",
      "maxPalBound",
      "component",
      "cycle",
      "componentEdges",
      "allEdges"
    ]
  },
  "38a148d59d7e7ec4d41675bfe9c6271887c719d5": {
    "bytes": 1946,
    "git_blob": "38a148d59d7e7ec4d41675bfe9c6271887c719d5",
    "sha256": "067faffaa5087e1617d75db0a44fd8f841846fe23f030bca91b106652b86d491",
    "result_keys": [
      "crossRank",
      "bulk",
      "rows",
      "example"
    ]
  },
  "4f71333f67b5db0fd5f184153d38329a31cf2f04": {
    "bytes": 2675,
    "git_blob": "4f71333f67b5db0fd5f184153d38329a31cf2f04",
    "sha256": "42d0a365df4663031e8aed7676d1a9c36788978e739b46573c18f196cad3364c",
    "result_keys": [
      "checks",
      "even",
      "odd",
      "rows",
      "examples"
    ]
  }
};
if (process.argv.length !== 3) throw Error('EXACT_ONE_SOURCE_ARGUMENT');
const path = process.argv[2], stat = fs.lstatSync(path);
if (!stat.isFile() || stat.isSymbolicLink() || stat.size > 16384) throw Error('REGULAR_BOUNDED_SOURCE');
const raw = fs.readFileSync(path);
const git = crypto.createHash('sha1').update(Buffer.from('blob ' + raw.length + '\0')).update(raw).digest('hex');
const selected = EXPECTED[git];
if (!selected || raw.length !== selected.bytes ||
    crypto.createHash('sha256').update(raw).digest('hex') !== selected.sha256) throw Error('EXACT_SELECTED_SOURCE');
const source = new TextDecoder('utf-8', {fatal: true}).decode(raw);
if (!Buffer.from(source, 'utf8').equals(raw)) throw Error('EXACT_UTF8_SOURCE');
const result = new vm.Script(source, {filename: path}).runInNewContext(Object.create(null), {
  timeout: 1200000, breakOnSigint: true, contextCodeGeneration: {strings: false, wasm: false}
});
if (!result || typeof result !== 'object' || Array.isArray(result) ||
    JSON.stringify(Object.keys(result).sort()) !== JSON.stringify(selected.result_keys.slice().sort())) throw Error('COMPLETE_RESULT_KEYS');
function plain(value) {
  if (value === null || typeof value === 'string' || typeof value === 'boolean') return value;
  if (typeof value === 'number') {
    if (!Number.isFinite(value) || !Number.isSafeInteger(value)) throw Error('EXACT_RESULT_INTEGER');
    return value;
  }
  if (Array.isArray(value)) return value.map(plain);
  if (!value || typeof value !== 'object') throw Error('PLAIN_COMPLETE_RESULT');
  const out = Object.create(null);
  for (const key of Object.keys(value)) {
    if (key === '__proto__' || key === 'constructor' || key === 'prototype') throw Error('RESULT_KEY');
    out[key] = plain(value[key]);
  }
  return out;
}
const encoded = Buffer.from(JSON.stringify(plain(result)) + '\n', 'utf8');
if (encoded.length > 16777216) throw Error('COMPLETE_RESULT_OUTPUT_LIMIT');
process.stdout.write(encoded);
