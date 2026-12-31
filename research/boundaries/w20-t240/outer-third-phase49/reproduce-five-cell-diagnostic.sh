node - <<'JS'
const assert = require('node:assert/strict');
const base = './research/boundaries/w20-t240/outer-third-phase49/';
const result = require(base + 'inspect-five-prefix.js')(require(base + 'source-leftRows.json'));
assert.deepStrictEqual(result, require(base + 'diagnostic-result.json'));
console.log(JSON.stringify(result, null, 2));
JS
