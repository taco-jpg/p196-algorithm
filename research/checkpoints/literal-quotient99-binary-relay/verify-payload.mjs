import fs from 'node:fs';
import assert from 'node:assert/strict';
const p=JSON.parse(fs.readFileSync(new URL('./payload.json',import.meta.url),'utf8'));
const got=eval(p.verify+'\ntest()');assert.deepEqual(got,p.receipt);console.log('PASS arbitrary payload',got);
