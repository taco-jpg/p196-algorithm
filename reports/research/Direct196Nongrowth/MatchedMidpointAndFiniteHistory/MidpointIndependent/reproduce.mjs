import fs from 'node:fs/promises';
import path from 'node:path';
import assert from 'node:assert/strict';
const dir=process.argv[2]??'.';
const read=name=>fs.readFile(path.join(dir,name),'utf8');
const report=new Function('input',await read('CHECK.js'))(JSON.parse(await read('INPUTS.json')));
assert.equal(JSON.stringify(report,null,2)+'\n',await read('REPORT.json'));
process.stdout.write(JSON.stringify({passed:report.passed,findings:report.findings.length,native:false})+'\n');
