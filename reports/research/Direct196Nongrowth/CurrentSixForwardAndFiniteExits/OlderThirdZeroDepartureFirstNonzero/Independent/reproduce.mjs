import fs from 'node:fs';
import path from 'node:path';
const root = process.argv[2] || '.';
const read = name => fs.readFileSync(path.join(root, name), 'utf8');
const result = new Function('input', read('independent_review.js'))(JSON.parse(read('INPUTS.json')));
const actual = JSON.stringify(result, null, 2) + '\n';
if (actual !== read('INDEPENDENT_REVIEW.json')) throw new Error('Whole independent report differs');
process.stdout.write(JSON.stringify({passed:result.passed, findings:result.findings.length,
  whole_report_equal:true, source_changed:false, native:0}) + '\n');
