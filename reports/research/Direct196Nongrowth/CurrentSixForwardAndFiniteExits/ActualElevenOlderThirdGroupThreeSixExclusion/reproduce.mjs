import fs from 'node:fs';
import path from 'node:path';
const root = process.argv[2] || '.';
const read = name => fs.readFileSync(path.join(root, name), 'utf8');
const input = JSON.parse(read('AUTHOR_INPUTS.json'));
const program = read('author_check.js');
const report = new Function('input', program)(input);
const actual = JSON.stringify(report, null, 2) + '\n';
const expected = read('AUTHOR_REVIEW.json');
if (actual !== expected) throw new Error('Whole author report differs');
const build = new Function(input.files['build_source.js'])();
const outputs = build(JSON.parse(input.files['BUILD_INPUTS.json']));
const map = {source:'ActualElevenOlderThirdGroupThreeSixExclusion.lean.txt',
  audit:'ImportedAudit.lean.txt', delta:'WHOLE_PARENT_INVERSE.json',
  provenance:'SOURCE_PROVENANCE.json', endpoints:'ENDPOINTS.json'};
for (const [key, name] of Object.entries(map)) {
  if (outputs[key] !== input.files[name]) throw new Error('Whole source output differs: ' + name);
}
process.stdout.write(JSON.stringify({passed:report.passed, findings:report.findings.length,
  whole_report_equal:true, whole_source_outputs:5, native:0}) + '\n');
