import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'.';
const read=n=>fs.readFileSync(path.join(root,n),'utf8');
const report=new Function(read('review.js'))()(JSON.parse(read('INPUTS.json')));
if(JSON.stringify(report,null,2)+'\n'!==read('INDEPENDENT_REVIEW.json'))throw Error('Whole report mismatch');
console.log(JSON.stringify({checks:report.checks_passed,findings:report.findings_count,status:report.status}));
