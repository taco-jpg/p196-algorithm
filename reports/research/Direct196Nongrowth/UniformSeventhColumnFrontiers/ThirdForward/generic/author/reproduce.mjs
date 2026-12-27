import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
const root=process.argv[2]||path.dirname(fileURLToPath(import.meta.url));
const read=n=>fs.readFileSync(path.join(root,n),'utf8');
const report=new Function(read('author_check.js'))()(JSON.parse(read('AUTHOR_INPUTS.json')));
if(JSON.stringify(report,null,2)+'\n'!==read('AUTHOR_REPORT.json'))throw new Error('Whole report mismatch');
console.log(JSON.stringify({checks:report.checks_passed,findings:report.findings_count,status:report.status,native:0}));
