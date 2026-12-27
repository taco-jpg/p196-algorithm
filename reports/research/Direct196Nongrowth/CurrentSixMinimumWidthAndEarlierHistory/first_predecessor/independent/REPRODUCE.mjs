import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
const root=process.argv[2]||'.';
const read=n=>readFileSync(resolve(root,n),'utf8');
const report=new Function(read('REVIEW.js'))()(JSON.parse(read('INPUTS.json')));
const raw=JSON.stringify(report,null,2)+'\n';
if(raw!==read('REPORT.json'))throw Error('whole report mismatch');
process.stdout.write(raw);
