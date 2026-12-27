import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
const root=process.argv[2]||'.',read=n=>readFileSync(resolve(root,n),'utf8');
const raw=JSON.stringify(new Function(read('REVIEW.js'))()(JSON.parse(read('INPUTS.json'))),null,2)+'\n';
if(raw!==read('REPORT.json'))throw Error('whole report differs');
process.stdout.write(raw);
