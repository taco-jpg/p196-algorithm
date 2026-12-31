import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2];
if(!root)throw Error('packet directory required');
const files={};
function walk(dir,rel=''){for(const e of fs.readdirSync(dir,{withFileTypes:true})){const r=path.posix.join(rel,e.name),p=path.join(dir,e.name);if(e.isDirectory())walk(p,r);else files[r]=fs.readFileSync(p,'utf8');}}
walk(root);
const report=(new Function(files['checks/author_checks.js']))()(files);
process.stdout.write(JSON.stringify(report,null,2)+'\n');
