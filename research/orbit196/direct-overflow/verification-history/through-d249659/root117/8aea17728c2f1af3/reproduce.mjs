import fs from 'node:fs';
import vm from 'node:vm';
const c=vm.createContext({});vm.runInContext(fs.readFileSync('review.js','utf8'),c);
const r=c.review(JSON.parse(fs.readFileSync('inputs.json','utf8')));
process.stdout.write(JSON.stringify(r,null,2)+'\n');
process.exitCode=r.failed?1:0;
