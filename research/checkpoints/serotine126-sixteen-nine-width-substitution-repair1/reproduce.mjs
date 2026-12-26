import fs from 'node:fs';
import vm from 'node:vm';
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const H=vm.runInNewContext(read('./evidence_utilities.js'));
const check=vm.runInNewContext(read('./check_repair.js'));
const result=check(JSON.parse(read('./AUTHOR_INPUTS.json')),H);
process.stdout.write(JSON.stringify(result,null,2)+'\n');
if(result.checks_failed)process.exitCode=1;
