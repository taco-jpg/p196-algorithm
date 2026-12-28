import fs from 'node:fs';
import {createRequire} from 'node:module';
const require=createRequire(import.meta.url),{run}=require('./CUSTODY_CHECKER.cjs'),{H}=require('./hash_runtime.cjs');
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const input=JSON.parse(read('./CUSTODY_INPUTS.json'));
const got=run(input,H),expected=JSON.parse(read('./CUSTODY_CHECKS.json'));
if(JSON.stringify(got)!==JSON.stringify(expected))throw new Error('Current custody reproduction mismatch');
console.log(JSON.stringify(got,null,2));
if(got.failed)process.exitCode=1;
