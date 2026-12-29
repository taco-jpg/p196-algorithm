import fs from 'node:fs';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
const require=createRequire(import.meta.url);
const {checkSource}=require('./check_source.cjs');
const {H}=require('./hash_runtime.cjs');
export function reproduce(input){return checkSource(input,H);}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const input=JSON.parse(fs.readFileSync(new URL('./INPUTS.json',import.meta.url),'utf8'));
  const result=reproduce(input);process.stdout.write(JSON.stringify(result,null,2)+'\n');
  if(result.failed)process.exitCode=1;
}
