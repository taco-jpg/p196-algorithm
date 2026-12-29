import fs from 'node:fs';
import { inspectControls } from './checks.mjs';
const input=JSON.parse(fs.readFileSync(new URL('./checks.input.json',import.meta.url),'utf8'));
const result=inspectControls(input);
console.log(JSON.stringify(result,null,2));
if(result.failed)process.exitCode=1;
