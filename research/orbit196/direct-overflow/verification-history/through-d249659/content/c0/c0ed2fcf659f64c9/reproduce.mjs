import fs from 'node:fs';
import {review} from './review.mjs';
const B=JSON.parse(fs.readFileSync(new URL('./inputs.json',import.meta.url),'utf8')).files;
const code=fs.readFileSync(new URL('./integrity.js',import.meta.url),'utf8');
const pin=new Function(code+';return pin;')();
const result=review(B,pin);
process.stdout.write(JSON.stringify(result,null,2)+'\n');
if(result.failed)process.exitCode=1;
