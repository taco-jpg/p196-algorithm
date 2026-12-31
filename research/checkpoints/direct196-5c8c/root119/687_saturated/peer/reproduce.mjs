import {readFileSync,writeFileSync} from 'node:fs';
const input=JSON.parse(readFileSync(new URL('./inputs.json',import.meta.url),'utf8'));
const pin=new Function(readFileSync(new URL('./integrity.js',import.meta.url),'utf8')+';return pin;')();
const review=new Function(readFileSync(new URL('./review.js',import.meta.url),'utf8')+';return reviewSaturated687;')();
const result=review(input,pin);
writeFileSync(new URL('./actual_result.reproduced.json',import.meta.url),JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify({status:result.status,passed:result.passed,failed:result.failed}));
if(result.failed)process.exitCode=1;
