import fs from 'node:fs';
const code=fs.readFileSync(new URL('./author_review.js',import.meta.url),'utf8');
const input=JSON.parse(fs.readFileSync(new URL('./author_review_inputs.json',import.meta.url),'utf8'));
const result=new Function(code+'; return review;')()(input);
console.log(JSON.stringify(result,null,2));
if(result.failed)process.exitCode=1;
