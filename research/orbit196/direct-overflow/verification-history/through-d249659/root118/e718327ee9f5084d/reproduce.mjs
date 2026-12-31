import fs from 'node:fs';
const c=fs.readFileSync(new URL('./author_review.js',import.meta.url),'utf8');
const x=JSON.parse(fs.readFileSync(new URL('./author_review_inputs.json',import.meta.url),'utf8'));
const r=new Function(c+';return review;')()(x);
console.log(JSON.stringify(r,null,2));
if(r.failed)process.exitCode=1;
