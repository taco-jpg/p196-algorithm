import fs from 'node:fs';
const input=JSON.parse(fs.readFileSync('INPUT.json','utf8')),run=new Function(fs.readFileSync('extend.js','utf8')+'\nreturn extendHighSeventeenZero;')();
const a=JSON.stringify(run(input))+'\n',b=JSON.stringify(run(JSON.parse(JSON.stringify(input))))+'\n';
if(a!==b||a!==fs.readFileSync('RESULT.json','utf8'))throw Error('whole new extension differs');
console.log('Two exact new tenth-column calculations; no old producer or Lean execution.');
