import fs from 'node:fs';
const tableRaw=fs.readFileSync(process.argv[2],'utf8'),input=JSON.parse(fs.readFileSync('INPUT.json','utf8'));
const run=new Function(fs.readFileSync('project.js','utf8')+'\nreturn projectSeventeenZero;')();
const a=JSON.stringify(run({...input,tableRaw},JSON.parse(tableRaw)),null,2)+'\n';
const b=JSON.stringify(run({...input,tableRaw},JSON.parse(tableRaw)),null,2)+'\n';
if(a!==b||a!==fs.readFileSync('RESULT.json','utf8'))throw Error('whole projection differs');
console.log('Two exact projections of the saved table; old producer is not executed.');
