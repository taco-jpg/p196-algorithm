import fs from 'node:fs';
const [inputPath,codePath,reportPath,replayPath]=process.argv.slice(2);
const input=JSON.parse(fs.readFileSync(inputPath,'utf8'));
const code=fs.readFileSync(codePath,'utf8');
const report=new Function(code+';return auditHighMatchedAdjacent;')()(input);
const raw=JSON.stringify(report,null,2)+'\n';
if(raw!==fs.readFileSync(reportPath,'utf8'))throw new Error('complete scalar report differs');
fs.writeFileSync(replayPath,raw);
