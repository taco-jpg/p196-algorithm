import fs from 'node:fs';
const [inputPath,codePath,resultPath,outputPath]=process.argv.slice(2);
const input=JSON.parse(fs.readFileSync(inputPath,'utf8'));
const code=fs.readFileSync(codePath,'utf8');
const result=new Function(code+';return highExitExtension;')()(input);
const raw=JSON.stringify(result,null,2)+'\n';
if(raw!==fs.readFileSync(resultPath,'utf8'))throw new Error('whole saved result differs');
fs.writeFileSync(outputPath,raw);
