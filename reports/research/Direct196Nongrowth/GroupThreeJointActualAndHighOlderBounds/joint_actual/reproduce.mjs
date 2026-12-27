import fs from 'node:fs';
const [inputPath,codePath,functionName,outputMapPath]=process.argv.slice(2);
const input=JSON.parse(fs.readFileSync(inputPath,'utf8'));
const code=fs.readFileSync(codePath,'utf8');
const actual=new Function(code+';return '+functionName+';')()(input);
const outputMap=JSON.parse(fs.readFileSync(outputMapPath,'utf8'));
for(const [key,path] of Object.entries(outputMap)){if(actual[key]!==fs.readFileSync(path,'utf8'))throw new Error('complete output differs: '+key);}
console.log(JSON.stringify({status:'exact source reproduction; no Lean compilation',outputs:Object.keys(outputMap)}));
