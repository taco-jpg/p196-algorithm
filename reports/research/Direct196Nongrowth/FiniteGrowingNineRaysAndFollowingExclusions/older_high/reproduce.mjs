import fs from 'node:fs';
const build=new Function(fs.readFileSync('build.js','utf8')+'\nreturn buildActualPortModule;')();
const input=fs.readFileSync('BUILD_INPUTS.json','utf8');
const a=build(JSON.parse(input)),b=build(JSON.parse(input));
if(JSON.stringify(a)!==JSON.stringify(b))throw Error('two source builds differ');
for(const[k,path]of Object.entries({source:'OlderHighAdjacentBounds.lean.txt',audit:'ImportedAudit.lean.txt',metadata:'ENDPOINTS.json'}))
 if(a[k]!==fs.readFileSync(path,'utf8'))throw Error('complete saved output differs '+path);
console.log('Exact source reproduction only; no Lean compilation.');
