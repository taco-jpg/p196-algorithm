const fs=require('node:fs'),path=require('node:path');
const root=__dirname;
const recipe=JSON.parse(fs.readFileSync(path.join(root,'CURRENT_DATA_INPUT_RECIPE.json'),'utf8'));
const H=new Function(fs.readFileSync(path.join(root,'AUTHOR_HASH_HELPERS.js'),'utf8')+'\nreturn {utf8,fingerprint,sha256bytes,sha1bytes,canon};')();
const build=new Function(fs.readFileSync(path.join(root,'BUILD_COMPACT_ORIGINAL_CONSUMER.js'),'utf8')+'\nreturn buildCompactOriginalConsumer;')();
const inputs={};
for(const x of recipe.ordered_inputs){const text=fs.readFileSync(path.join(root,x.path),'utf8');const fp=H.fingerprint(text);for(const k of ['bytes','sha256','git_blob_sha1','mode'])if(fp[k]!==x[k])throw Error('Input differs: '+x.path);inputs[x.key]=text;}
const result=build(inputs,H);
if(result.failed.length)throw Error(JSON.stringify(result.failed));
for(const [name,text]of Object.entries(result.files))if(text!==fs.readFileSync(path.join(root,name),'utf8'))throw Error('Frozen output differs: '+name);
process.stdout.write(JSON.stringify({status:'PASS_EXACT_CURRENT_SOURCE_STRUCTURAL_REPRODUCTION',records:result.records.length,Lean:0,historical_suite:0,environment:'Node '+process.version})+'\n');
