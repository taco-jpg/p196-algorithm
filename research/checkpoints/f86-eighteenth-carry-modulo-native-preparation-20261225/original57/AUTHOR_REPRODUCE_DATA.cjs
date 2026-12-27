#!/usr/bin/env node
/* Executes only the pure DATA checker. Project/controllers/helpers are strings. */
const fs=require('fs'),path=require('path'),vm=require('vm'),crypto=require('crypto');
const [packet,rowsFile,output]=process.argv.slice(2);
if(!packet||!rowsFile||!output)throw Error('Usage: node AUTHOR_REPRODUCE_DATA.cjs PACKET CURRENT_GIT_ROWS.json REPORT.json');
const read=n=>fs.readFileSync(path.join(packet,n));
const recipe=JSON.parse(read('AUTHOR_DATA_INPUT_RECIPE.json'));
const files={};for(const n of recipe.paths)files[n]=read(n).toString('utf8');files[recipe.self_file]=read(recipe.self_file).toString('utf8');
const binary={};for(const n of recipe.binary_paths)binary[n]=read(n);
const bytePin=b=>({bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob_sha1:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')});
const fingerprint=s=>bytePin(Buffer.from(s,'utf8'));
const canon=x=>JSON.stringify(x&&typeof x==='object'?Array.isArray(x)?x.map(v=>JSON.parse(canon(v))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))])):x);
function buildGitTree(rows){
 const root={};for(const r of rows){let n=root,p=r.path.split('/');for(const a of p.slice(0,-1))n=n[a]??={};if(n[p.at(-1)])throw Error('duplicate tree');n[p.at(-1)]={blob:r};}
 function visit(n){const entries=Object.entries(n).map(([name,v])=>v.blob?{name,type:'blob',mode:v.blob.mode,sha:v.blob.git_blob_sha1}:{name,type:'tree',mode:'40000',sha:visit(v)});
 entries.sort((a,b)=>Buffer.compare(Buffer.from(a.name+(a.type==='tree'?'/':'')),Buffer.from(b.name+(b.type==='tree'?'/':''))));
 const raw=Buffer.concat(entries.map(e=>Buffer.concat([Buffer.from(e.mode+' '+e.name+'\0'),Buffer.from(e.sha,'hex')])));
 return crypto.createHash('sha1').update(Buffer.concat([Buffer.from('tree '+raw.length+'\0'),raw])).digest('hex');}
 return visit(root);
}
const context={};vm.createContext(context);vm.runInContext(read('AUTHOR_DATA_CHECKER.js').toString('utf8'),context,{timeout:10000});
const report=context.verifySeventeenth57Gate({files,rows:JSON.parse(fs.readFileSync(rowsFile)),binary},{fingerprint,bytePin,canon,buildGitTree});
fs.writeFileSync(output,JSON.stringify(report,null,2)+'\n');
process.stdout.write(JSON.stringify({status:report.status,checks:report.check_count,failed:report.failed,failed_checks:report.failed_checks,report:bytePin(fs.readFileSync(output))})+'\n');
process.exitCode=report.failed?1:0;
