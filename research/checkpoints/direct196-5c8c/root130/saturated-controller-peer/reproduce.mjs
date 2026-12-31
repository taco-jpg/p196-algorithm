import fs from 'node:fs/promises';
import crypto from 'node:crypto';
const root=new URL('./',import.meta.url);
const pin=text=>{const b=Buffer.from(text,'utf8');return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};};
const inv=JSON.parse(await fs.readFile(new URL('input_inventory.json',root),'utf8'));
const files={},cache=new Map();
for(const p of inv.files){
 let content=cache.get(p.git_blob);
 if(content===undefined){
  const response=await fetch('https://api.github.com/repos/'+inv.repository+'/git/blobs/'+p.git_blob,{headers:{Accept:'application/vnd.github+json'}});
  if(!response.ok)throw Error('Git GET '+response.status+' '+p.git_blob);
  const b=await response.json();if(b.encoding!=='base64')throw Error('unexpected Git blob encoding');
  content=Buffer.from(b.content.replace(/\s/g,''),'base64').toString('utf8');cache.set(p.git_blob,content);
 }
 const q=pin(content);if(q.bytes!==p.bytes||q.sha256!==p.sha256||q.blob!==p.git_blob)throw Error('input identity '+p.id);
 files[p.id]={...p,content};
}
const code=await fs.readFile(new URL('review.js',root),'utf8');
const review=new Function(code+';return review;')();
const result=review({files},pin);
await fs.writeFile(new URL('reproduced_checks.json',root),JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify({passed:result.passed,failed:result.failed,native_actions:0}));
if(result.failed)process.exitCode=1;
