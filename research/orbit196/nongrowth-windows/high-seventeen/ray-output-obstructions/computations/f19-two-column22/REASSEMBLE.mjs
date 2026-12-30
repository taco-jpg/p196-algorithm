import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
const dir=path.dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(fs.readFileSync(path.join(dir,'RESULT_PARTS.json'),'utf8'));
const bytes=Buffer.concat(manifest.parts.map(p=>{
 const b=fs.readFileSync(path.join(dir,p.path));
 const sha=crypto.createHash('sha256').update(b).digest('hex');
 const git=crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex');
 if(b.length!==p.bytes||sha!==p.sha256||git!==p.git_blob)throw new Error('Part identity '+p.path);
 return b;
}));
const sha=crypto.createHash('sha256').update(bytes).digest('hex');
const git=crypto.createHash('sha1').update(Buffer.from('blob '+bytes.length+'\0')).update(bytes).digest('hex');
if(bytes.length!==manifest.whole.bytes||sha!==manifest.whole.sha256||git!==manifest.whole.computed_git_blob)throw new Error('Whole identity');
fs.writeFileSync(path.join(dir,'RESULT.json'),bytes);
console.log(JSON.stringify({status:'EXACT_REASSEMBLY_ONLY',bytes:bytes.length,sha256:sha,computed_git_blob:git,transition_runs:0}));
