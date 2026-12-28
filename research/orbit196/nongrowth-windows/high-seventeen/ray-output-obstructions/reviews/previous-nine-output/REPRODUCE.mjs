import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {fileURLToPath} from 'node:url';
const dir=path.dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(fs.readFileSync(path.join(dir,'REPRODUCTION.json'),'utf8'));
function read(p){const raw=fs.readFileSync(path.join(dir,p.path));const sha=crypto.createHash('sha256').update(raw).digest('hex');const git=crypto.createHash('sha1').update(Buffer.from('blob '+raw.length+'\0')).update(raw).digest('hex');if(raw.length!==p.bytes||sha!==p.sha256||git!==p.git_blob)throw new Error('Identity '+p.path);return raw.toString('utf8');}
const checker=read(manifest.checker),input=JSON.parse(read(manifest.input)),expected=read(manifest.report);
const result=new Function('input',checker)(input);
if(result!==expected)throw new Error('Exact report differs');
fs.writeFileSync(path.join(dir,'REPORT.reproduced.json'),result);
console.log(JSON.stringify({status:'EXACT_SOURCE_REVIEW_REPRODUCED',native:0,old_proof_reexecutions:0,report:manifest.report.git_blob}));
