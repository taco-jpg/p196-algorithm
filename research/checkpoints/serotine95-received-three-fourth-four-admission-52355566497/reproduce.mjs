import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createRequire} from 'node:module';
import crypto from 'node:crypto';
const here=path.dirname(fileURLToPath(import.meta.url)),require=createRequire(import.meta.url);
const manifest=JSON.parse(fs.readFileSync(path.join(here,'INPUTS_MANIFEST.json'),'utf8'));
const pin=b=>({bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')});
function verifyPin(b,p){const a=pin(b);for(const k of ['bytes','sha256','git_blob'])if(a[k]!==p[k])throw Error('Pin mismatch '+k);}
const parts=manifest.parts.map(p=>{const b=fs.readFileSync(path.join(here,p.path));verifyPin(b,p);return b;});
const raw=Buffer.concat(parts);verifyPin(raw,manifest.complete);
const result=require('./check_admission.cjs').verify(JSON.parse(raw.toString('utf8')));
console.log(JSON.stringify(result,null,2));if(result.checks_failed)process.exitCode=1;
