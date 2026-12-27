import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const pin=s=>{const b=Buffer.from(s,'utf8');return {bytes:b.length,sha256:createHash('sha256').update(b).digest('hex'),git_blob:createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};};
const m=JSON.parse(read('REPRODUCTION.json'));
for(const f of m.files){const p=pin(read(f.path));if(['bytes','sha256','git_blob'].some(k=>p[k]!==f.pin[k]))throw Error('Pin mismatch '+f.path);}
const inspect=new Function(read('inspect.js')+';return inspect;')(),input=JSON.parse(read('INPUT.json'));
const a=JSON.stringify(inspect(input),null,2)+'\n',b=JSON.stringify(inspect(input),null,2)+'\n';
if(a!==b||a!==read('ERRATUM.json'))throw Error('Complete report mismatch');
process.stdout.write(a);
