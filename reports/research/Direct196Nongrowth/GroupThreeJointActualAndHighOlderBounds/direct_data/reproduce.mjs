import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const pin=s=>{const b=Buffer.from(s,'utf8');return {bytes:b.length,sha256:createHash('sha256').update(b).digest('hex'),git_blob:createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};};
const m=JSON.parse(read('REPRODUCTION.json'));
for(const f of m.files){const p=pin(read(f.path));if(['bytes','sha256','git_blob'].some(k=>p[k]!==f.pin[k]))throw Error('Pin mismatch: '+f.path);}
const input=JSON.parse(read('INPUT.json')),data=JSON.parse(read('COLUMN8.json')),fn=new Function(read('extend_nine.js')+';return extendNine;')();
const a=JSON.stringify(fn(input,data))+'\n',b=JSON.stringify(fn(input,data))+'\n';
const expected=m.result_parts.map(p=>read(p)).join('');
if(a!==b||a!==expected)throw Error('Whole result mismatch');
process.stdout.write(JSON.stringify({whole_outputs_equal:true,pin:pin(a),old_producer_executed:false,native_stages:0},null,2)+'\n');
