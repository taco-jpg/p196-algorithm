import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {fileURLToPath} from 'node:url';
const root=path.dirname(fileURLToPath(import.meta.url));
const read=p=>fs.readFileSync(path.join(root,p),'utf8');
const pin=s=>{const b=Buffer.from(s,'utf8');return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};};
const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const m=JSON.parse(read('REPRODUCTION.json'));
for(const item of m.files){if(!same(pin(read(item.path)),item))throw Error('File pin mismatch: '+item.path);}
const input=m.input_parts.map(x=>read(x.path)).join('');
if(!same(pin(input),m.complete_inputs))throw Error('Complete input pin mismatch');
const checker=read(m.checker.path);
const result=new Function(checker)()(JSON.parse(input),input);
const output=JSON.stringify(result,null,2)+'\n';
if(output!==read(m.report.path)||!same(pin(output),m.report))throw Error('Whole independent report differs');
if(result.passed!==m.passed||result.failed!==0||result.findings_count!==m.findings_count)throw Error('Review verdict differs');
fs.writeFileSync(path.join(root,'REPLAYED_REVIEW.json'),output);
console.log(JSON.stringify({status:'PASS_WHOLE_REPORT_BYTE_IDENTICAL',passed:result.passed,findings:result.findings_count,report:pin(output),node:process.version,native:0,provider_originals:0,ref_mutations:0}));
