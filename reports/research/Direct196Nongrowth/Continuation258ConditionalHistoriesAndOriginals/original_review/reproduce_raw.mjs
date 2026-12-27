import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {fileURLToPath} from 'node:url';
const root=path.dirname(fileURLToPath(import.meta.url)),read=p=>fs.readFileSync(path.join(root,p),'utf8');
const bp=b=>({bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')});
const pin=s=>bp(Buffer.from(s,'utf8')),same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const m=JSON.parse(read('RAW_INPUT_TRANSPORT.json'));
for(const f of m.text_files)if(!same(pin(read(f.path)),f))throw Error('Text pin mismatch: '+f.path);
const review=new Function(read(m.checker.path))();
const results=[];
for(const [scope,s] of Object.entries(m.scopes)){
 const raw=s.raw_parts.map(p=>read(p.path)).join('');
 if(!same(pin(raw),s.whole_input))throw Error('Raw input mismatch: '+scope);
 const result=review(JSON.parse(raw),raw),output=JSON.stringify(result,null,2)+'\n';
 if(output!==read(scope+'/REVIEW.json')||!same(pin(output),s.review))throw Error('Whole original review mismatch: '+scope);
 const encoded=read(s.object.encoded_body.path),binary=Buffer.from(encoded,'base64');
 if(!same(bp(binary),s.object))throw Error('Decoded object mismatch: '+scope);
 const pathToBinary=path.join(root,'objects',scope+'.olean');
 if(fs.existsSync(pathToBinary)&&!same(bp(fs.readFileSync(pathToBinary)),s.object))throw Error('Published binary mismatch: '+scope);
 fs.writeFileSync(path.join(root,scope,'INPUTS.json'),raw);
 fs.writeFileSync(path.join(root,scope,'REPLAYED_REVIEW.json'),output);
 results.push({scope,passed:result.passed,findings:result.findings_count,report:pin(output),object:bp(binary)});
}
console.log(JSON.stringify({status:'PASS_COMPLETE_RAW_INPUTS_AND_ORIGINAL_REPORTS',results,node:process.version,native:0,provider_originals:0,ref_mutations:0}));
