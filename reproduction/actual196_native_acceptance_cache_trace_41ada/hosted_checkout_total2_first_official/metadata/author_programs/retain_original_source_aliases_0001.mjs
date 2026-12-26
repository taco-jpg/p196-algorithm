// Add exact immutable source/evidence aliases for the new official packet.
// This is file custody only; no old source validator or subject is evaluated.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const root='/workspace/scratch/41adaf5a294f';
const base=path.join(root,'cache_checkout_total2_official_preparation');
const packet=path.join(base,'packet');
const src=path.join(root,'cache_trace_checkout_total_repair2/packet');
const out=path.join(packet,'metadata/original_source_aliases_0001.json');
if(fs.existsSync(out))throw Error('Already retained; no repeated custody work');
const pin=b=>({bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')});
const read=p=>fs.readFileSync(p);
const m=JSON.parse(read(path.join(src,'source_manifest.json')));
const rows=[...m.files,...['source_manifest.json','review_request.json'].map(p=>({path:p,...pin(read(path.join(src,p)))}))];
if(rows.length!==203||new Set(rows.map(x=>x.path)).size!==203)throw Error('Exact original 203-file inventory');
const aliases=[],checks=[];
for(const row of rows){
 if(row.path.startsWith('/')||row.path.includes('\\')||row.path.split('/').some(x=>!x||x==='.'||x==='..'))throw Error('Noncanonical source path');
 const origin=path.join(src,row.path),dest='original_hosted_compile_source/'+row.path;
 let available=fs.existsSync(origin);
 if(available){
  const body=read(origin),p=pin(body);
  for(const k of ['bytes','sha256','git_blob']){const pass=p[k]===row[k];checks.push({name:dest+' '+k,pass,actual:p[k],expected:row[k]});if(!pass)throw Error('Source alias identity '+dest);}
  fs.mkdirSync(path.dirname(path.join(packet,dest)),{recursive:true});fs.writeFileSync(path.join(packet,dest),body,{flag:'wx'});
 }else if(!row.path.startsWith('checkout_payloads/'))throw Error('Missing required source body '+row.path);
 aliases.push({path:dest,source_path:row.path,source_commit:'027331c837f615ae0e3639a816982193b4d8230d',source_prefix:'reproduction/actual196_native_acceptance_cache_trace_41ada/elaboration_repair1_compile',bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob,mode:'100644',local_exact_body:available,reuse_existing_git_blob:true,existence_evidence:'Exact accepted current source manifest and Root current-source path readback; no remote request repeated here'});
}
const handoff=JSON.parse(read(path.join(root,'cache_trace_checkout_total2_independent_review/FINAL_DURABLE_HANDOFF.json')));
const peerRaw=read(handoff.operations.local_path),peerPin=pin(peerRaw);
for(const k of ['bytes','sha256','git_blob']){const pass=peerPin[k]===handoff.operations[k];checks.push({name:'original operations peer '+k,pass,actual:peerPin[k],expected:handoff.operations[k]});if(!pass)throw Error('Operations peer exact alias');}
const peerDest='history/original_compile_operations_review.json';
fs.writeFileSync(path.join(packet,peerDest),peerRaw,{flag:'wx'});
aliases.push({path:peerDest,source_path:handoff.prefix+'/'+handoff.operations.path,source_commit:handoff.review_commit,...peerPin,mode:'100644',local_exact_body:true,reuse_existing_git_blob:true,existence_evidence:'Exact prior FINAL_DURABLE_HANDOFF and original immutable review readback '+handoff.readback_commit});
const record={schema:'p196-cache-official-exact-original-source-alias-custody-v1',status:'EXACT_SOURCE_ALIASES_RETAINED_NO_VALIDATOR_REPLAY',source_commit:'027331c837f615ae0e3639a816982193b4d8230d',original_source_paths:203,original_source_local_bodies:aliases.slice(0,203).filter(x=>x.local_exact_body).length,original_source_git_alias_only:aliases.slice(0,203).filter(x=>!x.local_exact_body).length,additional_original_operations_peer:1,files:aliases,new_alias_identity_comparisons:checks.length,checks,subject_calls:0,original_calls:0,old_validator_calls:0,proof_calls:0,source_only:true,execution_authorized:false};
fs.writeFileSync(out,JSON.stringify(record,null,2)+'\n',{flag:'wx'});
console.log(JSON.stringify({paths:aliases.length,new_exact_local_bodies:record.original_source_local_bodies+1,alias_only:record.original_source_git_alias_only,comparisons:checks.length,record:pin(read(out))},null,2));
