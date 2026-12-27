import fs from 'node:fs';
import path from 'node:path';
const base=path.dirname(new URL(import.meta.url).pathname);
const output=path.join(base,'whole_identity_and_bounded_headers.json');
if(fs.existsSync(output))throw new Error('Bounded metadata observations already recorded; do not replay.');
const identity=JSON.parse(fs.readFileSync(path.join(base,'whole_identity.json'),'utf8'));
if(identity.exact!==true||identity.observed.sha256!=='e2ffe10b4ebb810a0c18b6e3ed0993ca73d9b31e797505db6f3af4c5ae5ba796'||identity.observed.git_blob!=='1f8409826cb668a806607946109a08eff0309c68'||identity.observed.bytes!==6734920)throw new Error('Required completed whole-identity evidence is absent.');
const stat=fs.lstatSync(identity.source_path);
if(!stat.isFile()||stat.isSymbolicLink()||stat.size!==identity.observed.bytes)throw new Error('Retained original file no longer matches its recorded boundary.');
const raw=fs.readFileSync(identity.source_path);
if(raw.length!==identity.observed.bytes)throw new Error('Retained original length changed.');
const utf8=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(raw);
if(!Buffer.from(utf8,'utf8').equals(raw))throw new Error('BOM-preserving UTF8 roundtrip failed.');
function boundedLine(at){
 const start=raw.lastIndexOf(10,at-1)+1;let end=raw.indexOf(10,at);if(end<0)end=raw.length;
 if(end-start>4096)throw new Error('Metadata header exceeds independent 4096-byte bound.');
 return {start_byte:start,end_byte:end,raw_line:raw.subarray(start,end).toString('utf8')};
}
const workspaceNeedle=Buffer.from("Working directory is '");
const workspaceAt=raw.indexOf(workspaceNeedle);
if(workspaceAt<0||raw.indexOf(workspaceNeedle,workspaceAt+workspaceNeedle.length)!==-1)throw new Error('Expected exactly one bounded checkout workspace line.');
const workspace=boundedLine(workspaceAt);
const match=workspace.raw_line.match(/^\d{4}-\d\d-\d\dT[^\s]+\s+Working directory is '([^']+)'\r?$/);
if(!match)throw new Error('Unexpected checkout workspace metadata shape.');
workspace.observed=match[1];
const marker=Buffer.from('"kind":"OWNED_');const headers=[];let offset=0;
while(headers.length<2){
 const at=raw.indexOf(marker,offset);if(at<0)throw new Error('Missing bounded diagnostic metadata header.');
 const line=boundedLine(at),jsonAt=line.raw_line.indexOf('{');
 if(jsonAt<0||!/^(?:\uFEFF)?\d{4}-\d\d-\d\dT[^\s]+\s+$/.test(line.raw_line.slice(0,jsonAt)))throw new Error('Unexpected timestamp prefix on bounded metadata header.');
 const value=JSON.parse(line.raw_line.slice(jsonAt).trim());
 if(!value||typeof value!=='object'||Array.isArray(value)||Object.hasOwn(value,'data')||/CHUNK|PAYLOAD/.test(value.kind))throw new Error('Refused payload-like frame during metadata binding.');
 headers.push({...line,value});offset=line.end_byte+1;
}
const observation={schema:'p196.factored.descriptor1.bounded_postcustody_observation.v1',whole_identity:identity.observed,whole_identity_exact:true,completed_whole_hash_adopted_without_repeat:true,whole_hash_before_header_inspection:true,whole_UTF8_roundtrip_exact:true,leading_UTF8_BOM_preserved:true,reviewer_correction:'reviewer_bom_correction_0001.json',workspace,diagnostic_headers:headers,diagnostic_header_count:2,maximum_header_bytes:4096,parsed_payload_frames:0,base64_decodes:0,proof_receipts_read:0,decoder_invocations:0,original_provider_reads:0,artifact_reads:0,compiler_outcome_inferred:false};
fs.writeFileSync(output,JSON.stringify(observation,null,2)+'\n',{flag:'wx'});
console.log(JSON.stringify({whole_identity:identity.observed,workspace,headers,parsed_payload_frames:0}));
