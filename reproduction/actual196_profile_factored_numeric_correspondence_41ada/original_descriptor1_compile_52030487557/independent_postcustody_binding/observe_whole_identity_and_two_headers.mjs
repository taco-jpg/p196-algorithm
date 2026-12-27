import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

const base=path.dirname(new URL(import.meta.url).pathname);
const output=path.join(base,'whole_identity_and_bounded_headers.json');
if(fs.existsSync(output))throw new Error('This retained-original observation is already recorded; do not repeat.');
const source='/workspace/scratch/41adaf5a294f/root_current_activations/rootFactoredDescriptor1/original52030487557/workflow_job.log';
const stat=fs.lstatSync(source);
if(!stat.isFile()||stat.isSymbolicLink())throw new Error('Retained original is not a regular non-symlink file.');
const raw=fs.readFileSync(source);
const pin={bytes:raw.length,sha256:crypto.createHash('sha256').update(raw).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from(`blob ${raw.length}\0`),raw])).digest('hex')};
const expected={bytes:6734920,sha256:'e2ffe10b4ebb810a0c18b6e3ed0993ca73d9b31e797505db6f3af4c5ae5ba796',git_blob:'1f8409826cb668a806607946109a08eff0309c68'};
const exact=Object.keys(expected).every(k=>pin[k]===expected[k]);
const identity={schema:'p196.factored.descriptor1.independent_retained_whole_original_identity.v1',source_path:source,published_commit:'8484c6830bdb33cda3c4cfd3ddf462dc034a5e01',published_path:'reproduction/actual196_profile_factored_numeric_correspondence_41ada/original_descriptor1_compile_52030487557/raw_custody/workflow_job.log',observed:pin,expected,exact,whole_hash_completed_before_any_protocol_or_workspace_inspection:true,provider_original_reads:0};
fs.writeFileSync(path.join(base,'whole_identity.json'),JSON.stringify(identity,null,2)+'\n',{flag:'wx'});
if(!exact)throw new Error('Whole retained-original identity mismatch: no header inspection allowed.');
if(raw.length>67108864)throw new Error('Whole original exceeds frozen UTF8 bound.');
const utf8=new TextDecoder('utf-8',{fatal:true}).decode(raw);
if(!Buffer.from(utf8,'utf8').equals(raw))throw new Error('Whole UTF8 transport is not byte-exact.');
function boundedLine(at){
 const start=raw.lastIndexOf(10,at-1)+1;
 let end=raw.indexOf(10,at);if(end<0)end=raw.length;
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
const marker=Buffer.from('"kind":"OWNED_');
const headers=[];
let offset=0;
while(headers.length<2){
 const at=raw.indexOf(marker,offset);if(at<0)throw new Error('Missing bounded diagnostic metadata header.');
 const line=boundedLine(at);const jsonAt=line.raw_line.indexOf('{');
 if(jsonAt<0||!/^(?:\uFEFF)?\d{4}-\d\d-\d\dT[^\s]+\s+$/.test(line.raw_line.slice(0,jsonAt)))throw new Error('Unexpected timestamp prefix on bounded metadata header.');
 const value=JSON.parse(line.raw_line.slice(jsonAt).trim());
 if(!value||typeof value!=='object'||Array.isArray(value)||Object.hasOwn(value,'data')||/CHUNK|PAYLOAD/.test(value.kind))throw new Error('Refused payload-like frame during metadata binding.');
 headers.push({...line,value});offset=line.end_byte+1;
}
const observation={schema:'p196.factored.descriptor1.bounded_postcustody_observation.v1',whole_identity:identity.observed,whole_identity_exact:true,whole_hash_before_header_inspection:true,whole_UTF8_roundtrip_exact:true,workspace,diagnostic_headers:headers,diagnostic_header_count:2,maximum_header_bytes:4096,parsed_payload_frames:0,base64_decodes:0,proof_receipts_read:0,decoder_invocations:0,original_provider_reads:0,artifact_reads:0,compiler_outcome_inferred:false};
fs.writeFileSync(output,JSON.stringify(observation,null,2)+'\n',{flag:'wx'});
console.log(JSON.stringify({identity:pin,workspace,headers,parsed_payload_frames:0}));
