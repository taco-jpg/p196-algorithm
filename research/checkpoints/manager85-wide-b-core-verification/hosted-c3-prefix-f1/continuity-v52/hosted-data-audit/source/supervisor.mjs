import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {spawn} from "node:child_process";
import {fileURLToPath} from "node:url";
import {performance} from "node:perf_hooks";
const base=path.dirname(fileURLToPath(import.meta.url));
const hash=b=>crypto.createHash("sha256").update(b).digest("hex");
const git=b=>crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex");
const H={utf8:s=>Buffer.from(s,"utf8"),sha256:x=>hash(typeof x==="string"?Buffer.from(x):x),gitBlob:s=>git(Buffer.from(s))};
const strictUTF8=b=>{const s=new TextDecoder("utf-8",{fatal:true}).decode(b);if(!Buffer.from(s).equals(b))throw Error("Lossless UTF8 body required");return s;};
const args=process.argv.slice(2);
if(args.length!==2||!args.every(x=>/^[0-9a-f]{64}$/.test(x)))throw Error("Exact contract and source registry pins required");
const [contractSha,registrySha]=args;
const contractRaw=fs.readFileSync(path.join(base,"contract.json"));if(hash(contractRaw)!==contractSha)throw Error("Contract SHA");
const c=JSON.parse(strictUTF8(contractRaw));
const registryRaw=fs.readFileSync(path.join(base,"controls.json"));if(hash(registryRaw)!==registrySha)throw Error("Source registry SHA");
const registry=JSON.parse(strictUTF8(registryRaw));
if(!Array.isArray(registry.files)||registry.files.length!==7)throw Error("Exact seven control sources");
for(const r of registry.files){
 if(!/^[a-z][a-z0-9_.-]+$/.test(r.path))throw Error("Fixed control path");
 const b=fs.readFileSync(path.join(base,r.path));
 if(b.length!==r.bytes||hash(b)!==r.sha256||git(b)!==r.git_blob)throw Error("Exact complete source control");
}
const P=Function(fs.readFileSync(path.join(base,"pure_contract.js"),"utf8")+"\nreturn hostedDataPure;")()(H);
const inputPlan=P.inputPlan(c);
if(process.env.GITHUB_REPOSITORY!==c.repository||process.env.GITHUB_REF!=="refs/heads/"+c.branch||process.env.GITHUB_RUN_ATTEMPT!=="1"||!/^\d+$/.test(process.env.GITHUB_RUN_ID||"")||!/^[0-9a-f]{40}$/.test(process.env.GITHUB_SHA||""))throw Error("One exact owned-branch DATA workflow attempt");
if(process.env.GITHUB_WORKFLOW_REF!==c.repository+"/"+c.workflow_path+"@refs/heads/"+c.branch)throw Error("Exact one-path DATA workflow");
const token=process.env.GITHUB_TOKEN;if(typeof token!=="string"||token.length<10)throw Error("Parent publication credential missing");
const started=performance.now(),absoluteDeadline=started+c.limits.total_wall_seconds*1000;
let phaseDeadline=Math.min(absoluteDeadline-c.limits.publication_reserve_seconds*1000,started+c.limits.input_wall_seconds*1000);
let calls=0,gets=0,posts=0,httpBytes=0,publishedBytes=0,publishedCount=0,decodedInputBytes=0,childInvocations=0;
const journal=[],confirmed=[],cache=new Map();
const now=()=>performance.now();
const needTime=()=>{if(process.memoryUsage().rss>c.limits.parent_rss_bytes)throw Error("Observed parent RSS bound exceeded");if(now()>=phaseDeadline||now()>=absoluteDeadline)throw Error("Finite current phase/whole wall budget expired");};
const safeError=e=>({name:String(e&&e.name||"Error"),message:String(e&&e.message||e).slice(0,1000)});
const prefix="/repos/"+c.repository+"/git/blobs";
const runRoot=path.join(process.env.RUNNER_TEMP||"/tmp","manager257_terminal_data519087_"+process.env.GITHUB_RUN_ID+"_1");
if(fs.existsSync(runRoot))throw Error("Fresh one-shot DATA destination required");
fs.mkdirSync(runRoot,{mode:0o700});
const write=(name,body)=>{P.validateRelative(name);fs.writeFileSync(path.join(runRoot,name),body,{flag:"wx",mode:0o600});};
function saveJournal(){
 fs.writeFileSync(path.join(runRoot,"http-journal.json"),P.canonical({schema:"manager257-hosted-data-http-journal-v1",journal,calls,gets,posts,http_bytes:httpBytes}),{mode:0o600});
}
async function request(method,target,body=null){
 needTime();
 if(!((method==="GET"&&new RegExp("^"+prefix+"/[0-9a-f]{40}$").test(target))||(method==="POST"&&target===prefix)))throw Error("Only immutable Git blob GET/POST permitted");
 if(++calls>c.limits.http_calls)throw Error("HTTP count bound");
 if(method==="GET"&&++gets>c.limits.get_calls)throw Error("GET bound");
 if(method==="POST"&&++posts>c.limits.post_calls)throw Error("POST bound");
 const payload=body===null?null:Buffer.from(JSON.stringify(body));
 if(payload&&payload.length>c.limits.request_bytes)throw Error("Bounded JSON request");
 httpBytes+=payload?payload.length:0;if(httpBytes>c.limits.total_http_bytes)throw Error("Aggregate HTTP byte bound");
 const row={number:calls,method,path:target,started_unix_ms:Date.now(),request_bytes:payload?payload.length:0,status:"STARTED",retry:false};
 journal.push(row);saveJournal();
 const ac=new AbortController(),ms=Math.max(1,Math.min(c.limits.request_seconds*1000,phaseDeadline-now(),absoluteDeadline-now()));
 const timer=setTimeout(()=>ac.abort(),ms);
 try{
  const response=await fetch("https://api.github.com"+target,{method,headers:{Authorization:"Bearer "+token,Accept:"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":"manager257-exact-terminal-data-auditor","Content-Type":"application/json"},body:payload,redirect:"error",signal:ac.signal});
  const chunks=[];let n=0;
  for await(const chunk of response.body){n+=chunk.length;httpBytes+=chunk.length;if(n>c.limits.response_bytes||httpBytes>c.limits.total_http_bytes){ac.abort();throw Error("Complete HTTP response exceeds finite budget");}chunks.push(Buffer.from(chunk));}
  const raw=Buffer.concat(chunks);
  row.http_status=response.status;row.response_bytes=raw.length;row.response_sha256=hash(raw);row.finished_unix_ms=Date.now();
  if(!response.ok)throw Error("Immutable Git HTTP status "+response.status);
  const result=JSON.parse(strictUTF8(raw));row.status="COMPLETE";saveJournal();return result;
 }catch(error){row.status=method==="POST"?"PUBLICATION_RESULT_UNKNOWN_NO_RETRY":"READ_FAILED_NO_RETRY";row.error=safeError(error);row.finished_unix_ms=Date.now();saveJournal();throw error;}
 finally{clearTimeout(timer);}
}
async function fetchText(pin){
 const old=cache.get(pin.git_blob);
 if(old!==undefined){P.exact(old,pin,c.limits.source_blob_bytes);return old;}
 if(cache.size>=c.limits.input_unique_blobs)throw Error("Finite immutable input count");
 const obj=await request("GET",prefix+"/"+pin.git_blob);
 const bytes=P.gitEnvelope(obj,pin,s=>Buffer.from(s,"base64"),b=>Buffer.from(b).toString("base64"));
 if(git(bytes)!==pin.git_blob)throw Error("Full original Git identity");
 decodedInputBytes+=bytes.length;if(decodedInputBytes>c.limits.input_decoded_bytes)throw Error("Total immutable input bytes");
 const raw=strictUTF8(Buffer.from(bytes));P.exact(raw,pin,c.limits.source_blob_bytes);cache.set(pin.git_blob,raw);return raw;
}
async function publishBlob(raw,label){
 needTime();
 const b=Buffer.isBuffer(raw)?raw:Buffer.from(raw);
 if(b.length>c.limits.publication_part_bytes||publishedCount+1>c.limits.publication_blobs||publishedBytes+b.length>c.limits.publication_decoded_bytes)throw Error("Finite immutable publication budget");
 publishedCount++;publishedBytes+=b.length;
 const expected={git_blob:git(b),bytes:b.length,sha256:hash(b)};
 const created=await request("POST",prefix,{encoding:"base64",content:b.toString("base64")});
 if(created.sha!==expected.git_blob)throw Error("Created immutable blob identity");
 const decoded=P.gitEnvelope(await request("GET",prefix+"/"+created.sha),expected,s=>Buffer.from(s,"base64"),x=>Buffer.from(x).toString("base64"));
 if(!Buffer.from(decoded).equals(b))throw Error("Complete immutable publication readback");
 const pin={...expected,label,full_readback:true};confirmed.push(pin);return pin;
}
async function publishComplete(raw,label){
 const b=Buffer.isBuffer(raw)?raw:Buffer.from(raw);
 if(b.length<=c.limits.publication_part_bytes)return publishBlob(b,label);
 const parts=[];
 for(let start=0;start<b.length;start+=c.limits.publication_part_bytes){
  const pin=await publishBlob(b.subarray(start,Math.min(b.length,start+c.limits.publication_part_bytes)),label+"/part-"+parts.length);
  parts.push({index:parts.length,offset:start,...pin});
 }
 const descriptor={schema:"manager257-hosted-data-complete-raw-byte-parts-v1",label,encoding:"raw_git_blob_bytes",bytes:b.length,sha256:hash(b),git_blob_calculated_only:git(b),parts,complete_readback:true,assembly:"Concatenate exact decoded raw Git blob bytes in index and offset order, with no separator."};
 return {label,bytes:b.length,sha256:hash(b),parts_index:await publishBlob(P.canonical(descriptor),label+"/index"),part_count:parts.length,full_readback:true};
}
function readRSS(pid){
 try{const s=fs.readFileSync("/proc/"+pid+"/status","utf8");const m=/^VmRSS:\s+(\d+)\s+kB$/m.exec(s);return m?Number(m[1])*1024:0;}catch(error){if(error.code==="ENOENT")return 0;throw error;}
}
function readBoundedResult(fs,file,maxBytes,childClosed){
 const observation={status:"UNOBSERVED",present:false,read:false,bytes:null};
 let fd=null;
 try{
  let st;
  try{st=fs.lstatSync(file);}catch(error){if(error.code==="ENOENT"){observation.status="ABSENT";return {buffer:null,observation};}throw error;}
  observation.present=true;observation.bytes=st.size;
  if(!childClosed){observation.status="UNREAD_CHILD_CLOSE_UNOBSERVED";return {buffer:null,observation};}
  if(!st.isFile()||st.isSymbolicLink()){observation.status="REJECTED_NONREGULAR_OR_SYMLINK";return {buffer:null,observation};}
  if(!Number.isSafeInteger(st.size)||st.size<0||st.size>maxBytes){observation.status="REJECTED_OVERSIZE";return {buffer:null,observation};}
  fd=fs.openSync(file,fs.constants.O_RDONLY|fs.constants.O_NOFOLLOW);
  const opened=fs.fstatSync(fd);
  if(!opened.isFile()||opened.dev!==st.dev||opened.ino!==st.ino||opened.size!==st.size){observation.status="REJECTED_CHANGED_AT_OPEN";return {buffer:null,observation};}
  const buffer=Buffer.alloc(st.size+1);let total=0,n;
  while(total<buffer.length&&(n=fs.readSync(fd,buffer,total,buffer.length-total,null))>0)total+=n;
  const after=fs.fstatSync(fd);
  if(total!==st.size||after.dev!==st.dev||after.ino!==st.ino||after.size!==st.size){observation.status="REJECTED_CHANGED_DURING_READ";return {buffer:null,observation};}
  observation.status="READ_BOUNDED_EXACT";observation.read=true;observation.bytes=total;
  return {buffer:buffer.subarray(0,total),observation};
 }catch(error){observation.status="READ_FAILED";observation.error={name:String(error.name||"Error"),message:String(error.message||error).slice(0,1000)};return {buffer:null,observation};}
 finally{if(fd!==null)fs.closeSync(fd);}
}
async function runChild(){
 if(++childInvocations!==1)throw Error("Exactly one DATA auditor child");
 if(now()+c.limits.audit_wall_seconds*1000+c.limits.publication_reserve_seconds*1000>absoluteDeadline)throw Error("Insufficient bounded audit/publication time");
 const childStart=now(),wallDeadline=childStart+c.limits.audit_wall_seconds*1000;
 const env=P.childEnvironment(process.execPath,runRoot);
 const invocation={schema:"manager257-hosted-data-child-invocation-v1",argv:["/usr/bin/python3","-I",path.join(base,"launch_child.py"),process.execPath,runRoot,contractSha,registrySha],environment_keys:Object.keys(env).sort(),credential_values_in_child:false,started_unix_ms:Date.now(),limits:c.limits,inputs:{preparation:c.preparation_bound,metadata:c.inputs.actual_metadata,frames:c.expected_frames},prior_interrupted_execution:c.prior_execution,native_calls:0,original_provider_acquisitions:0};
 write("child-invocation.json",P.canonical(invocation));
 const child=spawn(invocation.argv[0],invocation.argv.slice(1),{cwd:runRoot,env,detached:true,stdio:["ignore","pipe","pipe"],shell:false});
 const streams={stdout:{parts:[],bytes:0,preserved:0,truncated:false},stderr:{parts:[],bytes:0,preserved:0,truncated:false}};
 let reason=null,maxRSS=0,maxParentRSS=0,killAt=null,closed=false,spawnError=null;
 const kill=why=>{if(!reason){reason=why;killAt=now();try{process.kill(-child.pid,"SIGKILL");}catch(e){if(e.code!=="ESRCH")throw e;}}};
 for(const name of ["stdout","stderr"])child[name].on("data",chunk=>{
  const x=streams[name];x.bytes+=chunk.length;
  const remaining=c.limits.stream_preservation_bytes_each-x.preserved;
  if(remaining>0){const part=Buffer.from(chunk).subarray(0,remaining);x.parts.push(part);x.preserved+=part.length;}
  if(x.bytes>x.preserved)x.truncated=true;
  if(x.bytes>c.limits.stream_bytes_each)kill("CHILD_"+name.toUpperCase()+"_BOUND_EXCEEDED");
 });
 let hardStopTimer;
 const terminal=new Promise(resolve=>{
  child.once("error",e=>{spawnError=safeError(e);});
  child.once("close",(code,signal)=>{closed=true;resolve({code,signal});});
  hardStopTimer=setTimeout(()=>{
   kill("CHILD_WALL_OR_CLEANUP_BOUND_EXCEEDED");
   child.stdout.destroy();child.stderr.destroy();child.unref();
   resolve({code:null,signal:null});
  },(c.limits.audit_wall_seconds+c.limits.kill_grace_seconds)*1000);
 });
 const timer=setInterval(()=>{
  try{
   maxRSS=Math.max(maxRSS,readRSS(child.pid));maxParentRSS=Math.max(maxParentRSS,process.memoryUsage().rss);
   if(maxRSS>c.limits.child_rss_bytes)kill("CHILD_RSS_BOUND_EXCEEDED");
   if(maxParentRSS>c.limits.parent_rss_bytes)kill("PARENT_RSS_BOUND_EXCEEDED");
   if(now()>=wallDeadline)kill("CHILD_WALL_BOUND_EXCEEDED");
   if(killAt!==null&&now()-killAt>c.limits.kill_grace_seconds*1000&&!closed){child.stdout.destroy();child.stderr.destroy();}
  }catch(e){kill("RESOURCE_OBSERVATION_FAILED");}
 },100);
 const end=await terminal;clearInterval(timer);clearTimeout(hardStopTimer);
 for(const name of ["stdout","stderr"])write("child."+name+".log",Buffer.concat(streams[name].parts));
 const resultPath=path.join(runRoot,"result.json");
 const readResult=readBoundedResult(fs,resultPath,c.limits.result_bytes,closed);
 const result=readResult.buffer;
 if(readResult.observation.present&&!result)reason=reason||"INVALID_OR_UNREAD_RESULT_FILE";
 const disposition=P.assessExit(end.code,end.signal,reason||spawnError||(!closed?"CHILD_CLOSE_NOT_OBSERVED":null),!!result);
 const observation={...disposition,schema:"manager257-hosted-data-child-completion-v1",...end,reason,spawn_error:spawnError,child_invocations:childInvocations,started_unix_ms:invocation.started_unix_ms,finished_unix_ms:Date.now(),elapsed_ms:now()-childStart,max_child_rss_bytes:maxRSS,max_parent_rss_bytes:maxParentRSS,process_close_observed:closed,output_streams:Object.fromEntries(Object.entries(streams).map(([k,x])=>[k,{observed_bytes:x.bytes,preserved_bytes:x.preserved,truncated:x.truncated,complete:!x.truncated}])),result_bytes:result?result.length:null,result_sha256:result?hash(result):null,result_is_semantic_completion:disposition.semantic_result_available,result_file_observation:readResult.observation,native_calls:0,provider_original_calls:0};
 write("child-completion.json",P.canonical(observation));
 return {observation,result:disposition.semantic_result_available?result:null,partialResult:result};
}
let result=null,retainedBoundedResult=null,completion=null,failure=null;
try{
 const fixed={};for(const [name,pin] of Object.entries(c.inputs))fixed[name]=await fetchText(pin);
 const manifest=JSON.parse(fixed.reader_manifest),inventory=JSON.parse(fixed.export_inventory);
 const plan=P.framePlan(manifest,inventory,c);
 const parts=[];for(const pin of c.preparation_parts)parts.push(await fetchText(pin));
 const preparation=P.preparation(parts,JSON.parse(fixed.axiom_source_delta),JSON.parse(fixed.binding_delta),c);
 for(const pin of P.unique(plan))await fetchText(pin);
 const frames=P.frames(plan,cache,fixed.export_inventory,c);
 const metadata=P.metadata(fixed.actual_metadata,c);
 P.need(P.equal(JSON.parse(fixed.cloud_invocation).actual_execution_status,"NOT_YET_INVOKED"),"Original invocation record is preserved history");
 write("preparation.json",preparation);write("metadata.json",metadata);write("frames.json",frames);
 write("immutable-input-custody.json",P.canonical({schema:"manager257-exact-hosted-data-input-custody-v1",contract_sha256:contractSha,controls_sha256:registrySha,inputs:inputPlan,decoded_input_bytes:decodedInputBytes,unique_fetched:cache.size,frame_count:149,whole_frames:c.expected_frames,whole_preparation:c.preparation_bound,all_original_frame_strings_preserved:true,whole_preparation_two_member_inverse:true,full_auditor_invocations_before_child:0,provider_original_acquisitions:0}));
 cache.clear();
 const out=await runChild();completion=out.observation;result=out.result;retainedBoundedResult=out.partialResult;
 if(!completion.semantic_result_available)failure={name:"DataChildDidNotReturn",message:completion.reason||completion.spawn_error||"Exact completion unavailable"};
}catch(error){failure=safeError(error);}
phaseDeadline=absoluteDeadline;
const publicationStarted=Date.now();
try{
 const records={};
 for(const file of ["immutable-input-custody.json","child-invocation.json","child.stdout.log","child.stderr.log","child-completion.json"]){
  const f=path.join(runRoot,file);if(fs.existsSync(f))records[file]=await publishComplete(fs.readFileSync(f),file);
 }
 if(retainedBoundedResult!==null)records["result.json"]=await publishComplete(retainedBoundedResult,"result.json");
 const execution={schema:"manager257-exact-original-hosted-data-execution-v1",status:completion&&completion.semantic_result_available?"EXACT_AUDITOR_RETURNED_ORIGINAL_RESULT":"FAILED_OR_INTERRUPTED_NO_ACCEPTANCE_CLAIM",original:c.original,actual_binding:c.actual_binding,data_workflow:{repository:process.env.GITHUB_REPOSITORY,branch:c.branch,source_commit:process.env.GITHUB_SHA,run_id:process.env.GITHUB_RUN_ID,run_attempt:1,job:process.env.GITHUB_JOB||null},contract:{bytes:contractRaw.length,sha256:contractSha,git_blob:git(contractRaw)},controls:{bytes:registryRaw.length,sha256:registrySha,git_blob:git(registryRaw)},fixed_inputs:c.inputs,whole_preparation:c.preparation_bound,whole_frames:c.expected_frames,prior_interrupted_execution:c.prior_execution,child_invocations:childInvocations,completion,failure,native_calls:0,provider_original_acquisitions:0,ref_writes:0,grant_or_claim_creation:0,accepted_modules_claimed_by_wrapper:[],accepted_endpoints_claimed_by_wrapper:[],elapsed_ms:now()-started,resource_limits:c.limits,records};
 write("execution.json",P.canonical(execution));
 records["execution.json"]=await publishComplete(P.canonical(execution),"execution.json");
 const journalRaw=P.canonical({schema:"manager257-hosted-data-complete-journal-through-result-v1",cutoff:"Every complete input request and result/stream publication, before this journal and final descriptor.",journal,calls,gets,posts,http_bytes:httpBytes,published_bytes:publishedBytes,published_count:publishedCount});
 records["http-journal.json"]=await publishComplete(journalRaw,"http-journal.json");
 const final={schema:"manager257-hosted-data-final-custody-v1",status:execution.status,original:c.original,actual_binding:c.actual_binding,records,contract:execution.contract,controls:execution.controls,semantic_result_available:!!(completion&&completion.semantic_result_available),wrapper_acceptance:false,prior_cloud_execution_cause:"UNKNOWN",limits:c.limits,publication_started_unix_ms:publicationStarted,publication_descriptor_written_last:true,raw_original_evidence_changed:false,native_calls:0,provider_original_acquisitions:0,ref_writes:0};
 const pin=await publishBlob(P.canonical(final),"FINAL_HOSTED_DATA_CUSTODY.json");
 console.log("FINAL_HOSTED_DATA_CUSTODY "+JSON.stringify(pin));
 if(failure)process.exitCode=2;
}catch(error){
 console.log("HOSTED_DATA_PUBLICATION_FAILED "+JSON.stringify({schema:"manager257-hosted-data-publication-failure-v1",status:"RESULT_CUSTODY_INCOMPLETE_NO_RETRY",error:safeError(error),confirmed_immutable_publications:confirmed,child_invocations:childInvocations,semantic_result_available:!!result,accepted_modules_claimed_by_wrapper:[],native_calls:0,provider_original_acquisitions:0,unknown_mutation_outcomes:journal.filter(x=>x.status==="PUBLICATION_RESULT_UNKNOWN_NO_RETRY")}));
 process.exitCode=3;
}
