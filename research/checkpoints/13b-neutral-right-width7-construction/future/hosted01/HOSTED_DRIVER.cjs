"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const REPO="taco-jpg/p196-algorithm",API="https://api.github.com/repos/"+REPO;
const NS="p196_right7_prescribed_near_nine01",MAX_BLOB=524288,MAX_GIT_BODY=8388608;
const sha=x=>crypto.createHash("sha256").update(x).digest("hex");
const gitBlob=x=>crypto.createHash("sha1").update(Buffer.from("blob "+x.length+"\0")).update(x).digest("hex");
const canon=x=>JSON.stringify(x)+"\n";
const assert=(p,m)=>{if(!p)throw Error(m);};
const clone=x=>x===undefined?undefined:JSON.parse(JSON.stringify(x));
let out=null,writeSequence=0,apiSequence=0,lastPost=0,networkStopped=false,queryEntered=false;
let plan=null,claimRef=null;
function syncDir(p){const fd=fs.openSync(p,"r");try{fs.fsyncSync(fd);}finally{fs.closeSync(fd);}}
function saveNew(p,raw){
 fs.mkdirSync(path.dirname(p),{recursive:true,mode:0o700});
 const fd=fs.openSync(p,"wx",0o600);try{fs.writeFileSync(fd,raw);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
 syncDir(path.dirname(p));
}
function replaceOwned(p,raw){
 const temp=p+".tmp."+process.pid+"."+(++writeSequence);saveNew(temp,raw);fs.renameSync(temp,p);syncDir(path.dirname(p));
}
function appendEvent(file,x){
 const fd=fs.openSync(path.join(out,file),"a",0o600);
 try{fs.writeFileSync(fd,canon(x));fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
}
function event(status,fields={}){appendEvent("HOST_EVENTS.jsonl",{status,utc:new Date().toISOString(),...fields});}
async function gh(method,route,body,allowMissing=false){
 assert(!networkStopped,"Network stopped after an observed HTTP403/429");
 assert(route.startsWith("/")&&!route.includes("..")&&!route.includes("://"),"Repository API route only");
 if(method!=="GET"){assert(method==="POST","Only create-only Git mutations");const d=1100-(Date.now()-lastPost);if(d>0)await new Promise(r=>setTimeout(r,d));lastPost=Date.now();}
 const seq=++apiSequence;
 event("GIT_REQUEST_ENTERING",{sequence:seq,method,route,body_sha256:body===undefined?null:sha(JSON.stringify(body)),automatic_retry:false});
 let response;
 try{response=await fetch(API+route,{method,redirect:"error",headers:{Authorization:"Bearer "+process.env.GITHUB_TOKEN,Accept:"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-right7-once"},body:body===undefined?undefined:JSON.stringify(body),signal:AbortSignal.timeout(120000)});}
 catch(error){event("GIT_REQUEST_OUTCOME_UNKNOWN",{sequence:seq,method,route,error_type:error.name,automatic_retry:false});throw error;}
 if(response.status===403||response.status===429)networkStopped=true;
 if(response.status===404&&allowMissing){await response.arrayBuffer();event("GIT_GET_ABSENT",{sequence:seq,route});return null;}
 if(!response.ok){event("GIT_REQUEST_REJECTED",{sequence:seq,method,route,http_status:response.status,automatic_retry:false});throw Error("Git "+method+" HTTP"+response.status);}
 const reader=response.body.getReader(),chunks=[];let size=0;
 for(;;){const item=await reader.read();if(item.done)break;size+=item.value.length;assert(size<=MAX_GIT_BODY,"Bounded Git response");chunks.push(Buffer.from(item.value));}
 const raw=Buffer.concat(chunks),result=JSON.parse(raw.toString("utf8"));
 event("GIT_RESPONSE_COLLECTED",{sequence:seq,method,route,http_status:response.status,bytes:raw.length,sha256:sha(raw)});
 return result;
}
async function blobRead(oid,bytes,digest){
 assert(/^[a-f0-9]{40}$/.test(oid)&&Number.isInteger(bytes)&&bytes>=0&&bytes<=MAX_GIT_BODY,"Bounded immutable blob");
 const obj=await gh("GET","/git/blobs/"+oid),raw=Buffer.from(obj.content.replace(/\s/g,""),"base64");
 assert(obj.sha===oid&&obj.size===bytes&&obj.encoding==="base64"&&raw.length===bytes&&gitBlob(raw)===oid&&sha(raw)===digest,"Exact immutable blob bytes");
 return raw;
}
async function recordRead(ref){
 assert(ref&&ref.repository===REPO&&/^[a-f0-9]{40}$/.test(ref.commit)&&/^[a-f0-9]{64}$/.test(ref.sha256)&&
  Number.isInteger(ref.bytes)&&ref.bytes>0&&ref.bytes<=MAX_GIT_BODY,"Immutable record reference");
 assert(typeof ref.path==="string"&&ref.path.startsWith("research/")&&!ref.path.split("/").includes(".."),"Research record path");
 const encoded=ref.path.split("/").map(encodeURIComponent).join("/");
 const obj=await gh("GET","/contents/"+encoded+"?ref="+ref.commit);
 assert(obj.type==="file"&&obj.encoding==="base64"&&obj.size===ref.bytes,"Exact content record metadata");
 const raw=Buffer.from(obj.content.replace(/\s/g,""),"base64");
 assert(raw.length===ref.bytes&&gitBlob(raw)===obj.sha&&sha(raw)===ref.sha256,"Exact content record bytes");
 return raw;
}
async function blobWrite(raw){
 assert(Buffer.isBuffer(raw)&&raw.length<=MAX_BLOB,"Bounded immutable output part");
 const oid=gitBlob(raw),digest=sha(raw),old=await gh("GET","/git/blobs/"+oid,undefined,true);
 if(old!==null){const got=Buffer.from(old.content.replace(/\s/g,""),"base64");assert(old.sha===oid&&old.size===raw.length&&gitBlob(got)===oid&&got.equals(raw),"Existing blob exact");return {git_blob_sha1:oid,bytes:raw.length,sha256:digest,reused:true};}
 const made=await gh("POST","/git/blobs",{content:raw.toString("base64"),encoding:"base64"});
 assert(made.sha===oid,"Created blob identity exact");
 await blobRead(oid,raw.length,digest);
 return {git_blob_sha1:oid,bytes:raw.length,sha256:digest,reused:false};
}
async function fileParts(name,raw){
 const parts=[];for(let offset=0,index=0;offset<raw.length||index===0;offset+=MAX_BLOB,index++){
  const part=await blobWrite(raw.subarray(offset,Math.min(raw.length,offset+MAX_BLOB)));
  parts.push({index,offset,...part});if(raw.length===0)break;
 }return {name,bytes:raw.length,sha256:sha(raw),parts};
}
async function createRecordRef(refName,recordName,raw,parent){
 assert((await gh("GET","/git/ref/heads/"+refName,undefined,true))===null,"Permanent block reference already exists; never repeat");
 const descriptor=await fileParts(recordName,raw);assert(descriptor.parts.length===1,"Single bounded permanent claim");
 const tree=await gh("POST","/git/trees",{tree:[{path:recordName,mode:"100644",type:"blob",sha:descriptor.parts[0].git_blob_sha1}]});
 const commit=await gh("POST","/git/commits",{message:"Preserve once-only RIGHT7 physical block claim",tree:tree.sha,parents:[parent]});
 await gh("POST","/git/refs",{ref:"refs/heads/"+refName,sha:commit.sha});
 const actual=await gh("GET","/git/ref/heads/"+refName);
 assert(actual.object.sha===commit.sha,"Permanent claim reference exact readback");
 const check=await recordRead({repository:REPO,commit:commit.sha,path:recordName,sha256:descriptor.sha256,bytes:descriptor.bytes});
 assert(check.equals(raw),"Permanent claim raw record exact");
 return {ref:"refs/heads/"+refName,commit:commit.sha,path:recordName,sha256:descriptor.sha256,bytes:descriptor.bytes};
}
function localSource(ref){
 assert(ref&&typeof ref.path==="string"&&!path.isAbsolute(ref.path)&&!ref.path.split("/").includes(".."),"Pinned source path");
 const raw=fs.readFileSync(path.resolve(process.cwd(),ref.path));
 assert(raw.length===ref.bytes&&sha(raw)===ref.sha256,"Pinned local source exact");
 return raw;
}
function journalPath(key){
 assert(typeof key==="string"&&key.startsWith(NS+"_")&&/^[a-zA-Z0-9_]+$/.test(key),"Isolated RIGHT7 key");
 return path.join(out,"journal",sha(key)+".json");
}
function loadValue(key){
 const p=journalPath(key);if(!fs.existsSync(p))return undefined;
 const raw=fs.readFileSync(p),obj=JSON.parse(raw.toString("utf8"));
 assert(obj.key===key&&obj.value_sha256===sha(canon(obj.value)),"Exact isolated journal envelope");
 return clone(obj.value);
}
function storeValue(key,value){
 const p=journalPath(key),data=clone(value),raw=canon({schema:"p196-right7-hosted-value-v1",key,value_sha256:sha(canon(data)),value:data});
 replaceOwned(p,raw);
 appendEvent("JOURNAL_WRITES.jsonl",{sequence:writeSequence,key,bytes:Buffer.byteLength(raw),sha256:sha(raw)});
}
async function publishFiles(names){
 const descriptors=[];
 for(const name of names)descriptors.push(await fileParts(name,fs.readFileSync(path.join(out,name))));
 const manifest={schema:"p196-right7-hosted-original-result-manifest-v1",status:"COMPLETE_ORIGINAL_BLOCK_RESULT_PRESERVED",run_id:Number(process.env.GITHUB_RUN_ID),source_head:process.env.GITHUB_SHA,
  block:plan.a+"_"+plan.b,input_sha256:plan.query_input.sha256,query_sha256:plan.query_source.sha256,permanent_claim:claimRef,files:descriptors,query_function_invocations:1,automatic_retry:false,P196_verdict:"UNRESOLVED"};
 const raw=Buffer.from(canon(manifest));saveNew(path.join(out,"MANIFEST.json"),raw);const md=await fileParts("MANIFEST.json",raw);
 const entries=[];for(const item of [...descriptors,md])for(const p of item.parts)entries.push({path:"research/checkpoints/13b-neutral-right-width7-construction/actual/run"+process.env.GITHUB_RUN_ID+"/"+item.name+(item.parts.length>1?".part"+String(p.index).padStart(4,"0"):""),mode:"100644",type:"blob",sha:p.git_blob_sha1});
 const tree=await gh("POST","/git/trees",{tree:entries});
 const commit=await gh("POST","/git/commits",{message:"Preserve original RIGHT7 block result without a replay",tree:tree.sha,parents:[process.env.GITHUB_SHA,claimRef.commit]});
 const refName="p196-right7-near-nine01-result-"+plan.a+"-"+plan.b;
 assert((await gh("GET","/git/ref/heads/"+refName,undefined,true))===null,"Original result reference must be absent");
 await gh("POST","/git/refs",{ref:"refs/heads/"+refName,sha:commit.sha});
 const actual=await gh("GET","/git/ref/heads/"+refName);assert(actual.object.sha===commit.sha,"Original result reference exact");
 const manifestPath="research/checkpoints/13b-neutral-right-width7-construction/actual/run"+process.env.GITHUB_RUN_ID+"/MANIFEST.json";
 const check=await recordRead({repository:REPO,commit:commit.sha,path:manifestPath,sha256:sha(raw),bytes:raw.length});
 assert(check.equals(raw),"Published complete original manifest exact readback");
 const receipt={schema:"p196-right7-hosted-publication-receipt-v1",status:"EXACT_ORIGINAL_RESULT_PUBLISHED",commit:commit.sha,ref:"refs/heads/"+refName,manifest_path:manifestPath,manifest_sha256:sha(raw),manifest_bytes:raw.length,run_id:Number(process.env.GITHUB_RUN_ID),query_function_invocations:1};
 saveNew(path.join(out,"PUBLICATION_RECEIPT.json"),canon(receipt));process.stdout.write(canon(receipt));
}
async function main(){
 assert(process.argv.length===4&&/^[a-f0-9]{64}$/.test(process.argv[3]),"Pinned hosted plan arguments");
 const rawPlan=fs.readFileSync(process.argv[2]);assert(sha(rawPlan)===process.argv[3],"Exact hosted plan");
 plan=JSON.parse(rawPlan.toString("utf8"));
 assert(plan.schema==="p196-right7-hosted-once-plan-v1"&&plan.status==="FROZEN_REVIEWED_HOSTED_ONCE"&&plan.maximum_query_blocks===1,"Reviewed single block only");
 assert(process.version==="v24.24.0"&&process.env.GITHUB_REPOSITORY===REPO&&process.env.GITHUB_EVENT_NAME==="push"&&process.env.GITHUB_RUN_ATTEMPT==="1"&&process.env.GITHUB_REF==="refs/heads/"+plan.branch,"Exact first hosted branch/runtime");
 const push=JSON.parse(fs.readFileSync(process.env.GITHUB_EVENT_PATH,"utf8"));
 assert(push.created===true&&push.deleted===false&&push.after===process.env.GITHUB_SHA,"First source-branch creation event");
 assert(sha(fs.readFileSync(__filename))===plan.driver_sha256,"Exact reviewed host driver");
 assert(process.env.GITHUB_TOKEN&&/^\d+$/.test(process.env.GITHUB_RUN_ID),"Repository token and actual run");
 const leading=[9,8,10],index=3*leading.indexOf(plan.a)+leading.indexOf(plan.b);
 assert(leading.includes(plan.a)&&leading.includes(plan.b)&&index===plan.block_index,"Frozen ordered block");
 out=path.join(process.env.RUNNER_TEMP,"p196_right7_block_"+process.env.GITHUB_RUN_ID);
 assert(!fs.existsSync(out),"Fresh owned output directory");fs.mkdirSync(out,{mode:0o700});fs.mkdirSync(path.join(out,"journal"),{mode:0o700});syncDir(path.dirname(out));
 saveNew(path.join(out,"HOSTED_PLAN.json"),rawPlan);
 saveNew(path.join(out,"ENTRY.json"),canon({status:"ENTERED_ONCE_NO_AUTOMATIC_RETRY",run_id:Number(process.env.GITHUB_RUN_ID),source_head:process.env.GITHUB_SHA,node:process.version,block:plan.a+"_"+plan.b,plan_sha256:process.argv[3]}));
 const refs={input:plan.query_input,source:plan.query_source,frames:plan.frames,carry:plan.carry_projection,executor:plan.executor_source};
 const data={};for(const [k,ref]of Object.entries(refs)){data[k]=localSource(ref);saveNew(path.join(out,"SOURCE_"+k+".txt"),data[k]);}
 for(const key of ["root_source_review","hosted_independent_review","accepted_parent_proof"]){
  const raw=await recordRead(plan[key]);saveNew(path.join(out,key+".json"),raw);
 }
 const peer=JSON.parse(fs.readFileSync(path.join(out,"hosted_independent_review.json"),"utf8"));
 assert(peer.status==="PASS_HOSTED_RIGHT7_ONCE_SOURCE"&&peer.hosted_driver_sha256===plan.driver_sha256&&peer.query_source_sha256===plan.query_source.sha256&&peer.executor_source_sha256===plan.executor_source.sha256,"Independent concrete host peer binds all executable sources");
 const parentProof=JSON.parse(fs.readFileSync(path.join(out,"accepted_parent_proof.json"),"utf8"));
 assert(parentProof.status===plan.accepted_parent_status,"Original accepted Lean proof status exact");
 assert(plan.rootcheck_acceptance.proof_sha256===plan.accepted_parent_proof.sha256,"Parent qualification bound to exact proof");
 storeValue(NS+"_input",JSON.parse(data.input));storeValue(NS+"_query_source",data.source.toString("utf8"));storeValue(NS+"_frames76",JSON.parse(data.frames));storeValue(NS+"_carry_projection_text",data.carry.toString("utf8"));storeValue(NS+"_rootcheck_acceptance",plan.rootcheck_acceptance);
 if(index>0){
  assert(plan.previous_result&&plan.previous_result_record,"Exact predecessor references required");
  const recRaw=await recordRead(plan.previous_result_record),rec=JSON.parse(recRaw.toString("utf8"));
  const previousParts=plan.previous_result;let bytes=0;const buffers=[];
  for(const part of previousParts.parts){assert(part.index===buffers.length&&part.offset===bytes,"Contiguous prior original result");const raw=await blobRead(part.git_blob_sha1,part.bytes,part.sha256);buffers.push(raw);bytes+=raw.length;}
  const raw=Buffer.concat(buffers);assert(raw.length===previousParts.bytes&&sha(raw)===previousParts.sha256,"Complete original predecessor result");
  const previous=JSON.parse(raw.toString("utf8")),j=index-1,pk=NS+"_"+leading[Math.floor(j/3)]+"_"+leading[j%3];
  assert(rec.actual_result_sha256===sha(canon(previous)),"Original previous result binds its external record");
  storeValue(pk+"_result",previous);storeValue(pk+"_external_result",rec);
  storeValue(pk+"_external_result_readback",{status:"EXACT_IMMUTABLE_RESULT_READ_BACK",record_json_sha256:sha(canon(rec)),immutable_external_ref:rec.immutable_external_ref,source_sha256:plan.query_source.sha256,input_sha256:plan.query_input.sha256,block:leading[Math.floor(j/3)]+"_"+leading[j%3],actual_result_sha256:sha(canon(previous))});
 }
 const block=plan.a+"_"+plan.b,base=NS+"_"+block,refName="p196-right7-near-nine01-attempt-"+plan.a+"-"+plan.b;
 const claim={status:"CLAIMED_NEVER_AUTO_RETRY",block,block_index:index,input_sha256:plan.query_input.sha256,source_sha256:plan.query_source.sha256,
  immutable_external_ref:"refs/heads/"+refName,run_id:Number(process.env.GITHUB_RUN_ID),source_head:process.env.GITHUB_SHA,driver_sha256:plan.driver_sha256,plan_sha256:process.argv[3],parent_proof_sha256:plan.accepted_parent_proof.sha256};
 claimRef=await createRecordRef(refName,"research/checkpoints/13b-neutral-right-width7-construction/claims/block_"+block+".json",Buffer.from(canon(claim)),process.env.GITHUB_SHA);
 saveNew(path.join(out,"PERMANENT_CLAIM.json"),canon(claimRef));
 storeValue(base+"_external_claim",claim);storeValue(base+"_external_claim_readback",{status:"EXACT_IMMUTABLE_CLAIM_READ_BACK",claim_json_sha256:sha(canon(claim)),immutable_external_ref:claim.immutable_external_ref,block,block_index:index,commit:claimRef.commit});
 const execute=Function('"use strict";return ('+data.executor.toString("utf8")+');')();
 assert(typeof execute==="function","Reviewed executor declaration");
 saveNew(path.join(out,"PHYSICAL_ENTRY.json"),canon({status:"QUERY_WRAPPER_ENTERING_ONCE",source_head:process.env.GITHUB_SHA,block,claim:claimRef,utc:new Date().toISOString()}));
 queryEntered=true;
 const got=execute(loadValue,storeValue,sha,plan.a,plan.b);
 saveNew(path.join(out,"ORIGINAL_RESULT.json"),canon(got.result));saveNew(path.join(out,"EXECUTOR_RECEIPT.json"),canon(got.receipt));
 saveNew(path.join(out,"ORIGINAL_ATTEMPT.json"),canon(loadValue(base+"_attempt")));saveNew(path.join(out,"EXECUTOR_ATTEMPT.json"),canon(loadValue(base+"_executor_attempt")));
 const resultRecord={status:"ORIGINAL_RESULT_COLLECTED_PENDING_EXTERNAL_READBACK",block,block_index:index,input_sha256:plan.query_input.sha256,source_sha256:plan.query_source.sha256,
  all_forms_complete:got.result.all_forms_complete,found:got.result.found,actual_result_sha256:sha(canon(got.result)),intended_result_ref:"refs/heads/p196-right7-near-nine01-result-"+plan.a+"-"+plan.b};
 saveNew(path.join(out,"RESULT_REFERENCE_DRAFT.json"),canon(resultRecord));
 await publishFiles(["HOSTED_PLAN.json","ENTRY.json","PERMANENT_CLAIM.json","PHYSICAL_ENTRY.json","ORIGINAL_RESULT.json","EXECUTOR_RECEIPT.json","ORIGINAL_ATTEMPT.json","EXECUTOR_ATTEMPT.json","RESULT_REFERENCE_DRAFT.json","JOURNAL_WRITES.jsonl"]);
}
main().catch(error=>{
 const failure={schema:"p196-right7-hosted-failure-v1",status:"FAILED_OR_UNKNOWN_NO_REQUERY",query_wrapper_entered:queryEntered,run_id:process.env.GITHUB_RUN_ID||null,source_head:process.env.GITHUB_SHA||null,claim:claimRef,error_type:error.name,error:String(error.message),automatic_retry:false};
 if(out){try{saveNew(path.join(out,"FAILURE.json"),canon(failure));}catch{}}
 process.stderr.write(canon(failure));process.exitCode=1;
});
