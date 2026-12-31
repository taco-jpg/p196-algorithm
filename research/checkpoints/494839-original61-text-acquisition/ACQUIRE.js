function original61TextPlan(index){
 const primary=["originals/RESTORE_MANIFEST.json","originals/BATCH_RECEIPT.json","originals/AUTHORIZATION.json","originals/RESTORE_RECEIPT.json","originals/RUNTIME.json","originals/OFFICIAL_SDK_IMPORTS.json","originals/CUMULATIVE_CONSUMPTION.json","originals/NATIVE61_FROZEN_SUBJECTS.json","metadata/native_run.json","metadata/native_job.json","metadata/native_job_normalized.json","metadata/original_artifact.json","metadata/recovery_activation.json","EVIDENCE_EXPORT.json","ORIGINAL_RECORD_PRESENCE.json"];
 const fileMap=new Map(index.files.map(f=>[f.path,f]));
 const sourcePattern=/^originals\/source_(\d+)\/(UNINVOKED\.json|RECEIPT\.json|SOURCE_CONSUMED\.json|INSTALLED_SUPPLIER\.json|SOURCE\.lean\.txt|STDOUT\.txt|STDERR\.txt)$/;
 const selected=index.files.filter(f=>{const match=f.path.match(sourcePattern);return match&&Number(match[1])<76;}).map(f=>f.path);
 const failures=index.files.filter(f=>f.path.startsWith("originals/")&&f.path.toUpperCase().endsWith("FAILURE.JSON")).map(f=>f.path);
 const paths=[...new Set([...primary,...selected,...failures])];
 const missing=paths.filter(p=>!fileMap.has(p)),records=paths.filter(p=>fileMap.has(p)).map(p=>fileMap.get(p));
 return {schema:"P196_ORIGINAL61_BOUNDED_TEXT_PLAN_V1",paths,records,missing_required_paths:missing,total_text_bytes:records.reduce((n,f)=>n+f.bytes,0),binary_reads_required:false,whole_zip_or_accepted_source_copies_required:false};
}
function prepareOriginal61TextAcquisition(inputs,H){
 const fixed={selection:{"git_blob":"69cfb7ba883fdc4d848d1f89bcc9869a3e0c437c","bytes":739333,"sha256":"b1b0a5598ffa81ca99c5d915c709d9593c513502258679763a4e914cacb6b1f5"},manifest:{"git_blob":"1139d0917dacdc8b8351462fb1c77ddc7bed4d10","bytes":3425251,"sha256":"dfb482081acacf1a358597edeb9f560a02974b7a6c7a289d6bfb31dcba16c8c0"}};
 const expect=inputs.expected||{},needed=["manifest","publication","file_index","recovery_summary"],missing=needed.filter(k=>!expect[k]);
 if(missing.length)return {schema:"P196_ORIGINAL61_TEXT_ACQUISITION_PLAN_V1",status:"AWAITING_ROOT_EXACT_RECOVERY_PINS",missing,requests:[],source_outcomes:"UNKNOWN_76",network_calls:0};
 const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canon(a)===canon(b);
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const check=(ok,msg)=>{if(!ok)throw Error(msg);};
 const valid=x=>x&&/^[0-9a-f]{40}$/.test(x.git_blob)&&Number.isSafeInteger(x.bytes)&&x.bytes>=0&&/^[0-9a-f]{64}$/.test(x.sha256);
 for(const k of needed)check(valid(expect[k]),"Invalid Root pin "+k);
 check(eq(expect.manifest,fixed.manifest),"Executed manifest identity");
 function parsed(name,expected){const v=inputs[name];check(v&&typeof v.raw==="string"&&eq(v.identity,expected)&&eq(H.textPin(v.raw),expected),"Raw "+name+" identity");return JSON.parse(v.raw);}
 const ix=parsed("index",expect.file_index),pub=parsed("publication",expect.publication);
 check(ix.schema==="p196.evidence-file-sha-index.v1"&&Array.isArray(ix.files),"File-index schema");
 check(pub.schema==="P196_NATIVE61_IMMUTABLE_EVIDENCE_PUBLICATION_V1"&&pub.native_run===52868908296&&pub.native_job===163669065132&&pub.native_head==="b8f7a2c459c5af1d562e60a01ed7861e8e501750","Publication original scope");
 check(eq(pin(pub.complete_file_index),expect.file_index),"Publication/index join");
 check(pub.source_dispositions==="NOT_ASSESSED"&&pub.compiler_or_provider_invocations===0&&pub.git_ref_updates===0,"Copy-only publication");
 const plan=original61TextPlan(ix),paths=new Set;
 check(plan.missing_required_paths.length===0,"Missing original text records");
 check(plan.total_text_bytes<=16777216&&plan.records.every(f=>f.bytes<=8388608),"Unchanged text bounds");
 const indexMap=new Map(ix.files.map(f=>[f.path,f])),published=new Map(pub.published_files.map(f=>[f.path,f]));
 check(indexMap.size===ix.files.length&&published.size===pub.published_files.length,"Unique original paths");
 check(eq(pin(indexMap.get("originals/NATIVE61_FROZEN_SUBJECTS.json")||{}),fixed.selection),"Exact76 frozen selection");
 check(eq(pin(indexMap.get("originals/RESTORE_MANIFEST.json")||{}),fixed.manifest),"Exact executed manifest");
 const unique=new Map;
 for(const f of plan.records){
  check(typeof f.path==="string"&&!f.path.startsWith("/")&&!f.path.split("/").includes("..")&&!paths.has(f.path),"Unsafe/duplicate original path");paths.add(f.path);
  check(valid(pin(f))&&eq(pin(f),pin(published.get(f.path)||{})),"Text record must be immutably published");
  const old=unique.get(f.git_blob);if(old){check(eq(old.identity,pin(f)),"Repeated blob identity mismatch");old.paths.push(f.path);}
  else unique.set(f.git_blob,{identity:pin(f),paths:[f.path]});
 }
 return {schema:"P196_ORIGINAL61_TEXT_ACQUISITION_PLAN_V1",status:"READY_FOR_OWNER_EXACT_TEXT_BLOB_READS_ONLY",expected:expect,selection:fixed.selection,plan,requests:[...unique.values()],counts:{original_text_paths:plan.records.length,unique_text_blobs:unique.size,logical_text_bytes:plan.total_text_bytes,unique_text_bytes:[...unique.values()].reduce((n,x)=>n+x.identity.bytes,0)},max_parallel_blob_reads:4,automatic_retry:false,binary_reads:false,original_log_reads:false,source_outcomes:"UNKNOWN_76",network_calls:0};
}

function recordOriginal61TextResponse(plan,journal,requestIndex,response,H){
 if(plan.status!=="READY_FOR_OWNER_EXACT_TEXT_BLOB_READS_ONLY")throw Error("Acquisition is not ready");
 if(journal&&journal.status==="HOLD")throw Error("A prior read is held; no automatic retry");
 if(!Number.isSafeInteger(requestIndex)||requestIndex<0||requestIndex>=plan.requests.length)throw Error("Request index");
 const request=plan.requests[requestIndex],prior=journal||{status:"READING",records:[],verified_unique_bytes:0};
 if(prior.records.some(r=>r.request_index===requestIndex))throw Error("Duplicate read attempt; preserve the first record");
 const record={request_index:requestIndex,identity:request.identity,paths:request.paths};
 const raw=response?.raw;
 if(response?.isError||typeof raw!=="string"){
  const held={...record,status:"READ_FAILED_OR_UNKNOWN",error:response?.error??"No complete UTF-8 content"};
  return {journal:{...prior,status:"HOLD",records:[...prior.records,held]},files:null,original_outcomes:"UNKNOWN_76"};
 }
 const actual=H.textPin(raw),exact=request.identity;
 if(actual.git_blob!==exact.git_blob||actual.bytes!==exact.bytes||actual.sha256!==exact.sha256)
  return {journal:{...prior,status:"HOLD",records:[...prior.records,{...record,status:"IDENTITY_MISMATCH",actual}]},preserved_response:raw,files:null,original_outcomes:"UNKNOWN_76"};
 const files={};for(const path of request.paths)files[path]={raw,identity:exact};
 const records=[...prior.records,{...record,status:"EXACT_TEXT_VERIFIED"}],verified=prior.verified_unique_bytes+exact.bytes;
 if(verified>16777216)throw Error("Text memory bound");
 return {journal:{status:records.length===plan.requests.length?"ALL_TEXT_VERIFIED":"READING",records,verified_unique_bytes:verified},files,original_outcomes:"UNKNOWN_76"};
}
function assembleOriginal61Context(plan,journal,fixed,files,reviews=[]){
 if(plan.status!=="READY_FOR_OWNER_EXACT_TEXT_BLOB_READS_ONLY"||journal.status!=="ALL_TEXT_VERIFIED")throw Error("Exact text acquisition incomplete");
 if(plan.plan.paths.some(path=>!files[path]))throw Error("Original text path missing");
 for(const key of ["selection","registry","ledger","canonical60","adoption60","root_recovery_activation","index","publication","recovery_summary"])if(!fixed[key])throw Error("Fixed input missing "+key);
 return {...fixed,expected:plan.expected,files,non_audit_stdout_reviews:reviews};
}
