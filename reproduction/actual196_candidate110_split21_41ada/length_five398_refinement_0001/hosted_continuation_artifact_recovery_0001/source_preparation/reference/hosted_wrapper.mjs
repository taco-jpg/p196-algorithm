// INERT reviewed-source proposal. No acquisition, helper or search ran during preparation.
// Future entry: node hosted_wrapper.mjs. An exact Root freeze hash must be installed in the workflow.
import fs from "node:fs";
import path from "node:path";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {TextDecoder} from "node:util";
import {spawnSync} from "node:child_process";

const PACKAGE=path.dirname(fileURLToPath(import.meta.url));
const REPOSITORY="taco-jpg/p196-algorithm";
const PREFIX="reproduction/actual196_candidate110_split21_41ada/length_five398_refinement_0001/hosted_continuation_adapter_0001/stdout_integration_0001";
const WORKSPACE="/home/runner/work/p196-algorithm/p196-algorithm";
const STAGE="/tmp/p196_length_five398_hosted_0001";
const INTEGRATION_PIN={"bytes":12526,"sha256":"598a4fd651adc4b9fc66d1a42892649138112fbb5c38f2eea77ab84fee2b9926","git_blob":"9d9e249075c8857c3107e69630af0f9ea1f199b7"};
const DRIVER_PIN={"bytes":23358,"sha256":"69a59decc3029abaf978cf9abcea07bcb066878d8c0a7f0fb87fbdec50a1894a","git_blob":"a0c6009272a14ed9055b2db18afbfe24dfc1b21b"};
const PRODUCER_PIN={"bytes":8384,"sha256":"c93470195a7c60fa78a752c96e7e9523c87159fe509a7be7573cbf2d5f1cd1fd","git_blob":"5f72e902bef96396f8c93a16e060fe211b7351e4"};
const DECODER_PIN={"bytes":15611,"sha256":"d07e50ec404d07ca78b6745167d40ad62088970c1919e071f84cbb5d9677b2b8","git_blob":"bdd4f4a854f8f49a343e07928462c8c8252b3165"};
const H40=/^[0-9a-f]{40}$/,H64=/^[0-9a-f]{64}$/;
const UTF8=new TextDecoder("utf-8",{fatal:true});
const json=x=>JSON.stringify(x)+"\n";
let integration=null,freeze=null,manifest=null,child=null,stageCreated=false,searchDriverInvocations=0;
const network=[],saved=[],observed={repository:null,source_commit:null,run_id:null,job_id:null,attempt:null};
function need(ok,why){if(!ok)throw Error(why);}
function identity(bytes){const b=Buffer.isBuffer(bytes)?bytes:Buffer.from(bytes,"utf8");return {
 bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
 git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};}
function same(a,b){return a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
function eq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;
 const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&eq(a[k],b[k]));}
function validPin(d,cap){return d&&Number.isSafeInteger(d.bytes)&&d.bytes>0&&d.bytes<=cap&&H40.test(d.git_blob)&&H64.test(d.sha256);}
function utf8(b){const s=UTF8.decode(b);need(Buffer.from(s,"utf8").equals(b),"UTF8 roundtrip");return s;}
function relative(s){need(typeof s==="string"&&!path.isAbsolute(s)&&s.split("/").every(x=>/^[A-Za-z0-9_.-]+$/.test(x)&&x!=="."&&x!==".."),"Relative owned path");return s;}
function regular(root,name,cap){
 const full=path.join(root,relative(name));let here=root;
 for(const component of name.split("/")){here=path.join(here,component);const st=fs.lstatSync(here);need(!st.isSymbolicLink(),"No symlink");}
 const fd=fs.openSync(full,fs.constants.O_RDONLY|fs.constants.O_NOFOLLOW);
 try{const st=fs.fstatSync(fd);need(st.isFile()&&st.size>0&&st.size<=cap,"Bounded regular file");
  const b=fs.readFileSync(fd);need(b.length===st.size,"Stable file size");return b;}finally{fs.closeSync(fd);}
}
function exact(root,d,cap){need(validPin(d,cap),"Exact bounded descriptor");const b=regular(root,d.path,cap);need(same(identity(b),d),"Raw file identity");return b;}
function mkdir(p){fs.mkdirSync(p,{mode:0o700});sync(path.dirname(p));}
function sync(p){const fd=fs.openSync(p,fs.constants.O_RDONLY);try{fs.fsyncSync(fd);}finally{fs.closeSync(fd);}}
function write(root,name,raw,cap){
 const b=Buffer.isBuffer(raw)?raw:Buffer.from(raw,"utf8");need(b.length>0&&b.length<=cap,"Save bound: "+name);
 const p=path.join(root,relative(name));const fd=fs.openSync(p,fs.constants.O_WRONLY|fs.constants.O_CREAT|fs.constants.O_EXCL|fs.constants.O_NOFOLLOW,0o600);
 try{fs.writeFileSync(fd,b);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}sync(path.dirname(p));
 const pin=identity(b);need(same(identity(regular(root,name,cap)),pin),"Saved-byte readback");saved.push({root,path:name,...pin});return {path:name,...pin};
}
function writeJSON(root,name,obj,cap){return write(root,name,json(obj),cap);}
function currentFile(name,cap){return JSON.parse(utf8(regular(PACKAGE,name,cap)));}
async function getOnce(suffix,cap,name){
 need(/^\/(?:actions\/runs\/[0-9]+(?:\/attempts\/1\/jobs\?per_page=100)?|git\/commits\/[a-f0-9]{40}|git\/blobs\/[a-f0-9]{40})$/.test(suffix),"Fixed read-only GitHub endpoint");
 const entry={path:suffix,status:"DISPATCHED_ONCE_NO_RETRY"};network.push(entry);
 let response;
 try{response=await fetch("https://api.github.com/repos/"+REPOSITORY+suffix,{
  method:"GET",redirect:"error",signal:AbortSignal.timeout(60000),
  headers:{"Authorization":"Bearer "+process.env.GITHUB_TOKEN,"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"}});
 }catch{throw Error("One provider metadata/blob read failed; no retry");}
 entry.http_status=response.status;
 const chunks=[];let bytes=0;const reader=response.body?.getReader();need(reader,"Provider body stream");
 try{for(;;){const {done,value}=await reader.read();if(done)break;bytes+=value.length;
  if(bytes>cap){await reader.cancel();throw Error("Provider response exceeded frozen cap");}chunks.push(Buffer.from(value));}}
 finally{reader.releaseLock();}
 const raw=Buffer.concat(chunks);const receipt=write(STAGE,"http/"+name,raw,cap);
 entry.raw_response=receipt;entry.status="RAW_RESPONSE_SAVED_BEFORE_JSON";
 need(response.ok,"Provider returned non-success; no retry");
 return {raw:uf(raw),pin:identity(raw),value:JSON.parse(uf(raw))};
}
function uf(b){return utf8(b);}
const blobCache=new Map();
async function getBlob(d,name,cap){
 need(validPin(d,cap),"Fixed Git blob descriptor");
 let v=blobCache.get(d.git_blob);
 if(!v){const response=await getOnce("/git/blobs/"+d.git_blob,Math.ceil(d.bytes*1.5)+1048576,name);
  const x=response.value;need(x.sha===d.git_blob&&x.size===d.bytes&&x.encoding==="base64"&&typeof x.content==="string","Exact Git blob response");
  const clean=x.content.replace(/\n/g,"");need(/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(clean),"Canonical blob base64");
  const bytes=Buffer.from(clean,"base64");need(bytes.toString("base64")===clean&&same(identity(bytes),d),"Git blob raw identity");
  v={bytes,response_pin:response.pin};blobCache.set(d.git_blob,v);
 }
 need(same(identity(v.bytes),d),"Repeated descriptor identity");return v.bytes;
}
async function evidence(d,label,cap){
 need(d&&H40.test(d.commit||"")&&typeof d.repository_path==="string","Immutable evidence locator");relative(d.repository_path);
 const b=await getBlob(d,label+".response.json",cap);
 write(STAGE,"evidence/"+label+".raw",b,cap);
 return JSON.parse(utf8(b));
}
function cleanChildEnv(admissionSHA){
 const out={LF398_ADMISSION_SHA256:admissionSHA};
 for(const k of ["PATH","LANG","LC_ALL","TZ","GITHUB_REPOSITORY","GITHUB_EVENT_NAME","GITHUB_RUN_ATTEMPT","GITHUB_REF","GITHUB_WORKFLOW_REF","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_JOB"])
  if(typeof process.env[k]==="string")out[k]=process.env[k];
 return out;
}
function safeError(error){return String(error?.message||error).replace(/[\r\n]/g," ").slice(0,480);}
function requiredRecordFields(record,fields,label){for(const [k,v] of Object.entries(fields))need(eq(record[k],v),label+"."+k);}
async function main(){
 need(PACKAGE===path.join(WORKSPACE,PREFIX)&&fs.realpathSync(PACKAGE)===PACKAGE,"Exact package checkout");
 need(process.env.GITHUB_WORKSPACE===WORKSPACE&&process.env.GITHUB_REPOSITORY===REPOSITORY,"Exact workspace/repository");
 need(!fs.existsSync(STAGE),"Fresh stage; no automatic replay");
 mkdir(STAGE);stageCreated=true;for(const name of ["wrapper","bundle","http","evidence"])mkdir(path.join(STAGE,name));
 mkdir(path.join(STAGE,"bundle/transports"));
 need(!fs.existsSync(path.join(PACKAGE,"execution_evidence")),"Fresh execution evidence");mkdir(path.join(PACKAGE,"execution_evidence"));
 need(Number(process.versions.node.split(".")[0])>=20,"Preinstalled Node >=20 required; no installation");
 need(typeof process.env.GITHUB_TOKEN==="string"&&process.env.GITHUB_TOKEN.length>0,"Read-only provider token required");
 integration=JSON.parse(utf8(exact(PACKAGE,{path:"integration_contract.json",...INTEGRATION_PIN},1048576)));
 need(integration.schema==="p196.lengthfive398.hosted_stdout_integration.v1"&&integration.package===PREFIX&&integration.stage===STAGE,"Integration contract");
 const frozenRaw=regular(PACKAGE,"activation/Root_hosted_freeze.json",131072);
 need(H64.test(process.env.LF398_FREEZE_SHA256||"")&&identity(frozenRaw).sha256===process.env.LF398_FREEZE_SHA256,"Workflow-anchored Root freeze");
 freeze=JSON.parse(utf8(frozenRaw));
 write(STAGE,"wrapper/Root_hosted_freeze.json",frozenRaw,131072);
 need(freeze.schema==="p196.lengthfive398.root_hosted_freeze.v1"&&freeze.status==="ROOT_AUTHORIZED_DISTINCT_HOSTED_CONTINUATION"&&
  freeze.execution_authorized===true&&freeze.source_package===PREFIX&&H40.test(freeze.source_packet_commit||""),"Actual Root freeze required");
 need(/^research\/41ada-length-five398-[a-z0-9-]+$/.test(freeze.branch||"")&&
  /^\.github\/workflows\/[a-z0-9-]+\.yml$/.test(freeze.workflow_path||"")&&
  freeze.workflow_name==="P196 LengthFive398 hosted continuation"&&freeze.job_name==="continuation","Exact future workflow names");
 need(freeze.latest_baseline_confirmed===true&&freeze.v8_owner_paused===true&&freeze.exclusive_continuation_owner==="THIS_HOSTED_SCOPE"&&
  freeze.old_scopes_reopened===false&&freeze.legacy_9_10_outcomes==="UNKNOWN_RETIRED"&&freeze.possible_unknown_legacy_overlap===true&&
  freeze.always_preserve_complete_output_directory===true&&freeze.remote_custody_before_later_scope===true,"Root ownership and closed ledger");
 need(process.env.GITHUB_EVENT_NAME==="push"&&process.env.GITHUB_RUN_ATTEMPT==="1"&&
  process.env.GITHUB_REF==="refs/heads/"+freeze.branch&&process.env.GITHUB_WORKFLOW_REF===REPOSITORY+"/"+freeze.workflow_path+"@refs/heads/"+freeze.branch&&
  process.env.GITHUB_WORKFLOW===freeze.workflow_name&&process.env.GITHUB_JOB===freeze.job_name&&
  H40.test(process.env.GITHUB_SHA||"")&&/^[1-9][0-9]{0,18}$/.test(process.env.GITHUB_RUN_ID||""),"One first-attempt current push");
 manifest=JSON.parse(utf8(exact(PACKAGE,freeze.source_manifest,2097152)));
 need(manifest.schema==="p196.lengthfive398.integration_source_manifest.v1"&&manifest.prefix===PREFIX&&
  manifest.source_only===true&&Array.isArray(manifest.rows)&&new Set(manifest.rows.map(r=>r.path)).size===manifest.rows.length,"Exact source manifest");
 const sourceChecks=[];
 for(const row of manifest.rows){const bytes=exact(PACKAGE,row,8388608);sourceChecks.push({path:row.path,...identity(bytes)});}
 const manifestMap=new Map(manifest.rows.map(r=>[r.path,r]));
 need(same(manifestMap.get("node_driver.mjs"),DRIVER_PIN)&&same(manifestMap.get("integration_contract.json"),INTEGRATION_PIN)&&
  same(manifestMap.get("print_owned_diagnostics.py"),PRODUCER_PIN)&&same(manifestMap.get("decode_owned_diagnostics.js"),DECODER_PIN)&&
  same(manifestMap.get("hosted_wrapper.mjs"),identity(regular(PACKAGE,"hosted_wrapper.mjs",1048576))),"Current executable source bindings");
 writeJSON(STAGE,"wrapper/source_identity_receipt.json",{schema:"p196.lengthfive398.runtime_source_identity.v1",
  manifest:freeze.source_manifest,rows:sourceChecks,source_packet_commit:freeze.source_packet_commit,source_calls:0},131072);
 // Entire provider responses are held before their JSON fields are interpreted.
 const run=await getOnce("/actions/runs/"+process.env.GITHUB_RUN_ID,131072,"provider_run.json");
 const jobs=await getOnce("/actions/runs/"+process.env.GITHUB_RUN_ID+"/attempts/1/jobs?per_page=100",131072,"provider_attempt_jobs.json");
 const commit=await getOnce("/git/commits/"+process.env.GITHUB_SHA,131072,"provider_source_commit.json");
 writeJSON(STAGE,"wrapper/provider_metadata_bundle.json",{schema:"p196.lengthfive398.provider_metadata_raw_bundle.v1",
  run:{raw:run.raw,identity:run.pin},jobs:{raw:jobs.raw,identity:jobs.pin},commit:{raw:commit.raw,identity:commit.pin}},524288);
 const R=run.value,J=jobs.value,C=commit.value;
 need(String(R.id)===process.env.GITHUB_RUN_ID&&R.head_sha===process.env.GITHUB_SHA&&R.head_branch===freeze.branch&&R.run_attempt===1&&
  R.event==="push"&&R.repository?.full_name===REPOSITORY&&R.path===freeze.workflow_path&&R.status==="in_progress","Actual provider run");
 need(Array.isArray(J.jobs)&&J.total_count===J.jobs.length&&J.jobs.length===1,"Complete single-job attempt inventory");
 const job=J.jobs[0];
 need(Number.isSafeInteger(job.id)&&job.id>0&&String(job.run_id)===process.env.GITHUB_RUN_ID&&job.head_sha===process.env.GITHUB_SHA&&
  job.run_attempt===1&&job.name===freeze.job_name&&job.status==="in_progress","Current provider job");
 need(C.sha===process.env.GITHUB_SHA&&Array.isArray(C.parents)&&C.parents.length===1&&C.parents[0].sha===freeze.source_packet_commit&&H40.test(C.tree?.sha||""),"Actual source has exact sole source-packet parent");
 Object.assign(observed,{repository:REPOSITORY,source_commit:C.sha,source_tree:C.tree.sha,source_parent:C.parents[0].sha,
  run_id:R.id,job_id:job.id,job_name:job.name,attempt:1,event:"push",branch:freeze.branch,workflow_path:freeze.workflow_path,
  provider_run_status:R.status,provider_job_status:job.status,terminal_outcome:"NOT_YET_OBSERVED"});
 writeJSON(PACKAGE,"execution_evidence/context.json",{schema:"p196.lengthfive398.hosted_provider_context.v1",actual:observed,
  Root_freeze:identity(frozenRaw),source_manifest:freeze.source_manifest,driver_invocations:0,automatic_retry:false},32768);
 const review=await evidence(freeze.source_review,"source_review",262144);
 requiredRecordFields(review,{status:integration.required_source_review_status,reviewed_commit:freeze.source_packet_commit,driver_sha256:DRIVER_PIN.sha256,
  wrapper_sha256:identity(regular(PACKAGE,"hosted_wrapper.mjs",1048576)).sha256,
  producer_sha256:PRODUCER_PIN.sha256,decoder_sha256:DECODER_PIN.sha256,
  integration_contract_sha256:INTEGRATION_PIN.sha256,source_manifest_sha256:freeze.source_manifest.sha256},"Source review");
 const reservation=await evidence(freeze.Root_reservation,"Root_reservation",131072);
 const disposition=await evidence(freeze.governing_disposition,"Root_disposition",131072);
 const baselineRaw=await getBlob(freeze.baseline_plan,"baseline_plan.response.json",131072);
 const baseline=JSON.parse(utf8(baselineRaw));
 need(baseline.schema==="p196.lengthfive398.hosted_ordered_baseline.v1"&&Array.isArray(baseline.ordered)&&baseline.ordered.length>=11&&
  baseline.ordered.length<=128&&baseline.final_batch===baseline.ordered.length&&H40.test(baseline.source_commit||"")&&H40.test(baseline.source_tree||""),"Latest ordered baseline");
 need(H40.test(freeze.baseline_plan.commit||"")&&typeof freeze.baseline_plan.repository_path==="string"&&
  freeze.latest_baseline_commit===baseline.source_commit&&freeze.baseline_batch===baseline.final_batch&&
  same(freeze.baseline_full_identity,baseline.final_full_identity),"Final Root freeze binds actual latest baseline");
 relative(freeze.baseline_plan.repository_path);
 requiredRecordFields(reservation,{schema:"p196.lengthfive398.hosted_root_reservation.v1",status:"RESERVED_NOT_INVOKED",
  scope_id:freeze.scope_id,source_packet_commit:freeze.source_packet_commit,source_manifest:freeze.source_manifest,
  source_review:freeze.source_review,branch:freeze.branch,workflow_path:freeze.workflow_path,
  latest_baseline_commit:baseline.source_commit,baseline_plan:freeze.baseline_plan,baseline_batch:baseline.final_batch,
  baseline_full_identity:baseline.final_full_identity,reservations:freeze.reservations,
  known_completed_attempt_ids:freeze.known_completed_attempt_ids,retired_attempt_ids:freeze.retired_attempt_ids,
  runtime6_step4_reconciliation:freeze.runtime6_step4_reconciliation,v8_owner_paused:true,exclusive_continuation_owner:"THIS_HOSTED_SCOPE",
  execution_authorized:true,old_scopes_reopened:false},"Root reservation");
 requiredRecordFields(disposition,{schema:"p196.lengthfive398.hosted_disposition.v1",status:"ROOT_AUTHORIZED_DISTINCT_HOSTED_CONTINUATION",
  scope_id:freeze.scope_id,old_scopes_reopened:false,possible_unknown_legacy_overlap:true,legacy_9_10_outcomes:"UNKNOWN_RETIRED",
  runtime6_step4_reconciliation:freeze.runtime6_step4_reconciliation,latest_baseline_commit:baseline.source_commit,
  baseline_full_identity:baseline.final_full_identity,v8_owner_paused:true,exclusive_continuation_owner:"THIS_HOSTED_SCOPE"},"Root disposition");
 need(freeze.runtime6_step4_reconciliation&&!("Root_disposition_commit" in freeze.runtime6_step4_reconciliation),"No disposition self-embedded commit");
 const runtimeBaseline=structuredClone(baseline),locatorRows=[];let transportTotal=0;
 for(let i=0;i<baseline.ordered.length;i++){
  const row=baseline.ordered[i],d=row.transport;
  need(row.batch===i+1&&H40.test(row.commit||"")&&typeof row.attempt==="string"&&
   d&&typeof d.repository_path==="string"&&H40.test(d.commit||"")&&validPin(d,67108864),"Ordered immutable transport locator");
  relative(d.repository_path);transportTotal+=d.bytes;need(transportTotal<=268435456,"Baseline raw total cap");
  const raw=await getBlob(d,"baseline_transport_"+String(i+1).padStart(4,"0")+".response.json",67108864);
  const local="transports/row_"+String(i+1).padStart(4,"0")+".json";
  write(STAGE,"bundle/"+local,raw,67108864);runtimeBaseline.ordered[i].transport={...d,path:local};
  locatorRows.push({batch:row.batch,attempt:row.attempt,commit:row.commit,transport:{repository:REPOSITORY,
   commit:d.commit,repository_path:d.repository_path,...identity(raw)},base_full_identity:row.base_full_identity,full_identity:row.full_identity});
 }
 const runtimeBaselineRaw=json(runtimeBaseline),runtimeBaselinePin=write(STAGE,"bundle/ordered_baseline.json",runtimeBaselineRaw,131072);
 writeJSON(STAGE,"wrapper/baseline_locators.json",{schema:"p196.lengthfive398.baseline_locator_custody.v1",
  original_plan:{locator:freeze.baseline_plan,raw:utf8(baselineRaw)},runtime_plan:{identity:runtimeBaselinePin,raw:runtimeBaselineRaw},
  ordered:locatorRows,total_transport_bytes:transportTotal,payload_retransmitted:false,
  reconstruction_requires_existing_immutable_transports:true,full_identities_are_not_raw_Git_custody:true},524288);
 const admission={schema:"p196.lengthfive398.hosted_root_admission.v1",status:"ROOT_AUTHORIZED_DISTINCT_HOSTED_CONTINUATION",
  execution_authorized:true,contract:integration.original_adapter.contract,integration_contract:INTEGRATION_PIN,driver:DRIVER_PIN,
  source_review_commit:freeze.source_review.commit,source_review_status:integration.required_source_review_status,
  Root_reservation_commit:freeze.Root_reservation.commit,governing_disposition_commit:freeze.governing_disposition.commit,
  latest_baseline_confirmed:true,latest_baseline_commit:baseline.source_commit,baseline_batch:baseline.final_batch,
  baseline_full_identity:baseline.final_full_identity,baseline_plan:{...runtimeBaselinePin,path:"ordered_baseline.json"},
  v8_owner_paused:true,exclusive_continuation_owner:"THIS_HOSTED_SCOPE",old_scopes_reopened:false,
  possible_unknown_legacy_overlap:true,legacy_9_10_outcomes:"UNKNOWN_RETIRED",always_preserve_complete_output_directory:true,
  remote_custody_before_later_scope:true,scope_id:freeze.scope_id,branch:freeze.branch,workflow_path:freeze.workflow_path,
  reservations:freeze.reservations,known_completed_attempt_ids:freeze.known_completed_attempt_ids,retired_attempt_ids:freeze.retired_attempt_ids,
  runtime6_step4_reconciliation:{...freeze.runtime6_step4_reconciliation,Root_disposition_commit:freeze.governing_disposition.commit},provider_actual:observed,
  provider_metadata_bundle:identity(regular(STAGE,"wrapper/provider_metadata_bundle.json",524288)),
  Root_freeze:identity(frozenRaw),source_packet_commit:freeze.source_packet_commit,source_manifest:freeze.source_manifest};
 const admissionPin=writeJSON(STAGE,"bundle/admission.json",admission,131072);
 writeJSON(STAGE,"wrapper/driver_invocation_started.json",{schema:"p196.lengthfive398.driver_invocation_started.v1",actual:observed,
  admission:admissionPin,driver:DRIVER_PIN,invocations_reserved:1,automatic_retry:false,wall_timeout_ms:5400000},16384);
 const stdout=fs.openSync(path.join(STAGE,"wrapper/driver.stdout.log"),"wx",0o600),
  stderr=fs.openSync(path.join(STAGE,"wrapper/driver.stderr.log"),"wx",0o600);
 try{
  searchDriverInvocations=1;
  child=spawnSync(process.execPath,[path.join(PACKAGE,"node_driver.mjs"),path.join(STAGE,"bundle"),path.join(STAGE,"driver")],
   {cwd:STAGE,env:cleanChildEnv(admissionPin.sha256),stdio:["ignore",stdout,stderr],timeout:5400000,killSignal:"SIGKILL"});
 }finally{fs.fsyncSync(stdout);fs.fsyncSync(stderr);fs.closeSync(stdout);fs.closeSync(stderr);sync(path.join(STAGE,"wrapper"));}
 writeJSON(STAGE,"wrapper/driver_return.json",{schema:"p196.lengthfive398.driver_return.v1",
  status:child.status,signal:child.signal,error_code:child.error?.code||null,invocations:searchDriverInvocations,automatic_retry:false},16384);
 need(!child.error&&child.status===0,"Driver stopped, timed out, or failed; held output must be reconciled");
 buildReconstruction(true,null);
}
function optionalJSON(root,name,cap){try{return JSON.parse(utf8(regular(root,name,cap)));}catch(e){if(e.code==="ENOENT")return null;throw e;}}
function buildReconstruction(success,reason){
 const destination=path.join(STAGE,"wrapper/reconstruction_manifest.json");if(fs.existsSync(destination))return;
 const driverRoot=path.join(STAGE,"driver"),records=[],missing=[],batches=[];
 let complete=success,budget=null,compact=null,total=0;
 try{
  budget=optionalJSON(driverRoot,"stdout/diagnostic_budget.json",65536);
  compact=optionalJSON(driverRoot,"compact_manifest.json",65536);
  if(!budget||!compact)complete=false;
  if(budget){need(budget.schema==="p196.lengthfive398.stdout_budget.v1"&&budget.maximum_total_bytes===16777216&&
   budget.metadata_reserved_bytes===2097152&&Array.isArray(budget.batches)&&budget.batches.length<=8,"Saved diagnostic allocation");
   if(budget.status!=="COMPLETE_NEW_OUTPUTS_WITH_BASELINE_GIT_LOCATORS")complete=false;
   let previous=freeze?.baseline_full_identity||null;
   for(const [i,row] of budget.batches.entries()){
    need(row.ordinal===i+1,"Sequential diagnostic batches");const tag=String(i+1).padStart(2,"0");
    const descriptorBytes=regular(driverRoot,"stdout/batch_"+tag+"_descriptor.json",524288),
     descriptorPin=identity(descriptorBytes),d=JSON.parse(utf8(descriptorBytes));
    need(same(descriptorPin,row.descriptor)&&d.ordinal===i+1&&d.attempt===freeze.reservations[i].attempt_id&&
     d.logical_batch===freeze.reservations[i].logical_batch,"Exact batch descriptor");
    need(same(d.base_full_identity,previous),"Ordered diagnostic predecessor");
    need(Array.isArray(d.transport_parts)&&d.transport_parts.length>=1&&d.transport_parts.length<=2,"Bounded transport parts");
    let offset=0;const parts=[];
    for(const [j,p] of d.transport_parts.entries()){
     need(p.path==="stdout/batch_"+tag+"_transport_part_"+String(j+1).padStart(2,"0")+".raw"&&p.offset===offset,"Exact ordered part path/offset");
     const b=exact(driverRoot,p,4194304);offset+=b.length;parts.push(b);
    }
    const joined=Buffer.concat(parts);need(same(identity(joined),d.transport_identity)&&joined.length<=8388608,"Lossless append byte concatenation");
    // Only hash the already-saved raw outputs here. Do not invoke a transport, restorer or search helper.
    for(const key of ["append_delta_identity","full_checkpoint_identity","complete_output_identity"]){
     const original=exact(driverRoot,d[key],268435456);need(same(identity(original),d[key]),"Saved original reconstruction identity");
    }
    need(same(identity(d.summary_raw),d.summary_identity)&&same(identity(d.checkpoint_raw),d.checkpoint_identity),"Exact summary/checkpoint bytes");
    need(same(identity(exact(driverRoot,d.summary_identity,2097152)),d.summary_identity)&&
     same(identity(exact(driverRoot,d.checkpoint_identity,2097152)),d.checkpoint_identity),"Original summary/checkpoint custody");
    const checkpoint=JSON.parse(d.checkpoint_raw);
    need(checkpoint.exact_append_roundtrip===true&&checkpoint.search_calls_this_attempt===1&&
     checkpoint.attempt===d.attempt&&same(checkpoint.full_identity,d.full_checkpoint_identity)&&
     d.full_identity_is_not_raw_Git_custody===true,"Current checkpoint binding, no new semantic acceptance");
    previous=d.full_checkpoint_identity;
    batches.push({ordinal:d.ordinal,attempt:d.attempt,logical_batch:d.logical_batch,descriptor:descriptorPin,
     transport:d.transport_identity,full_checkpoint:d.full_checkpoint_identity,complete_output:d.complete_output_identity,
     reconstruction:"Pinned existing baseline + exact append parts + unchanged transport/restorer; complete output uses exact saved summary.",
     helper_invocations_by_wrapper:0});
   }
   need(budget.search_calls===batches.length&&compact?.search_calls===batches.length&&
    compact?.completed?.length===batches.length,"All entered successful batches represented");
  }
  for(const role of integration.roles){
   if(role.role==="reconstruction_manifest"||role.role==="wrapper_failure")continue;
   try{
    const root=role.path.startsWith(PACKAGE+"/")?PACKAGE:STAGE,name=role.path.slice(root.length+1);
    const b=regular(root,name,role.cap);total+=b.length;records.push({role:role.role,...identity(b)});
   }catch(error){if(error.code==="ENOENT")missing.push(role.role);else throw error;}
  }
  need(total+131072+16384<=16777216,"Global diagnostic raw cap including completion/error reservation");
 }catch(error){complete=false;reason=reason||safeError(error);}
 writeJSON(STAGE,"wrapper/reconstruction_manifest.json",{schema:"p196.lengthfive398.stdout_reconstruction_manifest.v1",
  status:complete?"COMPLETE_NEW_BATCH_TRANSPORT_CUSTODY_WITH_EXISTING_GIT_BASELINE":"INCOMPLETE_DIAGNOSTIC_CUSTODY",
  reason:complete?null:reason||"Driver or reconstruction gate did not complete",actual:observed,
  source_manifest:freeze?.source_manifest||null,baseline_commit:freeze?.latest_baseline_commit||null,
  baseline_transport_payloads_exported:false,baseline_locator_role:"baseline_locators",batches,available_role_identities:records,
  absent_roles:missing,maximum_raw_stdout_bytes:16777216,complete_output_directory_selected_for_always_artifact_upload:true,
  complete_output_bytes_available_for_every_entered_batch:complete,remote_artifact_custody:"UNOBSERVED_UNTIL_PROVIDER_CONFIRMATION",
  raw_full_Git_custody_claimed:false,transport_helper_calls:0,search_calls_by_wrapper:0,driver_invocations:searchDriverInvocations,
  new_Lean_result:false,proof_acceptance:false,Root_must_confirm_complete_provider_original_and_remote_artifact:true,
  later_scope_requires_custody_reconciliation:true},131072);
 if(!complete&&success)throw Error("INCOMPLETE_DIAGNOSTIC_CUSTODY; no further search or automatic resume");
}
try{await main();}
catch(error){
 const reason=safeError(error);
 if(stageCreated){
  try{buildReconstruction(false,reason);}catch{}
  const failure={schema:"p196.lengthfive398.hosted_wrapper_failure.v1",status:"STOPPED_NO_AUTOMATIC_RETRY",
   reason,actual:observed,driver_invocations:searchDriverInvocations,
   entered_attempts_must_be_retired:true,old_legacy_9_10:"UNKNOWN_RETIRED",
   runtime6_step4:"REQUIRES_EXPLICIT_ROOT_RECONCILIATION",output_preservation_required:true,
   diagnostic_completeness:"NOT_INFERRED_FROM_PRESENCE",new_Lean_result:false,proof_acceptance:false};
  try{writeJSON(PACKAGE,"execution_evidence/failure.json",failure,16384);}catch{}
  try{writeJSON(STAGE,"wrapper/failure_fallback.json",failure,16384);}catch{}
 }
 process.stderr.write("Hosted wrapper stopped. Preserve the complete stage and inspect bounded custody records.\n");
 process.exitCode=1;
}finally{
 if(stageCreated){
  try{writeJSON(STAGE,"wrapper/network_receipt.json",{schema:"p196.lengthfive398.read_only_network_receipt.v1",
   requests:network,automatic_retries:0,write_calls:0,original_log_requests:0,artifact_requests:0,credentials_recorded:false},262144);}catch{}
 }
}
