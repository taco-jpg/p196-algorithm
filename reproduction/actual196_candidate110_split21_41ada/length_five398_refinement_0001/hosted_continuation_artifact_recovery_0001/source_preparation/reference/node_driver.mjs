// INERT source proposal. Preparation invoked no search or helper.
// Reviewed hosted usage: node node_driver.mjs <admission-bundle> <fresh-output-directory>
// The wrapper must independently anchor LF398_ADMISSION_SHA256 and preserve outputs on every exit.
import fs from "node:fs";
import path from "node:path";
import vm from "node:vm";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {TextDecoder} from "node:util";

const CONTRACT_PIN={"bytes":5509,"sha256":"cb67e0e934f0ab75b66851aa1517470a23cb77ec061a835335b6adcf8e869938","git_blob":"c4df38559e8561d0a13931b4c86912b642794fc6"};
const INTEGRATION_PIN={"bytes":12526,"sha256":"598a4fd651adc4b9fc66d1a42892649138112fbb5c38f2eea77ab84fee2b9926","git_blob":"9d9e249075c8857c3107e69630af0f9ea1f199b7"};
const PACKAGE=path.dirname(fileURLToPath(import.meta.url));
const UTF8=new TextDecoder("utf-8",{fatal:true});
const H40=/^[a-f0-9]{40}$/, H64=/^[a-f0-9]{64}$/;
const STATE="sparse-length-five398-tuple-Horn-frontier-v1";
let outputRoot=null, totalWritten=0, currentAttempt=null, searchCalls=0;
let contract=null, limits=null, admitted=null, completed=[];
let integration=null,diagnosticUsed=2097152,diagnosticStop=null,diagnosticIncomplete=false,diagnosticBudgetAttempted=false;
const diagnosticBatches=[];
function saveDiagnosticBudget(){
 if(!outputRoot||diagnosticBudgetAttempted)return;
 diagnosticBudgetAttempted=true;
 save("stdout/diagnostic_budget.json",json({schema:"p196.lengthfive398.stdout_budget.v1",
  status:diagnosticIncomplete?"INCOMPLETE_DIAGNOSTIC_CUSTODY":"COMPLETE_NEW_OUTPUTS_WITH_BASELINE_GIT_LOCATORS",
  metadata_reserved_bytes:2097152,total_reserved_or_saved_bytes:diagnosticUsed,maximum_total_bytes:16777216,
  next_batch_reservation_bytes:8912896,stop_reason:diagnosticStop,entered_attempt:currentAttempt,search_calls:searchCalls,
  batches:diagnosticBatches,baseline_payload_retransmitted:false,artifact_preservation_required:true}),65536);
}
function need(ok,message){if(!ok)throw Error(message);}
function pin(raw){
 const b=Buffer.isBuffer(raw)?raw:Buffer.from(raw,"utf8");
 return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),
  git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};
}
function same(a,b){return a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
function boundedPin(p,cap){return p&&Number.isSafeInteger(p.bytes)&&p.bytes>0&&p.bytes<=cap&&H64.test(p.sha256)&&H40.test(p.git_blob);}
function text(b){const s=UTF8.decode(b);need(Buffer.from(s,"utf8").equals(b),"Exact UTF-8 roundtrip");return s;}
function realDir(p){
 const x=path.resolve(p),st=fs.lstatSync(x);
 need(st.isDirectory()&&!st.isSymbolicLink()&&fs.realpathSync(x)===x,"Real directory required");return x;
}
function sourceFile(root,name,cap){
 need(typeof name==="string"&&!path.isAbsolute(name),"Relative source path");
 const parts=name.split("/");
 need(parts.every(x=>/^[A-Za-z0-9_.-]+$/.test(x)&&x!=="."&&x!==".."),"Unsafe source path");
 let p=root;
 for(let i=0;i<parts.length;i++){
  p=path.join(p,parts[i]);const st=fs.lstatSync(p);
  need(!st.isSymbolicLink()&&(i===parts.length-1?st.isFile():st.isDirectory()),"Regular file and directories only");
 }
 const fd=fs.openSync(p,fs.constants.O_RDONLY|fs.constants.O_NOFOLLOW);
 try{
  const st=fs.fstatSync(fd);need(st.isFile()&&st.size>0&&st.size<=cap,"Input size bound");
  const b=fs.readFileSync(fd);need(b.length===st.size&&b.length<=cap,"Input changed or exceeded bound");return b;
 }finally{fs.closeSync(fd);}
}
function exactFile(root,d,cap){
 need(boundedPin(d,cap),"Complete bounded input descriptor");
 const b=sourceFile(root,d.path,cap);need(same(pin(b),d),"Raw identity mismatch: "+d.path);return b;
}
function exactJSON(root,d,cap){return JSON.parse(text(exactFile(root,d,cap)));}
function syncDir(p){const fd=fs.openSync(p,fs.constants.O_RDONLY);try{fs.fsyncSync(fd);}finally{fs.closeSync(fd);}}
function newDir(p){fs.mkdirSync(p,{mode:0o700});syncDir(path.dirname(p));}
function json(x){return JSON.stringify(x)+"\n";}
function save(name,raw,cap){
 const b=Buffer.from(raw,"utf8");
 need(b.length<=cap&&totalWritten+b.length<=limits.max_output_total_bytes,"Output size bound");
 const p=path.join(outputRoot,name);
 const fd=fs.openSync(p,fs.constants.O_WRONLY|fs.constants.O_CREAT|fs.constants.O_EXCL|fs.constants.O_NOFOLLOW,0o600);
 try{fs.writeFileSync(fd,b);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
 syncDir(path.dirname(p));totalWritten+=b.length;
 const identity=pin(b);need(same(pin(sourceFile(outputRoot,name,cap)),identity),"Local custody readback mismatch");
 return {path:name,...identity};
}
function saveJSON(name,x){return save(name,json(x),limits.max_control_bytes);}

function main(){
 need(process.argv.length===4,"Admission bundle and fresh output directory required");
 contract=exactJSON(PACKAGE,{path:"adapter_contract.json",...CONTRACT_PIN},2097152);limits=contract.limits;
 need(contract.schema==="p196.lengthfive398.hosted_continuation_adapter.v1","Contract schema");
 integration=exactJSON(PACKAGE,{path:"integration_contract.json",...INTEGRATION_PIN},2097152);
 need(integration.schema==="p196.lengthfive398.hosted_stdout_integration.v1"&&integration.maximum_file_bytes===4194304&&
  integration.maximum_total_bytes===16777216&&integration.metadata_reservation_bytes===2097152&&
  integration.per_batch_diagnostic_reservation_bytes===8912896,"Fixed stdout allocation");
 const bundle=realDir(process.argv[2]),admissionBytes=sourceFile(bundle,"admission.json",limits.max_control_bytes);
 need(H64.test(process.env.LF398_ADMISSION_SHA256||"")&&
  pin(admissionBytes).sha256===process.env.LF398_ADMISSION_SHA256,"Externally anchored Root admission hash");
 const a=JSON.parse(text(admissionBytes));admitted=a;
 need(admissionBytes.length<=131072&&same(a.integration_contract,INTEGRATION_PIN),"Current bounded integration admission");
 need(a.schema==="p196.lengthfive398.hosted_root_admission.v1"&&
  a.status==="ROOT_AUTHORIZED_DISTINCT_HOSTED_CONTINUATION"&&a.execution_authorized===true,"Inert or unauthorized admission");
 need(same(a.contract,CONTRACT_PIN)&&same(a.driver,pin(sourceFile(PACKAGE,"node_driver.mjs",1048576))),"Reviewed adapter identities");
 need(H40.test(a.source_review_commit||"")&&H40.test(a.Root_reservation_commit||"")&&
  H40.test(a.governing_disposition_commit||"")&&
  a.source_review_status==="PASS_LENGTH_FIVE398_HOSTED_CONTINUATION_INTEGRATION_SOURCE","New review, disposition and reservation");
 need(a.latest_baseline_confirmed===true&&a.v8_owner_paused===true&&
  a.exclusive_continuation_owner==="THIS_HOSTED_SCOPE"&&a.old_scopes_reopened===false&&
  a.possible_unknown_legacy_overlap===true&&a.legacy_9_10_outcomes==="UNKNOWN_RETIRED"&&
  a.always_preserve_complete_output_directory===true&&a.remote_custody_before_later_scope===true,
  "Exclusive owner and current custody disposition");
 need(/^length_five398_hosted_[a-z0-9_]{1,80}$/.test(a.scope_id||""),"Distinct hosted namespace");
 need(/^research\/41ada-length-five398-[a-z0-9-]+$/.test(a.branch||"")&&
  /^\.github\/workflows\/[a-z0-9-]+\.yml$/.test(a.workflow_path||""),"New branch and workflow");
 need(process.env.GITHUB_REPOSITORY===contract.repository&&process.env.GITHUB_EVENT_NAME==="push"&&
  process.env.GITHUB_RUN_ATTEMPT==="1"&&process.env.GITHUB_REF==="refs/heads/"+a.branch&&
  process.env.GITHUB_WORKFLOW_REF===contract.repository+"/"+a.workflow_path+"@refs/heads/"+a.branch&&
  H40.test(process.env.GITHUB_SHA||"")&&/^[1-9][0-9]{0,18}$/.test(process.env.GITHUB_RUN_ID||""),
  "One current first-attempt push only; no workflow rerun");
 need(a.provider_actual&&a.provider_actual.source_commit===process.env.GITHUB_SHA&&String(a.provider_actual.run_id)===process.env.GITHUB_RUN_ID&&
  a.provider_actual.attempt===1&&a.provider_actual.event==="push"&&a.provider_actual.branch===a.branch&&
  Number.isSafeInteger(a.provider_actual.job_id)&&a.provider_actual.job_id>0&&a.provider_actual.job_name===process.env.GITHUB_JOB,
  "Wrapper-bound actual provider tuple");
 const reservations=a.reservations,done=a.known_completed_attempt_ids,retired=a.retired_attempt_ids;
 need(Array.isArray(reservations)&&reservations.length>=1&&reservations.length<=limits.max_batches&&
  Array.isArray(done)&&Array.isArray(retired)&&[...done,...retired].every(x=>typeof x==="string")&&
  new Set(done).size===done.length&&new Set(retired).size===retired.length&&
  retired.every(x=>!done.includes(x))&&contract.retired_unknown_attempts.every(x=>retired.includes(x)),
  "Exact closed-attempt ledger");
 const plan=exactJSON(bundle,a.baseline_plan,limits.max_control_bytes);
 need(plan.schema==="p196.lengthfive398.hosted_ordered_baseline.v1"&&
  H40.test(plan.source_commit||"")&&H40.test(plan.source_tree||"")&&
  Array.isArray(plan.ordered)&&plan.ordered.length>=contract.minimum_baseline_batch&&
  plan.ordered.length<=limits.max_baseline_rows&&plan.final_batch===plan.ordered.length&&
  same(plan.final_full_identity,a.baseline_full_identity)&&plan.source_commit===a.latest_baseline_commit&&
  plan.final_batch===a.baseline_batch,"Latest exact ordered baseline");
 const anchor=contract.completed_anchor,row9=plan.ordered[anchor.batch-1];
 need(row9.batch===anchor.batch&&row9.attempt===anchor.attempt&&row9.commit===anchor.commit&&
  same(row9.full_identity,anchor.full_identity)&&same(row9.transport,anchor.transport),
  "Known completed runtime6 step1 must be included, never rerun");
 const anchor11=integration.known_completed_anchor,r11=plan.ordered[anchor11.batch-1],u=integration.newer_unresolved_attempt;
 need(r11&&r11.batch===11&&r11.attempt===anchor11.attempt&&r11.commit===anchor11.commit&&
  same(r11.full_identity,anchor11.full_identity)&&same(r11.transport,anchor11.transport),"Completed runtime6 step3 anchor");
 const disposition=a.runtime6_step4_reconciliation;
 need(disposition&&disposition.attempt===u.attempt&&disposition.reservation_commit===u.reservation_commit&&
  H40.test(disposition.Root_disposition_commit||"")&&
  ((disposition.status==="RETIRED_UNKNOWN_DISTINCT_OVERLAP_AUTHORIZED"&&retired.includes(u.attempt))||
   (disposition.status==="RECONCILED_COMPLETED_FROM_IMMUTABLE_CUSTODY"&&done.includes(u.attempt)&&
    plan.ordered[11]?.attempt===u.attempt&&plan.ordered[11]?.commit===disposition.completed_commit)),
  "Invoked runtime6 step4 requires genuine Root reconciliation; no uninvoked assumption");
 need(new Set(reservations.map(r=>r.attempt_id)).size===reservations.length&&
  reservations.every((r,i)=>r.attempt_id===a.scope_id+"_batch_"+String(i+1).padStart(4,"0")&&
   r.logical_batch===plan.final_batch+i+1&&!done.includes(r.attempt_id)&&!retired.includes(r.attempt_id)),
  "Distinct sequential new attempt reservations");
 const wanted=path.resolve(process.argv[3]),parent=realDir(path.dirname(wanted));
 need(path.dirname(wanted)===parent&&!fs.existsSync(wanted)&&wanted!==PACKAGE&&
  !wanted.startsWith(PACKAGE+path.sep)&&wanted!==bundle&&!wanted.startsWith(bundle+path.sep),
  "Fresh independent output directory");
 newDir(wanted);outputRoot=wanted;newDir(path.join(outputRoot,"stdout"));
 const observed={repository:process.env.GITHUB_REPOSITORY,source_commit:process.env.GITHUB_SHA,
  run_id:process.env.GITHUB_RUN_ID,attempt:1,event:"push",branch:a.branch,
  job_name:process.env.GITHUB_JOB||null,provider_numeric_job_id:a.provider_actual.job_id};
 saveJSON("scope_entered.json",{schema:"p196.lengthfive398.hosted_scope_entered.v1",scope:a.scope_id,
  Root_reservation:a.Root_reservation_commit,observed,admission:pin(admissionBytes),
  status:"ENTERED_NO_AUTOMATIC_RETRY",old_attempts_9_10:"UNKNOWN_RETIRED"});
 save("admission.json",text(admissionBytes),limits.max_control_bytes);
 save("baseline_plan.json",text(exactFile(bundle,a.baseline_plan,limits.max_control_bytes)),limits.max_control_bytes);
 const manifest=exactJSON(PACKAGE,contract.input_manifest,limits.max_control_bytes);
 need(manifest.schema==="p196.lengthfive398.search_input_manifest.v1"&&manifest.input_count===7&&
  manifest.inputs.length===7&&new Set(manifest.inputs.map(r=>r.store_key)).size===7&&
  contract.input_keys.length===7&&contract.input_keys.every(k=>manifest.inputs.some(r=>r.store_key===k)),
  "Exactly seven named frozen raw inputs");
 const exactInputs=Object.create(null);
 for(const d of manifest.inputs)exactInputs[d.store_key]=exactJSON(PACKAGE,d,limits.max_input_bytes);
 const source=Object.fromEntries(Object.entries(contract.helpers).map(([name,d])=>
  [name,text(exactFile(PACKAGE,d,1048576))]));
 // The VM is a binding boundary, not a claimed security sandbox.
 // These are the exact four verified helper bodies, with no algorithm edits.
 const ctx=vm.createContext({exactInputs},{codeGeneration:{strings:false,wasm:false}});
 const evaluate=code=>new vm.Script(code,{filename:"pinned-lengthfive-helper"}).runInContext(ctx,{timeout:limits.restore_or_pack_timeout_ms});
 evaluate("globalThis.slots=("+source["tuple_slots.js"]+")(5990310891379200);\n"+
  "globalThis.codec=("+source["transport.js"]+")(slots);\n"+
  "globalThis.restore=("+source["restore_delta.js"]+");\n"+
  "globalThis.search=("+source["search_candidate.js"]+");");

 let previousRaw=null,previousPin=null,transportBytes=0;const seen=new Set();
 for(let i=0;i<plan.ordered.length;i++){
  const r=plan.ordered[i];
  need(r.batch===i+1&&typeof r.attempt==="string"&&!seen.has(r.attempt)&&
   done.includes(r.attempt)&&!retired.includes(r.attempt)&&H40.test(r.commit||"")&&
   boundedPin(r.full_identity,limits.max_full_state_bytes)&&
   r.transport.kind===(i===0?"initial_state":"append_delta")&&
   (i===0?r.base_full_identity===null:same(r.base_full_identity,previousPin)),
   "Ordered baseline chain/closed-attempt mismatch");
  seen.add(r.attempt);
  const b=exactFile(bundle,r.transport,limits.max_one_transport_bytes);
  transportBytes+=b.length;need(transportBytes<=limits.max_baseline_transport_bytes,"Baseline transport total bound");
  ctx.transportRaw=text(b);
  const decoded=evaluate("codec.unpackLengthFive398Checkpoint(transportRaw)");
  need(JSON.parse(decoded).schema===(i===0?STATE:"sparse-length-five398-tuple-Horn-append-checkpoint-v1"),
   "Initial/append kind mismatch");
  if(i===0)previousRaw=decoded;
  else{ctx.previousRaw=previousRaw;ctx.deltaRaw=decoded;previousRaw=evaluate("restore(previousRaw,deltaRaw)");}
  previousPin=pin(previousRaw);need(same(previousPin,r.full_identity),"Reconstructed whole checkpoint identity");
 }
 need(plan.ordered.at(-1).commit===plan.source_commit&&same(previousPin,plan.final_full_identity),"Final baseline binding");
 ctx.state=JSON.parse(previousRaw);
 need(json(ctx.state)===previousRaw&&ctx.state.schema===STATE&&ctx.state.states===5990310891379200&&
  ctx.state.slotEncoding==="state,centerSlot"&&ctx.state.slotCountDecimal==="65893419805171200"&&
  ctx.state.status==="RUNNING"&&ctx.state.batches===plan.final_batch,"Exact RUNNING predecessor only");
 save("baseline_full.json",previousRaw,limits.max_full_state_bytes);
 saveJSON("baseline_restored.json",{schema:"p196.lengthfive398.hosted_baseline_restored.v1",
  full_identity:previousPin,ordered_transports:plan.ordered.length,transport_bytes:transportBytes,
  source_commit:plan.source_commit,search_calls:0,
  prior_full_git_field:"COMPUTED_IDENTITY_NOT_A_CLAIM_OF_RAW_GIT_RESIDENCE"});
 const call=new vm.Script("globalThis.result=search(exactInputs.freshseed_literal_data,"+
  "exactInputs.uniform_residue_parity_refinement,exactInputs.uniform_two_step_refinement_result,"+
  "exactInputs.third_preimage_minimization_result,exactInputs.uniform_bad_closure_candidate.uniform_bad_mode_projection,"+
  "[60,63,3,0],state,{maxActions:75000,maxNewNodes:15000},exactInputs.lengthFiveConstruction.accepted,"+
  "exactInputs.positiveTrieConstruction,exactInputs.lengthFiveConstruction,slots);",
  {filename:"one-unchanged-search-call"});
 for(const r of reservations){
  if(diagnosticUsed+8912896>16777216){diagnosticStop="NO_SPACE_FOR_NEXT_FULL_DIAGNOSTIC_RESERVATION";break;}
  currentAttempt=r.attempt_id;
  const dir="batches/"+currentAttempt;
  if(!fs.existsSync(path.join(outputRoot,"batches")))newDir(path.join(outputRoot,"batches"));
  newDir(path.join(outputRoot,dir));const basePin=previousPin;
  saveJSON(dir+"/entered.json",{attempt:currentAttempt,logical_batch:r.logical_batch,
   base_full_identity:basePin,scope:a.scope_id,Root_reservation:a.Root_reservation_commit,
   status:"ENTERED_ONCE_RETIRED_IF_INTERRUPTED",budget:{maxActions:75000,maxNewNodes:15000}});
  // Interruption from this marker onward retires the attempt, even without returned output.
  searchCalls++;call.runInContext(ctx,{timeout:limits.search_call_timeout_ms});
  // Complete output, full checkpoint and append transport precede every status-dependent branch.
  const outputPin=save(dir+"/complete_output.json",json(ctx.result),limits.max_complete_output_bytes);
  const fullRaw=json(ctx.result.state),deltaRaw=json(ctx.result.delta);
  const fullPin=save(dir+"/full_checkpoint.json",fullRaw,limits.max_full_state_bytes);
  const deltaPin=save(dir+"/append_delta.json",deltaRaw,limits.max_append_bytes);
  ctx.deltaRaw=deltaRaw;const transportRaw=evaluate("codec.packLengthFive398Checkpoint(deltaRaw)");
  const transportPin=save(dir+"/append_transport.json",transportRaw,limits.max_one_transport_bytes);
  saveJSON(dir+"/raw_custody.json",{attempt:currentAttempt,logical_batch:r.logical_batch,
   base_full_identity:basePin,complete_output:outputPin,full_checkpoint:fullPin,append_delta:deltaPin,
   append_transport:transportPin,status_inspected:false,custody:"LOCAL_FSYNC_READBACK_REMOTE_UPLOAD_PENDING"});
  if(Buffer.byteLength(transportRaw,"utf8")>8388608){diagnosticIncomplete=true;throw Error("INCOMPLETE_DIAGNOSTIC_CUSTODY: append exceeds two 4MiB parts; complete original bytes retained in artifact");}
  // No outcome or summary status is inspected before the files above are saved and read back.
  const out=ctx.result;
  need(json({state:out.state,delta:out.delta,summary:out.summary})===json(out),"Exact three-field complete output reconstruction");
  need(out.state?.batches===r.logical_batch&&out.summary?.batch===r.logical_batch&&
   out.state.status===out.summary.status&&Number.isSafeInteger(out.summary.actions)&&
   out.summary.actions>=0&&out.summary.actions<=75000&&Number.isSafeInteger(out.summary.newProductNodes)&&
   out.summary.newProductNodes>=0&&out.summary.newProductNodes<=15000,"Returned current batch/budget binding");
  ctx.transportRaw=transportRaw;ctx.previousRaw=previousRaw;
  need(evaluate("restore(previousRaw,codec.unpackLengthFive398Checkpoint(transportRaw))")===fullRaw,
   "Saved append/full exact reconstruction");
  const summaryPin=save(dir+"/summary.json",json(out.summary),limits.max_control_bytes);
  const checkpoint={schema:"p196.lengthfive398.hosted_saved_batch.v1",attempt:currentAttempt,
   logical_batch:r.logical_batch,status:out.summary.status,base_full_identity:basePin,
   full_identity:{bytes:fullPin.bytes,sha256:fullPin.sha256,git_blob:fullPin.git_blob},
   complete_output:outputPin,append_transport:transportPin,summary:summaryPin,exact_append_roundtrip:true,
   search_calls_this_attempt:1,observed,old_attempts_9_10:"UNKNOWN_RETIRED",possible_unknown_legacy_overlap:true,
   no_new_Lean_result:true,numeric_to_typed_DFA_correspondence:"UNCHANGED_PENDING_INHERITED_GAP",
   full_kernel_acceptance:false,P196:"UNRESOLVED",custody:"LOCAL_COMPLETE_REMOTE_ARTIFACT_CONFIRMATION_REQUIRED"};
  const checkpointPin=saveJSON(dir+"/checkpoint.json",checkpoint);
  const ordinal=reservations.indexOf(r)+1,tag=String(ordinal).padStart(2,"0"),tb=Buffer.from(transportRaw,"utf8"),parts=[];
  for(let offset=0;offset<tb.length;offset+=4194304){
   const b=tb.subarray(offset,Math.min(offset+4194304,tb.length));
   parts.push({path:"stdout/batch_"+tag+"_transport_part_"+String(parts.length+1).padStart(2,"0")+".raw",offset,...pin(b)});
  }
  const descriptor={schema:"p196.lengthfive398.lossless_batch_transport.v1",ordinal,attempt:currentAttempt,logical_batch:r.logical_batch,
   base_full_identity:basePin,transport_identity:pin(transportRaw),transport_parts:parts,append_delta_identity:deltaPin,
   full_checkpoint_identity:fullPin,complete_output_identity:outputPin,summary_raw:json(out.summary),summary_identity:summaryPin,
   checkpoint_raw:json(checkpoint),checkpoint_identity:checkpointPin,
   complete_output_reconstruction:"JSON.stringify({state:JSON.parse(full_checkpoint),delta:JSON.parse(append_delta),summary:JSON.parse(summary_raw)}) plus LF",
   full_identity_is_not_raw_Git_custody:true,old_attempts_9_10:"UNKNOWN_RETIRED",new_Lean_result:false};
  const descriptorRaw=json(descriptor),projectedBytes=tb.length+Buffer.byteLength(descriptorRaw,"utf8");
  if(Buffer.byteLength(descriptorRaw,"utf8")>524288||projectedBytes>8912896||diagnosticUsed+projectedBytes>16777216){
   diagnosticIncomplete=true;throw Error("INCOMPLETE_DIAGNOSTIC_CUSTODY: complete batch exceeds stdout allocation; all complete bytes retained in artifact");
  }
  for(const part of parts)save(part.path,tb.subarray(part.offset,part.offset+part.bytes),4194304);
  const dp=save("stdout/batch_"+tag+"_descriptor.json",descriptorRaw,524288);
  diagnosticUsed+=projectedBytes;
  diagnosticBatches.push({ordinal,attempt:currentAttempt,logical_batch:r.logical_batch,descriptor:dp,transport_parts:parts,raw_export_bytes:projectedBytes});
  completed.push({attempt:currentAttempt,logical_batch:r.logical_batch,status:checkpoint.status,
   checkpoint:checkpointPin,complete_output:outputPin,full_checkpoint:fullPin,append_transport:transportPin});
  previousRaw=fullRaw;previousPin=checkpoint.full_identity;ctx.state=out.state;currentAttempt=null;
  if(checkpoint.status!=="RUNNING")break;
 }
 saveDiagnosticBudget();
 const result={schema:"p196.lengthfive398.hosted_compact_manifest.v1",scope:a.scope_id,diagnostic_stop:diagnosticStop,diagnostic_status:"COMPLETE_NEW_OUTPUTS_WITH_BASELINE_GIT_LOCATORS",
  status:"LOCAL_BATCH_OUTPUTS_SAVED_REMOTE_CUSTODY_PENDING",observed,search_calls:searchCalls,
  reserved_batches:reservations.length,completed,
  remaining_reserved_attempts:reservations.slice(completed.length).map(r=>r.attempt_id),
  final_full_identity:previousPin,bytes_written_before_final_manifest:totalWritten,
  old_attempts_9_10:"UNKNOWN_RETIRED",automatic_resume:false,new_Lean_result:false,
  full_kernel_acceptance:false,P196:"UNRESOLVED"};
 save("compact_manifest.json",json(result),65536);
 const line=json(result);need(Buffer.byteLength(line,"utf8")<=65536,"Compact stdout bound");process.stdout.write(line);
}
try{main();}
catch(error){
 diagnosticIncomplete=true;
 try{saveDiagnosticBudget();}catch{}
 const failure={schema:"p196.lengthfive398.hosted_adapter_failure.v1",status:"STOPPED_NO_AUTOMATIC_RETRY",
  scope:admitted?.scope_id||null,entered_attempt:currentAttempt,search_calls:searchCalls,diagnostic_status:"INCOMPLETE_DIAGNOSTIC_CUSTODY",
  completed_attempts:completed.map(x=>x.attempt),message:String(error?.message||error).slice(0,512),
  disposition:"Preserve the entire directory, including partial files. Every entered attempt is spent; Root reconciles custody before any distinct new scope.",
  old_attempts_9_10:"UNKNOWN_RETIRED",new_Lean_result:false};
 if(outputRoot){try{save("failure.json",json(failure),16384);}catch{}}
 process.stderr.write(json(failure));process.exitCode=1;
}
