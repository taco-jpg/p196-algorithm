// SOURCE ONLY. One new saved-input admission and one separately reserved continuation call.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { pathToFileURL } from "node:url";
const MiB=1048576, SCOPE="original196-recurrent-product-continuation-hosted-0001";
const INPUT_SCOPE="original196-recurrent-product-continuation-inputs-0001";
const WORKSPACE="/home/runner/work/p196-algorithm/p196-algorithm";
const PACKAGE=WORKSPACE+"/reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/recurrent_permutation_factor_0001/current_base_product_0001/saved_state_continuation_0001/hosted_continuation_0001";
const OUTPUT="/home/runner/work/_temp/p196-original196-recurrent-product-continuation-hosted-0001-output";
const FLAGS=["--max-old-space-size=4096","--stack_size=262144"];
const STATUS=new Set(["FINITE_COMPLETION_PARTIAL_UNVERIFIED",
 "FINITE_COMPLETION_LABEL_CONFLICT_UNVERIFIED","FINITE_COMPLETION_CLOSED_UNVERIFIED"]);
const state={phase:"NOT_ENTERED",metadata_parses:0,input_parse_attempts:{},input_parse_completed:{},
 factory_attempted:false,factory_returned:false,continuation_attempted:false,continuation_returned:false,result_written:false};
let context=null;
function need(ok,name){if(!ok)throw new Error(name);}
function same(a,b){
 if(a===b)return true;
 if(a===null||b===null||typeof a!==typeof b||typeof a!=="object")return false;
 if(Array.isArray(a)!==Array.isArray(b))return false;
 const x=Object.keys(a).sort(),y=Object.keys(b).sort();
 return x.length===y.length&&x.every((k,i)=>k===y[i]&&same(a[k],b[k]));
}
function three(d){return {bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob};}
function content(d){return {bytes:d.bytes,sha256:d.sha256,computed_git_blob:d.computed_git_blob??d.git_blob};}
function localExpected(d){return {bytes:d.bytes,sha256:d.sha256,git_blob:d.computed_git_blob??d.git_blob};}
function pin(raw){
 const bytes=typeof raw==="string"?Buffer.byteLength(raw,"utf8"):raw.length;
 return {bytes,sha256:crypto.createHash("sha256").update(raw).digest("hex"),
  git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+bytes+"\0","ascii")).update(raw).digest("hex")};
}
function identity(s){return [s.dev,s.ino,s.size,s.mtimeMs,s.ctimeMs].join(":");}
function plain(p){
 need(path.isAbsolute(p)&&path.normalize(p)===p,"CANONICAL_ABSOLUTE_PATH");
 for(let q=p;;q=path.dirname(q)){
  if(fs.existsSync(q))need(!fs.lstatSync(q).isSymbolicLink(),"NO_PATH_SYMLINK");
  if(path.dirname(q)===q)break;
 }
 return p;
}
function exactText(p,expected,cap){
 plain(p);const before=fs.lstatSync(p);
 need(before.isFile()&&before.size<=cap,"BOUNDED_REGULAR_INPUT");
 const fd=fs.openSync(p,fs.constants.O_RDONLY|fs.constants.O_NOFOLLOW);let raw;
 try{
  need(identity(fs.fstatSync(fd))===identity(before),"OPENED_FILE_IDENTITY");
  raw=fs.readFileSync(fd);
  need(identity(fs.fstatSync(fd))===identity(before),"UNCHANGED_OPENED_FILE");
 }finally{fs.closeSync(fd);}
 need(identity(fs.lstatSync(p))===identity(before)&&raw.length===before.size,"UNCHANGED_COMPLETE_FILE");
 const d=pin(raw);if(expected!==null)need(same(d,three(expected)),"EXACT_WHOLE_FILE_PIN");
 const text=raw.toString("utf8");need(Buffer.from(text,"utf8").equals(raw),"EXACT_UTF8_ROUNDTRIP");
 return {text,pin:d};
}
function writeOwned(name,text,cap=MiB){
 need(typeof name==="string"&&/^[A-Za-z0-9][A-Za-z0-9_.-]{0,159}$/.test(name),"OWNED_BASENAME");
 need(typeof text==="string"&&Buffer.byteLength(text,"utf8")<=cap,"COMPLETE_OUTPUT_CAP");
 const dst=plain(path.join(OUTPUT,name)),tmp=dst+".partial";
 const fd=fs.openSync(tmp,fs.constants.O_WRONLY|fs.constants.O_CREAT|fs.constants.O_EXCL|fs.constants.O_NOFOLLOW,0o600);
 try{fs.writeFileSync(fd,text,{encoding:"utf8"});fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
 fs.linkSync(tmp,dst);fs.unlinkSync(tmp);
 const dir=fs.openSync(OUTPUT,fs.constants.O_RDONLY|fs.constants.O_DIRECTORY);
 try{fs.fsyncSync(dir);}finally{fs.closeSync(dir);}
 const d=pin(text);need(same(exactText(dst,d,cap).pin,d),"OWNED_WRITE_READBACK");return d;
}
function save(name,value,cap=MiB){return writeOwned(name,JSON.stringify(value,null,2)+"\n",cap);}
function metadata(p,expected,cap=MiB){
 const d=exactText(p,expected,cap);state.metadata_parses++;return {value:JSON.parse(d.text),pin:d.pin};
}
function phase(name){
 state.phase=name;save("node_phase_"+String(phase.count++).padStart(3,"0")+".json",
  {phase:name,epoch_ms:Date.now(),counts:{...state},old_scope_reentered:false});
}
phase.count=1;
try{
 need(process.argv.length===4&&process.argv[2]===PACKAGE+"/hosted_plan.json"&&process.argv[3]===OUTPUT,
  "EXACT_DRIVER_ARGUMENTS");
 need(process.version==="v20.19.0"&&process.platform==="linux"&&process.arch==="x64"&&
  same(process.execArgv,FLAGS),"EXACT_NODE_ENGINE");
 need(Object.keys(process.env).every(k=>["PATH","LANG","LC_ALL","TZ",
  "P196_HOSTED_PLAN_SHA256","P196_CALL_CONTEXT_SHA256"].includes(k)),"TOKEN_FREE_CHILD_ENVIRONMENT");
 plain(OUTPUT);need(fs.lstatSync(OUTPUT).isDirectory(),"OWNED_OUTPUT_DIRECTORY");
 phase("METADATA_AND_SOURCE_ADMISSION");
 const planText=exactText(process.argv[2],null,MiB);
 need(planText.pin.sha256===process.env.P196_HOSTED_PLAN_SHA256,"WORKFLOW_PLAN_PIN");
 state.metadata_parses++;const plan=JSON.parse(planText.text);
 need(plan.schema==="p196.original196.recurrent_product_continuation0001.plan.v1"&&
  plan.scope===SCOPE&&plan.status==="READY_FOR_SEPARATELY_RESERVED_HOSTED_EXECUTION","EXACT_HOST_PLAN");
 const contextText=exactText(OUTPUT+"/call_context.json",null,MiB);
 need(contextText.pin.sha256===process.env.P196_CALL_CONTEXT_SHA256,"SUPERVISOR_CONTEXT_PIN");
 state.metadata_parses++;context=JSON.parse(contextText.text);
 need(context.schema==="p196.original196.recurrent_product_continuation0001.call_context.v1"&&
  context.scope===SCOPE&&same(context.plan,planText.pin),"EXACT_CALL_CONTEXT");
 const auth=metadata(PACKAGE+"/Root_execution_reservation.json",context.Root_reservation).value;
 need(auth.status==="ROOT_RESERVED_ONE_HOSTED_RECURRENT_CONTINUATION0001"&&auth.authorized===true&&
  auth.scope===SCOPE&&auth.operations_commit===context.actual.source_parent&&
  auth.Root_input_reservation_commit===context.Root_input_reservation_commit&&
  auth.Root_continuation_reservation_commit===context.Root_continuation_reservation_commit&&
  auth.plan_sha256===planText.pin.sha256&&auth.automatic_retry===false,"EXACT_CURRENT_ROOT_RESERVATION");
 const startup=metadata(OUTPUT+"/startup_receipt.json",context.startup_receipt).value;
 need(startup.status==="PASS_INERT_NODE_STARTUP"&&startup.returncode===0&&startup.completion_within_deadline===true&&startup.hard_timeout===false&&
  startup.input_parses===0&&startup.continuation_calls===0&&startup.node_version==="v20.19.0"&&
  same(startup.engine_argv,FLAGS),"STARTUP_PASSED_BEFORE_INPUT_PARSE");
 const custody=metadata(OUTPUT+"/input_custody.json",context.input_custody).value;
 need(custody.status==="COMPLETE_LOCAL_INPUT_BYTES_VERIFIED_BEFORE_PARSE"&&custody.scope===INPUT_SCOPE&&
  custody.payload_parses===0&&custody.Root_input_reservation_commit===auth.Root_input_reservation_commit&&
  Array.isArray(custody.files)&&custody.files.length===2,"COMPLETE_DISTINCT_INPUT_CUSTODY");
 const outer=metadata(OUTPUT+"/outer_control.json",context.outer_control).value;
 need(outer.scope===SCOPE&&outer.reservation_commit===auth.Root_continuation_reservation_commit&&
  outer.outer_termination_armed===true&&outer.claims_hosted_address_space_limit===true&&
  outer.absolute_deadline_epoch_ms>Date.now()&&outer.absolute_deadline_epoch_ms-Date.now()<=20000,
  "ARMED_REAL_OUTER_BOUND");
 need(Array.isArray(plan.inputs)&&plan.inputs.length===2,"EXACT_TWO_SAVED_INPUTS");
 const sourceRows=plan.computational_sources;
 need(Array.isArray(sourceRows)&&sourceRows.length===2,"EXACT_TWO_NODE_SOURCES");
 for(const d of sourceRows){
  need(["source/continue_recurrent_product.mjs","source/run_continuation_once.mjs"].includes(d.path),"NODE_SOURCE_PATH");
  exactText(PACKAGE+"/"+d.path,d,MiB);
 }
 const adapter=sourceRows.find(d=>d.path==="source/continue_recurrent_product.mjs");
 const driver=sourceRows.find(d=>d.path==="source/run_continuation_once.mjs");
 need(adapter&&driver&&same(outer.trial_adapter_source,three(adapter))&&
  same(context.driver_source,three(driver))&&same(outer.controller_source,context.coordinator_source),
  "EXACT_ENTERED_SOURCES");

 phase("READ_BOTH_SAVED_INPUTS_BEFORE_ANY_PARSE");
 const rawInputs=[],files=[],parseCounts={};let total=0;
 for(let i=0;i<plan.inputs.length;i++){
  const d=plan.inputs[i];
  need(d.ordinal===i+1&&d.relative_path==="inputs/"+d.path&&/^[A-Za-z0-9_]+\.json$/.test(d.path),
   "ORDERED_EXACT_INPUT_PATH");
  const q=exactText(OUTPUT+"/inputs/"+d.path,localExpected(d),32*MiB);
  total+=q.pin.bytes;rawInputs.push(q.text);
  need(same(custody.files[i],{path:d.path,identity:content(q.pin)}),"LOCAL_ASSEMBLY_RECEIPT_JOIN");
  parseCounts[d.path]=0;state.input_parse_attempts[d.path]=0;state.input_parse_completed[d.path]=0;
  files.push({path:d.path,identity:content(q.pin)});
 }
 need(total===16303036&&same(custody.files,files),"COMPLETE_INPUT_AGGREGATE");
 const readback=save("input_readback_before_parsing.json",{
  schema:"p196.original196.recurrent_product_continuation0001.input_readback.v1",
  scope:INPUT_SCOPE,files,aggregate_bytes:total,input_parses:0,upstream_custody:context.input_custody,
  Root_input_reservation_commit:auth.Root_input_reservation_commit,semantic_acceptance:false});
 const parsed=[];
 phase("TWO_SEPARATELY_GUARDED_LOCAL_PARSES");
 for(let i=0;i<files.length;i++){
  const f=files[i];
  save("input_parse_claim_"+String(i+1)+".json",{status:"ATTEMPTED_CLOSED_NO_RETRY",
   scope:INPUT_SCOPE,path:f.path,input_identity:f.identity,complete_prior_readback:readback,
   ordinal:i+1,parse_allowance:1,retry_budget:0});
  state.input_parse_attempts[f.path]=1;
  const value=JSON.parse(rawInputs[i]);
  state.input_parse_completed[f.path]=1;parseCounts[f.path]=1;
  // Both complete raw inputs were authenticated before this parse; do not reserialize the predecessor.
  parsed.push({path:f.path,identity:f.identity,value});
  save("input_parse_receipt_"+String(i+1)+".json",{
   status:"ONE_LOCAL_PARSE_COMPLETED",scope:INPUT_SCOPE,path:f.path,input_identity:f.identity,
   parse_attempts:1,parse_completed:1,semantics_admitted:false});
 }
 const admissionPin=save("local_input_admission.json",{
  schema:"p196.original196.recurrent_product_continuation0001.local_admission_receipt.v1",
  status:"TWO_CURRENT_JOB_CONTINUATION_INPUT_PARSES_COMPLETE",scope:INPUT_SCOPE,current_actual:context.actual,
  files,input_parse_counts:parseCounts,complete_prior_readback:readback,
  Root_scope_commit:auth.Root_input_reservation_commit,external_parsed_capability_restored:false,
  semantic_acceptance:false,old_scope_reentered:false});
 const admission={
  schema:"p196.original196.recurrent_permutation.hosted_continuation_input_admission.v1",
  kind:"CURRENT_JOB_WHOLE_VERIFIED_ONCE_PARSED_CONTINUATION_INPUTS",scope:INPUT_SCOPE,
  Root_scope_commit:auth.Root_input_reservation_commit,local_admission_record:admissionPin,
  Root_DATA_authority:plan.predecessor.Root_DATA_authority,
  predecessor_publication:plan.predecessor.publication,
  predecessor_identity:plan.predecessor.identity,state_inventory:plan.predecessor.state_inventory,
  files:parsed,input_parse_counts:parseCounts,
  whole_identity_verified:true,no_input_mutation:true,semantic_acceptance:false};
 const binding={schema:"p196.original196.current_recurrent_permutation.hosted_continuation_binding0001.v1",
  status:"ROOT_RESERVED_ONCE_CURRENT_RECURRENT_SAVED_STATE_CONTINUATION0001",
  scope:SCOPE,reservation_commit:auth.Root_continuation_reservation_commit,attempt:1,
  Root_input_scope_commit:auth.Root_input_reservation_commit,local_input_admission_record:admissionPin,
  Root_DATA_authority:plan.predecessor.Root_DATA_authority,
  predecessor_publication:plan.predecessor.publication,
  predecessor_identity:plan.predecessor.identity,predecessor_actions:250000,
  product_rebuild_authorized:false,completed_action_replay_authorized:false,
  semantic_acceptance:false,automatic_refinement_queries:false};
 save("continuation_binding.json",binding);
 save("node_runtime.json",{schema:"p196.original196.recurrent_product_continuation0001.node_runtime.v1",
  versions:process.versions,platform:process.platform,arch:process.arch,execArgv:process.execArgv,
  executable:process.execPath,pid:process.pid,current_actual:context.actual,call_context:contextText.pin,
  startup_receipt:context.startup_receipt,driver_source:three(driver),adapter_source:three(adapter),
  input_parses:2});
 phase("EXACT_ADAPTER_IMPORT");
 const imported=await import(pathToFileURL(PACKAGE+"/source/continue_recurrent_product.mjs").href);
 need(typeof imported.makeOriginal196HostedRecurrentPermutationContinuation0001==="function","EXACT_CURRENT_FACTORY");
 save("factory_claim.json",{status:"ATTEMPTED_CLOSED_NO_RETRY",scope:SCOPE,factory_limit:1,
  source:three(adapter),Root_continuation_reservation_commit:auth.Root_continuation_reservation_commit});
 state.factory_attempted=true;
 const factory=imported.makeOriginal196HostedRecurrentPermutationContinuation0001({admission,outerControl:outer});
 state.factory_returned=true;
 phase("ONE_RESERVED_SAVED_STATE_CONTINUATION");
 save("continuation_claim.json",{status:"ATTEMPTED_CLOSED_NO_RETRY",scope:SCOPE,continuation_limit:1,binding,
  policy:plan.mathematical_policy,external_deadline_epoch_ms:outer.absolute_deadline_epoch_ms,
  old_scope_reentered:false});
 state.continuation_attempted=true;
 const returned=factory.resumeOnce(binding,plan.mathematical_policy);
 state.continuation_returned=true;
 need(returned&&returned.schema==="p196.original196.current_base_recurrent_permutation.hosted_continuation_raw_output0001.v1"&&
  STATUS.has(returned.status)&&typeof returned.canonical_raw==="string"&&
  returned.bytes===Buffer.byteLength(returned.canonical_raw,"utf8")&&returned.bytes<=67108864&&
  returned.continuation_instance_closed===true&&returned.proofAcceptance===false&&
  returned.original196Resolved===false,"EXACT_COMPLETE_UNVERIFIED_RETURN");
 phase("PERSIST_EXACT_CANONICAL_OUTPUT_WITHOUT_REPARSE");
 const result=writeOwned("continuation_result.json",returned.canonical_raw,67108864);
 state.result_written=true;
 const summary=save("continuation_summary.json",returned.summary,MiB);
 const receipt={schema:"p196.original196.recurrent_product_continuation0001.driver_receipt.v1",
  status:"COMPLETE_UNVERIFIED_CONTINUATION_RESULT_WRITTEN",result_status:returned.status,result,
  continuation_summary:summary,local_input_admission:admissionPin,current_actual:context.actual,
  predecessor_identity:plan.predecessor.identity,Root_DATA_authority:plan.predecessor.Root_DATA_authority,
  predecessor_actions:250000,cumulative_actions:returned.summary.counts.actions,
  new_actions:returned.summary.newActions,candidate_rebuilt:false,completed_actions_replayed:0,
  Root_input_reservation_commit:auth.Root_input_reservation_commit,
  Root_continuation_reservation_commit:auth.Root_continuation_reservation_commit,startup_receipt:context.startup_receipt,
  input_parse_counts:parseCounts,new_input_parses:2,factory_calls:1,continuation_calls:1,node_invocations:1,
  factory_returned:true,continuation_returned:true,canonical_result_reserialized:false,result_JSON_parsed:false,
  numeric_supplier_calls:0,old_scope_reentered:false,proof_acceptance:false,compiled:false,
  original196_resolved:false,automatic_retry:false};
 save("node_receipt.json",receipt);phase("DRIVER_COMPLETE");
 process.stdout.write(JSON.stringify(receipt)+"\n");
}catch(error){
 const detail={schema:"p196.original196.recurrent_product_continuation0001.driver_error.v1",
  status:"FAILED_OR_UNKNOWN_NO_COMPLETE_RESULT_ADMISSION",state:{...state},
  current_actual:context?.actual??null,node_invocations:1,
  error_class:String(error?.name??"Error").slice(0,128),
  message:String(error?.message??error).slice(0,4096),stack:String(error?.stack??"").slice(0,16384),
  result_JSON_parsed:false,proof_acceptance:false,original196_resolved:false,
  automatic_retry:false,old_scope_reentered:false};
 try{save("node_error.json",detail);}catch{}
 process.stderr.write(detail.error_class+": "+detail.message+"\n");process.exitCode=1;
}
