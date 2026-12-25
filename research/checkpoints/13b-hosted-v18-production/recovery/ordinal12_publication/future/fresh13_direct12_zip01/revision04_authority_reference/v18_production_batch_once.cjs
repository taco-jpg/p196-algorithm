"use strict";
// Source-only wrapper. Requiring this module never evaluates any stored source.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const ROOT="/home/runner/work/_temp/p196_hosted_v18_production01";
const ADAPTER=path.join(ROOT,"native_adapter_sequential_keys.cjs"),BOOTSTRAP=path.join(ROOT,"bootstrap_store.json"),JOURNAL=path.join(ROOT,"native_journal");
const ADAPTER_SHA="a327c388790d8dd07dd18001043b958b30ec58af15b76f0590b4e633abdf2030";
const BOOTSTRAP_SHA="70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163";
const FACTORY_KEY="p196_make_original_compatible17413_v18_parent_source",FACTORY_SHA="3d697e2c7bf957cc02cd3fec68c6dbee78f65c18671bc7792aaca5a50e228e95";
const RUNNER_SHA="b3f5a37e07d59d4f03e3665b10457a51eb27b20862e51b9b20856f623646873d",PUBLISHER_SHA="521fe17b3fad4801d9e4968aaa7400b49c00175ff80c4d2dcf88280ddacf7125";
const RUNNER_BUDGET_PROFILE=Object.freeze({"schema":"p196-v18-runner-budget-guard-only-v1","stored_runner_sha256":"b3f5a37e07d59d4f03e3665b10457a51eb27b20862e51b9b20856f623646873d","executed_runner_sha256":"801e5370afb1cabe0e2aab6439a08800e99da76c8019fad7e31b1b3a5595ea6a","replaced_token_from":"millis>55000","replaced_token_to":"millis>300000","original_maximum_milliseconds":55000,"maximum_milliseconds":300000,"maximum_decisions":10000,"stored_source_keys_unchanged":true,"computational_body_unchanged":true});
const DRIVER_SHA="2f0a0ccf6e7987d0d6144ca62b046e31f749a2026f0d88fde77f4dacf8b41d7d",WIRE_SHA="e328199c2c13dddd6861f6f32ae292f505bea3b962b278895134a473e9731c73";
const CHECKPOINT_KEY="p196_neutral_fixed_carry_checkpoint",GOAL="original-compatible-neutral-pair-nonempty-right";
const ENGINE="v14_remaining_odd_root_opening_boundary_certified_fourstep_word_inletcrt_additionalboxes_predecessor_target18prefix_targetsome_guard02_paircycle_opening_core03_original_compatible17413_goal_typed_v18";
const DRIVER_SCHEMA="neutral-global-q-mass-tail-remaining-odd-opening-boundary-certified-fourstep-word-inlet-crt-additional-boxes-predecessor-target18-prefix-target-some-guard02-pair-cycle-opening-core03-original-compatible17413-goal-search-v18";
const PREFIX="p196_original_compatible17413_v18_",RUNS=path.join(JOURNAL,"runs");
const sha=x=>crypto.createHash("sha256").update(x).digest("hex"),canonical=x=>JSON.stringify(x)+"\n";
const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k),assert=(ok,m)=>{if(!ok)throw Error(m);};
const plain=x=>x!==null&&typeof x==="object"&&!Array.isArray(x)&&(Object.getPrototypeOf(x)===Object.prototype||Object.getPrototypeOf(x)===null);
const isHash=x=>typeof x==="string"&&/^[a-f0-9]{64}$/.test(x);
let invocationStarted=false;
function jsonFile(file){const b=fs.readFileSync(file),s=b.toString("utf8");assert(Buffer.from(s,"utf8").equals(b),"Exact UTF-8 file");const v=JSON.parse(s);assert(canonical(v)===s,"Canonical JSON file "+file);return {text:s,value:v,sha256:sha(b)};}
function syncDir(dir){const fd=fs.openSync(dir,"r");try{fs.fsyncSync(fd);}finally{fs.closeSync(fd);}}
function mkdir(dir){if(fs.existsSync(dir)){assert(fs.lstatSync(dir).isDirectory(),"Directory expected");return;}mkdir(path.dirname(dir));fs.mkdirSync(dir,{mode:0o700});syncDir(dir);syncDir(path.dirname(dir));}
function saveNew(file,text){mkdir(path.dirname(file));const fd=fs.openSync(file,"wx",0o600);try{fs.writeFileSync(fd,text,"utf8");fs.fsyncSync(fd);}finally{fs.closeSync(fd);}syncDir(path.dirname(file));}
function externalReference(r){assert(plain(r)&&r.repository==="taco-jpg/p196-algorithm"&&/^[a-f0-9]{40}$/.test(r.commit||"")&&typeof r.path==="string"&&r.path.startsWith("research/checkpoints/")&&!r.path.split("/").includes("..")&&isHash(r.sha256),"Exact immutable external reference");return r;}
function keys(offset,ordinal){
 assert([0,2].includes(offset)&&Number.isSafeInteger(ordinal)&&ordinal>=1,"Exact offset and positive global ordinal");
 const tag="v18_production_batch_"+ordinal;
 return {state:PREFIX+"state"+offset,cursor:PREFIX+"compact"+offset,result:PREFIX+"result"+offset,candidate:PREFIX+"candidate"+offset,
 intent:PREFIX+"native_batch_intent_"+ordinal,attempt:"p196_native_v18_production_batch_attempt_"+ordinal,receipt:"p196_native_v18_production_batch_receipt_"+ordinal,
 claim:path.join(RUNS,tag+".claim.json"),outcome:path.join(RUNS,tag+".outcome.json"),progress:path.join(RUNS,tag+".progress"),tag};
}
function argumentsOf(xs){
 const names={"--offset":"offset","--ordinal":"ordinal","--intent-file":"intentFile","--intent-sha256":"intentSha","--intent-commit":"intentCommit","--intent-path":"intentPath","--executor-sha256":"executorSha","--runner-key":"runnerKey","--publisher-key":"publisherKey"},o={};
 for(let n=0;n<xs.length;n+=2){assert(own(names,xs[n])&&n+1<xs.length&&!own(o,names[xs[n]]),"Exact nonduplicate arguments");o[names[xs[n]]]=xs[n+1];}
 assert(o.offset==="0"||o.offset==="2","Exact offset");o.offset=Number(o.offset);
 assert(/^[1-9][0-9]*$/.test(o.ordinal||""),"Positive decimal ordinal");o.ordinal=Number(o.ordinal);assert(Number.isSafeInteger(o.ordinal),"Safe ordinal");
 return o;
}
function context(o){
 assert(isHash(o.executorSha)&&sha(fs.readFileSync(__filename))===o.executorSha,"Exact externally pinned executor");
 assert(sha(fs.readFileSync(ADAPTER))===ADAPTER_SHA,"Exact reviewed adapter");
 const a=require(ADAPTER);assert(a.PINS.bootstrap===BOOTSTRAP_SHA,"Exact bootstrap pin");
 const s=a.openStore({bootstrap:BOOTSTRAP,journal:JOURNAL});return {s,k:keys(o.offset,o.ordinal)};
}
function bareIntent(o){
 assert(isHash(o.intentSha)&&/^[a-f0-9]{40}$/.test(o.intentCommit||"")&&typeof o.intentPath==="string"&&o.intentPath.startsWith("research/checkpoints/")&&!o.intentPath.split("/").includes(".."),"External intent reference");
 const f=jsonFile(path.resolve(o.intentFile)),d=f.value;
 assert(plain(d)&&!own(d,"external_record")&&f.sha256===o.intentSha,"Exact bare intent bytes");
 assert(d.schema==="p196-native-v18-production-batch-intent-v1"&&d.status==="PREEXECUTION_INTENT_SAVED"&&d.offset===o.offset&&d.ordinal===o.ordinal&&d.executor_sha256===o.executorSha,"Intent scope");
 assert(Number.isInteger(d.budget?.milliseconds)&&d.budget.milliseconds>=1&&d.budget.milliseconds<=300000&&Number.isInteger(d.budget.max_decisions)&&d.budget.max_decisions>=1&&d.budget.max_decisions<=10000,"Exact reviewed 300000ms/10000-decision runner budget");
 assert(equal(d.runner_budget_profile,RUNNER_BUDGET_PROFILE),"Exact original and executed runner guard-only identities");
 assert(d.factory_sha256===FACTORY_SHA&&d.runner_sha256===RUNNER_SHA&&d.publisher_sha256===PUBLISHER_SHA&&d.goal_id===GOAL&&d.active_engine===ENGINE,"Exact V18 goal and code pins");
 externalReference(d.activation_record);
 return {...d,external_record:{repository:"taco-jpg/p196-algorithm",commit:o.intentCommit,path:o.intentPath,sha256:o.intentSha}};
}
function unclaimed(x){assert(!fs.existsSync(x.k.claim)&&!fs.existsSync(x.k.outcome)&&!fs.existsSync(x.k.progress)&&!x.s.has(x.k.attempt)&&!x.s.has(x.k.receipt),"Existing batch claim, progress or result forbids repetition");}
function encode(x, seen = new Set()) {
  if (x === null || typeof x === 'string' || typeof x === 'boolean') return x;
  if (x === undefined) return ['undefined'];
  if (typeof x === 'number') {
    if (Object.is(x, -0)) return ['number', '-0'];
    if (!Number.isFinite(x)) return ['number', String(x)];
    return x;
  }
  assert(typeof x === 'object' && !seen.has(x), 'unsupported or cyclic stored value');
  assert(Object.getOwnPropertySymbols(x).length === 0, 'symbol property');
  seen.add(x);
  let out;
  if (Array.isArray(x)) {
    assert(Object.getPrototypeOf(x) === Array.prototype, 'custom array');
    for (const k of Object.getOwnPropertyNames(x)) {
      if (k === 'length') continue;
      const d = Object.getOwnPropertyDescriptor(x, k);
      assert(/^(0|[1-9][0-9]*)$/.test(k) && Number(k) < x.length && String(Number(k)) === k &&
        own(d, 'value') && d.enumerable, 'nonstandard array property');
    }
    const cells = [];
    for (let i = 0; i < x.length; i++) cells.push(own(x, i) ? encode(x[i], seen) : ['hole']);
    out = ['array', cells];
  } else {
    assert(plain(x), 'custom object');
    out = ['object', Object.getPrototypeOf(x) === null ? 0 : 1, Object.getOwnPropertyNames(x).map(k => {
      const d = Object.getOwnPropertyDescriptor(x, k);
      assert(own(d, 'value') && d.enumerable, 'accessor or hidden property');
      return [k, encode(d.value, seen)];
    })];
  }
  seen.delete(x); return out;
}

const valueHash=v=>sha(canonical(encode(v))),equal=(a,b)=>canonical(encode(a))===canonical(encode(b));
function binding(s,key){return s.has(key)?{present:true,json_sha256:sha(canonical(s.load(key))),lossless_sha256:valueHash(s.load(key))}:{present:false};}
const CONTROL_DEFS={
 migration0:{result:PREFIX+"migration_control_0",attempt:"p196_native_v18_migration_attempt_0",file:"v18_migration_0",offset:0,kind:"migration",legacy:true,controller:"28b25ef6ad2ed994187a10a4191333c8431f0884aaa2126eb63a2cfbcf4aea97",worker:"ef7f861317394e0230fc8937978de3df610542c1f1c1f709c7fe2c6daa2769b0"},
 restore0:{result:PREFIX+"restore_sequence01_control_0",attempt:"p196_native_v18_restore_sequence01_aggregate_attempt_0",file:"v18_restore_sequence01_aggregate_0",offset:0,stage:"aggregate",family:"restore",profile:"sequential-one-model-v1",controller:"b6e5bd2644531e78040491a2af77891498abac228041af7dacebc7d0a4e84613",worker:"b0bc35cd81e9b4a1ed624d37cd40165b810dfdf6593ae6bf3689384ac778a51e"},
 migration2:{result:PREFIX+"migration_control_2",attempt:"p196_native_v18_migration_sequence01_migrate_attempt_2",file:"v18_migration_sequence01_migrate_2",offset:2,stage:"migrate",family:"migration",profile:"sequential-one-model-migration-v1",controller:"85c5c3c95abd8f26883b8fd3d1d7380bd9c1542c088a71c3b104afd7d925a423",worker:"2320f805f544ed26cb5c0ac0bed131100f68e223b1bb79d2044caac3e2583210"},
 restore2:{result:PREFIX+"restore_sequence01_control_2",attempt:"p196_native_v18_restore_sequence01_aggregate_attempt_2",file:"v18_restore_sequence01_aggregate_2",offset:2,stage:"aggregate",family:"restore",profile:"sequential-one-model-v1",controller:"b6e5bd2644531e78040491a2af77891498abac228041af7dacebc7d0a4e84613",worker:"b0bc35cd81e9b4a1ed624d37cd40165b810dfdf6593ae6bf3689384ac778a51e"}
};
function verifyControls(s){
 const out={};
 for(const [name,d] of Object.entries(CONTROL_DEFS)){
  assert(s.has(d.result)&&s.has(d.attempt),"Missing actual control "+name);
  const c=jsonFile(path.join(RUNS,d.file+".claim.json")),o=jsonFile(path.join(RUNS,d.file+".outcome.json"));
  const claim=c.value,outcome=o.value,attempt=s.load(d.attempt),r=s.load(d.result),resultSha=sha(canonical(r));
  assert(claim.status==="CLAIMED_NEVER_AUTO_RETRY"&&claim.offset===d.offset&&claim.controller_sha256===d.controller&&claim.factory_sha256===FACTORY_SHA&&claim.bootstrap_sha256===BOOTSTRAP_SHA,"Exact control claim "+name);
  assert(outcome.status==="COMPLETED_NOT_ACTIVATED"&&outcome.offset===d.offset&&outcome.result_sha256===resultSha&&attempt.status==="COMPLETED"&&attempt.result_sha256===resultSha,"Actual completed control "+name);
  for(const key of Object.keys(claim))if(key!=="status")assert(equal(attempt[key],claim[key]),"Attempt retains its exact original claim "+name+"."+key);
  if(d.legacy){
   assert(claim.schema==="p196-native-v18-control-claim-v1"&&claim.kind===d.kind&&claim.executor_sha256===d.worker,"Legacy migration0 claim");
   assert(outcome.schema==="p196-native-v18-control-outcome-v1"&&outcome.kind===d.kind&&attempt.executor_sha256===d.worker,"Legacy migration0 outcome");
  }else{
   assert(claim.schema==="p196-native-v18-sequential-"+d.family+"-claim-v1"&&claim.profile===d.profile&&claim.stage===d.stage&&claim.worker_sha256===d.worker,"Sequential claim "+name);
   assert(outcome.schema==="p196-native-v18-sequential-"+d.family+"-outcome-v1"&&outcome.profile===d.profile&&outcome.stage===d.stage&&outcome.claim_sha256===c.sha256&&attempt.claim_sha256===c.sha256,"Sequential outcome "+name);
   assert(r.profile===d.profile&&r.stage===d.stage&&r.offset===d.offset&&r.new_search_decisions===0&&r.production_activated===false&&r.right_witness_constructed===false&&r.goal_id===GOAL,"Inactive qualified control "+name);
  }
  if(name.startsWith("migration")){
   assert(r.status==="V18_ORIGINAL_COMPATIBLE17413_GOAL_MIGRATION_CONTROL_ONLY_INACTIVE"&&r.separate_parent_full_compact_validation===true,"Migration qualification "+name);
   assert(r.full?.driver_schema===DRIVER_SCHEMA&&r.packet?.driver_schema===DRIVER_SCHEMA&&r.cursor_sha256===sha(canonical(r.packet))&&r.full.stats.decisions===r.packet.stats.decisions,"Exact migration target "+name);
  }else{
   const m=s.load(PREFIX+"migration_control_"+d.offset);
   assert(r.status==="PASS_ACTUAL_MAPPING_MIGRATION_FULL_COMPACT_WIRE_UNDO"&&r.model_instances_created===0&&r.input_full_sha256===sha(canonical(m.full))&&r.input_cursor_sha256===sha(canonical(m.packet)),"Same-target restore qualification "+name);
   assert(r.source_cursor_sha256===m.source_cursor_sha256&&r.target_cursor_sha256===m.cursor_sha256&&r.domain_count===26221&&r.factor_count===18582&&r.full_failure_checked===true&&r.wire_roundtrip_checked===true,"Complete physical restore "+name);
   assert(Array.isArray(r.temporary_controls)&&equal(r.temporary_controls.map(x=>x.phase),[0,76,152])&&r.temporary_controls.every(x=>x.all_domains_and_supports_restored===true),"All three undo roots "+name);
   assert(r.stage_receipts?.full?.prior_worker_exited===true&&r.stage_receipts?.compact?.prior_worker_exited===true&&equal(r.stage_receipts,claim.prerequisite_stage_receipts),"Exact completed stage receipts "+name);
  }
  out[name]={result_key:d.result,result_sha256:resultSha,attempt_sha256:sha(canonical(attempt)),claim_sha256:c.sha256,outcome_sha256:o.sha256,controller_sha256:d.controller,worker_sha256:d.worker};
 }
 return out;
}

function dataSnapshot(x,o){
 const mutable=new Set([x.k.state,x.k.cursor,x.k.result,x.k.candidate,CHECKPOINT_KEY]),metadata=new Set([x.k.intent,x.k.attempt,x.k.receipt]);
 const protectedValues={},sourceHashes={};
 for(const key of x.s.keys().sort()){
  if(mutable.has(key)||metadata.has(key))continue;
  const value=x.s.load(key);protectedValues[key]=valueHash(value);
  if(typeof value==="string")sourceHashes[key]=sha(value);
 }
 const other=keys(o.offset===0?2:0,o.ordinal);
 return {input_bindings:{checkpoint:binding(x.s,CHECKPOINT_KEY),full:binding(x.s,x.k.state),cursor:binding(x.s,x.k.cursor),result:binding(x.s,x.k.result),candidate:binding(x.s,x.k.candidate)},
 other_offset_bindings:{offset:o.offset===0?2:0,full:binding(x.s,other.state),cursor:binding(x.s,other.cursor),result:binding(x.s,other.result),candidate:binding(x.s,other.candidate)},
 source_hashes:sourceHashes,protected_store_sha256:sha(canonical(protectedValues)),protected_value_count:Object.keys(protectedValues).length,protectedValues};
}
function typedActive(x,o){
 const cp=x.s.load(CHECKPOINT_KEY),full=x.s.load(x.k.state),cursor=x.s.load(x.k.cursor),result=x.s.load(x.k.result);
 assert(cp?.active_engine===ENGINE&&cp.active_driver?.goal_id===GOAL&&cp.active_driver.schema===DRIVER_SCHEMA,"Typed V18 activation required");
 assert(cp.active_driver.source_sha256===DRIVER_SHA&&cp.active_driver.wire_source_sha256===WIRE_SHA&&cp.active_driver.factory_source_sha256===FACTORY_SHA,"Exact active driver/wire/factory");
 const holds=cp.absorbed_word_layer?.production_holds?.offsets;
 assert(Array.isArray(holds)&&holds.length===0,"All source/control/search holds must be cleared");
 assert(equal(Object.keys(cp.inputs||{}),["0","2"]),"Complete two-offset checkpoint required");
 assert(full?.driver_schema===DRIVER_SCHEMA&&cursor?.driver_schema===DRIVER_SCHEMA&&result?.goal_id===GOAL,"Exact typed selected state and cursor");
 const decisions=result.total_including_inherited;
 assert(Number.isSafeInteger(decisions)&&decisions>=0&&full.stats?.decisions===decisions&&cursor.stats?.decisions===decisions,"Reconciled complete full/cursor/result counters required");
 assert(!["EXHAUSTED_COMPUTATIONAL_ONLY","CANDIDATE_PENDING_LEAN"].includes(result.status)&&!x.s.has(x.k.candidate),"No exhausted or candidate batch may be reselected");
 assert(equal(cp.inputs[o.offset].result,result)&&equal(cp.inputs[o.offset].cursor,cursor),"Checkpoint contains exact selected complete result and cursor");
 for(const key of ["originalCompatibleProof","originalCompatibleBinding","originalCompatibleDriverBinding"])assert(equal(full[key],cursor[key])&&full[key]!==undefined,"All V18 proof/binding fields retained");
 assert(full.originalCompatibleBinding.goal_id===GOAL&&full.originalCompatibleDriverBinding.goal_id===GOAL,"Selected packet goal binding");
 const other=o.offset===0?2:0,ok=keys(other,o.ordinal),of=x.s.load(ok.state),oc=x.s.load(ok.cursor),orr=x.s.load(ok.result);
 assert(of?.driver_schema===DRIVER_SCHEMA&&oc?.driver_schema===DRIVER_SCHEMA&&orr?.goal_id===GOAL&&of.stats?.decisions===oc.stats?.decisions&&oc.stats?.decisions===orr.total_including_inherited&&equal(cp.inputs[other].cursor,oc)&&equal(cp.inputs[other].result,orr),"Other offset remains completely typed and reconciled");
 return {cp,full,cursor,result,decisions};
}
function priorBatch(x,o,intent){
 const names=fs.existsSync(RUNS)?fs.readdirSync(RUNS).filter(n=>/^v18_production_batch_[1-9][0-9]*\.claim\.json$/.test(n)):[];
 const ordinals=names.map(n=>Number(n.slice("v18_production_batch_".length,n.indexOf(".claim.json")))).sort((a,b)=>a-b);
 assert(ordinals.length===o.ordinal-1&&ordinals.every((n,i)=>n===i+1),"Unique contiguous global batch ordinal; no unresolved or later claim");
 if(o.ordinal===1){assert(intent.previous_batch===null,"First batch must have no previous batch");return null;}
 const n=o.ordinal-1,k=keys(0,n),c=jsonFile(k.claim),out=jsonFile(k.outcome),claim=c.value,outcome=out.value;
 assert(claim.schema==="p196-native-v18-production-claim-v1"&&claim.ordinal===n&&claim.status==="CLAIMED_NEVER_AUTO_RETRY","Exact preceding permanent claim");
 assert(outcome.schema==="p196-native-v18-production-outcome-v1"&&outcome.status==="COMPLETED"&&outcome.ordinal===n&&outcome.claim_sha256===c.sha256,"Incomplete or interrupted batch requires explicit recovery; never retry it");
 const attempt=x.s.load(k.attempt),receipt=x.s.load(k.receipt);
 assert(attempt?.status==="COMPLETED"&&attempt.outcome_sha256===out.sha256&&attempt.claim_sha256===c.sha256&&receipt?.claim_sha256===c.sha256&&valueHash(receipt)===outcome.receipt_lossless_sha256,"Complete durable predecessor receipts");
 const p=intent.previous_batch;
 assert(p?.ordinal===n&&p.claim_sha256===c.sha256&&p.outcome_sha256===out.sha256&&p.receipt_sha256===sha(canonical(receipt)),"Exact previous batch binding");
 const exit=p.collected_exit,ref=externalReference(exit?.reference),record=exit?.record;
 assert(plain(record)&&sha(canonical(record))===ref.sha256&&record.schema==="p196-native-v18-production-collected-exit-v1"&&record.status==="PROCESS_EXIT_COLLECTED"&&record.ordinal===n&&record.exit_code===0&&record.outcome_sha256===out.sha256&&Number.isSafeInteger(record.session_id),"Actual collected preceding process exit required; PID absence is insufficient");
 return {ordinal:n,claim_sha256:c.sha256,outcome_sha256:out.sha256,receipt_sha256:p.receipt_sha256,collected_exit:exit};
}
function sourcePins(x,intent){
 assert(typeof intent.runner_source_key==="string"&&intent.runner_source_key.length>0&&typeof intent.publisher_source_key==="string"&&intent.publisher_source_key.length>0&&intent.runner_source_key!==intent.publisher_source_key,"Existing exact runner and publisher source keys");
 assert(new Set([FACTORY_KEY,PREFIX+"driver_source",PREFIX+"wire_source",intent.runner_source_key,intent.publisher_source_key]).size===5,"Distinct source-key namespaces");
 const pins={[FACTORY_KEY]:FACTORY_SHA,[PREFIX+"driver_source"]:DRIVER_SHA,[PREFIX+"wire_source"]:WIRE_SHA,[intent.runner_source_key]:RUNNER_SHA,[intent.publisher_source_key]:PUBLISHER_SHA};
 for(const [key,pin] of Object.entries(pins)){const source=x.s.load(key);assert(typeof source==="string"&&sha(source)===pin,"Installed exact source "+key);}
 const original=x.s.load(intent.runner_source_key),from=RUNNER_BUDGET_PROFILE.replaced_token_from,to=RUNNER_BUDGET_PROFILE.replaced_token_to;
 assert(original.split(from).length===2&&!original.includes(to),"Exactly one original budget guard");
 const runner=original.replace(from,to);
 assert(sha(runner)===RUNNER_BUDGET_PROFILE.executed_runner_sha256&&runner.replace(to,from)===original,"Exact one-token guard-only source inverse");
 return {pins,runner};
}
function validate(x,o,intent){
 assert(x.s.has("p196_native_v18_data_activation_completed"),"Completed native activation record required");
 const activation=x.s.load("p196_native_v18_data_activation_completed");
 assert(plain(activation)&&activation.status==="COMPLETED_DATA_ONLY_ACTIVATION"&&activation.models_created===0&&activation.new_search_decisions===0&&activation.raw_queries===0,"Exact data-only completed activation");
 assert(sha(canonical(activation))===intent.activation_record.sha256,"External activation reference binds the saved native activation record");
 const sources=sourcePins(x,intent),typed=typedActive(x,o),controls=verifyControls(x.s),snapshot=dataSnapshot(x,o);
 assert(equal(intent.input_bindings,snapshot.input_bindings)&&equal(intent.other_offset_bindings,snapshot.other_offset_bindings),"Exact externally frozen active inputs and other offset");
 assert(equal(intent.source_hashes,snapshot.source_hashes)&&intent.protected_store_sha256===snapshot.protected_store_sha256&&intent.protected_value_count===snapshot.protected_value_count,"Complete immutable source and protected-store map");
 assert(equal(intent.control_bindings,controls),"All four exact actual control receipts");
 const previous=priorBatch(x,o,intent);
 return {sources,typed,controls,snapshot,previous};
}
function saveIntent(o){
 const x=context(o);unclaimed(x);assert(!x.s.has(x.k.intent),"Intent is already saved");
 const intent=bareIntent(o);validate(x,o,intent);x.s.store(x.k.intent,intent);
 assert(equal(x.s.load(x.k.intent),intent),"Exact durable saved intent");
 return {status:"INTENT_DURABLY_SAVED_NO_SOURCE_EVALUATION",offset:o.offset,ordinal:o.ordinal,intent_sha256:o.intentSha,stored_intent_sha256:sha(canonical(intent))};
}
function inspect(o){
 const x=context(o);unclaimed(x);
 const sources=sourcePins(x,{runner_source_key:o.runnerKey,publisher_source_key:o.publisherKey}),typed=typedActive(x,o),controls=verifyControls(x.s),snapshot=dataSnapshot(x,o);
 const {protectedValues,...published}=snapshot;
 return {schema:"p196-native-v18-production-data-only-inspection-v1",status:"DATA_ONLY_READY_INPUT_SNAPSHOT_NO_INTENT_OR_CLAIM",offset:o.offset,ordinal:o.ordinal,executor_sha256:o.executorSha,
 runner_source_key:o.runnerKey,publisher_source_key:o.publisherKey,source_pins:sources.pins,runner_budget_profile:RUNNER_BUDGET_PROFILE,goal_id:GOAL,active_engine:ENGINE,total_including_inherited:typed.decisions,control_bindings:controls,...published,
 existing_batch_claims:fs.existsSync(RUNS)?fs.readdirSync(RUNS).filter(n=>/^v18_production_batch_[1-9][0-9]*\.claim\.json$/.test(n)).sort():[],source_evaluations:0,model_instances:0,store_writes:0};
}

function run(o){
 assert(!invocationStarted,"One batch invocation per process");
 const x=context(o);unclaimed(x);
 const intent=x.s.load(x.k.intent);
 assert(intent&&equal(intent,bareIntent(o)),"Separately saved exact external intent required");
 const v=validate(x,o,intent),initialCheckpoint=v.typed.cp,initialDecisions=v.typed.decisions;
 const claim={schema:"p196-native-v18-production-claim-v1",status:"CLAIMED_NEVER_AUTO_RETRY",ordinal:o.ordinal,offset:o.offset,
 claimed_at_utc:new Date().toISOString(),node_version:process.version,process_id:process.pid,executor_sha256:o.executorSha,adapter_sha256:ADAPTER_SHA,bootstrap_sha256:BOOTSTRAP_SHA,
 factory_sha256:FACTORY_SHA,runner_sha256:RUNNER_SHA,runner_budget_profile:RUNNER_BUDGET_PROFILE,publisher_sha256:PUBLISHER_SHA,goal_id:GOAL,active_engine:ENGINE,
 budget:intent.budget,activation_record:intent.activation_record,external_intent:intent.external_record,stored_intent_sha256:sha(canonical(intent)),
 input_bindings:v.snapshot.input_bindings,other_offset_bindings:v.snapshot.other_offset_bindings,control_bindings:v.controls,
 source_hashes_sha256:sha(canonical(v.snapshot.source_hashes)),protected_store_sha256:v.snapshot.protected_store_sha256,
 previous_batch:v.previous};
 saveNew(x.k.claim,canonical(claim));invocationStarted=true;
 const claimSha=sha(canonical(claim)),allowed=new Set([x.k.state,x.k.cursor,x.k.result,x.k.candidate,CHECKPOINT_KEY]);
 let sequence=0,lastEntrySha=null,phase="SEARCH",lastCursorDecisions=initialDecisions,latestCursor=null;
 const entries=[],texts=[];let sourceEvaluationStarted=false,savedFull=null,savedCursor=null,savedResult=null,savedCheckpoint=null,savedCandidate=null;
 function recordEntry(kind,key,value){
  const n=++sequence,payload=encode(value),entry={schema:"p196-native-v18-production-progress-v1",claim_sha256:claimSha,ordinal:o.ordinal,offset:o.offset,sequence:n,kind,key,
   created_at_utc:new Date().toISOString(),previous_entry_sha256:lastEntrySha,json_sha256:sha(canonical(value)),lossless_sha256:sha(canonical(payload)),encoded_value:payload};
  const file=path.join(x.k.progress,String(n).padStart(8,"0")+"."+kind+".json"),text=canonical(entry);
  saveNew(file,text);const summary={sequence:n,kind,key,path:file,entry_sha256:sha(text),json_sha256:entry.json_sha256,lossless_sha256:entry.lossless_sha256};
  entries.push(summary);lastEntrySha=summary.entry_sha256;return summary;
 }
 function exactPacket(value){
  assert(value?.driver_schema===DRIVER_SCHEMA&&Number.isSafeInteger(value.stats?.decisions)&&value.stats.decisions>=initialDecisions,"Typed bounded batch packet");
  for(const key of ["originalCompatibleProof","originalCompatibleBinding","originalCompatibleDriverBinding"])assert(equal(value[key],v.typed.cursor[key]),"Retained proof/binding "+key);
 }
 function runnerLoad(key){
  assert(typeof key==="string"&&key.length>0,"Exact store key");
  const value=x.s.load(key);
  if(own(v.snapshot.protectedValues,key))assert(valueHash(value)===v.snapshot.protectedValues[key],"Protected value changed before load "+key);
  else if(!allowed.has(key))assert(!x.s.has(key),"Unexpected or private executor metadata load "+key);
  return value;
 }
 function runnerStore(key,value){
  assert(allowed.has(key),"Runner write outside selected offset and complete checkpoint");
  let nextPhase=phase;
  if(key===x.k.state){
   assert(phase==="SEARCH"&&savedFull===null,"Single final full-state write after callbacks");exactPacket(value);
   assert(value.stats.decisions>=lastCursorDecisions,"Final full state cannot precede saved progress");nextPhase="FULL";
  }else if(key===x.k.cursor){
   assert(phase==="SEARCH"||phase==="FULL","Cursor write order");exactPacket(value);
   assert(value.stats.decisions>=lastCursorDecisions,"Saved callback cursor counters are monotone");
   if(phase==="FULL"){assert(value.stats.decisions===savedFull.stats.decisions,"Final full/cursor counter identity");nextPhase="CURSOR";}
  }else if(key===x.k.result){
   assert(phase==="CURSOR"&&savedResult===null&&value?.goal_id===GOAL&&value.right_witness_constructed===false,"Single typed final result");
   assert(value.total_including_inherited===savedCursor.stats.decisions&&value.total_including_inherited===savedFull.stats.decisions,"Complete result/full/cursor counters");
   assert(Number.isInteger(value.last_batch?.new_decisions)&&value.last_batch.new_decisions===value.total_including_inherited-initialDecisions&&value.last_batch.new_decisions>=0,"Actual bounded-batch decision delta");
   nextPhase="RESULT";
  }else if(key===CHECKPOINT_KEY){
   assert(phase==="RESULT"&&savedCheckpoint===null,"Single complete checkpoint after result");
   const expected={...initialCheckpoint,inputs:{...initialCheckpoint.inputs,[o.offset]:{...initialCheckpoint.inputs[o.offset],result:savedResult,cursor:savedCursor}}};
   assert(equal(value,expected),"Complete checkpoint may change only selected result and cursor");nextPhase="CHECKPOINT";
  }else{
   assert(phase==="CHECKPOINT"&&savedCandidate===null&&savedResult.status==="CANDIDATE_PENDING_LEAN","Only the actual pending candidate may be recorded");
   assert(value?.goal_id===GOAL&&value.candidate_scope==="LEFT_ROWS_PENDING_LEAN_AND_NONEMPTY_SAME_CARRY_RIGHT"&&equal(value.full,savedFull)&&equal(value.compact,savedCursor)&&equal(value.result,savedResult)&&Array.isArray(value.rows)&&value.rows.length===228,"Exact pending candidate scope and packets");
   nextPhase="CANDIDATE";
  }
  const item=recordEntry("store",key,value);
  x.s.store(key,value);
  assert(valueHash(x.s.load(key))===item.lossless_sha256,"Durable value readback");
  const committed={schema:"p196-native-v18-production-progress-commit-v1",status:"DURABLY_COMMITTED",claim_sha256:claimSha,sequence:item.sequence,key,entry_sha256:item.entry_sha256,lossless_sha256:item.lossless_sha256};
  saveNew(path.join(x.k.progress,String(item.sequence).padStart(8,"0")+".committed.json"),canonical(committed));
  item.committed_sha256=sha(canonical(committed));phase=nextPhase;
  if(key===x.k.state)savedFull=x.s.load(key);
  if(key===x.k.cursor){lastCursorDecisions=value.stats.decisions;latestCursor={...item,decisions:lastCursorDecisions};if(nextPhase==="CURSOR")savedCursor=x.s.load(key);}
  if(key===x.k.result)savedResult=x.s.load(key);
  if(key===CHECKPOINT_KEY)savedCheckpoint=x.s.load(key);
  if(key===x.k.candidate)savedCandidate=x.s.load(key);
 }
 function collectText(value){
  const item=recordEntry("text",null,value);texts.push(item);
 }
 try{
  x.s.store(x.k.attempt,{...claim,status:"RUNNING",claim_sha256:claimSha});
  // All stored-source evaluation occurs only after the permanent fsynced claim.
  sourceEvaluationStarted=true;
  const runner=Function("load","store","text",'"use strict"; return ('+v.sources.runner+');')(runnerLoad,runnerStore,collectText);
  assert(typeof runner==="function","Exact reviewed runner must be callable");
  const returned=runner(o.offset,intent.budget.milliseconds,intent.budget.max_decisions);
  assert(returned===undefined,"Exact synchronous reviewed runner returns no independent result");
  assert(phase==="CHECKPOINT"||phase==="CANDIDATE","Complete final full/cursor/result/checkpoint sequence required");
  assert(savedResult.status==="CANDIDATE_PENDING_LEAN"?phase==="CANDIDATE":phase==="CHECKPOINT","Candidate recording matches actual result");
  assert(texts.length===1&&latestCursor!==null,"Exactly one reviewed summary and a durable final cursor");
  const after=dataSnapshot(x,o);
  assert(equal(after.protectedValues,v.snapshot.protectedValues)&&equal(after.source_hashes,v.snapshot.source_hashes),"Every original protected value and source key is unchanged");
  assert(equal(after.other_offset_bindings,v.snapshot.other_offset_bindings),"Other offset remains byte-bound unchanged");
  assert(equal(verifyControls(x.s),v.controls),"All four accepted control records remain unchanged");
  assert(equal(x.s.load(x.k.intent),intent),"Original batch intent remains unchanged");
  const receipt={schema:"p196-native-v18-production-receipt-v1",status:"COMPLETED",ordinal:o.ordinal,offset:o.offset,claim_sha256:claimSha,
   goal_id:GOAL,active_engine:ENGINE,activation_record:intent.activation_record,budget:intent.budget,
   executor_sha256:o.executorSha,runner_sha256:RUNNER_SHA,runner_budget_profile:RUNNER_BUDGET_PROFILE,factory_sha256:FACTORY_SHA,publisher_sha256:PUBLISHER_SHA,
   external_intent:intent.external_record,stored_intent_sha256:sha(canonical(intent)),initial_input_bindings:v.snapshot.input_bindings,
   actual_output_bindings:after.input_bindings,initial_decisions:initialDecisions,total_decisions:savedResult.total_including_inherited,
   new_decisions:savedResult.last_batch.new_decisions,result_status:savedResult.status,right_witness_constructed:false,
   latest_saved_cursor:latestCursor,progress_entries:entries,text_entries:texts,progress_chain_tail_sha256:lastEntrySha,
   other_offset_unchanged:true,all_source_keys_unchanged:true,all_protected_values_unchanged:true,control_bindings:v.controls,
   public_publisher_invoked:false,automatic_retry:false,finished_at_utc:new Date().toISOString()};
  assert(!x.s.has(x.k.receipt),"Receipt is create-only");x.s.store(x.k.receipt,receipt);
  const outcome={schema:"p196-native-v18-production-outcome-v1",status:"COMPLETED",ordinal:o.ordinal,offset:o.offset,claim_sha256:claimSha,
   receipt_sha256:sha(canonical(receipt)),receipt_lossless_sha256:valueHash(receipt),actual_output_bindings:after.input_bindings,
   latest_saved_cursor:latestCursor,finished_at_utc:receipt.finished_at_utc};
  saveNew(x.k.outcome,canonical(outcome));
  x.s.store(x.k.attempt,{...claim,status:"COMPLETED",claim_sha256:claimSha,receipt_sha256:outcome.receipt_sha256,outcome_sha256:sha(canonical(outcome)),finished_at_utc:receipt.finished_at_utc});
  return outcome;
 }catch(error){
  const failure={schema:"p196-native-v18-production-outcome-v1",status:"ERROR_NO_AUTOMATIC_RETRY",ordinal:o.ordinal,offset:o.offset,claim_sha256:claimSha,
   finished_at_utc:new Date().toISOString(),error:{name:error.name,message:error.message,stack:error.stack},last_completed_phase:phase,
   latest_saved_cursor:latestCursor,progress_entries:entries,text_entries:texts,progress_chain_tail_sha256:lastEntrySha,
   recovery_requirement:"Preserve the exact claim, all write-ahead entries and native journal. Reconcile the newest committed cursor and complete checkpoint externally before any separately reviewed continuation. Never repeat this ordinal or infer unsaved work.",
   source_evaluation_started:sourceEvaluationStarted};
  try{failure.actual_output_bindings=dataSnapshot(x,o).input_bindings;failure.latest_durable_cursor_binding=failure.actual_output_bindings.cursor;}catch(e){failure.snapshot_error=e.message;}
  try{x.s.store(x.k.attempt,{...claim,status:"ERROR_NO_AUTOMATIC_RETRY",claim_sha256:claimSha,error:failure.error,latest_saved_cursor:latestCursor,progress_entries:entries});
   if(!fs.existsSync(x.k.outcome))saveNew(x.k.outcome,canonical(failure));
  }catch(e){error.persistence_error=e.message;}
  error.claim_path=x.k.claim;throw error;
 }
}
module.exports=Object.freeze({inspect,saveIntent,run});
if(require.main===module){
 try{
  const command=process.argv[2],o=argumentsOf(process.argv.slice(3)),commands={inspect,"save-intent":saveIntent,run};
  assert(own(commands,command),"Exact inspect, save-intent or run command");
  process.stdout.write(canonical(commands[command](o)));
 }catch(error){
  process.stderr.write(canonical({status:"REJECTED_OR_INTERRUPTED_NO_AUTOMATIC_RETRY",error:error.message,claim:error.claim_path||null,persistence_error:error.persistence_error||null}));
  process.exitCode=1;
 }
}
