"use strict";
// Data-only serial boundary transport. No stored source evaluation or journal writes.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const ROOT="/home/runner/work/_temp/p196_hosted_v18_production01";
const ADAPTER=path.join(ROOT,"native_adapter_sequential_keys.cjs"),BOOTSTRAP=path.join(ROOT,"bootstrap_store.json"),JOURNAL=path.join(ROOT,"native_journal");
const ADAPTER_SHA="a327c388790d8dd07dd18001043b958b30ec58af15b76f0590b4e633abdf2030";
const BOOTSTRAP_SHA="70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163";
const FACTORY_KEY="p196_make_original_compatible17413_v18_parent_source",FACTORY_SHA="3d697e2c7bf957cc02cd3fec68c6dbee78f65c18671bc7792aaca5a50e228e95";
const RUNNER_SHA="b3f5a37e07d59d4f03e3665b10457a51eb27b20862e51b9b20856f623646873d",PUBLISHER_SHA="521fe17b3fad4801d9e4968aaa7400b49c00175ff80c4d2dcf88280ddacf7125";
const DRIVER_SHA="2f0a0ccf6e7987d0d6144ca62b046e31f749a2026f0d88fde77f4dacf8b41d7d",WIRE_SHA="e328199c2c13dddd6861f6f32ae292f505bea3b962b278895134a473e9731c73";
const CHECKPOINT_KEY="p196_neutral_fixed_carry_checkpoint",GOAL="original-compatible-neutral-pair-nonempty-right";
const ENGINE="v14_remaining_odd_root_opening_boundary_certified_fourstep_word_inletcrt_additionalboxes_predecessor_target18prefix_targetsome_guard02_paircycle_opening_core03_original_compatible17413_goal_typed_v18";
const DRIVER_SCHEMA="neutral-global-q-mass-tail-remaining-odd-opening-boundary-certified-fourstep-word-inlet-crt-additional-boxes-predecessor-target18-prefix-target-some-guard02-pair-cycle-opening-core03-original-compatible17413-goal-search-v18";
const PREFIX="p196_original_compatible17413_v18_",RUNS=path.join(JOURNAL,"runs");
const sha=x=>crypto.createHash("sha256").update(x).digest("hex"),canonical=x=>JSON.stringify(x)+"\n";
const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k),assert=(ok,m)=>{if(!ok)throw Error(m);};
const plain=x=>x!==null&&typeof x==="object"&&!Array.isArray(x)&&(Object.getPrototypeOf(x)===Object.prototype||Object.getPrototypeOf(x)===null);
const isHash=x=>typeof x==="string"&&/^[a-f0-9]{64}$/.test(x);

const EXECUTOR_SHA="aaeb7aba7696bf4b7a24ceea18ae4d34e3fa7eef7fe0591348d596fbd4f7bbea";
const BUDGET_EXECUTOR_SHA="f63561facbce23b998cd4fae90f6e03ecbfba79aa1d230f7921c9ddf8c8727e1";
const RUNNER_BUDGET_PROFILE=Object.freeze({"schema":"p196-v18-runner-budget-guard-only-v1","stored_runner_sha256":"b3f5a37e07d59d4f03e3665b10457a51eb27b20862e51b9b20856f623646873d","executed_runner_sha256":"801e5370afb1cabe0e2aab6439a08800e99da76c8019fad7e31b1b3a5595ea6a","replaced_token_from":"millis>55000","replaced_token_to":"millis>300000","original_maximum_milliseconds":55000,"maximum_milliseconds":300000,"maximum_decisions":10000,"stored_source_keys_unchanged":true,"computational_body_unchanged":true});
function safeFile(relative){
 assert(typeof relative==="string"&&relative.length>0&&!relative.includes("\\")&&!relative.includes("\0")&&!path.isAbsolute(relative)&&relative.split("/").every(p=>p!==""&&p!=="."&&p!==".."),"Exact relative file path");
 const file=path.join(ROOT,relative);assert(file.startsWith(ROOT+"/"),"File stays inside isolated root");
 let cur=ROOT;for(const p of relative.split("/")){cur=path.join(cur,p);assert(!fs.lstatSync(cur).isSymbolicLink(),"No symlink path");}
 assert(fs.lstatSync(file).isFile(),"Regular file");return file;
}
function jsonFile(file){
 const st=fs.lstatSync(file);assert(st.isFile()&&!st.isSymbolicLink()&&st.size<=8*1024*1024,"Bounded regular JSON");
 const b=fs.readFileSync(file),text=b.toString("utf8");assert(Buffer.from(text,"utf8").equals(b),"Exact UTF-8");
 const value=JSON.parse(text);assert(canonical(value)===text,"Canonical JSON required");return {text,value,sha256:sha(b)};
}
function exactFile(pin){
 assert(plain(pin)&&isHash(pin.sha256),"Exact local file pin");const out=jsonFile(safeFile(pin.path));assert(out.sha256===pin.sha256,"Pinned local JSON identity");return out;
}
function externalReference(r){
 assert(plain(r)&&r.repository==="taco-jpg/p196-algorithm"&&/^[a-f0-9]{40}$/.test(r.commit||"")&&typeof r.path==="string"&&r.path.startsWith("research/checkpoints/")&&!r.path.split("/").includes("..")&&isHash(r.sha256),"Exact immutable external reference");return r;
}
function open(){
 assert(sha(fs.readFileSync(ADAPTER))===ADAPTER_SHA,"Exact unchanged adapter");
 assert(sha(fs.readFileSync(path.join(ROOT,"v18_production_batch_once.cjs")))===EXECUTOR_SHA,"Exact unchanged executor");
 const a=require(ADAPTER);assert(a.PINS.bootstrap===BOOTSTRAP_SHA,"Exact bootstrap identity");
 return a.openStore({bootstrap:BOOTSTRAP,journal:JOURNAL,readOnly:true});
}
function keys(offset,ordinal){
 assert([0,2].includes(offset)&&Number.isSafeInteger(ordinal)&&ordinal>=1,"Exact offset and positive global ordinal");
 const tag="v18_production_batch_"+ordinal;
 return {state:PREFIX+"state"+offset,cursor:PREFIX+"compact"+offset,result:PREFIX+"result"+offset,candidate:PREFIX+"candidate"+offset,
 intent:PREFIX+"native_batch_intent_"+ordinal,attempt:"p196_native_v18_production_batch_attempt_"+ordinal,receipt:"p196_native_v18_production_batch_receipt_"+ordinal,
 claim:path.join(RUNS,tag+".claim.json"),outcome:path.join(RUNS,tag+".outcome.json"),progress:path.join(RUNS,tag+".progress"),tag};
}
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
function sourcePins(x,intent){
 assert(typeof intent.runner_source_key==="string"&&intent.runner_source_key.length>0&&typeof intent.publisher_source_key==="string"&&intent.publisher_source_key.length>0&&intent.runner_source_key!==intent.publisher_source_key,"Existing exact runner and publisher source keys");
 assert(new Set([FACTORY_KEY,PREFIX+"driver_source",PREFIX+"wire_source",intent.runner_source_key,intent.publisher_source_key]).size===5,"Distinct source-key namespaces");
 const pins={[FACTORY_KEY]:FACTORY_SHA,[PREFIX+"driver_source"]:DRIVER_SHA,[PREFIX+"wire_source"]:WIRE_SHA,[intent.runner_source_key]:RUNNER_SHA,[intent.publisher_source_key]:PUBLISHER_SHA};
 for(const [key,pin] of Object.entries(pins)){const source=x.s.load(key);assert(typeof source==="string"&&sha(source)===pin,"Installed exact source "+key);}
 return {pins,runner:x.s.load(intent.runner_source_key)};
}

function ordinalWindow(cfg){
 const first=cfg.first_completed_ordinal,count=cfg.maximum_additional_batches,last=first+count;
 assert(Number.isSafeInteger(first)&&first>=1&&Number.isSafeInteger(count)&&count>=1&&count<=10&&Number.isSafeInteger(last),"Reviewed completed ordinal and at most ten additional global ordinals");
 return {first,last};
}
function boundary(cfg){
 const window=ordinalWindow(cfg);
 assert(cfg.schema==="p196-hosted-v18-serial-boundary-config-v1"&&Number.isSafeInteger(cfg.ordinal)&&cfg.ordinal>=window.first&&cfg.ordinal<=window.last,"Exact ordinal inside the reviewed continuation window");
 const n=cfg.ordinal,s=open(),k=keys(0,n);
 const names=fs.readdirSync(RUNS).filter(f=>/^v18_production_batch_[1-9][0-9]*\.claim\.json$/.test(f));
 const ordinals=names.map(f=>Number(f.slice("v18_production_batch_".length,f.indexOf(".claim.json")))).sort((a,b)=>a-b);
 assert(ordinals.length===n&&ordinals.every((v,i)=>v===i+1),"No missing, unresolved or later global claim");
 for(const i of ordinals){
  const p=keys(0,i),c=jsonFile(p.claim),o=jsonFile(p.outcome);
  assert(c.value.schema==="p196-native-v18-production-claim-v1"&&c.value.status==="CLAIMED_NEVER_AUTO_RETRY"&&c.value.ordinal===i,"Exact retained claim");
  assert(o.value.schema==="p196-native-v18-production-outcome-v1"&&o.value.status==="COMPLETED"&&o.value.ordinal===i&&o.value.claim_sha256===c.sha256,"All retained outcomes are completed");
 }
 const cf=jsonFile(k.claim),of=jsonFile(k.outcome),claim=cf.value,outcome=of.value,offset=claim.offset;
 assert(offset===0||offset===2,"Predecessor offset");
 const selected=keys(offset,n),x={s,k:selected},intent=s.load(selected.intent),attempt=s.load(selected.attempt),receipt=s.load(selected.receipt);
 assert(plain(intent)&&intent.ordinal===n&&intent.offset===offset&&sha(canonical(intent))===claim.stored_intent_sha256,"Exact retained predecessor intent");
 assert(equal(intent.external_record,claim.external_intent),"Original external intent remains bound");
 const bare={...intent};delete bare.external_record;
 assert(sha(canonical(bare))===claim.external_intent.sha256,"Original bare intent hash");
 assert(attempt?.status==="COMPLETED"&&attempt.claim_sha256===cf.sha256&&attempt.outcome_sha256===of.sha256,"Exact completed attempt");
 assert(receipt?.schema==="p196-native-v18-production-receipt-v1"&&receipt.status==="COMPLETED"&&receipt.ordinal===n&&receipt.offset===offset&&receipt.claim_sha256===cf.sha256,"Exact completed receipt");
 assert(sha(canonical(receipt))===outcome.receipt_sha256&&valueHash(receipt)===outcome.receipt_lossless_sha256&&attempt.receipt_sha256===outcome.receipt_sha256,"Canonical and lossless receipt links");
 assert(receipt.other_offset_unchanged===true&&receipt.all_source_keys_unchanged===true&&receipt.all_protected_values_unchanged===true&&receipt.automatic_retry===false&&receipt.public_publisher_invoked===false,"Exact completed integrity assertions");
 if(intent.executor_sha256===EXECUTOR_SHA){
  assert(claim.executor_sha256===EXECUTOR_SHA&&receipt.executor_sha256===EXECUTOR_SHA&&!own(intent,"runner_budget_profile")&&!own(claim,"runner_budget_profile")&&!own(receipt,"runner_budget_profile"),"Exact retained original executor history");
 }else{
  assert(intent.executor_sha256===BUDGET_EXECUTOR_SHA&&claim.executor_sha256===BUDGET_EXECUTOR_SHA&&receipt.executor_sha256===BUDGET_EXECUTOR_SHA&&equal(intent.runner_budget_profile,RUNNER_BUDGET_PROFILE)&&equal(claim.runner_budget_profile,RUNNER_BUDGET_PROFILE)&&equal(receipt.runner_budget_profile,RUNNER_BUDGET_PROFILE),"Exact completed guard-only budget executor and all effective-source bindings");
 }
 assert(intent.runner_sha256===RUNNER_SHA&&claim.runner_sha256===RUNNER_SHA&&receipt.runner_sha256===RUNNER_SHA&&equal(intent.budget,claim.budget)&&equal(intent.budget,receipt.budget),"Original stored runner and exact claimed budget retained");
 const snapshot=dataSnapshot(x,{offset,ordinal:n}),controls=verifyControls(s);sourcePins(x,intent);
 assert(equal(snapshot.input_bindings,outcome.actual_output_bindings)&&equal(snapshot.input_bindings,receipt.actual_output_bindings),"Current saved outputs exactly equal completed outcome");
 assert(equal(snapshot.other_offset_bindings,intent.other_offset_bindings)&&equal(snapshot.source_hashes,intent.source_hashes)&&snapshot.protected_store_sha256===intent.protected_store_sha256&&snapshot.protected_value_count===intent.protected_value_count,"Previous protected values and other offset remain unchanged");
 assert(equal(controls,intent.control_bindings)&&equal(controls,receipt.control_bindings),"Four actual controls reused unchanged");
 const activation=s.load("p196_native_v18_data_activation_completed");
 assert(activation?.status==="COMPLETED_DATA_ONLY_ACTIVATION"&&activation.models_created===0&&activation.new_search_decisions===0&&activation.raw_queries===0&&sha(canonical(activation))===intent.activation_record.sha256,"Original accepted activation retained");
 const ef=exactFile(cfg.child_exit),e=ef.value;
 assert(e.schema==="p196-hosted-v18-collected-child-exit-v1"&&e.status==="PROCESS_EXIT_COLLECTED"&&e.physical_run_command===true&&e.exit_code===0&&Number.isSafeInteger(e.session_id)&&e.session_id>0&&Number.isSafeInteger(e.process_id)&&e.process_id>0,"Actual successful wait-collected physical child");
 const stdout=fs.readFileSync(safeFile(cfg.stdout_path)),stderr=fs.readFileSync(safeFile(cfg.stderr_path));
 assert(sha(stdout)===e.stdout_sha256&&sha(stderr)===e.stderr_sha256&&stdout.equals(Buffer.from(of.text,"utf8")),"Actual physical stdout is the exact saved completed outcome");
 assert(plain(cfg.exit_provenance),"Explicit original exit provenance");
 const nativeExit={schema:"p196-native-v18-production-collected-exit-v1",status:"PROCESS_EXIT_COLLECTED",ordinal:n,offset,exit_code:0,outcome_sha256:of.sha256,session_id:e.session_id,process_id:e.process_id,
  original_collected_exit:{path:cfg.child_exit.path,sha256:ef.sha256,schema:e.schema,stdout_sha256:e.stdout_sha256,stderr_sha256:e.stderr_sha256},provenance:cfg.exit_provenance};
 const stop=[];
 if(["EXHAUSTED_COMPUTATIONAL_ONLY","CANDIDATE_PENDING_LEAN"].includes(receipt.result_status))stop.push(receipt.result_status);
 if(snapshot.input_bindings.candidate.present)stop.push("SAVED_CANDIDATE");
 if(snapshot.input_bindings.full.json_sha256===claim.input_bindings.full.json_sha256)stop.push("UNCHANGED_SELECTED_FULL_STATE_HASH");
 if(receipt.new_decisions===0)stop.push("ZERO_NEW_DECISIONS_CONSERVATIVE_STOP");
 assert(Number.isSafeInteger(receipt.new_decisions)&&receipt.new_decisions>=0&&receipt.total_decisions===receipt.initial_decisions+receipt.new_decisions,"Actual complete decision delta");
 return {schema:"p196-hosted-v18-serial-boundary-inspection-v1",status:"COMPLETED_PREDECESSOR_DATA_BOUND",ordinal:n,offset,claim_sha256:cf.sha256,outcome_sha256:of.sha256,receipt_sha256:outcome.receipt_sha256,receipt_lossless_sha256:outcome.receipt_lossless_sha256,
  actual_output_bindings:snapshot.input_bindings,other_offset_bindings:snapshot.other_offset_bindings,source_hashes:snapshot.source_hashes,control_bindings:controls,activation_record:intent.activation_record,
  total_decisions:receipt.total_decisions,new_decisions:receipt.new_decisions,result_status:receipt.result_status,stop_reasons:stop,native_collected_exit:nativeExit,source_evaluations:0,models_created:0,store_writes:0};
}

function makeIntent(cfg){
 assert(cfg.schema==="p196-hosted-v18-serial-intent-config-v1","Exact serial intent configuration");
 const window=ordinalWindow(cfg);
 const bf=exactFile(cfg.boundary),sf=exactFile(cfg.inspection),tf=exactFile(cfg.template),b=bf.value,s=sf.value,t=tf.value;
 assert(b.schema==="p196-hosted-v18-serial-boundary-inspection-v1"&&b.status==="COMPLETED_PREDECESSOR_DATA_BOUND"&&Number.isSafeInteger(b.ordinal)&&b.ordinal>=window.first&&b.ordinal<window.last&&b.stop_reasons.length===0,"Only a completed continuing predecessor inside the reviewed window");
 assert(s.schema==="p196-native-v18-production-data-only-inspection-v1"&&s.status==="DATA_ONLY_READY_INPUT_SNAPSHOT_NO_INTENT_OR_CLAIM"&&s.ordinal===b.ordinal+1&&s.ordinal<=window.last&&s.offset===cfg.offset&&s.source_evaluations===0&&s.model_instances===0&&s.store_writes===0,"Fresh original data-only inspect");
 assert(cfg.offset===b.offset&&s.executor_sha256===BUDGET_EXECUTOR_SHA&&equal(s.runner_budget_profile,RUNNER_BUDGET_PROFILE),"Fixed offset and exact reviewed guard-only budget executor");
 assert(t.schema==="p196-native-v18-production-batch-intent-v1"&&t.status==="PREEXECUTION_INTENT_SAVED"&&t.ordinal===1&&t.offset===cfg.offset&&t.executor_sha256===EXECUTOR_SHA&&t.factory_sha256===FACTORY_SHA&&t.runner_sha256===RUNNER_SHA&&t.publisher_sha256===PUBLISHER_SHA,"Exact canonical original first intent template");
 assert(s.goal_id===t.goal_id&&s.active_engine===t.active_engine&&s.runner_source_key===t.runner_source_key&&s.publisher_source_key===t.publisher_source_key,"Original source namespace and goal");
 assert(equal(s.input_bindings,b.actual_output_bindings)&&equal(s.other_offset_bindings,b.other_offset_bindings)&&s.total_including_inherited===b.total_decisions,"Exact completed saved frontier");
 assert(equal(s.other_offset_bindings,t.other_offset_bindings)&&equal(s.source_hashes,t.source_hashes)&&equal(s.source_hashes,b.source_hashes)&&equal(s.control_bindings,t.control_bindings)&&equal(s.control_bindings,b.control_bindings),"Original sources, controls and other offset unchanged");
 const exitRef=externalReference(cfg.collected_exit_reference),boundaryRef=externalReference(cfg.boundary_manifest_reference),auth=externalReference(cfg.serial_authority);
 assert(sha(canonical(b.native_collected_exit))===exitRef.sha256,"Published exact preceding collected exit");
 assert(Number.isInteger(cfg.budget?.milliseconds)&&cfg.budget.milliseconds>=1&&cfg.budget.milliseconds<=300000&&Number.isInteger(cfg.budget.max_decisions)&&cfg.budget.max_decisions>=1&&cfg.budget.max_decisions<=10000,"Reviewed 300000ms/10000-decision runner budget");
 const intent={...t,executor_sha256:BUDGET_EXECUTOR_SHA,runner_budget_profile:RUNNER_BUDGET_PROFILE,offset:cfg.offset,ordinal:s.ordinal,budget:cfg.budget,
  input_bindings:s.input_bindings,other_offset_bindings:s.other_offset_bindings,source_hashes:s.source_hashes,protected_store_sha256:s.protected_store_sha256,protected_value_count:s.protected_value_count,control_bindings:s.control_bindings,
  previous_batch:{ordinal:b.ordinal,claim_sha256:b.claim_sha256,outcome_sha256:b.outcome_sha256,receipt_sha256:b.receipt_sha256,collected_exit:{reference:exitRef,record:b.native_collected_exit}},
  actual_preparation:{schema:"p196-hosted-v18-serial-actual-inspection-v1",snapshot_sha256:sf.sha256,inspection_exit_sha256:cfg.inspection_exit_sha256,completed_predecessor_manifest:boundaryRef},
  original_first_actual_preparation:t.actual_preparation,serial_authority:auth};
 assert(isHash(cfg.inspection_exit_sha256)&&!own(intent,"external_record"),"Bare exact next intent");
 return intent;
}
if(require.main===module){
 try{
  const [command,file,pin]=process.argv.slice(2);assert(process.argv.length===5&&["boundary","intent"].includes(command)&&isHash(pin),"Exact data-only command/configuration");
  const f=jsonFile(path.resolve(file));assert(f.sha256===pin,"Externally supplied configuration hash");
  process.stdout.write(canonical(command==="boundary"?boundary(f.value):makeIntent(f.value)));
 }catch(error){process.stderr.write(canonical({status:"SERIAL_DATA_BOUNDARY_REJECTED_NO_SOURCE_EVALUATION",error:error.message}));process.exitCode=1;}
}
