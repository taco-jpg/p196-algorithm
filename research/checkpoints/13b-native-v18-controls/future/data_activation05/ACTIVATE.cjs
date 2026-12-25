"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const ROOT="/workspace/scratch/13b237540e65/p196_native_recovery/q0_mass_frame_repair01";
const CP="p196_neutral_fixed_carry_checkpoint",BASE="p196_original_compatible17413_v18_publication_base";
const ACTIVE="v14_remaining_odd_root_opening_boundary_certified_fourstep_word_inletcrt_additionalboxes_predecessor_target18prefix_targetsome_guard02_paircycle_opening_core03_original_compatible17413_goal_typed_v18";
const GOAL="original-compatible-neutral-pair-nonempty-right",SCOPE="Selected original-compatible necessary subset only; not an isolated LEFT-cap exclusion or a P196 verdict";
const OLD="p196_neutral_pair_cycle_opening_core03_v16_",NEW="p196_original_compatible17413_v18_";
const sha=x=>crypto.createHash("sha256").update(x).digest("hex"),can=x=>JSON.stringify(x)+"\n",copy=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>can(a)===can(b);
const assert=(x,m)=>{if(!x)throw Error(m);};
function fileNew(p,t){const fd=fs.openSync(p,"wx",0o600);try{fs.writeFileSync(fd,t);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}}
function sync(p){const fd=fs.openSync(p,"r");try{fs.fsyncSync(fd);}finally{fs.closeSync(fd);}}
function readConfig(p,pin){const t=fs.readFileSync(p,"utf8"),c=JSON.parse(t);assert(can(c)===t&&sha(t)===pin,"Exact canonical external activation configuration");return c;}
function storeOpen(readOnly){assert(sha(fs.readFileSync(ROOT+"/native_adapter.cjs"))==="d4f6e13b8d7de9444bd320f03b452faf818ece0e668f255db4c4b6334b166752","Exact native adapter");return require(ROOT+"/native_adapter.cjs").openStore({readOnly});}
function validate(s,c){
 assert(c.schema==="p196-v18-data-activation-configuration-v1"&&c.status==="PREPARED_NO_ACTIVATION","Exact data-only activation scope");
 assert(sha(fs.readFileSync(__filename))===c.activation_source_sha256,"Externally pinned activation source");
 assert(sha(can(s.load(CP)))===c.input_checkpoint_sha256,"Unchanged complete core03 checkpoint");
 assert(eq(s.load(CP).absorbed_word_layer.production_holds.offsets,[0,2]),"Both original production holds");
 const requiredSources=["p196_original_compatible17413_v18_driver_source","p196_original_compatible17413_v18_wire_source","p196_original_compatible17413_v18_support_source","p196_original_compatible17413_v18_binding_text","p196_original_compatible17413_v18_proof_bundle_text","p196_make_original_compatible17413_v18_parent_source","p196_run_original_compatible17413_v18_one_offset_source","p196_prepare_original_compatible17413_v18_basecursor_live_source"];
 assert(c.source_pins&&eq(Object.keys(c.source_pins).sort(),[...requiredSources].sort()),"Exactly all eight source-pin keys required");
 for(const [k,pin]of Object.entries(c.source_pins))assert(typeof s.load(k)==="string"&&sha(s.load(k))===pin,"Exact installed source "+k);
 const allowedMetadata=["compatible_right_root_suffix_acceptance","original_root_third_last_acceptance","compatible_right_root_suffix_preparation"];
 assert(c.accepted_metadata&&eq(Object.keys(c.accepted_metadata).sort(),[...allowedMetadata].sort()),"Only the three reviewed acceptance metadata keys may be overlaid");
 assert(c.source_inputs&&eq(Object.keys(c.source_inputs),["0","2"]),"Exactly both frozen parent inputs required");
 for(const pins of Object.values(c.source_inputs))assert(eq(Object.keys(pins).sort(),["compact","result","state"]),"Exact full/compact/result input pin fields");
 assert(s.load("p196_untried_q0_forward_actual_attempt").status==="RUNTIME_REPLACED_OUTCOME_UNKNOWN_NO_REQUERY","Preserve unknown lost-query latch");
 for(const [off,pins]of Object.entries(c.source_inputs))for(const suffix of ["state","compact","result"])assert(sha(can(s.load(OLD+suffix+off)))===pins[suffix],"Exact retained parent "+suffix+off);
 for(const control of c.controls){
  const result=s.load(control.result_key),attempt=s.load(control.attempt_key),ct=fs.readFileSync(ROOT+"/native_journal/runs/"+control.claim_file,"utf8"),ot=fs.readFileSync(ROOT+"/native_journal/runs/"+control.outcome_file,"utf8"),outcome=JSON.parse(ot);
  assert(sha(can(result))===control.result_sha256&&sha(ct)===control.claim_sha256&&sha(ot)===control.outcome_sha256,"Exact completed control "+control.result_key);
  assert(attempt.status==="COMPLETED"&&attempt.result_sha256===control.result_sha256&&sha(can(attempt))===control.attempt_sha256,"Completed durable control attempt");
  assert(outcome.status==="COMPLETED_NOT_ACTIVATED"&&outcome.result_sha256===control.result_sha256&&(control.result_key===NEW+"migration_control_0"?(outcome.schema==="p196-native-v18-control-outcome-v1"&&outcome.kind==="migration"&&outcome.offset===0&&!Object.hasOwn(outcome,"claim_sha256")):outcome.claim_sha256===control.claim_sha256),"Completed actual outcome");
  assert(control.process_exit_observed.exit_code===0&&((Number.isInteger(control.process_exit_observed.session_id)&&control.process_exit_observed.session_id>0)||(typeof control.process_exit_observed.chunk_id==="string"&&control.process_exit_observed.chunk_id.length>0)),"Actual completed native command or collected session exit before data activation");
 }
 assert(c.controls.length===4&&new Set(c.controls.map(x=>x.result_key)).size===4,"Four distinct actual logical controls");
 for(const off of[0,2]){
  assert(c.controls.some(x=>x.result_key===NEW+"migration_control_"+off)&&c.controls.some(x=>x.result_key===NEW+"restore_sequence01_control_"+off),"Migration and restore per offset");
  for(const suffix of["state","compact","result"])assert(!s.has(NEW+suffix+off),"Previously unactivated target only");
 }
 assert(!s.has("p196_native_v18_data_activation_prepared")&&!s.has("p196_native_v18_data_activation_completed")&&!s.has(BASE),"New activation only; explicit recovery required after interruption");
}
function build(s,c){
 const prior=s.load(CP),cp=copy(prior),values={},receipt={status:"ALL_ACTUAL_CONTROLS_PASS",controls:copy(c.controls),new_search_decisions:0,models_created:0,raw_queries:0,right_witness_constructed:false};
 cp.previous_original_compatible17413_goal_driver=copy(cp.active_driver);
 cp.previous_original_compatible17413_goal_production_holds=copy(cp.absorbed_word_layer.production_holds);
 cp.previous_original_compatible_goal_preparation=copy(cp.original_compatible_goal_preparation);
 cp.active_engine=ACTIVE;
 const oldDriver=cp.active_driver;
 cp.active_driver={schema:s.load(NEW+"migration_control_0").full.driver_schema,parent_driver:oldDriver.schema,goal_id:GOAL,goal_scope:SCOPE,source_commit:c.source_publication.commit,source_path:c.source_publication.path,source_sha256:c.source_pins[NEW+"driver_source"],wire_source_sha256:c.source_pins[NEW+"wire_source"],factory_source_sha256:c.source_pins["p196_make_original_compatible17413_v18_parent_source"],runner_source_sha256:c.source_pins["p196_run_original_compatible17413_v18_one_offset_source"],publisher_source_sha256:c.source_pins["p196_prepare_original_compatible17413_v18_basecursor_live_source"],publisher_store_key:"p196_prepare_original_compatible17413_v18_basecursor_live_source",support_source_sha256:c.source_pins[NEW+"support_source"],prefix_binding_sha256:c.source_pins[NEW+"binding_text"],proof_bundle_sha256:c.source_pins[NEW+"proof_bundle_text"],source_peer:copy(c.source_peer),fixture_peer:copy(c.fixture_peer),fixed_pair_work_limit:2048,fixed_pair_layer_limit:512};
 for(const off of[0,2]){
  const m=s.load(NEW+"migration_control_"+off),r=s.load(NEW+"restore_sequence01_control_"+off),old=s.load(OLD+"result"+off),full=m.full,packet=m.packet;
  assert(m.status==="V18_ORIGINAL_COMPATIBLE17413_GOAL_MIGRATION_CONTROL_ONLY_INACTIVE"&&m.separate_parent_full_compact_validation===true,"Actual completed migration");
  assert(r.status==="PASS_ACTUAL_MAPPING_MIGRATION_FULL_COMPACT_WIRE_UNDO"&&r.new_search_decisions===0&&r.wire_roundtrip_checked===true,"Actual completed restore");
  assert(sha(can(full))===r.input_full_sha256&&sha(can(packet))===r.input_cursor_sha256&&m.cursor_sha256===r.input_cursor_sha256,"Exact validated migration outputs");
  assert(m.source_full_sha256===c.source_inputs[off].state&&m.source_cursor_sha256===c.source_inputs[off].compact,"Exact frozen parent frontier");
  assert(m.migration.new_search_decisions===0&&m.migration.new_variables===0&&m.migration.new_factors===0&&m.migration.old_choices_and_next_retained===true,"Data-only retained migration");
  assert(full.stats.decisions===old.total_including_inherited&&packet.stats.decisions===old.total_including_inherited&&(full.stack.length===packet.stack.length&&packet.stack.every((p,i)=>Object.keys(p).every(k=>Object.hasOwn(full.stack[i],k)&&eq(p[k],full.stack[i][k]))&&Object.keys(full.stack[i]).filter(k=>!Object.hasOwn(p,k)).every(k=>["mark","variable"].includes(k))))&&full.mode===packet.mode,"Counters and branch positions agree");
  assert(eq(prior.inputs[off].result,old)&&sha(can(prior.inputs[off].cursor))===c.source_inputs[off].compact,"Complete parent checkpoint agrees");
  const result={...copy(old),engine:ACTIVE,goal_id:GOAL,goal_scope:SCOPE,right_witness_constructed:false,source_comment:null,source_commit:c.source_publication.commit,source_sha256:cp.active_driver.source_sha256,pre_original_compatible_total:old.total_including_inherited,post_original_compatible_decisions:0,depth:packet.stack.length,mode:packet.mode,actual_original_compatible_restore:"PASS",original_compatible_migration:copy(m.migration),original_compatible_activation:copy(receipt),original_compatible_activation_source_cursor_sha256:m.source_cursor_sha256,original_compatible_activation_cursor_sha256:m.cursor_sha256};
  result.cut_stats={...result.cut_stats,original_compatible_evaluations:full.stats.originalCompatibleV18Evaluations??0,original_compatible_visits:full.stats.originalCompatibleV18Visits??0,original_compatible_reductions:full.stats.originalCompatibleV18Reductions??0,original_compatible_conflicts:full.stats.originalCompatibleV18Conflicts??0};
  values[NEW+"state"+off]=copy(full);values[NEW+"compact"+off]=copy(packet);values[NEW+"result"+off]=result;
  cp.inputs[off]={...cp.inputs[off],result:copy(result),cursor:copy(packet)};
 }
 cp.absorbed_word_layer.production_holds={...cp.absorbed_word_layer.production_holds,offsets:[],reason:"Both original-compatible V18 offsets released after completed actual migration and full/compact/wire/undo controls; all older holds remain recorded in history.",original_compatible17413_v18_migration:copy(receipt)};
 cp.original_compatible_goal_preparation={...cp.original_compatible_goal_preparation,status:"ACTUAL_CONTROLS_PASSED_SEPARATE_GOAL_ACTIVE",production_activated:true,source_publication:copy(c.source_publication),forbidden_prefixes:[[17,4,0],[17,4,1],[17,4,2],[17,4,3],[17,4,4],[17,4,5],[17,4,6],[17,4,7],[17,4,8],[17,4,13]],right_witness_constructed:false};
 cp.original_compatible17413_v18_layer={...copy(receipt),status:"ACTIVE_AFTER_ALL_ACTUAL_CONTROLS",source_publication:copy(c.source_publication),source_checkpoint_sha256:c.input_checkpoint_sha256,activation_source_sha256:c.activation_source_sha256};
 cp.previous_native_v18_preparation=copy(cp.native_v18_preparation);
 cp.native_v18_preparation={...cp.native_v18_preparation,status:"ALL_ACTUAL_CONTROLS_COMPLETE_DATA_ACTIVATED",completed_controls:4,production_activated:true,new_search_decisions:0,sequential_controls:copy(c.controls),sequential_source_installation:copy(c.sequential_source_installation),old_restore0_unchanged_retry_allowed:false,repair:"SEQUENTIAL_RESOURCE_REPAIR_COMPLETED_ACTUALLY"};
 for(const off of[0,2])for(const kind of["migration","restore"])cp.native_v18_preparation[kind+off]={status:"COMPLETED_ONCE",actual_control:copy(c.controls.find(x=>x.result_key===NEW+(kind==="migration"?"migration_control_":"restore_sequence01_control_")+off))};
 cp.native_reconnection01=copy(c.runtime_recovery);cp.environment={...cp.environment,native_host:"RESPONDING",active_node:"v24.24.0"};
 for(const[k,v]of Object.entries(c.accepted_metadata))cp[k]=copy(v);
 values[CP]=cp;return values;
}
function prepare(configFile,configPin,dest){
 assert(dest.startsWith(ROOT+"/")&&!fs.existsSync(dest),"Fresh repository-work destination");
 const c=readConfig(configFile,configPin),s=storeOpen(true);validate(s,c);const values=build(s,c),files={};
 const manifest={schema:"p196-v18-data-activation-plan-v1",status:"PREPARED_NOT_APPLIED",config_sha256:configPin,activation_source_sha256:c.activation_source_sha256,input_checkpoint_sha256:c.input_checkpoint_sha256,checkpoint_sha256:sha(can(values[CP])),new_search_decisions:0,models_created:0,raw_queries:0,entries:[]};
 let index=0;for(const[k,v]of Object.entries(values)){const name=k===CP?"CURRENT_CHECKPOINT.json":"VALUE_"+String(index++).padStart(2,"0")+".json",t=can(v);files[name]=t;manifest.entries.push({key:k,file:name,sha256:sha(t),bytes:Buffer.byteLength(t)});}
 files["CONFIG.json"]=can(c);files["PLAN.json"]=can(manifest);fs.mkdirSync(dest,{mode:0o700});for(const[n,t]of Object.entries(files))fileNew(path.join(dest,n),t);sync(dest);
 console.log(can({manifest,plan_sha256:sha(files["PLAN.json"]),directory:dest}).trimEnd());
}
function apply(dest,planPin,commit,basePath){
 assert(/^[a-f0-9]{40}$/.test(commit)&&basePath.startsWith("research/checkpoints/")&&!basePath.split("/").includes(".."),"Immutable publication reference");
 const mt=fs.readFileSync(path.join(dest,"PLAN.json"),"utf8"),m=JSON.parse(mt);assert(sha(mt)===planPin&&can(m)===mt&&m.status==="PREPARED_NOT_APPLIED","Exact prepared plan");
 const c=readConfig(path.join(dest,"CONFIG.json"),m.config_sha256),s=storeOpen(false);validate(s,c);const expected=build(s,c),entries=m.entries.map(x=>{const t=fs.readFileSync(path.join(dest,x.file),"utf8");assert(sha(t)===x.sha256&&Buffer.byteLength(t)===x.bytes&&t===can(expected[x.key]),"Exact planned value "+x.key);return {...x,text:t,value:JSON.parse(t)};});
 assert(entries.length===7&&eq(entries.map(x=>x.key),Object.keys(expected)),"All six typed records and complete checkpoint exactly once");
 const checkpoint=entries.find(x=>x.key===CP);assert(checkpoint.sha256===m.checkpoint_sha256,"Exact checkpoint base");
 const prepared={schema:"p196-v18-data-activation-actual-v1",status:"PREPARED_DURABLY_BEFORE_WRITES",plan_sha256:planPin,source_commit:commit,base_path:basePath,checkpoint_sha256:m.checkpoint_sha256,input_checkpoint_sha256:m.input_checkpoint_sha256,models_created:0,new_search_decisions:0,raw_queries:0};
 s.store("p196_native_v18_data_activation_prepared",prepared);
 for(const e of entries)s.store(e.key,e.value);
 s.store(BASE,{reference:{repository:"taco-jpg/p196-algorithm",commit,path:basePath,source_sha256:m.checkpoint_sha256},source_json:checkpoint.text});
 for(const e of entries)assert(sha(can(s.load(e.key)))===e.sha256,"Saved exact activated value "+e.key);
 for(const[off,pins]of Object.entries(c.source_inputs))for(const suffix of["state","compact","result"])assert(sha(can(s.load(OLD+suffix+off)))===pins[suffix],"Original source preserved");
 const done={...prepared,status:"COMPLETED_DATA_ONLY_ACTIVATION",entries:m.entries,controls:copy(c.controls),right_witness_constructed:false};
 s.store("p196_native_v18_data_activation_completed",done);console.log(can(done).trimEnd());
}
const[mode,...args]=process.argv.slice(2);if(mode==="prepare")prepare(...args);else if(mode==="apply")apply(...args);else throw Error("Exact prepare or apply command");
