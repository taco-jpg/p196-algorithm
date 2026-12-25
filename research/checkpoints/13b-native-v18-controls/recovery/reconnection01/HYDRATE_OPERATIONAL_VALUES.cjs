"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const ROOT="/workspace/scratch/13b237540e65/p196_native_recovery/q0_mass_frame_repair01";
const transfer="/tmp/p196_native_continuation_13b/cloud_recovery_transfer01";
const sha=x=>crypto.createHash("sha256").update(x).digest("hex"),can=x=>JSON.stringify(x)+"\n",assert=(v,m)=>{if(!v)throw Error(m);};
const adapter=ROOT+"/native_adapter.cjs";
assert(sha(fs.readFileSync(adapter))==="d4f6e13b8d7de9444bd320f03b452faf818ece0e668f255db4c4b6334b166752","exact original adapter");
assert(sha(fs.readFileSync(ROOT+"/bootstrap_store.json"))==="70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163","exact original bootstrap");
const dataText=fs.readFileSync(transfer+"/OPERATIONAL_VALUES.json","utf8");
assert(sha(dataText)==="d4a3efe4ad9fab2117afe7cbaae81d4a8d5a4c769de56c6977b4f86d5099bcae","exact operational recovery values");
const values=JSON.parse(dataText).stores,meta=JSON.parse(fs.readFileSync(transfer+"/RECOVERY_METADATA.json","utf8"));
assert(Object.keys(values).length===39&&meta.value_count===39,"exact override count");
const s=require(adapter).openStore();assert(s.records().length===0,"fresh hydration only; never overwrite a surviving journal");
for(const[k,v]of Object.entries(values)){
 assert(sha(typeof v==="string"?v:can(v))===meta.value_pins[k],"published input pin "+k);
 s.store(k,v);
 assert(sha(typeof v==="string"?s.load(k):can(s.load(k)))===meta.value_pins[k],"actual journal value "+k);
}
for(const f of meta.permanent_claim_and_outcome_files)assert(sha(fs.readFileSync(ROOT+"/"+f.path))===f.sha256,"exact historical claim/outcome "+f.path);
assert(!s.has("p196_original_compatible17413_v18_restore_control_0"),"no invented old restore result");
assert(!s.has("p196_original_compatible17413_v18_migration_control_2"),"migration2 remains uninvoked");
assert(s.load("p196_native_v18_restore_attempt_0").status==="RUNNING","retain original interrupted-attempt bytes");
assert(s.load("p196_native_v18_restore0_interruption_exit137").actual_exit_code===137,"separate actual interruption retained");
assert(s.load("p196_untried_q0_forward_actual_attempt").status==="RUNTIME_REPLACED_OUTCOME_UNKNOWN_NO_REQUERY","lost raw query latch retained");
const cp=s.load("p196_neutral_fixed_carry_checkpoint");
assert(sha(can(cp))==="cb70a0b521214a2d7d572f0d643615e1f7312ecd4b129198107d49bda15e1105","complete current checkpoint");
assert(cp.inputs[0].cursor.mode==="branch"&&cp.inputs[2].cursor.mode==="branch","promoted core03 modes");
assert(cp.inputs[0].cursor.stats.decisions===128496&&cp.inputs[2].cursor.stats.decisions===128223,"physical totals unchanged");
const records=s.records().map(r=>({key:r.key,payload_sha256:r.payload_sha256,file_sha256:sha(fs.readFileSync(ROOT+"/native_journal/values/"+sha(r.key)+".json"))}));
const receipt={schema:"p196-native-reconnected-data-recovery-v1",status:"EXACT_PUBLISHED_OPERATIONAL_VALUES_HYDRATED_NO_MODEL_OR_QUERY",runtime_node:process.version,bootstrap_sha256:sha(fs.readFileSync(ROOT+"/bootstrap_store.json")),override_data_sha256:sha(dataText),current_checkpoint_sha256:sha(can(cp)),value_records:records,old_claim_outcome_files:meta.permanent_claim_and_outcome_files,native_directory_capture_claimed:false,native_temp_directory_was_missing:true,original_adapter_unchanged:true,stored_source_functions_evaluated:0,models_created:0,queries:0,new_search_decisions:0,old_restore0_result_invented:false,migration0_repeated:false,production_activation:false,physical_frontiers:[128496,128223],modes:["branch","branch"],P196_verdict:"UNRESOLVED"};
const text=can(receipt),out=transfer+"/ACTUAL_RECOVERY.json";const fd=fs.openSync(out,"wx",0o600);try{fs.writeFileSync(fd,text);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
console.log(can({status:receipt.status,node:process.version,records:records.length,total_values:s.keys().length,receipt_sha256:sha(text),models:0,queries:0,checkpoint_sha256:receipt.current_checkpoint_sha256}).trimEnd());
