"use strict";
const fs=require("fs"),crypto=require("crypto"),ROOT="/workspace/scratch/13b237540e65/p196_native_recovery/q0_mass_frame_repair01",T="/tmp/p196_native_continuation_13b/cloud_recovery_transfer01";
const sha=x=>crypto.createHash("sha256").update(x).digest("hex"),can=x=>JSON.stringify(x)+"\n",assert=(v,m)=>{if(!v)throw Error(m);};
const s=require(ROOT+"/native_adapter.cjs").openStore(),cpSha=sha(can(s.load("p196_neutral_fixed_carry_checkpoint")));
assert(cpSha==="cb70a0b521214a2d7d572f0d643615e1f7312ecd4b129198107d49bda15e1105","unchanged restored checkpoint");
assert(sha(can(s.load("p196_original_compatible17413_v18_migration_control_0")))==="1503c1ca956dea641e70c62f24e02d5f188e8573565ecf1d366bed68ee9a97cd","reuse actual migration0");
assert(!s.has("p196_native_v18_sequence01_source_installation_completed"),"new source installation only once");
const specs=[
["p196_check_original_compatible17413_v18_restore_sequence01_full_source","RESTORE_FULL_SOURCE.txt","a6fbaba6a1e2e924cc7f3eaf9eabf7dc5bfd9ca373ee618b2d20ffefce947740"],
["p196_check_original_compatible17413_v18_restore_sequence01_compact_source","RESTORE_COMPACT_SOURCE.txt","eadabc05807ca5bdb06f79e29e26fbd4021bc4de61a55eca66a578ac10efbb22"],
["p196_check_original_compatible17413_v18_restore_sequence01_aggregate_source","RESTORE_AGGREGATE_SOURCE.txt","b6e5bd2644531e78040491a2af77891498abac228041af7dacebc7d0a4e84613"],
["p196_check_original_compatible17413_v18_migration_sequence01_parent_source","MIGRATION_PARENT_SOURCE.txt","a04c8d617b2c791816738a37844e0c170fe546a0ce96c8cd5e8847b1effaec15"],
["p196_check_original_compatible17413_v18_migration_sequence01_migrate_source","MIGRATION_TARGET_SOURCE.txt","85c5c3c95abd8f26883b8fd3d1d7380bd9c1542c088a71c3b104afd7d925a423"]
],values={};
for(const[key,file,pin]of specs){assert(!s.has(key),"new key "+key);const text=fs.readFileSync(T+"/"+file,"utf8");assert(sha(text)===pin,"reviewed source "+file);values[key]=text;}
const workers={"v18_restore_stage_once.cjs":"b0bc35cd81e9b4a1ed624d37cd40165b810dfdf6593ae6bf3689384ac778a51e","v18_migration_stage_once.cjs":"2320f805f544ed26cb5c0ac0bed131100f68e223b1bb79d2044caac3e2583210"};
for(const[file,pin]of Object.entries(workers))assert(sha(fs.readFileSync(ROOT+"/"+file))===pin,"unchanged original fixed-path worker "+file);
const manifest={schema:"p196-v18-sequential-control-source-installation-v1",status:"EXACT_REVIEWED_SOURCES_INSTALLED_DATA_ONLY_CONTROLS_UNINVOKED",sources:specs.map(([key,file,sha256])=>({key,file,sha256})),workers,root_restore_peer:{commit:"c9229dd65bbfdfca061042c281840e030b0fc9b1",sha256:"df0fe8fea8c6bab9d643c3acc976f9deaa13415160857a66d9f8739cd2ee34c3"},root_migration_peer:{commit:"82f1d8614b724e70ca7cdf340879fbd9128ebe2f",sha256:"cb00914108892a93fcd59ca11f03eb251ab3cff0cf5d9d8c80fe97396db6aaf0"},runtime:process.version,checkpoint_sha256:cpSha,old_migration0_reused:true,old_restore0_claim_retained:true,source_functions_evaluated:0,models_created:0,production_activated:false};
s.store("p196_native_v18_sequence01_source_installation_prepared",{manifest,values});
for(const[k,v]of Object.entries(values)){s.store(k,v);assert(s.load(k)===v,"exact installed value "+k);}
s.store("p196_native_v18_sequence01_source_installation_completed",manifest);
assert(sha(can(s.load("p196_neutral_fixed_carry_checkpoint")))===cpSha,"checkpoint unchanged");
const text=can(manifest),fd=fs.openSync(T+"/SEQUENTIAL_SOURCE_INSTALLATION.json","wx",0o600);try{fs.writeFileSync(fd,text);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
console.log(can({status:manifest.status,manifest_sha256:sha(text),sources:specs.length,models:0,source_functions:0}).trimEnd());
