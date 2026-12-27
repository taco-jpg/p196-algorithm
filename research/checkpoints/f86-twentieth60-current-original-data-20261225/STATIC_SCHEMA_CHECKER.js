function checkTwentiethOriginalSchemaRepair(F,H){
const d=JSON.parse(F["VERIFIER_SCHEMA_DELTA.json"]),s=JSON.parse(F["CURRENT_PRODUCER_BINDINGS.json"]),checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass}),fp=x=>H.fingerprint(x);
let x=F["prior/VERIFY_TWENTIETH60_ORIGINAL.DRAFT.js"];ck("baseline21731_exact",fp(x).bytes===21731&&fp(x).sha256==="28e888ceb6af3f4af525b2c77e9b3a8925abb9555c6171c97c48c071a626fb28");ck("exactly_two_operations",d.operations.length===2);
for(const[i,o]of d.operations.entries()){ck("forward_unique_"+i,x.split(o.before).length===2);x=x.replace(o.before,o.after);}ck("whole_forward",x===F["VERIFY_TWENTIETH60_ORIGINAL.js"]);
for(const[i,o]of [...d.operations].reverse().entries()){ck("inverse_unique_"+i,x.split(o.after).length===2);x=x.replace(o.after,o.before);}ck("whole_inverse",x===F["prior/VERIFY_TWENTIETH60_ORIGINAL.DRAFT.js"]);
ck("current_pin",fp(F["VERIFY_TWENTIETH60_ORIGINAL.js"]).sha256===d.current.sha256&&fp(F["VERIFY_TWENTIETH60_ORIGINAL.js"]).bytes===21751);
ck("actual_controller_whole_pin",fp(F["producer/run_gate.py.txt"]).sha256===s.current_native_producer.sha256);
ck("actual_workflow_whole_pin",fp(F["producer/WORKFLOW.yml"]).sha256===s.current_export_producer.sha256);
ck("native_schema_exact",F["producer/run_gate.py.txt"].includes("SCHEMA = 'p196-r64-fourteen-three-nine-seven-twentieth-native-v1'")&&F["VERIFY_TWENTIETH60_ORIGINAL.js"].includes('run.schema==="p196-r64-fourteen-three-nine-seven-twentieth-native-v1-receipt"'));
ck("export_schema_exact",F["producer/WORKFLOW.yml"].includes("'schema':'p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1'")&&F["VERIFY_TWENTIETH60_ORIGINAL.js"].includes('exported.schema==="p196-r64-fourteen-three-nine-seven-twentieth-evidence-export-v1"'));
ck("codec_exact",fp(F["COMPACT_PROJECTION_CODEC.js"]).sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
for(const n of ["decodeCompactProjection","compactBase64Decode","compactUTF8"])ck("codec_export_"+n,F["COMPACT_PROJECTION_CODEC.js"].includes("function "+n+"("));
ck("hash_helpers_exact",fp(F["HASH_HELPERS.js"]).sha256==="47ea4d8503dd65e355977859a6d6c9a55151f4778d6da3f4434aa32959195960");
ck("supplier300_consumer1200",s.supplier_limits.cpu_seconds===300&&s.supplier_limits.wall_seconds===300&&s.consumer_limits.cpu_seconds===1200&&s.consumer_limits.wall_seconds===1200);
ck("no_execution_or_actual_result",s.original_verifier_invocations===0&&s.compact_decoder_invocations===0&&s.native_execution===0&&s.actual_new_head===null&&s.actual_new_run===null&&s.actual_new_object===null);
const failed=checks.filter(x=>!x.pass);return{schema:1,status:failed.length?"FAIL_STATIC_SCHEMA_CORRECTION":"PASS_STATIC_TWO_LITERAL_SCHEMA_CORRECTION_UNEXECUTED",check_count:checks.length,failed,checks,original_verifier_invocations:0,compact_decoder_invocations:0};
}
