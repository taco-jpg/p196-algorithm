(function validateCopy371SavedReceipts(F,decoded,H){
const checks=[],ok=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),record=[];
for(const[line,s]of decoded.split("\n").entries()){const i=s.indexOf("{");if(i<0)continue;try{const data=JSON.parse(s.slice(i));if(data.schema?.startsWith("p196-")||data.module&&(data.name||typeof data.passed==="boolean"))record.push({line:line+1,json:s.slice(i),data});}catch{}}
const keys=["module","source","source_sha256","source_snapshot","started_utc","lean_sha256","checker_sha256","steps","passed","source_unchanged","olean_sha256","axioms","axiom_audit_passed"];
const batch=record.find(r=>r.data.schema==="p196-native657-ordered-target-original/v1"),p=record.find(r=>r.data.schema==="p196-original656-selected370-byte-copy-receipt/v1"),rt=record.find(r=>r.data.schema==="p196-native657-runtime-restoration/v1");
ok("all14_saved_json_records",record.length===14);
ok("saved_decoded_full_identity",H.id(decoded).git_blob==="8b702dccc9691b4b0761c21df346033f477c5a9f");
ok("exact_batch_substring_plus_newline",batch.json+"\n"===F["root_authority/original657_batch_projection.json"]);
const canon=x=>{const s=v=>Array.isArray(v)?v.map(s):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,s(v[k])])):v;return JSON.stringify(s(x),null,2)+"\n";};
ok("saved_provider_complete_projection",canon(p.data)===F["root_authority/original657_provider_projection.json"]);
ok("saved_runtime_complete_projection",canon(rt.data)===F["root_authority/original657_runtime_projection.json"]);
ok("provider_receipt_digest_runtime_join",H.id(F["root_authority/original657_provider_projection.json"]).sha256===rt.data.provider_receipt_sha256);
const plan=JSON.parse(F["original657_target_plan.json"]);
for(const[k,v]of Object.entries(plan.providers[0].receipt_expected))ok("saved_provider_expected_"+k,typeof p.data[k]===typeof v&&p.data[k]===v);
for(const k of plan.providers[0].zero_counters)ok("saved_provider_zero_"+k,p.data[k]===0);
ok("saved_runtime_transport_artifact_id",rt.data.transport_artifact_id===p.data.artifact_id);
ok("saved_runtime_transport_artifact_sha",rt.data.transport_artifact_sha256===p.data.actual_zip_sha256);
ok("saved_runtime_exact_output_path",rt.data.runtime_archive_path==="/home/runner/work/_temp/p196_native657_original656_copy370/runtime/P196_Completion36_Runtime_51818078399.zip");
ok("saved_runtime_original36_bytes",rt.data.zip_bytes===560416578&&rt.data.zip_sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38");
const targets=[...batch.data.completed_targets,batch.data.active_target],receipts=[];
targets.forEach((t,i)=>{const b=t.original_builder_result,r={};
for(const k of keys)if(Object.hasOwn(b,k)){if(k==="steps")r.steps=record.filter(x=>x.data.module===t.module&&["compile","official_kernel_replay"].includes(x.data.name)).map(x=>Object.fromEntries(Object.entries(x.data).filter(([k])=>k!=="module")));else if(k==="axioms")r.axioms=record.find(x=>x.data.module===t.module&&x.data.passed===true).data.axioms;else r[k]=b[k];}
const text=JSON.stringify(r,null,2)+"\n",id=H.id(text),path="root_authority/original657_"+(i<3?"success"+(i+1):"failed4")+"_builder_receipt.json";
ok("builder"+(i+1)+"_exact_text",text===F[path]);ok("builder"+(i+1)+"_exact_declared_sha",id.sha256===t.original_builder_receipt.sha256);ok("builder"+(i+1)+"_full_step_count",r.steps.length===(i<3?2:1));receipts.push({position:i+1,module:t.module,path,identity:id,declared_receipt:t.original_builder_receipt,whole_receipt_matches:true});
});
return{checks,records:record,receipts};
})
