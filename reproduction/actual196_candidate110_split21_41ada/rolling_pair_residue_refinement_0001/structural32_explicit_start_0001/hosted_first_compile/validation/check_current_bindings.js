function checkCurrentStructural32(arg){
 const s=arg.state,H=arg.identity,o=s.objects,f=s.files,c=s.config,old=arg.oldProjection;
 const root="/workspace/scratch/41adaf5a294f",runtime=root+"/"+c.runtime,plan=o["plan.json"],inv=o["compile_source/harness/import_inventory.json"],req=o["requirements.json"],inputs=o["compile_source/harness/execution_inputs.json"];
 const rows=[],canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 function ck(id,a,e){const r={id:arg.phase+"/"+id,status:canonical(a)===canonical(e)?"PASS":"FAIL",actual:a,expected:e};rows.push(r);if(arg.onRecord)arg.onRecord(r);if(r.status!=="PASS")throw Error(r.id);}
 const has=(path,text,id)=>ck(id||path+"/"+text,f[path].raw.includes(text),true),keyed=(a,key)=>Object.fromEntries(a.map(x=>[x[key],x])),pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 try {
 
 for(const [key,path]of Object.entries(s.digest_paths))ck("plan/"+key,plan[key],f[path].pin.sha256);
 ck("plan_parent_source_prefix",plan.parent_source_prefix,c.source_prefix);ck("parent_file_count",plan.parent_source_files,7);
 ck("parent_inventory",plan.parent_source_inventory_sha256,f["history/parent_source_inventory.json"].pin.sha256);
 for(const desc of plan.compile_source_files){const file=f["compile_source/"+desc.path];ck("compile_file/"+desc.path,{bytes:desc.bytes,sha256:desc.sha256},{bytes:file.pin.bytes,sha256:file.pin.sha256});}ck("seven_compile_files",plan.compile_source_files.length,7);
 const contract=o["compile_source/first_compile_contract.json"];
 for(const [key,path]of Object.entries(s.digest_paths))if(Object.hasOwn(contract,key))ck("compile_contract/"+key,contract[key],f[path].pin.sha256);
 ck("inputs_inventory_pin",inputs.import_inventory_sha256,f["compile_source/harness/import_inventory.json"].pin.sha256);ck("inputs_requirements_pin",inputs.requirements_sha256,f["requirements.json"].pin.sha256);
 for(const meta of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]){
  ck(meta+"/27",o[meta].bindings.length,27);for(const row of o[meta].bindings)ck(meta+"/"+row.field,row.identity,row.path==="source_manifest.json"?null:pin3(f[row.path].pin));
 }
 ck("operations_field_count",Object.keys(s.required_operations_fields).length,106);ck("decoder_field_count",Object.keys(s.required_decoder_fields).length,49);
 for(const [key,value]of Object.entries(s.required_operations_fields))if(key!=="status"&&Object.hasOwn(plan,key))ck("required_ops/"+key,value,plan[key]);
 ck("required_ops/status",s.required_operations_fields.status,plan.required_review_status);
 ck("required_ops/compile_status",s.required_operations_fields.compile_status,plan.required_compile_status);ck("required_ops/decoder_status",s.required_operations_fields.decoder_status,plan.required_decoder_status);
 ck("required_ops/coordinator",s.required_operations_fields.coordinator_sha256,f["run_first_compile.py"].pin.sha256);ck("required_ops/plan",s.required_operations_fields.plan_sha256,f["plan.json"].pin.sha256);ck("required_decoder/plan",s.required_decoder_fields.plan_sha256,f["plan.json"].pin.sha256);
 for(const k of ["actual_source_commit","actual_run_id","actual_job_id","actual_object","actual_compile_receipt","actual_kernel_receipt","actual_axiom_receipt"])ck("future/"+k,plan[k],null);
 ck("plan_limits",[plan.first_timeout_seconds,plan.official_timeout_per_step,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error],[60,60,8589934592,1,262144,true]);
 ck("planned_calls",[plan.planned_new_target_compiles,plan.planned_same_object_kernel_replays,plan.planned_fresh_imported_axiom_audits,plan.planned_fresh_endpoint_count],[1,1,1,7]);
 ck("source_no_execution",[plan.compiler_calls,plan.checker_calls,plan.decoder_calls,plan.original_requests,plan.workflow_activations,plan.ref_mutations],[0,0,0,0,0,0]);
 ck("frozen_endpoints",plan.endpoints,c.endpoints);ck("endpoint_plan",o["compile_source/harness/endpoint_plan.json"].endpoints.map(x=>x.qualified_name),c.endpoints);
 ck("fresh_query",plan.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(x=>"#print axioms "+x+"\n").join(""));
 ck("source_preservation_flags",[plan.target_axiom_print_commands,plan.new_target_axiom_print_commands_added,plan.target_source_modified_for_audit,plan.old_import_compiles,plan.old_proof_replays],[7,0,false,0,0]);
 return {phase:arg.phase,status:"PASS",checks:rows,subject_calls:0,old_successful_checks_replayed:0};
 } catch(e) {return {phase:arg.phase,status:"FAILED_CURRENT_METADATA_OBLIGATION",error:String(e),checks:rows,subject_calls:0,old_successful_checks_replayed:0};}
}