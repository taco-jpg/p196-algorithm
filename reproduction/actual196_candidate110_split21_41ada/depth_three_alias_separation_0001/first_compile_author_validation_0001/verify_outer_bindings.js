function verifyDepthThreeOuterBindings(s,H) {
 const O=s.files,P=s.plan,Q=s.request,D=s.decoder_request,records=[];
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(id,a,b)=>records.push({id,status:stable(a)===stable(b)?"PASS":"FAIL",actual:a,expected:b});
 const pin=(id,a,b)=>{for(const k of ["bytes","sha256","git_blob"])eq(id+"/"+k,a[k],b[k]);};
 const manifest=JSON.parse(O["source_manifest.json"].raw),dispatch=JSON.parse(O["activation_dispatch_contract.json"].raw);
 eq("manifest_path_count",manifest.files.length,Object.keys(O).length-3);
 eq("manifest_file_count",manifest.file_count,manifest.files.length);
 eq("manifest_unique_paths",new Set(manifest.files.map(r=>r.path)).size,manifest.files.length);
 for(const row of manifest.files){pin("manifest/"+row.path,row,O[row.path].pin);eq("mode/"+row.path,row.mode,"100644");}
 for(const [name,q]of [["operations",Q],["decoder",D]]){
  pin(name+"/manifest_descriptor",q.source_manifest,O["source_manifest.json"].pin);
  pin(name+"/plan_descriptor",q.plan,O["plan.json"].pin);
  eq(name+"/required_status",q.required_review_fields.status,q.required_status);
  eq(name+"/field_count",Object.keys(q.required_review_fields).length,q.required_review_fields_count);
  eq(name+"/execution_authorized",q.execution_authorized,false);
  eq(name+"/current_source_sha",q.required_review_fields.source_sha256,P.source_sha256);
  eq(name+"/current_source_bytes",q.required_review_fields.source_bytes,P.source_bytes);
  eq(name+"/current_endpoint_count",q.required_review_fields.endpoint_count,3);
  eq(name+"/future_source",q.required_review_fields.actual_source_commit,null);
  eq(name+"/future_run",q.required_review_fields.actual_run_id,null);
  eq(name+"/future_job",q.required_review_fields.actual_job_id,null);
  eq(name+"/proof_acceptance",q.required_review_fields.full_kernel_acceptance,false);
 }
 eq("99operations_fields",Q.required_review_fields_count,99);eq("49decoder_fields",D.required_review_fields_count,49);
 eq("dispatch99",dispatch.required_review_fields_count,99);eq("dispatch49",dispatch.required_decoder_review_fields_count,49);
 for(const row of dispatch.bindings)eq("current_dispatch_request/"+row.field,Q.required_review_fields[row.field],O[row.path].pin.sha256);
 for(const k of ["accepted_dependencies","required_dependencies","target_closure","physical_import_paths","protected_paths","distinct_payloads","prospective_compile_protection_entries","prospective_official_protection_entries","checkout_payload_count","checkout_payload_tree","checkout_payload_bytes","checkout_maximum_payload_bytes","source_api_review_commit","Root_source_API_commit","endpoints","planned_new_target_compiles","planned_same_object_kernel_replays","planned_fresh_imported_axiom_audits","planned_fresh_endpoint_count","target_axiom_print_commands","official_timeout_per_step","scheduled_proof_stage_budget_seconds","compile_child_outer_timeout_seconds","official_child_outer_timeout_seconds","address_space_limit_bytes","lean_threads","stack_kib","warning_as_error"])eq("operations_current_field/"+k,Q.required_review_fields[k],P[k]);
 for(const [field,path,key]of [["decoder_sha256","owned_decoder/decode_owned_original.js","sha256"],["decoder_bytes","owned_decoder/decode_owned_original.js","bytes"],["decoder_git_blob","owned_decoder/decode_owned_original.js","git_blob"],["producer_sha256","print_retained_diagnostics.py","sha256"],["producer_bytes","print_retained_diagnostics.py","bytes"],["producer_git_blob","print_retained_diagnostics.py","git_blob"],["contract_sha256","owned_decoder/binding_contract.json","sha256"],["contract_bytes","owned_decoder/binding_contract.json","bytes"],["stdout_export_contract_sha256","stdout_export_contract.json","sha256"],["original_intake_contract_sha256","original_intake_contract.json","sha256"],["role_projection_sha256","owned_decoder/role_projection.json","sha256"]])eq("decoder_current_field/"+field,D.required_review_fields[field],O[path].pin[key]);
 eq("decoder_current_donor",D.required_review_fields.accepted_donor_operations_commit,s.donor.commit);
 eq("compiler_timeout",Q.required_review_fields.compiler_timeout_seconds,60);
 eq("source_status_boundary",JSON.parse(O["source_only_boundary.json"].raw).source_status,"UNCOMPILED");
 eq("all_actual_gate_counts_zero",[Q.required_review_fields.compiler_calls,Q.required_review_fields.kernel_calls,Q.required_review_fields.decoder_evaluation_calls,Q.required_review_fields.original_log_reads,Q.required_review_fields.archive_reads],[0,0,0,0,0]);
 return{schema:"p196.depth_three_alias.current_outer_binding_checks.v1",records,passed:records.filter(r=>r.status==="PASS").length,failed:records.filter(r=>r.status!=="PASS").length,retained_current_source_data_checks:623,prior_checks_replayed:0,subject_calls:0,original_calls:0,decoder_calls:0,ref_calls:0};
}
