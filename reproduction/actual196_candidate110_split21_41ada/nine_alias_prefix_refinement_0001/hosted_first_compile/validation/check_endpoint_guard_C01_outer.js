return function(old,n) {
const checks=[],eq=(id,a,b)=>checks.push({id,actual:a,expected:b,pass:JSON.stringify(a)===JSON.stringify(b)});
const changed=(a,b)=>[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>JSON.stringify(a[k])!==JSON.stringify(b[k])).sort();
const o=old.files,f=n.files,op=n.operations_request,dr=n.decoder_request;
eq("only_expected_existing_paths_changed",Object.keys(o).filter(k=>o[k].pin.git_blob!==f[k].pin.git_blob).sort(),n.changed_existing_paths.slice().sort());
eq("operations_required_delta",changed(old.operations_request.required_review_fields,op.required_review_fields),["coordinator_sha256","source_manifest_sha256"]);
eq("decoder_required_delta",changed(old.decoder_request.required_review_fields,dr.required_review_fields),["source_manifest_sha256"]);
eq("operations_required_count",Object.keys(op.required_review_fields).length,127);eq("decoder_required_count",Object.keys(dr.required_review_fields).length,50);
eq("operations_coordinator_pin",op.coordinator,{path:"run_first_compile.py",...f["run_first_compile.py"].pin});
eq("operations_coordinator_required",op.required_review_fields.coordinator_sha256,f["run_first_compile.py"].pin.sha256);
for(const [kind,req] of [["operations",op],["decoder",dr]]) {
eq(kind+"_manifest_pin",req.source_manifest,{path:"source_manifest.json",...f["source_manifest.json"].pin});
eq(kind+"_manifest_required",req.required_review_fields.source_manifest_sha256,f["source_manifest.json"].pin.sha256);
}
eq("current_derivation_descriptor",op.exact_derivation,{path:"metadata/program_source_derivations.json",...f["metadata/program_source_derivations.json"].pin});
eq("current_delta_check_descriptor",op.current_metadata_comparisons,{path:"validation/endpoint_guard_C01_delta_checks.json",...f["validation/endpoint_guard_C01_delta_checks.json"].pin});
eq("current_decoder_delta_descriptor",dr.current_data_checks,op.current_metadata_comparisons);
eq("manifest_file_count",n.manifest.file_count,Object.keys(f).length-3);eq("manifest_row_count",n.manifest.files.length,n.manifest.file_count);
eq("manifest_complete_current_rows",n.manifest.files.every(v=>f[v.path]&&v.bytes===f[v.path].pin.bytes&&v.sha256===f[v.path].pin.sha256&&v.git_blob===f[v.path].pin.git_blob),true);
eq("manifest_unique_rows",new Set(n.manifest.files.map(v=>v.path)).size,n.manifest.files.length);
eq("manifest_summary_operations",n.manifest.program_derivation_summary.operations,152);eq("manifest_summary_substitutions",n.manifest.program_derivation_summary.substitutions,202);
eq("source_plan_official_decoder_unchanged",["plan.json","official/run_same_object.py","official/replay_owned_module.py","owned_decoder/decode_owned_original.js","print_retained_diagnostics.py","requirements.json"].every(k=>o[k].pin.git_blob===f[k].pin.git_blob),true);
eq("current_subject_tuple_unbound",[op.actual_source_commit,op.actual_run_id,op.actual_job_id,op.actual_object,dr.actual_original_log,dr.actual_decoder_binding],[null,null,null,null,null,null]);
eq("activation_not_authorized",op.execution_authorized,false);eq("decoder_not_authorized",dr.decoder_evaluation_authorized,false);
return {schema:"p196.nine_alias.endpoint_guard_C01.outer_current_binding_checks.v1",status:checks.every(v=>v.pass)?"PASS":"FAIL",checks,passed:checks.filter(v=>v.pass).length,failed:checks.filter(v=>!v.pass).length,prior_successful_checks_replayed:0,subject_calls:0};
};
