function verifyTerminalChainOuter(inputs) {
  const { files, config, plan, currentChecks, pinText } = inputs;
  const rows=[];
  const eq=(id,observed,expected)=>rows.push({id,status:JSON.stringify(observed)===JSON.stringify(expected)?"PASS":"FAIL",observed,expected});
  const read=p=>JSON.parse(files[p].raw);
  const m=read("source_manifest.json"),r=read("review_request.json"),d=read("owned_decoder/review_request.json");
  eq("manifest/schema",m.schema,"p196-hosted-nine-alias-terminal-chain-0001-source-manifest-v1");
  const expectedPaths=Object.keys(files).filter(p=>!["source_manifest.json","review_request.json","owned_decoder/review_request.json"].includes(p)).sort();
  eq("manifest/exact_paths",m.files.map(x=>x.path).sort(),expectedPaths);
  eq("manifest/file_count",m.file_count,expectedPaths.length);
  eq("manifest/unique_paths",new Set(m.files.map(x=>x.path)).size,expectedPaths.length);
  for(const row of m.files) {
    eq("manifest/identity/"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},files[row.path].pin);
    eq("manifest/mode/"+row.path,row.mode,"100644");
  }
  for(const [label,q] of [["operations",r],["decoder",d]]) {
    eq(label+"/manifest_pin",q.source_manifest,{path:"source_manifest.json",...files["source_manifest.json"].pin});
    eq(label+"/field_count",q.required_review_fields_count,Object.keys(q.required_review_fields).length);
    eq(label+"/status",q.required_review_fields.status,q.required_status);
    eq(label+"/plan_pin",q.plan,{path:"plan.json",...files["plan.json"].pin});
    eq(label+"/source_only",q.source_only,true);
    eq(label+"/execution_authorized",q.execution_authorized,false);
  }
  eq("operations/99_fields",r.required_review_fields_count,99);
  eq("decoder/49_fields",d.required_review_fields_count,49);
  const direct={status:config.operations_status,compile_status:config.compile_status,decoder_status:config.decoder_status,
    source_proof_unchanged:true,decoder_source_reviewed:true,diagnostic_role_count:37,decoder_function_name:config.decoder_function,
    maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
    decoder_evaluation_calls:0,kernel_calls:0,producer_calls:0,original_log_reads:0,archive_reads:0,
    plan_sha256:files["plan.json"].pin.sha256,coordinator_sha256:files["run_first_compile.py"].pin.sha256,
    source_manifest_sha256:files["source_manifest.json"].pin.sha256,namespace:config.namespace,compiler_timeout_seconds:60};
  for(const [k,v] of Object.entries(r.required_review_fields)) {
    const expected=Object.prototype.hasOwnProperty.call(direct,k)?direct[k]:plan[k];
    eq("operations/current_field/"+k,v,expected);
  }
  for(const [k,path,part] of [["decoder_sha256","owned_decoder/decode_owned_original.js","sha256"],["decoder_git_blob","owned_decoder/decode_owned_original.js","git_blob"],["decoder_bytes","owned_decoder/decode_owned_original.js","bytes"],["producer_sha256","print_retained_diagnostics.py","sha256"],["producer_git_blob","print_retained_diagnostics.py","git_blob"],["producer_bytes","print_retained_diagnostics.py","bytes"],["contract_sha256","owned_decoder/binding_contract.json","sha256"],["contract_bytes","owned_decoder/binding_contract.json","bytes"],["stdout_export_contract_sha256","stdout_export_contract.json","sha256"],["original_intake_contract_sha256","original_intake_contract.json","sha256"],["plan_sha256","plan.json","sha256"],["source_manifest_sha256","source_manifest.json","sha256"],["role_projection_sha256","owned_decoder/role_projection.json","sha256"]]) {
    eq("decoder/current_pin/"+k,d.required_review_fields[k],files[path].pin[part]);
  }
  const dc={status:config.decoder_status,module:config.module,source_sha256:config.source.sha256,source_bytes:2006,endpoint_count:3,decoder_function:config.decoder_function,decoder_function_name:config.decoder_function,accepted_donor_operations_commit:config.donor_commit,decoder_roles:37,maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,unchanged_byte_helpers:5,whole_UTF8_gate_bytes:566,whole_UTF8_preparse_gate_unchanged:true,actual_original_bindings_all_null:true,actual_binding_required_before_invocation:true,decoder_calls:0,producer_calls:0,fixture_calls:0,original_log_reads:0,archive_reads:0,compiler_calls:0,proof_calls:0,source_only:true,execution_authorized:false,full_kernel_acceptance:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,P196:"UNRESOLVED",branch:config.branch,workflow_path:config.workflow_path};
  for(const [k,v] of Object.entries(dc))eq("decoder/current_field/"+k,d.required_review_fields[k],v);
  const activation=read("activation_dispatch_contract.json");
  eq("dispatch/ops_field_count",activation.required_review_fields_count,99);
  eq("dispatch/decoder_field_count",activation.required_decoder_review_fields_count,49);
  eq("request/single_independent_source_record",r.source_API_roles_alias_one_exact_Root_record,true);
  eq("request/retained_699",r.author_current_data_checks.passed,currentChecks.passed);
  eq("request/no_old_replay",r.retained_comparisons.old_checks_replayed,0);
  const failed=rows.filter(x=>x.status==="FAIL").length;
  return {schema:"p196.nine_alias_terminal_chain.outer_bindings.v1",status:failed?"FAILED_OUTER_BINDING":"PASS_CURRENT_OUTER_BINDINGS",passed:rows.length-failed,failed,checks:rows,old_checks_replayed:0,subject_calls:0};
}