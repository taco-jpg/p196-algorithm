function bindRepair1ReviewConsumers(input) {
 const F=input.files,V=p=>F[p].value,records=[],p=V('plan.json'),r=V('requirements.json'),m=V('source_manifest.json'),src=F['compile_source/Candidate110SevenCellObstruction.lean.txt'],root=V('reference/current_Root_source_API_review.json'),failure=V('reference/prior_failure_verification.json'),contract=V('decoder/new_source_contract.json'),dr=V('decoder/review_request.json'),request=V('review_request.json');
 const canon=v=>JSON.stringify(v===null||typeof v!=='object'?v:Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))])));
 const check=(id,actual,expected)=>{const pass=canon(actual)===canon(expected);records.push({id,pass,actual,expected});return pass;};
 const pin=p=>F[p].pin, pick=(v,keys)=>Object.fromEntries(keys.map(k=>[k,v[k]]));
 check('completion/prior_current_batches_pass',input.prior_results.map(x=>x.failed),[0,0,0]);
 const oldM=V('history/accepted_parent_packet/source_manifest.json'),oldRows=Object.fromEntries(oldM.files.map(x=>[x.path,pick(x,['bytes','sha256','git_blob'])]));
 for(const p of oldM.excluded_outer_metadata)oldRows[p]=pin('history/accepted_parent_packet/'+p);
 const currentHistory=Object.fromEntries(m.files.filter(x=>x.path.startsWith('history/accepted_parent_packet/')).map(x=>[x.path.slice('history/accepted_parent_packet/'.length),pick(x,['bytes','sha256','git_blob'])]));
 check('preservation/all_accepted_parent_paths',currentHistory,oldRows);
 check('preservation/accepted_parent_path_count',Object.keys(currentHistory).length,125);
 for(const path of ['helpers/download_bootstrap_artifacts.py','helpers/restore_runtime_portable.py']){
  const row=m.files.find(x=>x.path===path);
  check('preservation/current_accepted_helper/'+path,pick(row,['bytes','sha256','git_blob']),oldRows[path]);
 }
 const digests={
 plan_sha256:'plan.json',coordinator_sha256:'run_first_compile.py',source_manifest_sha256:'source_manifest.json',restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',requirements_sha256:'requirements.json',harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',workflow_sha256:'workflow.yml.draft',dependency_guard_sha256:'require_actual_dependencies.py',dependency_binding_sha256:'dependency_binding.json',compile_contract_sha256:'compile_source/first_compile_contract.json',acceptance_contracts_sha256:'acceptance_contracts.json',source_api_review_sha256:'compile_source/independent_source_API_review.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',inventory_sha256:'compile_source/harness/import_inventory.json',accepted_import_receipt_sha256:'accepted_imports.json',checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',Root_source_api_review_sha256:'reference/current_Root_source_API_review.json',producer_sha256:'print_retained_diagnostics.py',decoder_sha256:'decoder/decode_owned_original.js',decoder_contract_sha256:'decoder/new_source_contract.json',decoder_role_projection_sha256:'decoder/role_projection.json',stdout_export_contract_sha256:'stdout_export_contract.json',original_intake_binding_contract_sha256:'original_intake_binding_contract.json'};
 const ops={
 status:p.required_review_status,compile_status:p.required_compile_review_status,decoder_status:p.required_decoder_review_status,module:p.module,module_count:p.module_count,endpoint_count:p.endpoints.length,endpoints:p.endpoints,
 accepted_dependencies:V('compile_source/harness/import_inventory.json').modules.length,target_closure:p.target_closure,protected_paths:r.destinations.length,distinct_payloads:Object.keys(r.contents).length,prospective_compile_protection_entries:r.destinations.length+1,
 source_sha256:src.pin.sha256,source_bytes:src.pin.bytes,source_api_review_commit:root.independent_review.commit,Root_source_API_commit:p.Root_source_API_commit,source_api_review_pending:p.source_api_review_pending,source_proof_unchanged:src.pin.sha256===root.source.sha256,
 checkout_payload_count:V('checkout_payload_index.json').entries.length,checkout_payload_tree:V('checkout_payload_index.json').git_tree,checkout_payload_bytes:V('checkout_payload_index.json').total_payload_bytes,checkout_maximum_payload_bytes:V('checkout_payload_index.json').maximum_payload_bytes,
 decoder_function_name:contract.decoder.function_name,decoder_roles:V('decoder/role_projection.json').roles.length,maximum_original_log_utf8_bytes:contract.maximum_original_log_utf8_bytes,maximum_file_bytes:contract.maximum_file_bytes,maximum_total_bytes:contract.maximum_total_bytes,chunk_bytes:contract.chunk_bytes,
 old_import_compiles:0,old_proof_replays:0,compiler_calls:0,checker_calls:0,decoder_calls:0,producer_calls:0,original_log_reads:0,archive_reads:0,source_only:true,execution_authorized:false,full_kernel_acceptance:false,actual_object:null,P196:'UNRESOLVED',
 ...Object.fromEntries(Object.entries(digests).map(([k,path])=>[k,pin(path).sha256])),
 material_source_changed_from_prior_failed_source:src.pin.sha256!==failure.source.sha256,prior_failed_original_closed:failure.original_and_decoder_scopes_permanently_closed,
 prior_original_requests:failure.original_requests,prior_decoder_invocations:failure.decoder_invocations,prior_archive_requests:failure.archive_requests,prior_protected_paths_preserved:V('history/prior_requirements.json').destinations.length,prior_payload_locators_preserved:Object.keys(V('history/prior_requirements.json').contents).length,new_current_evidence_paths:r.destinations.length-V('history/prior_requirements.json').destinations.length,
 prior_failure_verification_commit:root.failure_verification,prior_failure_verification_sha256:pin('reference/prior_failure_verification.json').sha256
 };
 const dec={
 status:contract.required_review_status,module:p.module,decoder_function:contract.decoder.function_name,decoder_function_name:contract.decoder.function_name,
 decoder_sha256:pin('decoder/decode_owned_original.js').sha256,decoder_git_blob:pin('decoder/decode_owned_original.js').git_blob,decoder_bytes:pin('decoder/decode_owned_original.js').bytes,
 producer_sha256:pin('print_retained_diagnostics.py').sha256,producer_git_blob:pin('print_retained_diagnostics.py').git_blob,producer_bytes:pin('print_retained_diagnostics.py').bytes,
 contract_sha256:pin('decoder/new_source_contract.json').sha256,contract_bytes:pin('decoder/new_source_contract.json').bytes,role_projection_sha256:pin('decoder/role_projection.json').sha256,
 original_intake_binding_contract_sha256:pin('original_intake_binding_contract.json').sha256,source_manifest_sha256:pin('source_manifest.json').sha256,hosted_plan_sha256:pin('plan.json').sha256,
 parent_decoder_source_commit:contract.parent.source_commit,parent_decoder_review_commit:contract.parent.source_review_commit,
 decoder_roles:V('decoder/role_projection.json').roles.length,maximum_original_log_utf8_bytes:contract.maximum_original_log_utf8_bytes,maximum_file_bytes:contract.maximum_file_bytes,maximum_total_bytes:contract.maximum_total_bytes,chunk_bytes:contract.chunk_bytes,
 unchanged_byte_helpers:V('derivations/decoder_byte_helpers.json').helpers.length,whole_UTF8_gate_bytes:contract.whole_UTF8_preparse_gate_bytes,whole_UTF8_preparse_gate_unchanged:contract.whole_UTF8_preparse_gate_unchanged,
 exact_decoder_operations:V('derivations/decoder/decode_owned_original.js.json').operation_count,exact_decoder_substitutions:V('derivations/decoder/decode_owned_original.js.json').substitutions,exact_producer_operations:V('derivations/print_retained_diagnostics.py.json').operation_count,exact_producer_substitutions:V('derivations/print_retained_diagnostics.py.json').substitutions,
 actual_original_bindings_all_null:Object.values(contract.actual_tuple).every(x=>x===null),actual_binding_required_before_invocation:contract.actual_binding_required_before_sole_decoder_invocation,
 decoder_calls:0,producer_calls:0,fixture_calls:0,original_log_reads:0,archive_reads:0,compiler_calls:0,proof_calls:0,source_only:true,execution_authorized:false,
 current_repaired_source_sha256:src.pin.sha256,prior_original_scope_permanently_closed:failure.original_and_decoder_scopes_permanently_closed
 };
 check('consumer/operations_count',Object.keys(ops).length,77);
 check('consumer/decoder_count',Object.keys(dec).length,43);
 check('consumer/operations_exact_keyset',Object.keys(ops).sort(),Object.keys(request.required_review_fields).sort());
 check('consumer/decoder_exact_keyset',Object.keys(dec).sort(),Object.keys(dr.required_review_fields).sort());
 for(const[k,v]of Object.entries(request.required_review_fields))check('consumer/operations/'+k,ops[k],v);
 for(const[k,v]of Object.entries(dr.required_review_fields))check('consumer/decoder/'+k,dec[k],v);
 return {schema:'p196.independent.seven_cell.repair1.current_consumer_bindings.v1',records,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,operations_fields:ops,decoder_fields:dec,old_checks_replayed:0,subject_evaluations:0};
}
