
function checkNineAliasOuter(s,base,I,H){
 const rows=[],F=s.files,C=s.config,P=s.plan;
 const canonical=x=>JSON.stringify(x);
 const add=(id,actual,expected)=>rows.push({id,pass:canonical(actual)===canonical(expected),actual,expected});
 const M=JSON.parse(F['source_manifest.json'].raw),Q=JSON.parse(F['review_request.json'].raw),D=JSON.parse(F['owned_decoder/review_request.json'].raw);
 const paths=Object.keys(F).filter(p=>!['source_manifest.json','review_request.json','owned_decoder/review_request.json'].includes(p)).sort();
 add('manifest_exact_sorted_paths',M.files.map(r=>r.path),paths);
 add('manifest_file_count',M.file_count,paths.length);
 add('package_count',Object.keys(F).length,M.file_count+3);
 for(const r of M.files){
  add('manifest_identity:'+r.path,{mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},{mode:'100644',...F[r.path].pin});
 }
 for(const [p,f] of Object.entries(base.files))add('completed_current_body_retained:'+p,F[p].pin,f.pin);
 for(const [p,f] of Object.entries(F))if(!base.files[p]&&typeof f.raw==='string')add('new_packaging_raw:'+p,H.pinText(f.raw),f.pin);
 add('schema_consumed',M.schema,'p196-hosted-nine-alias-prefix-refinement-0001-source-manifest-v1');
 add('manifest_source',M.source,C.source);
 add('manifest_source_authorities',M.source_API_unique_authority_count,2);
 add('manifest_source_roles_distinct',M.source_API_roles_alias_one_record,false);
 add('manifest_current_counts',M.counts,{restoration_paths:41,payload_locators:41,compile_protections:42,official_protections:64,checkout_payloads:26,checkout_bytes:2042373,checkout_maximum_payload_bytes:800836,endpoint_count:5,diagnostic_roles:37,dispatch_fields:27,parent_source_files:13});
 add('manifest_donor',M.donor,C.reviewed_donor);
 add('manifest_resources',M.resource_contract,C.limits);
 add('manifest_source_directory_commit',M.source_directory.commit,C.source_commit);
 add('manifest_source_directory_prefix',M.source_directory.prefix,C.source_prefix);
 add('manifest_source_directory_count',M.source_directory.file_count,13);
 add('operations_required_count',Q.required_review_fields_count,Object.keys(Q.required_review_fields).length);
 add('decoder_required_count',D.required_review_fields_count,Object.keys(D.required_review_fields).length);
 const extra={
 status:C.operations_status,compile_status:C.compile_status,decoder_status:C.decoder_status,
 source_proof_unchanged:true,target_source_modified_for_audit:false,
 decoder_source_reviewed:true,diagnostic_role_count:37,decoder_function_name:C.decoder_function,
 maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
 decoder_evaluation_calls:0,kernel_calls:0,producer_calls:0,original_log_reads:0,archive_reads:0,
 source_only:true,execution_authorized:false,full_kernel_acceptance:false,namespace:C.namespace,Root_source_API_commit:C.Root_commit,
 compiler_timeout_seconds:120,source_API_target_selector:'$',both_bootstrap_aliases_present:true,source_directory_sparse_checkout_complete:true,
 source_API_unique_authority_count:2,source_API_roles_alias:false,
 Prefix_FULL_commit:C.Prefix_FULL_commit,Prefix_FULL_acceptance_sha256:I.Prefix_FULL.pin.sha256,
 Adaptive_FULL_commit:C.Adaptive_FULL_commit,Adaptive_FULL_acceptance_sha256:I.Adaptive_FULL.pin.sha256,
 additional_FULL_dependency_pairs:2,direct_p196_imports:C.direct_imports,installed_direct_import_guard_matches_source:true,
 source_proof_unchanged_reference:'Original accepted 16767-byte NineAlias source at '+C.source_commit,
 current_source_API_schema:I.peer_API.data.schema,current_Root_readiness_schema:I.Root_readiness.data.schema,current_Root_readiness_status:I.Root_readiness.data.status,
 current_requirements_status:JSON.parse(F['requirements.json'].raw).status,
 source_parent_inventory_consumed_commit_key:true,inherited_parent_dependency_copies_are_history_only:true,current_target_compiled:false,numeric_to_typed_correspondence_pending:true
 };
 const expected={...P,...extra};
 for(const [k,p] of Object.entries(s.dispatch_paths))expected[k]=F[p].pin.sha256;
 for(const [k,v] of Object.entries(Q.required_review_fields)){
  add('operations_consumer_supplier:'+k,Object.prototype.hasOwnProperty.call(expected,k),true);
  if(Object.prototype.hasOwnProperty.call(expected,k))add('operations_consumer_value:'+k,v,expected[k]);
 }
 const fp=p=>F[p].pin;
 const de={
 status:C.decoder_status,module:C.module,source_sha256:C.source.sha256,source_bytes:16767,endpoint_count:5,
 decoder_function:C.decoder_function,decoder_function_name:C.decoder_function,
 decoder_sha256:fp('owned_decoder/decode_owned_original.js').sha256,decoder_git_blob:fp('owned_decoder/decode_owned_original.js').git_blob,decoder_bytes:fp('owned_decoder/decode_owned_original.js').bytes,
 producer_sha256:fp('print_retained_diagnostics.py').sha256,producer_git_blob:fp('print_retained_diagnostics.py').git_blob,producer_bytes:fp('print_retained_diagnostics.py').bytes,
 contract_sha256:fp('owned_decoder/binding_contract.json').sha256,contract_bytes:fp('owned_decoder/binding_contract.json').bytes,
 stdout_export_contract_sha256:fp('stdout_export_contract.json').sha256,original_intake_contract_sha256:fp('original_intake_contract.json').sha256,
 plan_sha256:fp('plan.json').sha256,source_manifest_sha256:fp('source_manifest.json').sha256,accepted_donor_operations_commit:C.donor_commit,
 decoder_roles:37,maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
 unchanged_byte_helpers:5,whole_UTF8_gate_bytes:566,whole_UTF8_preparse_gate_unchanged:true,actual_original_bindings_all_null:true,actual_binding_required_before_invocation:true,
 decoder_calls:0,producer_calls:0,fixture_calls:0,original_log_reads:0,archive_reads:0,compiler_calls:0,proof_calls:0,source_only:true,execution_authorized:false,full_kernel_acceptance:false,
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,P196:'UNRESOLVED',
 role_projection_sha256:fp('owned_decoder/role_projection.json').sha256,branch:C.branch,workflow_path:C.workflow_path,current_target_prior_attempts:0};
 add('decoder_consumer_keys',Object.keys(D.required_review_fields).sort(),Object.keys(de).sort());
 for(const[k,v]of Object.entries(de))add('decoder_consumer_value:'+k,D.required_review_fields[k],v);
 function descriptors(x,path){
  if(!x||typeof x!=='object')return;
  if(typeof x.path==='string'&&typeof x.sha256==='string'&&typeof x.git_blob==='string'&&typeof x.bytes==='number'&&F[x.path])
   add('outer_descriptor:'+path,{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob},F[x.path].pin);
  for(const[k,v]of Object.entries(x))if(k!=='files')descriptors(v,path+'/'+k);
 }
 descriptors(M,'manifest');descriptors(Q,'operations_request');descriptors(D,'decoder_request');
 for(const x of [M,Q,D]){
  add('outer_target_inert:'+x.schema,x.execution_authorized,false);
  add('outer_source_only:'+x.schema,x.source_only,true);
  add('outer_actual_commit_null:'+x.schema,x.actual_source_commit,null);
 }
 add('source_authority_different',Q.source_API.record.git_blob!==Q.Root_source_API.record.git_blob,true);
 add('original_peer_adopted',Q.source_API.commit,C.peer_commit);
 add('current_Root_readiness_adopted',Q.Root_source_API.commit,C.Root_commit);
 add('operations_status_matches_plan',Q.required_status,P.required_review_status);
 add('compile_status_matches_plan',Q.required_compile_status,P.required_compile_status);
 add('decoder_status_matches_plan',D.required_status,P.required_decoder_status);
 add('all_dispatch_fields_bound',Object.keys(s.dispatch_paths).length,27);
 add('author_current_checks_retained',JSON.parse(F['validation/current_static_checks.json'].raw).passed,1022);
 add('derivative_count_retained',M.program_derivation_summary.programs,10);
 add('derivative_operations_retained',M.program_derivation_summary.operations,151);
 add('derivative_substitutions_retained',M.program_derivation_summary.substitutions,201);
 const failures=rows.filter(r=>!r.pass);
 return{schema:'p196.nine_alias.current_outer_binding_comparisons.v1',status:failures.length?'FAIL':'PASS',comparison_count:rows.length,passed:rows.length-failures.length,failed:failures.length,checks:rows,
 scope:'Current final packaging, typed request suppliers, descriptor and manifest bindings only; 1022 prior current static comparisons adopted without replay.',
 retained_current_static_passes:1022,old_checks_replayed:0,subject_calls:0};
}
