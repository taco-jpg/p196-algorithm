function verifyGeneric16Repair1OuterControls(s,H){
 const f=s.files,C=s.config,P=s.plan,r=s.request,dr=s.decoder_request,m=s.manifest,checks=[];
 const canon=x=>x&&typeof x==='object'?(Array.isArray(x)?'['+x.map(canon).join(',')+']':'{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+':'+canon(x[k])).join(',')+'}'):JSON.stringify(x);
 const eq=(id,a,b)=>checks.push({id,pass:canon(a)===canon(b),actual:a,expected:b});
 const yes=(id,b,e)=>checks.push({id,pass:!!b,evidence:e});
 eq('outer.operation_field_count',Object.keys(r.required_review_fields).length,99);
 eq('outer.decoder_field_count',Object.keys(dr.required_review_fields).length,49);
 eq('outer.operation_declared_count',r.required_review_fields_count,99);
 eq('outer.decoder_declared_count',dr.required_review_fields_count,49);
 eq('outer.operation_status',r.required_status,C.operations_status);
 eq('outer.operation_status_map',r.required_review_fields.status,r.required_status);
 eq('outer.plan_operation_status',P.required_review_status,r.required_status);
 eq('outer.decoder_status',dr.required_status,C.decoder_status);
 eq('outer.decoder_status_map',dr.required_review_fields.status,dr.required_status);
 eq('outer.plan_decoder_status',P.required_decoder_status,dr.required_status);
 eq('outer.operation_plan_descriptor',r.plan,{path:'plan.json',...f['plan.json'].pin});
 eq('outer.decoder_plan_descriptor',dr.plan,r.plan);
 eq('outer.operation_manifest_descriptor',r.source_manifest,{path:'source_manifest.json',...f['source_manifest.json'].pin});
 eq('outer.decoder_manifest_descriptor',dr.source_manifest,r.source_manifest);
 eq('outer.current_source_API',r.source_API,C.source_API);
 eq('outer.current_Root_API',r.Root_source_API,C.Root_source_API);
 eq('outer.subject_source',r.source,{commit:C.source_commit,prefix:C.source_prefix,...C.source});
 const renameExpected={status:C.operations_status,compile_status:C.compile_status,decoder_status:C.decoder_status,namespace:C.namespace,decoder_function_name:C.decoder_function,compiler_timeout_seconds:60,source_proof_unchanged:true,decoder_source_reviewed:true,diagnostic_role_count:37,maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,decoder_evaluation_calls:0,kernel_calls:0,producer_calls:0,original_log_reads:0,archive_reads:0,plan_sha256:f['plan.json'].pin.sha256,coordinator_sha256:f['run_first_compile.py'].pin.sha256,source_manifest_sha256:f['source_manifest.json'].pin.sha256};
 for(const[k,value]of Object.entries(r.required_review_fields)){
   if(Object.prototype.hasOwnProperty.call(renameExpected,k))eq('outer.ops.'+k,value,renameExpected[k]);
   else if(Object.prototype.hasOwnProperty.call(P,k))eq('outer.ops.'+k,value,P[k]);
   else yes('outer.ops.explicit_expected.'+k,false,{key:k,value});
 }
 const dc=JSON.parse(f['owned_decoder/binding_contract.json'].raw),expectedDecoder={
   status:C.decoder_status,module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,endpoint_count:5,
   decoder_function:C.decoder_function,decoder_function_name:C.decoder_function,decoder_sha256:f['owned_decoder/decode_owned_original.js'].pin.sha256,decoder_git_blob:f['owned_decoder/decode_owned_original.js'].pin.git_blob,decoder_bytes:f['owned_decoder/decode_owned_original.js'].pin.bytes,
   producer_sha256:f['print_retained_diagnostics.py'].pin.sha256,producer_git_blob:f['print_retained_diagnostics.py'].pin.git_blob,producer_bytes:f['print_retained_diagnostics.py'].pin.bytes,contract_sha256:f['owned_decoder/binding_contract.json'].pin.sha256,contract_bytes:f['owned_decoder/binding_contract.json'].pin.bytes,stdout_export_contract_sha256:f['stdout_export_contract.json'].pin.sha256,original_intake_contract_sha256:f['original_intake_contract.json'].pin.sha256,plan_sha256:f['plan.json'].pin.sha256,source_manifest_sha256:f['source_manifest.json'].pin.sha256,accepted_donor_operations_commit:C.donor_commit,
   decoder_roles:37,maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,unchanged_byte_helpers:5,whole_UTF8_gate_bytes:566,whole_UTF8_preparse_gate_unchanged:true,actual_original_bindings_all_null:true,actual_binding_required_before_invocation:true,
   decoder_calls:0,producer_calls:0,fixture_calls:0,original_log_reads:0,archive_reads:0,compiler_calls:0,proof_calls:0,source_only:true,execution_authorized:false,full_kernel_acceptance:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,P196:'UNRESOLVED',role_projection_sha256:f['owned_decoder/role_projection.json'].pin.sha256,branch:C.branch,workflow_path:C.workflow_path
 };
 for(const[k,value]of Object.entries(dr.required_review_fields))eq('outer.decoder.'+k,value,expectedDecoder[k]);
 eq('outer.manifest_file_count',m.file_count,m.files.length);
 eq('outer.manifest_unique_count',new Set(m.files.map(x=>x.path)).size,m.files.length);
 eq('outer.manifest_source',m.source,C.source);
 eq('outer.manifest_source_commit',m.source_commit,C.source_commit);
 eq('outer.manifest_counts',m.counts,{restoration_paths:35,payload_locators:35,compile_protections:36,official_protections:58,checkout_payloads:20,checkout_bytes:1239898,checkout_maximum_payload_bytes:800836,endpoint_count:5,diagnostic_roles:37,dispatch_fields:27,parent_source_files:11});
 yes('outer.manifest_exact_rows',m.files.every(x=>f[x.path]&&x.bytes===f[x.path].pin.bytes&&x.sha256===f[x.path].pin.sha256&&x.git_blob===f[x.path].pin.git_blob),{rows:m.files.length});
 yes('outer.manifest_no_requests_or_self',!m.files.some(x=>['source_manifest.json','review_request.json','owned_decoder/review_request.json'].includes(x.path)),true);
 yes('outer.manifest_runtime_schema',f['run_first_compile.py'].raw.includes("manifest['schema'] == '"+m.schema+"'"),m.schema);
 yes('outer.plan_runtime_schema',f['run_first_compile.py'].raw.includes("plan['schema'] == '"+P.schema+"'"),P.schema);
 const requiredManifestPaths=['helpers/download_bootstrap_artifacts.py','helpers/restore_runtime_portable.py','download_bootstrap_artifacts.py','restore_runtime_portable.py','history/parent_source_inventory.json','reference/current_Root_source_API_review.json','compile_source/independent_source_API_review.json','compile_source/'+C.name+'.lean.txt'];
 for(const p of requiredManifestPaths)yes('outer.manifest_required_path.'+p,m.files.some(x=>x.path===p),p);
 const priorRows=m.files.filter(x=>x.path.startsWith('history/accepted_generic16_source/'));
 yes('outer.retained_donor_history',priorRows.length>=330,{retained:priorRows.length});
 eq('outer.actual_current_object_null',r.actual_object,null);eq('outer.compiler_calls_unobserved',r.required_review_fields.compiler_calls,0);
 eq('outer.old_scope_closed',r.prior_failed_scope.original_closed&&r.prior_failed_scope.decoder_closed,true);
 const programCount=Object.keys(s.derivations).length;eq('outer.ten_derivatives',programCount,10);
 return{schema:'p196.generic16.repair1.outer_control_checks.v1',checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),old_checks_replayed:0,subject_program_calls:0};
}