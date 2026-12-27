function verifyRollingCollisionOuterControls(state,H,adoptedChecks) {
 const f=state.files,C=state.config,P=state.plan,m=state.manifest,r=state.request,d=state.decoder_request;
 const checks=[], stable=x=>x&&typeof x==='object'?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(stable(a))===JSON.stringify(stable(b)),expected:b,observed:a});
 eq('outer/adopted_current_checks',{passed:adoptedChecks.passed,failed:adoptedChecks.failed},{passed:623,failed:0});
 eq('outer/manifest_count',m.file_count,Object.keys(f).length-3);
 eq('outer/manifest_unique',new Set(m.files.map(x=>x.path)).size,m.files.length);
 eq('outer/manifest_scope',m.files.map(x=>x.path).sort(),Object.keys(f).filter(x=>!['source_manifest.json','review_request.json','owned_decoder/review_request.json'].includes(x)).sort());
 for(const row of m.files) eq('outer/manifest_identity/'+row.path,{mode:row.mode,bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},{mode:'100644',...f[row.path].pin});
 const walkRefs=(x,at)=>{
   if(!x||typeof x!=='object')return;
   if(typeof x.path==='string'&&typeof x.sha256==='string'&&typeof x.git_blob==='string'){
     eq('outer/reference/'+at,f[x.path]?.pin??null,{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});return;
   }
   for(const[k,v]of Object.entries(x))walkRefs(v,at+'/'+k);
 };
 walkRefs(r,'operations');walkRefs(d,'decoder');
 eq('outer/operations_field_count',Object.keys(r.required_review_fields).length,99);
 eq('outer/operations_declared_count',r.required_review_fields_count,99);
 eq('outer/decoder_field_count',Object.keys(d.required_review_fields).length,49);
 eq('outer/decoder_declared_count',d.required_review_fields_count,49);
 const rf=r.required_review_fields,df=d.required_review_fields;
 const named=Object.fromEntries(state.named_bindings.map(x=>[x.field,f[x.path].pin.sha256]));
 const fixed={status:C.operations_status,compile_status:C.compile_status,decoder_status:C.decoder_status,
 module:C.module,namespace:C.namespace,endpoints:C.qualified_endpoints,endpoint_count:7,
 source_sha256:C.source.sha256,source_bytes:C.source.bytes,source_git_blob:C.source.git_blob,
 source_api_review_commit:C.peer_commit,Root_source_API_commit:C.Root_commit,
 diagnostic_role_count:37,decoder_function_name:C.decoder_function,maximum_original_log_utf8_bytes:67108864,
 maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
 decoder_source_reviewed:true,decoder_evaluation_calls:0,kernel_calls:0,producer_calls:0,
 original_log_reads:0,archive_reads:0,source_proof_unchanged:true,compiler_timeout_seconds:60};
 for(const[key,val]of Object.entries(rf)){
   let expected;
   if(Object.prototype.hasOwnProperty.call(named,key))expected=named[key];
   else if(Object.prototype.hasOwnProperty.call(fixed,key))expected=fixed[key];
   else if(Object.prototype.hasOwnProperty.call(P,key))expected=P[key];
   else throw Error('Unbound current operations request field '+key);
   eq('outer/operations_field/'+key,val,expected);
 }
 const dp=f['owned_decoder/decode_owned_original.js'].pin,pp=f['print_retained_diagnostics.py'].pin,cp=f['owned_decoder/binding_contract.json'].pin;
 const dexpect={
   status:C.decoder_status,module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,endpoint_count:7,
   decoder_function:C.decoder_function,decoder_function_name:C.decoder_function,decoder_sha256:dp.sha256,
   decoder_git_blob:dp.git_blob,decoder_bytes:dp.bytes,producer_sha256:pp.sha256,producer_git_blob:pp.git_blob,producer_bytes:pp.bytes,
   contract_sha256:cp.sha256,contract_bytes:cp.bytes,stdout_export_contract_sha256:f['stdout_export_contract.json'].pin.sha256,
   original_intake_contract_sha256:f['original_intake_contract.json'].pin.sha256,plan_sha256:f['plan.json'].pin.sha256,
   source_manifest_sha256:f['source_manifest.json'].pin.sha256,accepted_donor_operations_commit:C.donor_commit,
   decoder_roles:37,maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
   unchanged_byte_helpers:5,whole_UTF8_gate_bytes:566,whole_UTF8_preparse_gate_unchanged:true,
   actual_original_bindings_all_null:true,actual_binding_required_before_invocation:true,
   decoder_calls:0,producer_calls:0,fixture_calls:0,original_log_reads:0,archive_reads:0,compiler_calls:0,proof_calls:0,
   source_only:true,execution_authorized:false,full_kernel_acceptance:false,
   actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,
   P196:'UNRESOLVED',role_projection_sha256:f['owned_decoder/role_projection.json'].pin.sha256,branch:C.branch,workflow_path:C.workflow_path
 };
 eq('outer/decoder_required_field_keys',Object.keys(df).sort(),Object.keys(dexpect).sort());
 for(const[key,val]of Object.entries(dexpect))eq('outer/decoder_field/'+key,df[key],val);
 eq('outer/status_consumer_operations',r.required_status,P.required_review_status);
 eq('outer/status_consumer_compile',r.required_compile_status,P.required_compile_status);
 eq('outer/status_consumer_decoder',d.required_status,P.required_decoder_status);
 eq('outer/current_checks_custody',H.pinText(JSON.stringify(adoptedChecks,null,2)+'\n'),f['validation/current_data_checks.json'].pin);
 const inputs=JSON.parse(f['construction/input_inventory.json'].raw);
 for(const row of inputs.donor_inputs)eq('outer/constructor_input_alias/'+row.input_key,f[row.package_alias]?.pin??null,row.identity);
 eq('outer/retained_history_manifest',f['history/accepted_DepthThree_source/source_manifest.json'].pin,C.reviewed_donor.manifest);
 eq('outer/metadata_only_boundary',[r.source_only,r.execution_authorized,d.source_only,d.execution_authorized,d.decoder_evaluation_authorized],[true,false,true,false,false]);
 return {schema:'p196.rolling_pair_residue_collision.outer_control_checks.v1',checks,
 passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
 adopted_current_data_checks:623,adopted_checks_replayed:0,subject_calls:0,decoder_calls:0,compiler_calls:0};
}