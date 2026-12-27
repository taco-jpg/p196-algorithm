function verifyFocused385OuterRequests(s,H) {
 const checks=[];
 const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==='object'&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
 const eq=(id,a,b)=>checks.push({id,pass:stable(a)===stable(b),actual:a,expected:b});
 const C=s.config,f=s.files,M=JSON.parse(f['source_manifest.json'].raw),
  R=JSON.parse(f['review_request.json'].raw),D=JSON.parse(f['owned_decoder/review_request.json'].raw);
 eq('O001.operations_requested_status',R.required_status,C.operations_status);
 eq('O002.operations_status_field',R.required_review_fields.status,R.required_status);
 eq('O003.plan_consumer_status',s.plan.required_review_status,R.required_status);
 eq('O004.decoder_requested_status',D.required_status,C.decoder_status);
 eq('O005.decoder_status_field',D.required_review_fields.status,D.required_status);
 eq('O006.operations_field_count',Object.keys(R.required_review_fields).length,112);
 eq('O007.decoder_field_count',Object.keys(D.required_review_fields).length,49);
 eq('O008.operations_declared_count',R.required_review_fields_count,112);
 eq('O009.decoder_declared_count',D.required_review_fields_count,49);
 for(const [k,v]of Object.entries(s.outer_operations_fields))eq('OPS.'+k,R.required_review_fields[k],v);
 for(const [k,v]of Object.entries(s.outer_decoder_fields))eq('DEC.'+k,D.required_review_fields[k],v);
 const excluded=new Set(['source_manifest.json','review_request.json','owned_decoder/review_request.json']);
 const expected=Object.entries(f).filter(([p])=>!excluded.has(p)).sort(([a],[b])=>a.localeCompare(b)).map(([path,r])=>({path,mode:'100644',...r.pin}));
 const listed=M.files.map(x=>({path:x.path,mode:x.mode,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}));
 eq('M001.manifest_row_count',M.file_count,expected.length);
 eq('M002.manifest_complete_row_map_digest',H.pinText(stable(listed)).sha256,H.pinText(stable(expected)).sha256);
 eq('M003.final_file_count',Object.keys(f).length,M.file_count+3);
 eq('M004.manifest_schema',M.schema,'p196-hosted-adaptive-third-prefix-register-0001-source-manifest-v1');
 eq('M005.imports',M.accepted_dependencies,14);
 eq('M006.closure',M.target_closure,15);
 eq('M007.pending',M.pending_FULL_dependencies,0);
 eq('M008.source_parent_files',M.source_directory.file_count,20);
 eq('M009.counts',M.counts,{restoration_paths:38,payload_locators:37,compile_protections:39,official_protections:61,checkout_payloads:22,checkout_bytes:1603259,checkout_maximum_payload_bytes:800836,endpoint_count:5,diagnostic_roles:37,dispatch_fields:27,parent_source_files:20});
 eq('M010.one_source_API_authority',M.source_API_unique_authority_count,1);
 eq('M011.shared_roles',M.source_API_roles_alias_one_record,true);
 eq('M012.previous_current_checks_retained',M.retained_custody.current_metadata_passed,557);
 eq('M013.previous_current_failures',M.retained_custody.current_metadata_failed,0);
 eq('M014.history_finding_ids',M.retained_custody.two_resolved_current_metadata_findings,['F385-M01','F385-M02']);
 for(const [name,obj]of [['operations',R],['decoder',D]]){
  for(const [key,v]of Object.entries(obj)){
   if(v&&typeof v==='object'&&!Array.isArray(v)&&typeof v.path==='string'&&typeof v.sha256==='string'){
    eq('REF.'+name+'.'+key,{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob},f[v.path]?.pin);
   }
  }
  eq('BOUND.'+name+'.source_only',obj.source_only,true);
  eq('BOUND.'+name+'.execution_authorized',obj.execution_authorized,false);
  eq('BOUND.'+name+'.actual_source_commit',obj.actual_source_commit,null);
  eq('BOUND.'+name+'.actual_run_id',obj.actual_run_id,null);
  eq('BOUND.'+name+'.actual_job_id',obj.actual_job_id,null);
 }
 eq('BOUND.current_source',R.source,{commit:C.source_commit,tree:C.source_tree,prefix:C.source_prefix,...C.source});
 eq('BOUND.current_source_API',R.source_API.commit,'99a1ed1af18a014d7cf4bb4a235be0fe4d511285');
 eq('BOUND.genuine_Prefix_FULL',R.additional_FULL_dependency.Root_FULL.commit,'70c1a8a2d60b203281398e9d9e3a3f910d79872b');
 eq('BOUND.future_target_object',R.actual_object,null);
 eq('BOUND.decoder_invocation_forbidden',D.decoder_evaluation_authorized,false);
 eq('BOUND.prior_target_attempts',R.current_target_prior_attempts,0);
 eq('BOUND.no_actual_target_failure_claim',R.actual_focused_target_failure_claimed,false);
 for(const path of ['source_manifest.json','review_request.json','owned_decoder/review_request.json'])eq('ID.'+path,H.pinText(f[path].raw),f[path].pin);
 const failed=checks.filter(x=>!x.pass);
 return{schema:'p196.focused385.new_outer_request_comparisons.v1',status:failed.length?'FAIL':'PASS_NEW_OUTER_REQUEST_BINDINGS',
  passed:checks.length-failed.length,failed:failed.length,checks,
  adopted_prior_current_metadata_passes:557,prior_current_metadata_reexecutions:0,
  subject_calls:0,old_validator_replays:0,actual_execution:null};
}
