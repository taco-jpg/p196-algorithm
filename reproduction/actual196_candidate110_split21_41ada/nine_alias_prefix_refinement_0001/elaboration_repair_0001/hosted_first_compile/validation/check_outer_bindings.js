function checkRepairOuter(s){
 const F=s.files,C=s.config,M=s.manifest,R=s.operations_request,D=s.decoder_request,checks=[];
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(name,actual,expected)=>checks.push({name,pass:JSON.stringify(norm(actual))===JSON.stringify(norm(expected)),actual,expected});
 const paths=Object.keys(F).filter(p=>!["source_manifest.json","review_request.json","owned_decoder/review_request.json"].includes(p)).sort();
 eq("manifest exact path set",M.files.map(x=>x.path),paths);eq("manifest count",M.file_count,paths.length);
 for(const row of M.files)eq("manifest exact identity:"+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},F[row.path]?.pin);
 eq("operations field count",R.required_review_fields_count,Object.keys(R.required_review_fields).length);
 eq("decoder field count",D.required_review_fields_count,Object.keys(D.required_review_fields).length);
 for(const[field,path]of Object.entries(s.dispatch_paths))eq("named current dispatch:"+field,R.required_review_fields[field],F[path].pin.sha256);
 for(const request of[R,D]){
  for(const[k,v]of Object.entries(request))if(v&&typeof v==="object"&&!Array.isArray(v)&&typeof v.path==="string"&&F[v.path]&&"sha256"in v)eq("request descriptor:"+request.schema+":"+k,{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob},F[v.path].pin);
 }
 const q=R.required_review_fields,t=D.required_review_fields;
 eq("required current status",[R.required_status,q.status,D.required_status,t.status],[C.operations_status,C.operations_status,C.decoder_status,C.decoder_status]);
 eq("required source pair",[q.source_bytes,q.source_sha256,q.source_git_blob,t.source_bytes,t.source_sha256],[C.source.bytes,C.source.sha256,C.source.git_blob,C.source.bytes,C.source.sha256]);
 eq("current guard API schemas",[q.current_source_API_schema,q.current_Root_readiness_schema,q.current_Root_readiness_status],[C.source_API_schema,C.Root_API_schema,C.Root_API_status]);
 eq("current copied closure/counts",[q.accepted_dependencies,q.target_closure,q.protected_paths,q.prospective_compile_protection_entries,q.prospective_official_protection_entries],[15,16,41,42,64]);
 eq("current parent source",q.parent_source_files,24);eq("current checkout",[q.checkout_payload_count,q.checkout_payload_bytes,q.checkout_payload_tree],[C.checkout.count,C.checkout.bytes,C.checkout.tree]);
 eq("new branch/workflow",[q.branch,q.workflow_path,t.branch,t.workflow_path],[C.branch,C.workflow_path,C.branch,C.workflow_path]);
 eq("new attempt zero and prior scope closed",[q.current_target_prior_attempts,q.current_repaired_source_attempts,q.prior_actual_scope_permanently_closed,t.current_target_prior_attempts,t.current_repaired_source_attempts,t.prior_actual_scope_permanently_closed],[1,0,true,1,0,true]);
 eq("new source output absent",[q.actual_source_commit,q.actual_run_id,q.actual_job_id,q.actual_object,q.actual_compile_receipt,q.actual_kernel_receipt,q.actual_axiom_receipt],[null,null,null,null,null,null,null]);
 eq("current decoder source",[t.decoder_sha256,t.decoder_bytes,t.decoder_git_blob],[F["owned_decoder/decode_owned_original.js"].pin.sha256,F["owned_decoder/decode_owned_original.js"].pin.bytes,F["owned_decoder/decode_owned_original.js"].pin.git_blob]);
 eq("current decoder plan/manifest",[t.plan_sha256,t.source_manifest_sha256],[F["plan.json"].pin.sha256,F["source_manifest.json"].pin.sha256]);
 eq("no actual execution authority",[q.execution_authorized,t.execution_authorized,q.full_kernel_acceptance,t.full_kernel_acceptance],[false,false,false,false]);
 eq("source API adoption unread replay count",R.retained_comparisons.replayed,0);
 return{schema:"p196.nine_alias.repair1.outer_binding_checks.v1",status:checks.every(x=>x.pass)?"PASS":"HELD_OUTER_BINDING_FINDING",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,subject_calls:0,old_comparisons_replayed:0};
}
