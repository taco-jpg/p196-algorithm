function reviewPublication(n,H,K){
 const {get,raw,norm,eq}=K;
 const s=load(n+":subject"),rq=load(n+":current_request"),f=rq.required_review_fields,api=get("source_API.json"),m=get("source_manifest.json"),ho=load(n+":handoff");
 const fileMap=Object.fromEntries(m.source_files.map(x=>[x.path,x]));
 fileMap["source_manifest.json"]=H.describe(raw("source_manifest.json"));fileMap["review_request.json"]=H.describe(raw("review_request.json"));
 eq("current_required_field_count",Object.keys(f).length,103);eq("declared_current_required_field_count",rq.required_field_count,103);
 const projection={...api,source_API_record:H.describe(raw("source_API.json")),source_manifest_record:H.describe(raw("source_manifest.json")),reviewed_commit:s.commit,reviewed_root_tree:s.tree,reviewed_owned_tree:s.owned_tree,reviewed_parent:s.parent,reviewed_prefix:s.prefix};
 for(const [k,v]of Object.entries(f))eq("required_field/"+k,projection[k],v);
 eq("subject_publication",rq.subject_publication,s);eq("handoff_publication",ho.main,s);
 eq("review_schema",rq.review_schema,"p196.independent.original196.current_base_recurrent_permutation.source_API_review.v1");
 eq("review_status",rq.required_status,"PASS_CURRENT_BASE_RECURRENT_PERMUTATION_SOURCE_API_AND_CALLERS");
 eq("manifest_parent",m.parent.commit,s.parent);eq("manifest_prefix",m.prefix,s.prefix);
 eq("manifest_paths",m.total_owned_paths_including_manifest_and_request,39);eq("manifest_source_files_count",m.source_files.length,37);
 eq("subject_custody_paths",load(n+":subject_custody").paths,39);
 for(const k of ["commit","parent","prefix","owned_tree"])eq("subject_custody/"+k,load(n+":subject_custody")[k],s[k]);
 eq("subject_custody/root_tree",load(n+":subject_custody").root_tree,s.tree);
 for(const r of load(n+":subject_custody").path_checks){
   const p=fileMap[r.path];eq("subject_path/"+r.path,{bytes:r.actual.size,git_blob:r.actual.sha,mode:r.actual.mode},{bytes:p.bytes,git_blob:p.git_blob,mode:"100644"});
 }
 for(const [path,p]of Object.entries(fileMap))if(typeof raw(path)==="string")eq("whole_raw/"+path,H.describe(raw(path)),norm(p));
 for(const [path,p]of Object.entries(ho.records))eq("handoff_record/"+path,norm(p),norm(fileMap[path]));
 eq("handoff_request_pin",ho.current_review_request,H.describe(load(n+":current_requestRaw")));
 eq("handoff_readback_pin",ho.publication_readback,H.describe(load(n+":companion_readbackRaw")));
 const comp=load(n+":subject_companion_custody");
 eq("companion_parent",comp.parent,s.commit);eq("companion_path_count",comp.rows.length,3);
 for(const r of comp.rows){
   const body=r.path==="HANDOFF.json"?load(n+":handoffRaw"):r.path==="current_review_request.json"?load(n+":current_requestRaw"):load(n+":companion_readbackRaw");
   const p=H.describe(body);eq("companion_path/"+r.path,{bytes:r.bytes,git_blob:r.git_blob},{bytes:p.bytes,git_blob:p.git_blob});
 }
 const pinFields={adapter_source:"source/current_base_recurrent_permutation_trial.js",trial_launch_source:"launch/run_product_trial.js",input_program_source:"source/admit_current_product_inputs.js",input_caller_source:"launch/run_input_admission.js",input_plan:"input_admission_plan.json",caller_contract:"caller_contract.json",top_level_control:"top_level_tool_control.json",input_prepared_template:"input_prepared.template.json",trial_prepared_template:"trial_prepared.template.json",exact_source_derivation:"exact_source_derivation.json",minimal_future_Lean_route:"minimal_future_Lean_route.json",existing_action_boundary:"existing_action_boundary.json"};
 for(const [k,p]of Object.entries(pinFields))eq("API_content_pin/"+k,f[k],H.describe(raw(p)));
}
