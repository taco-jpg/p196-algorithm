return function(H,S,Old){
 const checks=[],ck=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",evidence}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),files=S.files;
 const expected=S.expected_changed.slice().sort(),changed=S.changed.slice().sort();
 ck("changed_path_boundary",same(changed,expected),{changed});
 ck("original_path_preservation",Object.keys(Old.files).every(p=>files[p]),{old_paths:Object.keys(Old.files).length,current_paths:Object.keys(files).length});
 const retained=Object.keys(Old.files).filter(p=>!expected.includes(p));
 ck("unchanged_existing_identity_vector",retained.every(p=>files[p].pin.git_blob===Old.files[p].pin.git_blob),{count:retained.length});
 const historical=expected.every(p=>files["history/CANONICAL12184-PEER-C01/before/"+p].pin.git_blob===Old.files[p].pin.git_blob);
 ck("all_nine_beforeimages_exact",historical,{count:expected.length});
 for(const r of S.manifest.files){
   ck("manifest:"+r.path,!!files[r.path]&&["bytes","sha256","git_blob"].every(k=>r[k]===files[r.path].pin[k]),{pin:{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}});
 }
 ck("manifest_complete_excluding_self_outer",same(S.manifest.files.map(r=>r.path).sort(),Object.keys(files).filter(p=>!S.manifest.excluded_self_and_outer_requests.includes(p)).sort()),{count:S.manifest.files.length});
 ck("manifest_count",S.manifest.file_count===Object.keys(files).length-3,{declared:S.manifest.file_count});
 for(const [kind,q,paths]of [["operations",S.operations_request,{source_manifest:"source_manifest.json",plan:"plan.json",coordinator:"run_first_compile.py",exact_derivations:"metadata/program_source_derivations.json",required_runtime_review_fields:"metadata/runtime_review_consumer_requirements.json"}],["decoder",S.decoder_request,{source_manifest:"source_manifest.json",plan:"plan.json",coordinator:"run_first_compile.py",current_derivations:"metadata/program_source_derivations.json"}]]){
   for(const [key,p]of Object.entries(paths))ck(kind+":"+key,["bytes","sha256","git_blob"].every(k=>q[key][k]===files[p].pin[k]),{path:p,pin:files[p].pin});
   ck(kind+":required_field_count",q.required_review_fields_count===Object.keys(q.required_review_fields).length,{count:q.required_review_fields_count});
   ck(kind+":source_only_null_actual",q.source_only===true&&q.execution_authorized===false&&q.actual_source_commit===null&&q.actual_run_id===null&&q.actual_job_id===null&&q.actual_object===null,{source_only:q.source_only});
   const before=JSON.parse(Old.files[kind==="operations"?"review_request.json":"owned_decoder/review_request.json"].raw);
   const keys=Object.keys(q.required_review_fields).filter(k=>!same(q.required_review_fields[k],before.required_review_fields[k])).sort();
   const expectedKeys=(kind==="operations"?["plan_sha256","coordinator_sha256","source_manifest_sha256"]:["plan_sha256","source_manifest_sha256"]).sort();
   ck(kind+":only_affected_required_hashes",same(keys,expectedKeys),{keys});
   ck(kind+":plan_required_hash",q.required_review_fields.plan_sha256===files["plan.json"].pin.sha256,{sha256:q.required_review_fields.plan_sha256});
   ck(kind+":manifest_required_hash",q.required_review_fields.source_manifest_sha256===files["source_manifest.json"].pin.sha256,{sha256:q.required_review_fields.source_manifest_sha256});
 }
 ck("operations:coordinator_required_hash",S.operations_request.required_review_fields.coordinator_sha256===files["run_first_compile.py"].pin.sha256,{sha256:files["run_first_compile.py"].pin.sha256});
 const program=JSON.parse(files["metadata/program_source_derivations.json"].raw);
 ck("current_coordinator_derivation",same(program.programs.find(x=>x.path==="run_first_compile.py").current,files["run_first_compile.py"].pin),{current:files["run_first_compile.py"].pin});
 ck("retained_program_records_unreplayed",program.programs.filter(x=>x.path!=="run_first_compile.py").every(x=>same(x,JSON.parse(Old.files["metadata/program_source_derivations.json"].raw).programs.find(y=>y.path===x.path))),{count:program.programs.length-1});
 ck("new_operation_count",program.final_binding_operations===11&&program.final_binding_substitutions===12,{operations:program.final_binding_operations,substitutions:program.final_binding_substitutions});
 ck("schema_and_resource_controls_unchanged",["schema","status","accepted_dependencies","required_dependencies","target_closure","first_timeout_seconds","same_object_kernel_timeout_seconds","fresh_imported_axiom_timeout_seconds","endpoints","branch","workflow_path"].every(k=>same(S.plan[k],Old.plan[k])),{endpoints:S.plan.endpoint_count,accepted:S.plan.accepted_dependencies,closure:S.plan.target_closure});
 return {schema:"p196.canonical_DFA12184.C01.outer_delta_checks.v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks,pass:checks.filter(x=>x.status==="PASS").length,fail:checks.filter(x=>x.status==="FAIL").length,old_checks_replayed:0,subject_calls:0};
}