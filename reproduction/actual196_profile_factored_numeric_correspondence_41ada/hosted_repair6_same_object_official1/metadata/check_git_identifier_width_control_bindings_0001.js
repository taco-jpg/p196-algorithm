function checkGitWidthCurrentControls(parent,files){
 const out=[],eq=(id,a,b)=>out.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b}),ok=(id,v)=>eq(id,Boolean(v),true);
 const q=JSON.parse(files["review_request.json"].raw),oldQ=JSON.parse(parent["review_request.json"].raw),d=JSON.parse(files["owned_decoder/review_request.json"].raw),oldD=JSON.parse(parent["owned_decoder/review_request.json"].raw),m=JSON.parse(files["source_manifest.json"].raw);
 for(const [field,path]of [["plan_sha256","plan.json"],["coordinator_sha256","run_first_official.py"],["restorer_sha256","restore_inputs.py"],["source_manifest_sha256","source_manifest.json"]])eq("operations_required/"+field,q.required_review_fields[field],files[path].pin.sha256);
 eq("operations/required_field_count",Object.keys(q.required_review_fields).length,77);eq("operations/declared_field_count",q.required_review_field_count,77);
 eq("operations/required_key_names_unchanged",Object.keys(q.required_review_fields),Object.keys(oldQ.required_review_fields));
 eq("operations/only_affected_required_values",Object.keys(oldQ.required_review_fields).filter(k=>JSON.stringify(q.required_review_fields[k])!==JSON.stringify(oldQ.required_review_fields[k])).sort(),["plan_sha256","coordinator_sha256","restorer_sha256","source_manifest_sha256"].sort());
 for(const[field,path]of [["plan","plan.json"],["source_manifest","source_manifest.json"],["coordinator","run_first_official.py"],["author_current_checks","validation/comparison_summary.json"],["current_consumer_bindings","metadata/current_dispatch_bindings.json"]])for(const k of ["bytes","sha256","git_blob"])eq("operations_descriptor/"+field+"/"+k,q[field][k],files[path].pin[k]);
 for(const[path,desc]of Object.entries(q.source_derivations))for(const k of ["bytes","sha256","git_blob"])eq("derivation_descriptor/"+path+"/"+k,desc[k],files[desc.path].pin[k]);
 eq("operations/parent_commit",q.parent_commit,"9a48ab5f4c1e842eb7b0bc8c53e9d8704a3c1591");eq("operations/parent_tree",q.parent_tree,"1af00bf851f6dd3f77ca1507a96a1f75802b28de");
 eq("decoder/required_count",Object.keys(d.required_fields).length,44);eq("decoder/required_key_names_unchanged",Object.keys(d.required_fields),Object.keys(oldD.required_fields));
 eq("decoder/only_affected_required_values",Object.keys(oldD.required_fields).filter(k=>JSON.stringify(d.required_fields[k])!==JSON.stringify(oldD.required_fields[k])).sort(),["plan_sha256","source_manifest_sha256"].sort());
 for(const[field,path]of [["plan","plan.json"],["manifest","source_manifest.json"]])for(const k of ["bytes","sha256","git_blob"])eq("decoder_descriptor/"+field+"/"+k,d[field][k],files[path].pin[k]);
 eq("decoder/plan_sha",d.required_fields.plan_sha256,files["plan.json"].pin.sha256);eq("decoder/manifest_sha",d.required_fields.source_manifest_sha256,files["source_manifest.json"].pin.sha256);
 const expected=Object.entries(files).filter(([p])=>!m.excluded_control_paths.includes(p)).map(([path,f])=>({path,mode:"100644",...f.pin})).sort((a,b)=>a.path.localeCompare(b.path));
 eq("manifest/entry_count",m.files.length,expected.length);ok("manifest/all_current_rows_match",JSON.stringify(m.files)===JSON.stringify(expected));
 eq("manifest/exclusions",m.excluded_control_paths,["source_manifest.json","review_request.json","owned_decoder/review_request.json"]);
 for(const p of Object.keys(parent).filter(p=>p.startsWith("official_checkout_payloads/")))if(files[p].pin.git_blob!==parent[p].pin.git_blob)throw Error("Unexpected checkout change: "+p);
 eq("scope/checkout_preserved",Object.keys(parent).filter(p=>p.startsWith("official_checkout_payloads/")).length,1397);
 eq("scope/decoder_source_unchanged",files["owned_decoder/decode_owned_original.js"].pin,parent["owned_decoder/decode_owned_original.js"].pin);
 eq("scope/producer_unchanged",files["print_retained_diagnostics.py"].pin,parent["print_retained_diagnostics.py"].pin);
 eq("scope/current_independent_gate_pending",m.preexecution_correction.independent_operations_and_decoder_binding_review_pending,true);
 eq("scope/original_packet_unexecuted",m.preexecution_correction.original_packet_executed,false);
 eq("scope/old_success_replays",m.preexecution_correction.previous_successes_replayed,0);
 return {schema:"p196-factored6-git-width-correction-current-control-comparisons-v1",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),subject_calls:0,old_success_replays:0};
}
