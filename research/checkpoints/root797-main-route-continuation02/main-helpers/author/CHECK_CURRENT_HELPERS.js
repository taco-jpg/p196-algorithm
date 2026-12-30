function inspectMainCasAdapter(data,fingerprint){
 const rows=[];const add=(id,pass,evidence={})=>rows.push({id,pass:!!pass,...evidence});
 const count=(s,x)=>s.split(x).length-1;
 const tools=s=>[...s.matchAll(/tools\.([A-Za-z0-9_]+)/g)].map(x=>x[1]);
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const guard=data.guard;
 for(const [name,f] of Object.entries(data.functions)){
  const a=f.original,b=f.current,fp=fingerprint(a),cp=fingerprint(b);
  add(name+".original_whole_identity",fp.bytes===f.original_binding.bytes&&fp.sha256===f.original_binding.sha256&&fp.git_blob_sha1===f.original_binding.git_blob_sha1,{pin:fp});
  add(name+".candidate_whole_identity",same(cp,f.current_computed),{pin:cp});
  add(name+".signature_only_name_change",a.split("\n")[0].replace("function "+name+"(","function "+f.spec.name+"(")===b.split("\n")[0]);
  let syntax=true;try{new Function("return ("+b+");");}catch(e){syntax=false;}
  add(name+".parse_only_no_invocation",syntax);
  let forward=a;
  for(const g of f.groups){const n=count(forward,g.before);add(name+".forward."+g.id,n===1,{occurrences:n});if(n===1){const at=forward.indexOf(g.before);forward=forward.slice(0,at)+g.after+forward.slice(at+g.before.length);}}
  add(name+".complete_forward",forward===b);
  let inverse=b;
  for(const g of [...f.groups].reverse()){const n=count(inverse,g.after);add(name+".inverse."+g.id,n===1,{occurrences:n});if(n===1){const at=inverse.indexOf(g.after);inverse=inverse.slice(0,at)+g.before+inverse.slice(at+g.after.length);}}
  add(name+".complete_inverse",inverse===a);
  add(name+".tool_call_inventory_unchanged",same(tools(a),tools(b)),{tools:tools(b)});
  add(name+".no_historical_branch_state_access",!b.includes('"root198_latest_ref"')&&!b.includes('"root198_latest_tree"')&&!b.includes("p196-custody/f86-v163-recovery"));
  add(name+".explicit_main_route_guard_once",count(b,guard)===1);
  const external=b.indexOf("await tools.");
  add(name+".route_guard_before_any_direct_tool_call",external<0||b.indexOf(guard)<external);
  add(name+".shared_hash_dependency_unchanged",count(a,'load("root198_hash_helpers_code")')===count(b,'load("root198_hash_helpers_code")'));
  add(name+".shared_unwrap_dependency_unchanged",count(a,'load("root198_unwrap_code")')===count(b,'load("root198_unwrap_code")'));
 }
 function protectedSpan(name,id,start,end){
  const a=data.functions[name].original,b=data.functions[name].current;
  const i=a.indexOf(start),j=a.indexOf(end,i+start.length);
  add(name+".protected."+id,i>=0&&j>i&&count(a,start)===1&&count(a,end)===1&&b.includes(a.slice(i,j)),{start,end});
 }
 const pub=data.functions.publishReviewedFiles.current,bound=data.functions.publishBoundPacket.current,act=data.functions.activateRecoveredNative.current,adm=data.functions.publishAdmittedNative.current;
 for(const [name,s]of [["publishReviewedFiles",pub],["publishBoundPacket",bound]]){
  add(name+".isolated_cache_key_guard",s.includes('if(typeof key!=="string"||!key.startsWith("root797_main_"))throw Error('));
  add(name+".single_main_CAS_target",count(s,'branch_name:"main"')===1&&count(s,"force:false")===1);
  add(name+".state_written_only_after_success_guard",count(s,'store("root797_main_route_state"')===1&&s.indexOf('store("root797_main_route_state"')>s.indexOf('if(moved.success!==true)throw Error('));
  add(name+".published_branch_and_ref",s.includes('branch:"main"')&&s.includes('route_ref:"refs/heads/main"'));
 }
 add("publishReviewedFiles.explicit_parent_tree",pub.includes("const parent=mainRoute.expected_sha,base=mainRoute.base_tree_sha,")&&pub.includes("base_tree_sha:base")&&pub.includes("parent_sha:parent")&&pub.includes("expected_sha:parent"));
 add("publishReviewedFiles.candidate_parent_tree_tag",pub.includes('const candidate={parent,base_tree:base,route_ref:"refs/heads/main",tree:tree.sha,commit:commit.sha};'));
 add("publishBoundPacket.explicit_parent_tree",bound.includes("const parent=mainRoute.expected_sha;")&&bound.includes("base_tree_sha:mainRoute.base_tree_sha")&&bound.includes("parent_sha:parent")&&bound.includes("expected_sha:candidate.parent"));
 add("publishBoundPacket.resume_matches_current_parent_tree_ref",bound.includes('candidate.parent!==mainRoute.expected_sha||candidate.base_tree!==mainRoute.base_tree_sha||candidate.route_ref!=="refs/heads/main"'));
 add("publishBoundPacket.resume_guard_before_readback_CAS",bound.indexOf("Cached candidate does not match")<bound.indexOf('let critical=load(key+"_critical_readback")')&&bound.indexOf("Cached candidate does not match")<bound.indexOf("github_update_ref"));
 add("publishBoundPacket.cached_result_main_tag",bound.includes('if(done.branch!=="main"||done.route_ref!=="refs/heads/main")throw Error("Cached publication is not main")'));
 protectedSpan("publishReviewedFiles","file_pin_loop_and_tree","for(const p of paths)","const commit=");
 protectedSpan("publishReviewedFiles","commit_creation","const commit=","const candidate=");
 protectedSpan("publishReviewedFiles","full_readback","const rows=[];","const moved=");
 protectedSpan("publishBoundPacket","packet_tree_and_all_leaf_bindings"," const pins={};"," let candidate=");
 protectedSpan("publishBoundPacket","critical_whole_readback"," let critical="," const moved=");
 add("activation.global_native_dedup_preserved",act.includes('if(load("root"+scope+"_native_activation_head"))throw Error("Native already activated");'));
 add("activation.main_preparation_join",act.includes('prep.branch!=="main"||prep.route_ref!=="refs/heads/main"')&&act.includes('typeof prep.commit!=="string"||!/^[0-9a-f]{40}$/.test(prep.commit)'));
 add("activation.template_route_join",act.includes('routeTemplate.expected_branch!=="main"'));
 add("activation.runner_hash_join",act.includes('routeTemplate.approved_runner_sha256!==H.fingerprint(cf["HOSTED_RUNNER.py"]).sha256'));
 add("activation.workflow_hash_join",act.includes('routeTemplate.approved_workflow_sha256!==H.fingerprint(cf["HOSTED_WORKFLOW.yml.txt"]).sha256'));
 add("activation.route_joins_before_claim_renewal",act.indexOf("Current main template and executable pins do not match")<act.indexOf("serotine_renew"));
 add("activation.main_delegate_and_cache",act.includes('load("root797_main_publish_reviewed_files_code")')&&act.includes('"root797_main_root"+scope+"_native_activation_publication"')&&!act.includes('load("root797_publish_reviewed_files_recovered_code")'));
 add("activation.main_self_archive",act.includes('"research/checkpoints/root797-main-route-helpers01/ACTIVATE_CORRECTED_NATIVE_MAIN.js":load("root797_main_activate_corrected_native_with_closures_code")'));
 protectedSpan("activateRecoveredNative","actual_claim_renewal_and_797","const current=load(","const act=JSON.parse");
 protectedSpan("activateRecoveredNative","disabled_template_paths_peer_source_ledger","const act=JSON.parse","const requiredOriginalScopes=");
 protectedSpan("activateRecoveredNative","original_failed_scope_closures","const requiredOriginalScopes=","act.deduplication=");
 protectedSpan("activateRecoveredNative","dedup_ledger_pending","act.deduplication=","const files=");
 protectedSpan("activateRecoveredNative","actual_activation_head_record",'store("root"+scope+"_native_activation_head"',"return{scope,head:");
 add("admission.main_key_and_publisher",adm.includes('key="root797_main_root"+scope+"_accepted_publication"')&&adm.includes('load("root797_main_publish_reviewed_files_code")')&&!adm.includes('load("root797_publish_reviewed_files_recovered_code")'));
 add("admission.main_preparation_before_staging",adm.includes('mainPrep.branch!=="main"||mainPrep.route_ref!=="refs/heads/main"')&&adm.indexOf("Admission requires the actual main-route preparation")<adm.indexOf('if(!load(key+"_prepared"))'));
 add("admission.existing_candidate_no_double_charge_guard",adm.includes('if(load(key+"_candidate"))throw Error("Resume existing publication candidate without repeating charge");'));
 add("admission.cached_result_main_tag",adm.includes('if(done.branch!=="main"||done.route_ref!=="refs/heads/main")throw Error("Cached admission publication is not main")'));
 add("admission.main_self_archive",adm.includes('files["research/checkpoints/root797-main-route-helpers01/PUBLISH_ADMITTED_NATIVE_MAIN.js"]=load("root797_main_publish_admitted_native_code")'));
 protectedSpan("publishAdmittedNative","actual_admission_and_receipt_guards","const a=load(","function addDecimal");
 protectedSpan("publishAdmittedNative","exact_decimal_and_cost","function addDecimal","a.current_root_unique_cost=");
 protectedSpan("publishAdmittedNative","opaque_receipt_logs_objects_sources","a.current_root_unique_cost=","ledger[costKey]=cost;");
 protectedSpan("publishAdmittedNative","once_cost_and_accepted_components","ledger[costKey]=cost;",'files["research/checkpoints/root516-current/CHECKPOINT.json"]');
 protectedSpan("publishAdmittedNative","staged_cost_state",'store("root"+scope+"_unique_cost"',"const p=load(key");
 protectedSpan("publishAdmittedNative","global_accepted_result","const cp=load(","return{...published,scope,");
 const state=JSON.parse(data.state_template),t=data.controller_template;
 add("template.main_route_exact",state.repository==="taco-jpg/p196-algorithm"&&state.branch==="main"&&state.ref==="refs/heads/main");
 add("template.disabled_and_unbound",state.enabled===false&&state.expected_sha===null&&state.base_tree_sha===null&&state.last_successful_publication===null);
 add("operative_route.current_runner_hash",t.approved_runner_sha256===fingerprint(data.controller_runner).sha256);
 add("operative_route.current_workflow_hash",t.approved_workflow_sha256===fingerprint(data.controller_workflow).sha256);
 add("operative_route.current_template_main_disabled",t.expected_branch==="main"&&t.enabled===false&&t.approved_preparation_commit===null);
 add("operative_route.current_runner_main",/^BRANCH = "main"$/m.test(data.controller_runner));
 add("operative_route.workflow_main_contexts",data.controller_workflow.includes("main")&&!data.controller_workflow.includes("p196-custody/f86-v163-recovery"));
 add("operative_route.no_actual_main_binding",data.actual_main_binding_present===false);
 add("operative_route.no_candidate_installed",data.candidate_stores_present.every(x=>x===false));
 return{schema:"p196-main-cas-helper-static-checks-v1",status:rows.every(x=>x.pass)?"PASS_SOURCE_ONLY_CURRENT_STATIC_CHECKS":"FAIL",check_count:rows.length,pass_count:rows.filter(x=>x.pass).length,rows,execution:{helper_invocations:0,native:0,provider:0,ref_mutations:0,old_suites:0},qualification:"Author-side current DATA checks only. Function bodies were syntax parsed but never invoked; no mocked or real publication/CAS/native behavior is claimed."};
}
