function comparePersistentRegisterCurrentBindings(S,I,task,H) {
  const O=S.files,C=S.config,P=S.plan,records=[];
  const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}"):JSON.stringify(x);
  const check=(id,yes,expected,observed)=>records.push({id,status:yes?"PASS":"FAIL",expected,observed});
  const eq=(id,a,b)=>check(id,canonical(a)===canonical(b),b,a);
  const J=p=>JSON.parse(O[p].raw),old=p=>JSON.parse(I[p].raw);
  const text=(p,s)=>check("literal/"+p+"/"+s,O[p].raw.includes(s),s,O[p].raw.includes(s));
  const sourcePath="compile_source/"+task.short+".lean.txt";
  eq("new_subject_exact",O[sourcePath].pin,task.source);
  eq("new_subject_complete_raw_pin",H.pinText(O[sourcePath].raw),task.source);
  eq("source_API_aggregate_pin",H.pinText(O["compile_source/independent_source_API_review.json"].raw),O["compile_source/independent_source_API_review.json"].pin);
  const peer=J("compile_source/independent_source_API_review.json"),root=J("reference/current_Root_source_API_review.json");
  eq("nested_generic_review_module",peer.generic_donor.module,task.module);
  eq("nested_generic_review_source",peer.generic_donor.source,task.source);
  eq("nested_generic_review_status",peer.generic_donor.status,"PASS_SOURCE_API_UNCOMPILED");
  check("aggregate_top_subject_not_misused",peer.module!==task.module,true,peer.module!==task.module);
  eq("Root_generic_module",root.module,task.module);
  eq("Root_generic_source",root.source,task.source);
  eq("Root_generic_source_commit",root.source_commit,task.source_commit);
  eq("Root_generic_status",root.status,"PASS_PERSISTENT_PREFIX_REGISTER_SOURCE_API");
  eq("Root_genuine_peer_pin",root.independent_review,O["compile_source/independent_source_API_review.json"].pin);
  eq("Root_peer_commit",root.independent_review_commit,task.independent_API_commit);
  eq("Root_ordered_endpoint_names",root.public_endpoints,task.endpoint_names);
  check("Root_actual_tuple_null",Object.values(root.actual).every(x=>x===null),true,Object.values(root.actual).every(x=>x===null));
  const contracts=J("acceptance_contracts.json");
  for(const[k,v]of Object.entries(contracts.source_api.required_fields))eq("current_peer_selector/"+k,peer[k],v);
  for(const[k,v]of Object.entries(contracts.Root_source_api.required_fields))eq("current_Root_selector/"+k,root[k],v);
  eq("guard_contract_actual_peer_status",contracts.source_api.required_status,peer.status);
  eq("guard_contract_target_selector",contracts.source_api.target_selector,"generic_donor");
  eq("guard_contract_Root_commit",contracts.Root_source_api.accepted_commit,task.root_API_commit);
  const inv=J("compile_source/harness/import_inventory.json"),srcInv=J("reference/accepted_source_inventory.json");
  eq("accepted_13_rows_unchanged",inv.modules,old("compile_source/harness/import_inventory.json").modules);
  eq("accepted_source_inventory_rows_unchanged",srcInv.modules,old("reference/accepted_source_inventory.json").modules);
  eq("accepted_import_receipt_raw_unchanged",O["accepted_imports.json"].raw,I["accepted_imports.json"].raw);
  eq("exact_13_14",[inv.accepted_dependency_modules,inv.required_dependency_modules,inv.pending_full_dependency_modules,inv.prospective_total_module_closure],[13,13,0,14]);
  eq("runtime_inventory_new_source",[inv.module,inv.source_sha256,inv.source_bytes],[task.module,task.source.sha256,7372]);
  eq("runtime_inventory_current_source_inventory",inv.source_inventory_sha256,O["reference/accepted_source_inventory.json"].pin.sha256);
  const req=J("requirements.json"),oldReq=old("requirements.json"),execution=J("compile_source/harness/execution_inputs.json"),shape=J("expected_official_protection_shape.json"),index=J("checkout_payload_index.json");
  eq("accepted_pairs_and_tools_preserved",req.destinations.filter(r=>!req.contents[r.content_key].package_path),oldReq.destinations.filter(r=>!oldReq.contents[r.content_key].package_path));
  eq("all_restoration_counts",[req.destinations.length,new Set(req.destinations.map(r=>r.path)).size,req.required_paths,Object.keys(req.contents).length,req.distinct_payloads],[35,35,35,35,35]);
  eq("restoration_byte_sum",req.required_bytes,req.destinations.reduce((s,r)=>s+r.bytes,0));
  eq("payload_byte_sum",req.unique_bytes,Object.values(req.contents).reduce((s,r)=>s+r.bytes,0));
  eq("current_protection_map",execution.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
  eq("official_shape_fixed_files",shape.original_fixed_files,execution.protected_files);
  eq("official_shape_fixed_paths",shape.original_fixed_paths,execution.protected_files);
  eq("official_shape_counts",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count,shape.newly_bound_paths.length],[35,23,58,23]);
  check("official_dynamic_paths_unique",new Set(shape.newly_bound_paths.map(r=>r.path)).size===23,23,new Set(shape.newly_bound_paths.map(r=>r.path)).size);
  for(const r of req.destinations){
    const c=req.contents[r.content_key];eq("destination_content/"+r.path,[c.sha256,c.bytes],[r.sha256,r.bytes]);
    if(c.package_path)eq("current_package_fixture/"+c.package_path,{git_blob:c.blob,bytes:c.bytes,sha256:c.sha256},O[c.package_path].pin);
  }
  const expectedGit=Object.values(req.contents).filter(c=>c.kind==="git_blob").map(c=>({sha256:c.sha256,git_blob:c.blob,bytes:c.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  eq("current_checkout_catalog",index.entries,expectedGit);
  eq("checkout_counts",[index.entry_count,index.direct_content_rows,index.entries.length],[20,20,20]);
  eq("checkout_total_bytes",index.total_payload_bytes,index.entries.reduce((s,r)=>s+r.bytes,0));
  eq("checkout_maximum_bytes",index.maximum_payload_bytes,Math.max(...index.entries.map(r=>r.bytes)));
  eq("checkout_required_exact_current_total",index.total_payload_bytes,1245675);
  eq("checkout_max_unchanged",index.maximum_payload_bytes,800836);
  const bb=[];for(const r of index.entries){bb.push(...H.utf8Bytes("100644 "+r.sha256+"\0"));for(let a=0;a<40;a+=2)bb.push(parseInt(r.git_blob.slice(a,a+2),16));}
  eq("checkout_tree_exact_serialization",index.git_tree,H.sha1Bytes([...H.utf8Bytes("tree "+bb.length+"\0"),...bb]));
  eq("checkout_requirement_current_pin",index.requirements_sha256,O["requirements.json"].pin.sha256);
  for(const r of index.entries)eq("checkout_alias/"+r.sha256,O["checkout_payloads/"+r.sha256].pin,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
  for(const p of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){
    eq("required_helper_alias/"+p,O["helpers/"+p].pin,O[p].pin);
    text("restore_inputs.py","package / 'helpers/"+p+"'");
  }
  const parent=J("history/parent_source_inventory.json"),directory=J("inputs/canonical_parent_source_directory.json");
  eq("original_source_directory_commit",parent.commit,task.source_commit);
  eq("original_source_directory_path",parent.prefix,task.source_prefix);
  eq("original_source_inventory_count",parent.files.length,5);
  eq("original_directory_filenames",parent.files.map(x=>x.path).sort(),directory.filter(x=>x.type==="file").map(x=>x.name).sort());
  for(const row of parent.files){
    const d=directory.find(x=>x.name===row.path);eq("original_directory_entry/"+row.path,[row.git_blob,row.bytes],[d.sha,d.size]);
    eq("prepared_original_source_alias/"+row.path,O["prepared_source/"+row.path].pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
  }
  const workflow=O["workflow.yml.draft"].raw;
  eq("source_directory_two_workflow_consumers",workflow.split(task.source_prefix).length-1,2);
  const sparse=workflow.split("sparse-checkout: |")[1]?.split("      - name:")[0]||"";
  check("source_directory_in_sparse_checkout",sparse.split("\n").map(x=>x.trim()).includes(task.source_prefix),task.source_prefix,sparse.split("\n").map(x=>x.trim()).filter(Boolean));
  check("current_package_in_sparse_checkout",sparse.split("\n").map(x=>x.trim()).includes(C.package),C.package,sparse.split("\n").map(x=>x.trim()).filter(Boolean));
  check("no_false_source_sibling_path",!workflow.includes(C.snake+"/physical_certificate_source")&&!workflow.includes(C.snake+"/source_preparation"),true,!workflow.includes(C.snake+"/physical_certificate_source")&&!workflow.includes(C.snake+"/source_preparation"));
  eq("plan_parent_inventory",[P.parent_source_prefix,P.parent_source_files,P.parent_source_inventory_sha256],[task.source_prefix,5,O["history/parent_source_inventory.json"].pin.sha256]);
  const ep=J("compile_source/harness/endpoint_plan.json");
  eq("current_endpoints",[ep.endpoint_count,ep.endpoints.map(r=>r.qualified_name)],[5,C.endpoints]);
  eq("exact_source_axiom_print_names",O[sourcePath].raw.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14)),task.endpoint_names);
  eq("fresh_query","import "+task.module+"\n"+C.endpoints.map(x=>"#print axioms "+x+"\n").join(""),P.fresh_imported_audit_query);
  const contract=J("compile_source/first_compile_contract.json"),budget=J("metadata/first_attempt_budget.json");
  eq("new_compile_contract_resource",[contract.compiler_timeout_seconds,contract.official_timeout_by_stage],[120,{official_kernel_replay:120,imported_axiom_audit:60}]);
  eq("plan_resource",[P.first_timeout_seconds,P.official_timeout_by_stage,P.address_space_limit_bytes,P.lean_threads,P.stack_kib,P.warning_as_error],[120,{official_kernel_replay:120,imported_axiom_audit:60},8589934592,1,262144,true]);
  eq("outer_supervision",[P.compile_child_outer_timeout_seconds,P.official_child_outer_timeout_seconds],[240,300]);
  eq("scheduled_stage_sum",P.scheduled_proof_stage_budget_seconds,300);
  eq("budget_mirrors_current_limits",[budget.first_compile_timeout_seconds,budget.same_object_kernel_timeout_seconds,budget.fresh_imported_axiom_audit_timeout_seconds],[120,120,60]);
  eq("compiler_helper_command",P.compiler_command,["python3","-B",C.snake+"/first_compile/harness/compile_new_module.py",task.module,"--group",task.short,"--seconds","120","--stack-kib","262144"]);
  text("compile_source/harness/compile_new_module.py",O["compile_source/harness/execution_inputs.json"].pin.sha256);
  text("compile_source/harness/compile_new_module.py",'ap.add_argument("--seconds",type=int,default=120)');
  text("install_new_source.py",O["compile_source/first_compile_contract.json"].pin.sha256);
  text("install_new_source.py",task.source.sha256);
  text("install_new_source.py",task.source_commit);
  text("install_new_source.py",C.source_API_aggregate_status);
  text("restore_inputs.py","CHECKOUT_INDEX_BYTES = "+O["checkout_payload_index.json"].pin.bytes);
  text("restore_inputs.py","index['total_payload_bytes'] == "+index.total_payload_bytes);
  for(const p of ["requirements.json","checkout_payload_index.json"])text("restore_inputs.py",O[p].pin.sha256);
  text("restore_inputs.py",index.git_tree);
  text("require_actual_dependencies.py","source_review['generic_donor']['source']['git_blob'] == plan['source_git_blob']");
  text("require_actual_dependencies.py","root_review['independent_review']['git_blob'] == source_review_identity['git_blob']");
  text("require_actual_dependencies.py","root_review['actual']['object'] is None");
  text("official/replay_owned_module.py","TIMEOUTS={'official_kernel_replay':120,'imported_axiom_audit':60}");
  text("official/replay_owned_module.py","timeout=TIMEOUTS[kind],preexec_fn=limits");
  text("official/replay_owned_module.py","'timeout_by_stage':dict(TIMEOUTS)");
  text("official/replay_owned_module.py","'timeout_seconds':TIMEOUTS[kind]");
  text("official/run_same_object.py","'timeout_seconds': step['timeout_seconds']");
  text("official/run_same_object.py","step['timeout_seconds'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}[kind]");
  text("official/run_same_object.py","fresh_endpoint_audits=5");
  text("official/run_same_object.py","'fresh_endpoint_audits': 5");
  text("official/run_same_object.py","cr['timeout_seconds'] == 120");
  text("official/run_same_object.py",O["official/replay_owned_module.py"].pin.sha256);
  text("run_first_compile.py",O["plan.json"].pin.sha256);
  text("run_first_compile.py","child(plan['compiler_command'], STATE / 'compile_helper.log', 240");
  text("run_first_compile.py","child(command, STATE / 'official_wrapper.log', 300");
  text("run_first_compile.py","'--group', GROUP, '--seconds', '120'");
  text("run_first_compile.py","plan['source_bytes'] == 7372");
  text("run_first_compile.py","official['fresh_endpoint_audits'] == 5");
  text("run_first_compile.py","plan['official_timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}");
  for(const p of Object.keys(S.derivations)){
    check("no_stale_current_target_spelling/"+p,!O[p].raw.includes("DepthThreeAliasSeparation0001")&&!O[p].raw.includes("depth_three_alias_separation_0001"),true,!O[p].raw.includes("DepthThreeAliasSeparation0001")&&!O[p].raw.includes("depth_three_alias_separation_0001"));
    check("no_shared_timeout_field/"+p,!O[p].raw.includes("timeout_per_step"),true,!O[p].raw.includes("timeout_per_step"));
    eq("derived_current_pin/"+p,O[p].pin,S.derivations[p].current);
  }
  for(const[field,path]of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",source_review_sha256:"compile_source/independent_source_API_review.json"}))eq("compile_contract_current_pin/"+field,contract[field],O[path].pin.sha256);
  const dispatch=J("activation_dispatch_contract.json");
  eq("named_dispatch_count",dispatch.bindings.length,27);
  for(const row of dispatch.bindings){
    if(row.path==="source_manifest.json")continue;
    eq("dispatch_current_pin/"+row.field,row.identity,O[row.path].pin);
    if(!["plan_sha256","coordinator_sha256"].includes(row.field))eq("plan_current_pin/"+row.field,P[row.field],O[row.path].pin.sha256);
  }
  const dec=J("owned_decoder/binding_contract.json"),proj=J("owned_decoder/role_projection.json"),out=J("stdout_export_contract.json"),intake=J("original_intake_contract.json");
  eq("decoder_role_count",[dec.role_count,proj.role_count,out.role_count,intake.role_count],[37,37,37,37]);
  eq("decoder_source_descriptor",dec.decoder,{path:"owned_decoder/decode_owned_original.js",...O["owned_decoder/decode_owned_original.js"].pin});
  eq("decoder_producer_descriptor",dec.producer,{path:"print_retained_diagnostics.py",...O["print_retained_diagnostics.py"].pin});
  eq("projection_current_producer",proj.producer,dec.producer);eq("projection_current_decoder",proj.decoder,dec.decoder);
  eq("decoder_current_role_projection",dec.current_role_projection,{path:"owned_decoder/role_projection.json",...O["owned_decoder/role_projection.json"].pin});
  eq("intake_current_role_projection",intake.fixed_role_projection,dec.current_role_projection);
  eq("decoder_current_guard",dec.current_dependency_guard_sha256,O["require_actual_dependencies.py"].pin.sha256);
  eq("decoder_scope_endpoints",dec.scope.endpoints,C.endpoints);
  eq("export_scope_endpoints",[out.endpoint_count,out.source_stages.endpoint_count,out.endpoints],[5,5,C.endpoints]);
  eq("caps",[dec.maximum_file_bytes,dec.maximum_total_bytes,dec.chunk_bytes,dec.maximum_original_utf8_bytes],[4194304,16777216,3072,67108864]);
  for(const[k,v]of Object.entries(dec).filter(([k])=>k.startsWith("actual_")))eq("decoder_future_null/"+k,v,null);
  check("plan_future_actual_null",Object.entries(P).filter(([k])=>k.startsWith("actual_")).every(([,v])=>v===null),true,Object.entries(P).filter(([k])=>k.startsWith("actual_")).every(([,v])=>v===null));
  eq("source_only_control",[P.source_only,P.execution_authorized,P.target_compiled,P.full_kernel_acceptance],[true,false,false,false]);
  eq("closed_preparation_calls",[P.compiler_calls,P.checker_calls,P.decoder_calls,P.original_requests,P.workflow_activations,P.ref_mutations],[0,0,0,0,0,0]);
  eq("construction_derivation_records",S.construction_checks.map(x=>x.status),Array(10).fill("PASS"));
  return{schema:"p196.persistent_register.new_current_binding_comparisons.v1",scope:"New current source/data/guard relationships only; no donor validator or proof execution",records,
    passed:records.filter(x=>x.status==="PASS").length,failed:records.filter(x=>x.status==="FAIL").length,
    subject_calls:0,source_process_calls:0,original_calls:0,decoder_calls:0,physical_calls:0,old_validator_calls:0};
}