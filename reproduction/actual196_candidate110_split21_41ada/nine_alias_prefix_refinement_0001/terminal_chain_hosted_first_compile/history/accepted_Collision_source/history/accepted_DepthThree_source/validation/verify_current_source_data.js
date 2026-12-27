function verifyDepthThreeCurrentDataAndGates(s,D,task,root,canonical,H) {
 const O=s.files,P=s.plan,C=s.config,R=O["requirements.json"].value,records=[];
 const val=path=>O[path].value??JSON.parse(O[path].raw);
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(id,a,b)=>{records.push({id,status:stable(a)===stable(b)?"PASS":"FAIL",actual:a,expected:b});};
 const has=(path,text,id)=>eq("source/"+(id||path+"/"+text),O[path].raw.includes(text),true);
 const pinEq=(id,a,b)=>{for(const k of ["bytes","sha256","git_blob"])eq(id+"/"+k,a[k],b[k]);};
 pinEq("target_source",O["compile_source/"+C.short+".lean.txt"].pin,task.source);
 eq("source_unchanged_exact",O["compile_source/"+C.short+".lean.txt"].raw,O["prepared_source/"+C.short+".lean"].raw);
 const api=JSON.parse(O["compile_source/independent_source_API_review.json"].raw),RA=JSON.parse(O["reference/current_Root_source_API_review.json"].raw);
 const contracts=val("acceptance_contracts.json"),binding=val("dependency_binding.json"),inventory=val("compile_source/harness/import_inventory.json"),sourceInv=val("reference/accepted_source_inventory.json"),inputs=val("compile_source/harness/execution_inputs.json"),endpoints=val("compile_source/harness/endpoint_plan.json"),shape=val("expected_official_protection_shape.json"),index=val("checkout_payload_index.json");
 for(const [k,v]of Object.entries(contracts.source_api.required_fields))eq("current_API/"+k,api[k],v);
 for(const [k,v]of Object.entries(contracts.Root_source_api.required_fields))eq("current_Root_API/"+k,RA[k],v);
 eq("Root_nested_peer_commit",RA.independent_review.commit,P.source_api_review_commit);
 eq("Root_nested_peer_sha",RA.independent_review.record.sha,P.source_api_review_sha256);
 eq("Root_nested_peer_blob",RA.independent_review.record.blob,O["compile_source/independent_source_API_review.json"].pin.git_blob);
 eq("Root_nested_peer_bytes",RA.independent_review.record.bytes,O["compile_source/independent_source_API_review.json"].pin.bytes);
 eq("Root_uncompiled",RA.source_status,"UNCOMPILED");eq("Root_object_pending",RA.actual_object,null);
 eq("API_status_shared",api.status,contracts.source_api.required_status);
 eq("API_descriptor",contracts.source_api.actual_review,binding.source_api_review);
 eq("Root_descriptor",contracts.Root_source_api.actual_review,binding.Root_source_api_review);
 const planValues={module:C.module,endpoint_count:3,endpoints:C.endpoints,source_sha256:task.source.sha256,source_git_blob:task.source.git_blob,source_bytes:2317,accepted_dependencies:13,required_dependencies:13,target_closure:14,physical_import_paths:26,protected_paths:35,distinct_payloads:35,prospective_compile_protection_entries:36,prospective_official_protection_entries:58,checkout_payload_count:20,checkout_payload_bytes:1240093,checkout_maximum_payload_bytes:800836,first_timeout_seconds:60,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,old_import_compiles:0,old_proof_replays:0,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:3,target_axiom_print_commands:3,new_target_axiom_print_commands_added:0,target_source_modified_for_audit:false,parent_source_files:5};
 for(const [k,v]of Object.entries(planValues))eq("plan/"+k,P[k],v);
 eq("plan_source_commit",P.compile_preparation_commit,task.source_commit);eq("plan_current_SourceAPI",P.source_api_review_commit,task.independent_API_commit);eq("plan_current_RootAPI",P.Root_source_API_commit,task.root_API_commit);
 for(const row of P.compile_source_files)pinEq("compile_file/"+row.path,O["compile_source/"+row.path].pin,row);
 eq("compile_source_files_count",P.compile_source_files.length,7);
 eq("current_direct_imports",inventory.direct_p196_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
 eq("source_inventory_direct_imports",sourceInv.direct_p196_imports,inventory.direct_p196_imports);
 eq("accepted_module_count",inventory.modules.length,13);
 const donorInventory=JSON.parse(D["donor_inputs/compile_source/harness/import_inventory.json"].raw);
 const donorReq=JSON.parse(D["donor_inputs/requirements.json"].raw);
 const donorBy=Object.fromEntries(donorInventory.modules.map(x=>[x.module,x]));
 const currentBy=Object.fromEntries(inventory.modules.map(x=>[x.module,x]));
 eq("unique13modules",Object.keys(currentBy).length,13);
 const reqBy=Object.fromEntries(R.destinations.map(x=>[x.path,x]));
 for(const row of inventory.modules){
  eq("unchanged_accepted_pair/"+row.module,row,donorBy[row.module]);
  eq("current_source_inventory_pair/"+row.module,sourceInv.modules.find(x=>x.module===row.module),row);
  for(const kind of ["source","object"]){
   const path="/workspace/scratch/41adaf5a294f/"+row[kind],got=reqBy[path];
   eq("restore_pair/"+row.module+"/"+kind,got&&{bytes:got.bytes,sha256:got.sha256},{bytes:row[kind+"_bytes"],sha256:row[kind+"_sha256"]});
   if(got)eq("unchanged_locator/"+row.module+"/"+kind,R.contents[got.content_key],donorReq.contents[got.content_key]);
  }
 }
 eq("requirements_counts",[R.destinations.length,Object.keys(R.contents).length,R.required_paths,R.distinct_payloads],[35,35,35,35]);
 eq("unique35destinations",Object.keys(reqBy).length,35);
 eq("required_bytes",R.destinations.reduce((n,x)=>n+x.bytes,0),R.required_bytes);
 eq("unique_bytes",Object.values(R.contents).reduce((n,x)=>n+x.bytes,0),R.unique_bytes);
 for(const row of R.destinations){const c=R.contents[row.content_key];eq("destination_content/"+row.path,c&&{sha256:c.sha256,bytes:c.bytes},{sha256:row.sha256,bytes:row.bytes});}
 eq("requirements_artifacts_unchanged",R.artifacts,donorReq.artifacts);
 eq("runtime_controls_unchanged",R.runtime,donorReq.runtime);
 const expectedInputs=R.destinations.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}));
 eq("compile_original_protection_map",inputs.protected_files,expectedInputs);
 eq("official_original_fixed_files",shape.original_fixed_files,expectedInputs);
 eq("official_original_fixed_paths",shape.original_fixed_paths,expectedInputs);
 eq("official_new_paths_count",shape.newly_bound_paths.length,23);
 eq("official_total_count",shape.original_fixed_files.length+shape.newly_bound_paths.length,58);
 eq("official_unique_keys",new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(x=>x.path)).size,58);
 eq("official_counts",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[35,23,58]);
 eq("compile_protection_count",inputs.protected_files.length+1,36);
 const direct=Object.values(R.contents).filter(c=>c.kind==="git_blob");
 eq("checkout_count",index.entries.length,20);eq("direct_payload_count",direct.length,20);
 eq("checkout_sum",index.entries.reduce((n,x)=>n+x.bytes,0),1240093);
 eq("checkout_max",Math.max(...index.entries.map(x=>x.bytes)),800836);
 eq("checkout_origin",index.origin_requirements.sha256,O["requirements.json"].pin.sha256);
 eq("checkout_tree_plan",index.git_tree,P.checkout_payload_tree);
 for(const row of index.entries){
  const c=R.contents[row.sha256];
  eq("checkout_locator/"+row.sha256,c&&{bytes:c.bytes,sha256:c.sha256,git_blob:c.blob},{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
  pinEq("checkout_alias/"+row.sha256,O["checkout_payloads/"+row.sha256].pin,row);
 }
 const parent=val("history/parent_source_inventory.json");
 eq("parent_source_count",parent.files.length,5);eq("parent_commit",parent.commit,task.source_commit);
 eq("canonical_source_count",canonical.length,5);
 for(const row of parent.files){const c=canonical.find(x=>x.name===row.path);eq("canonical_source_path/"+row.path,c&&{git_blob:c.sha,bytes:c.size},{git_blob:row.git_blob,bytes:row.bytes});pinEq("prepared_source_alias/"+row.path,O["prepared_source/"+row.path].pin,row);}
 eq("endpoint_count",endpoints.endpoint_count,3);eq("ordered_endpoint_names",endpoints.endpoints.map(x=>x.qualified_name),C.endpoints);
 eq("fresh_query",P.fresh_imported_audit_query,"import "+C.module+"\n"+C.endpoints.map(e=>"#print axioms "+e+"\n").join(""));
 eq("source_prints_preserved",O["compile_source/"+C.short+".lean.txt"].raw.split("\n").filter(x=>x.trim().startsWith("#print axioms ")).length,3);
 const dispatch=val("activation_dispatch_contract.json");eq("dispatch_fields",dispatch.bindings.length,27);
 for(const row of dispatch.bindings){
  if(row.path==="source_manifest.json"){eq("manifest_selfhash_null",row.identity,null);eq("manifest_runtime_binding",row.binding,"RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED");}
  else {pinEq("dispatch/"+row.field,row.identity,O[row.path].pin);if(row.field in P)eq("plan_dispatch/"+row.field,P[row.field],row.identity.sha256);}
 }
 for(const name of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){pinEq("both_helper_aliases/"+name,O[name].pin,O["helpers/"+name].pin);}
 const co="run_first_compile.py",wr="official/run_same_object.py",rest="restore_inputs.py",guard="require_actual_dependencies.py";
 for(const [path,text,id] of [
  [co,"PLAN_SHA = '"+O["plan.json"].pin.sha256+"'","coordinator_plan"],
  [co,"plan['source_bytes'] == 2317","coordinator_source_size"],
  [co,"plan['source_sha256'], 2317","coordinator_snapshot_size"],
  [co,"official['source_bytes'] == 2317","coordinator_receipt_size"],
  [co,"review['endpoint_count'] == 3","coordinator_peer_endpoint_count"],
  [co,"plan['endpoint_count'] == 3","coordinator_plan_endpoint_count"],
  [co,"official['fresh_endpoint_audits'] == 3","coordinator_receipt_audits"],
  [co,"'fresh_endpoint_audits': 3","coordinator_report_audits"],
  [co,JSON.stringify(C.endpoints),"coordinator_endpoint_order"],
  [co,"len(parent_inventory['files']) == 5","coordinator_parent_count"],
  [co,"cr['timeout_seconds'] == 60","compile_seconds"],
  [wr,"SOURCE_BYTES = 2317","wrapper_source_size"],
  [wr,P.required_review_status,"wrapper_consumed_status"],
  [wr,"fresh_endpoint_audits=3","wrapper_invocation_audits"],
  [wr,"'fresh_endpoint_audits': 3","wrapper_report_audits"],
  [wr,"endpoint['endpoint_count'] == 3","wrapper_endpoint_count"],
  [wr,"review['endpoint_count'] == 3","wrapper_peer_endpoint_count"],
  [wr,"len(before) == int('58')","wrapper_protections"],
  [wr,"len(steps) == 2","separate_kernel_and_audit_stages"],
  [wr,"rec['timeout_per_step'] == 60","official_seconds"],
  [rest,"len(index['entries']) == 20","checkout_actual_count"],
  [rest,"index['total_payload_bytes'] == 1240093","checkout_actual_sum"],
  [rest,"index['maximum_payload_bytes'] == 800836","checkout_actual_max"],
  [rest,"CHECKOUT_INDEX_BYTES = "+O["checkout_payload_index.json"].pin.bytes,"checkout_index_bytes"],
  [rest,"CHECKOUT_TREE = '"+index.git_tree+"'","checkout_exact_tree"],
  [guard,"root_review['independent_review']['record']['sha']","actual_Root_peer_sha_schema"],
  [guard,"root_review['independent_review']['record']['blob']","actual_Root_peer_blob_schema"],
  [guard,"root_review['independent_review']['record']['bytes']","actual_Root_peer_size_schema"],
  [guard,"root_review['source_status'] == 'UNCOMPILED'","actual_Root_uncompiled_schema"],
  [guard,"PASS_DEPTH_THREE_ALIAS_SEPARATION_0001_PHYSICAL_SOURCE_API","current_API_status"],
  [guard,"source_inventory['source_bytes'] == 2317","guard_exact_source_size"],
  ["install_new_source.py",O["compile_source/first_compile_contract.json"].pin.sha256,"installer_contract"],
  ["compile_source/harness/compile_new_module.py",O["compile_source/harness/execution_inputs.json"].pin.sha256,"harness_input"],
  [rest,O["requirements.json"].pin.sha256,"restorer_requirements"]
 ])has(path,text,id);
 for(const path of [co,wr,rest,guard,"install_new_source.py"])eq("no_old_target_literal/"+path,/2749|accepted_input_requires_separation|actual196_quotient_split_required/.test(O[path].raw),false);
 has(co,"'[0-9a-f]{40}'","Git_commit_width_40");has(rest,"'[0-9a-f]{40}'","Git_blob_width_40");
 const rp=val("owned_decoder/role_projection.json"),dc=val("owned_decoder/binding_contract.json"),sc=val("stdout_export_contract.json"),ic=val("original_intake_contract.json");
 eq("role_counts",[rp.roles.length,dc.roles.length,sc.roles.length,rp.role_count,dc.role_count,sc.role_count,ic.role_count],[37,37,37,37,37,37,37]);
 for(const row of rp.roles){has("print_retained_diagnostics.py",row.python_expression,"producer_role/"+row.role);has("owned_decoder/decode_owned_original.js",row.javascript_expression,"decoder_role/"+row.role);}
 pinEq("current_projection_producer",rp.producer,O["print_retained_diagnostics.py"].pin);
 pinEq("current_projection_decoder",rp.decoder,O["owned_decoder/decode_owned_original.js"].pin);
 eq("protocols",[rp.protocol,dc.protocol,sc.protocol,ic.protocol],[P.stdout_diagnostic.schema,P.stdout_diagnostic.schema,P.stdout_diagnostic.schema,P.stdout_diagnostic.schema]);
 for(const [path,c]of [["decoder",dc],["stdout",sc],["intake",ic]])for(const [k,v]of Object.entries({maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_original_utf8_bytes:67108864}))eq("limits/"+path+"/"+k,c[k],v);
 for(const row of s.decoder_span_checks)eq("current_unchanged_span/"+row.name,row.status,"PASS");
 eq("whole_UTF8_gate_bytes",s.decoder_span_checks.find(x=>x.name==="whole_UTF8_gate").current.bytes,566);
 for(const key of ["actual_source_commit","actual_run_id","actual_job_id","actual_object","actual_compile_receipt","actual_kernel_receipt","actual_axiom_receipt"])eq("unbound_plan/"+key,P[key],null);
 for(const key of ["actual_source_commit","actual_run_id","actual_job_id","actual_provider_workspace","actual_log_sha256","actual_log_bytes"])eq("unbound_decoder/"+key,dc[key],null);
 eq("source_only_boundary_source",val("source_only_boundary.json").source.source,task.source);
 eq("source_only_boundary_counts",[val("source_only_boundary.json").current_accepted_dependencies,val("source_only_boundary.json").complete_target_closure,val("source_only_boundary.json").restoration_paths,val("source_only_boundary.json").payload_locators,val("source_only_boundary.json").prospective_compile_protections,val("source_only_boundary.json").prospective_official_protections,val("source_only_boundary.json").ordered_endpoint_count],[13,14,35,35,36,58,3]);
 return{schema:"p196.depth_three_alias.current_source_data_comparisons.v1",passed:records.filter(r=>r.status==="PASS").length,failed:records.filter(r=>r.status!=="PASS").length,records,source_program_calls:0,accepted_validators_replayed:0,physical_predicate_evaluations:0,original_calls:0,decoder_calls:0};
}
