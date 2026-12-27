function inspectUniformResidueParityCurrentPacket(s,donor,input,H){
 const f=s.files,o=s.objects,c=s.config,rows=[]; const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v; const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const add=(id,pass,expected,actual)=>rows.push({id,pass:!!pass,expected,actual});
 const identical=(id,a,b)=>add(id,eq(a,b),a,b);
 const text=(path,needle,label)=>add("source:"+path+":"+label,f[path].raw.includes(needle),needle,f[path].raw.includes(needle));
 const p=x=>f[x].pin,sha=x=>p(x).sha256,J=x=>JSON.parse(donor[x].raw);
 const root="/workspace/scratch/41adaf5a294f",req=o["requirements.json"],inventory=o["compile_source/harness/import_inventory.json"],sourceInventory=o["reference/accepted_source_inventory.json"],plan=o["plan.json"],peer=input.peer,Root=input.Root;
 identical("exact_current_source",c.source,H.pinText(f["compile_source/"+c.name+".lean.txt"].raw));
 identical("exact_current_peer",c.source_API,H.pinText(f["compile_source/independent_source_API_review.json"].raw));
 identical("exact_current_Root",c.Root_source_API,H.pinText(f["reference/current_Root_source_API_review.json"].raw));
 for(const [k,v]of Object.entries(c.source_API_selectors))identical("genuine_peer_selector:"+k,v,peer[k]);
 for(const [k,v]of Object.entries(c.Root_source_API_selectors))identical("genuine_Root_selector:"+k,v,Root[k]);
 identical("Root_names_current_peer_commit",c.source_API_commit,Root.independent_review.commit);
 identical("Root_names_current_peer_record",c.source_API,{bytes:Root.independent_review.record.bytes,sha256:Root.independent_review.record.sha256,git_blob:Root.independent_review.record.git_blob});
 add("two_distinct_current_records",sha("compile_source/independent_source_API_review.json")!==sha("reference/current_Root_source_API_review.json"),true,sha("compile_source/independent_source_API_review.json")!==sha("reference/current_Root_source_API_review.json"));
 identical("four_exact_source_parent",4,o["history/parent_source_inventory.json"].files.length);
 identical("source_parent_commit",c.source_commit,o["history/parent_source_inventory.json"].commit);
 identical("source_parent_prefix",c.source_prefix,o["history/parent_source_inventory.json"].prefix);
 identical("source_parent_readback","PASS",input.parent_readback.status);
 identical("unchanged_thirteen_module_rows",J("compile_source/harness/import_inventory.json").modules,inventory.modules);
 identical("source_inventory_same_rows",inventory.modules,sourceInventory.modules);
 identical("same_accepted_pair_rows",J("accepted_imports.json").protected_files,o["accepted_imports.json"].protected_files);
 identical("source_inventory_current_source",c.source.sha256,sourceInventory.source_sha256);
 identical("source_inventory_current_bytes",105357,sourceInventory.source_bytes);
 identical("source_inventory_schema",c.base_schema+"-import-inventory-v1",sourceInventory.schema);
 identical("current_import_receipt_inventory_pin",sha("reference/accepted_source_inventory.json"),o["accepted_imports.json"].source_inventory_sha256);
 identical("current_harness_inventory_pin",sha("reference/accepted_source_inventory.json"),inventory.source_inventory_sha256);
 identical("current_direct_Core_import",[c.direct_import],inventory.direct_p196_imports);
 identical("closure_counts",[13,14,0],[inventory.accepted_dependency_modules,inventory.prospective_total_module_closure,inventory.pending_full_dependency_modules]);
 const expectedPairs=inventory.modules.flatMap(r=>["source","object"].map(role=>({path:root+"/"+r[role],sha256:r[role+"_sha256"],bytes:r[role+"_bytes"]})));
 identical("all26_pair_paths",expectedPairs,o["accepted_imports.json"].protected_files);
 for(const r of expectedPairs){
  const d=req.destinations.find(x=>x.path===r.path);
  identical("restored_unchanged_pair:"+r.path,r,d?{path:d.path,sha256:d.sha256,bytes:d.bytes}:null);
 }
 identical("restoration_counts",[35,35,35,35],[req.required_paths,req.destinations.length,new Set(req.destinations.map(r=>r.path)).size,Object.keys(req.contents).length]);
 for(const d of req.destinations){
  const body=req.contents[d.content_key];
  identical("content_key:"+d.path,d.sha256,d.content_key);
  identical("destination_body:"+d.path,{sha256:d.sha256,bytes:d.bytes},body?{sha256:body.sha256,bytes:body.bytes}:null);
  if(body?.package_path)identical("package_payload:"+d.path,{bytes:body.bytes,sha256:body.sha256,git_blob:body.blob},p(body.package_path));
 }
 identical("restoration_required_bytes",req.destinations.reduce((n,r)=>n+r.bytes,0),req.required_bytes);
 identical("restoration_unique_bytes",Object.values(req.contents).reduce((n,r)=>n+r.bytes,0),req.unique_bytes);
 add("no_old_runtime_destinations",req.destinations.every(r=>!r.path.startsWith(root+"/"+c.donor.runtime+"/")),true,req.destinations.every(r=>!r.path.startsWith(root+"/"+c.donor.runtime+"/")));
 const exactInputs=req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes}));
 identical("all35_current_compile_inputs",exactInputs,o["compile_source/harness/execution_inputs.json"].protected_files);
 identical("execution_requirements_pin",sha("requirements.json"),o["compile_source/harness/execution_inputs.json"].requirements_sha256);
 identical("execution_inventory_pin",sha("compile_source/harness/import_inventory.json"),o["compile_source/harness/execution_inputs.json"].import_inventory_sha256);
 const shape=o["expected_official_protection_shape.json"];
 identical("all35_official_original_inputs",exactInputs,shape.original_fixed_files);
 identical("official_counts",[35,23,58],[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count]);
 add("official_paths_distinct",new Set([...shape.original_fixed_paths,...shape.newly_bound_paths.map(r=>r.path)]).size===58,58,new Set([...shape.original_fixed_paths,...shape.newly_bound_paths.map(r=>r.path)]).size);
 add("official_paths_current_scope",shape.newly_bound_paths.every(r=>!r.path.includes(c.donor.runtime)&&!r.path.includes(c.donor.prefix)&&!r.path.includes(c.donor.staging)),true,shape.newly_bound_paths.every(r=>!r.path.includes(c.donor.runtime)&&!r.path.includes(c.donor.prefix)&&!r.path.includes(c.donor.staging)));
 const index=o["checkout_payload_index.json"],gitRows=Object.values(req.contents).filter(r=>r.kind==="git_blob").map(r=>({sha256:r.sha256,git_blob:r.blob,bytes:r.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 identical("checkout_exact_current_bodies",gitRows,index.entries);
 identical("checkout_counts",[20,20,1347852,800836],[index.entries.length,index.entry_count,index.total_payload_bytes,index.maximum_payload_bytes]);
 const treeBytes=[];for(const r of index.entries){treeBytes.push(...H.utf8Bytes("100644 "+r.sha256+"\0"));for(let i=0;i<40;i+=2)treeBytes.push(parseInt(r.git_blob.slice(i,i+2),16));identical("checkout_alias:"+r.sha256,r,p("checkout_payloads/"+r.sha256));}
 const tree=H.sha1Bytes(H.utf8Bytes("tree "+treeBytes.length+"\0").concat(treeBytes));
 identical("checkout_tree",tree,index.git_tree);
 identical("checkout_byte_sum",index.entries.reduce((n,r)=>n+r.bytes,0),index.total_payload_bytes);
 identical("transport_current_checkout",[20,1347852,800836,tree],[o["checkout_transport_contract.json"].checkout.unique_payloads,o["checkout_transport_contract.json"].checkout.total_payload_bytes,o["checkout_transport_contract.json"].checkout.maximum_payload_bytes,o["checkout_transport_contract.json"].checkout.git_tree]);
 for(const [k,path]of Object.entries(s.digest_paths))identical("plan_digest:"+k,sha(path),plan[k]);
 for(const r of plan.compile_source_files)identical("seven_compile_source_files:"+r.path,{path:r.path,...p("compile_source/"+r.path)},r);
 identical("compile_source_file_count",7,new Set(plan.compile_source_files.map(r=>r.path)).size);
 identical("plan_parent_inventory_pin",sha("history/parent_source_inventory.json"),plan.parent_source_inventory_sha256);
 identical("plan_parent_count",4,plan.parent_source_files);
 identical("plan_source_pins",[105357,c.source.sha256,c.source.git_blob],[plan.source_bytes,plan.source_sha256,plan.source_git_blob]);
 identical("one_exact_endpoint_order",c.endpoints,plan.endpoints);
 identical("fresh_query","import "+c.module+"\n"+c.endpoints.map(ep=>"#print axioms "+ep).join("\n")+"\n",plan.fresh_imported_audit_query);
 identical("plan_stage_limits",[120,120,60,8589934592,1,262144,true],[plan.first_timeout_seconds,plan.official_timeout_by_stage.official_kernel_replay,plan.official_timeout_by_stage.imported_axiom_audit,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib,plan.warning_as_error]);
 identical("old_and_current_target_attempts",[0,0,false],[plan.old_target_attempts,plan.current_source_attempts,plan.prior_target_execution_known]);
 for(const d of s.derivations){
  identical("derivative_before_identity:"+d.path,donor[d.path].pin,d.donor);
  identical("derivative_current_identity:"+d.path,p(d.path),d.result);
  add("construction_reversible_record:"+d.path,d.exact_forward_and_positional_inverse===true&&d.subject_executed===false,true,d.exact_forward_and_positional_inverse===true&&d.subject_executed===false);
  if(d.path!=="official/replay_owned_module.py"){
   add("no_old_source_byte_literal:"+d.path,!/\b13511\b/.test(f[d.path].raw),true,!/\b13511\b/.test(f[d.path].raw));
   add("no_old_runtime_binding:"+d.path,!f[d.path].raw.includes(c.donor.runtime)&&!f[d.path].raw.includes(c.donor.staging),true,!f[d.path].raw.includes(c.donor.runtime)&&!f[d.path].raw.includes(c.donor.staging));
  }
 }
 identical("unchanged_official_helper",donor["official/replay_owned_module.py"].raw,f["official/replay_owned_module.py"].raw);
 const snippets=[
 ["compile_source/harness/compile_new_module.py",sha("accepted_imports.json"),"current accepted receipt"],
 ["compile_source/harness/compile_new_module.py",sha("compile_source/harness/execution_inputs.json"),"current execution inputs"],
 ["compile_source/harness/compile_new_module.py",'len(rows)!=26 or len({row["path"] for row in rows})!=26',"exact26 physical paths"],
 ["restore_inputs.py","REQUIREMENTS_SHA = '"+sha("requirements.json")+"'", "current requirements"],
 ["restore_inputs.py","CHECKOUT_INDEX_SHA = '"+sha("checkout_payload_index.json")+"'", "current checkout index"],
 ["restore_inputs.py","CHECKOUT_INDEX_BYTES = "+p("checkout_payload_index.json").bytes,"current index bytes"],
 ["restore_inputs.py","CHECKOUT_TREE = '"+tree+"'", "current checkout tree"],
 ["restore_inputs.py","index['total_payload_bytes'] == 1347852","current checkout total"],
 ["require_actual_dependencies.py",c.source_API_schema,"actual peer schema"],
 ["require_actual_dependencies.py",c.Root_source_API_schema,"actual Root schema"],
 ["require_actual_dependencies.py",c.source_API_commit,"actual peer commit"],
 ["require_actual_dependencies.py",c.Root_source_API_commit,"actual Root commit"],
 ["require_actual_dependencies.py","source_review['subject_commit']","current peer subject selector"],
 ["require_actual_dependencies.py","source_review['proof_status'] == 'UNCOMPILED'","current proof status"],
 ["require_actual_dependencies.py","root_review['independent_review']['record']['git_blob']","current nested peer identity"],
 ["require_actual_dependencies.py","root_review['Root_literal_review']['commit'] == plan['compile_preparation_commit']","current unchanged source provenance"],
 ["require_actual_dependencies.py","source_review['source_code_changed'] is False","unchanged existing source"],
 ["require_actual_dependencies.py","source_inventory['source_bytes'] == 105357","current source inventory bytes"],
 ["install_new_source.py",sha("compile_source/first_compile_contract.json"),"current installation contract"],
 ["install_new_source.py",c.source_commit,"current source parent"],
 ["install_new_source.py",c.source_API_status,"current repair source API status"],
 ["official/run_same_object.py","SOURCE_BYTES = 105357","current source bytes"],
 ["official/run_same_object.py","SOURCE_SHA = '"+c.source.sha256+"'","current source hash"],
 ["official/run_same_object.py",c.operations_status,"current operations status"],
 ["official/run_same_object.py","fresh_endpoint_audits=1","one invocation endpoint"],
 ["run_first_compile.py","PLAN_SHA = '"+sha("plan.json")+"'","current plan"],
 ["run_first_compile.py","len(parent_inventory['files']) == 4","current parent count"],
 ["run_first_compile.py","parent_inventory['commit'] == plan['compile_preparation_commit']","parent commit consumer"],
 ["run_first_compile.py","plan['source_bytes'] == 105357","current source bytes"],
 ["run_first_compile.py",c.source_API.sha256,"current source API pin"],
 ["workflow.yml.draft",c.source_prefix,"current source directory"],
 ["workflow.yml.draft",c.branch,"distinct branch"],
 ["workflow.yml.draft",c.package,"distinct package"],
 ["owned_decoder/decode_owned_original.js","function "+c.decoder_function+"(log)","current decoder name"],
 ["owned_decoder/decode_owned_original.js",c.protocol,"current decoder protocol"],
 ["print_retained_diagnostics.py",c.protocol,"current producer protocol"]
 ];
 for(const[path,needle,label]of snippets)text(path,needle,label);
 const projected=o["owned_decoder/role_projection.json"];
 identical("ordered_role_count",37,projected.roles.length);
 identical("same_ordered_roles",J("owned_decoder/role_projection.json").roles.map(r=>r.role),projected.roles.map(r=>r.role));
 for(const r of projected.roles){
  identical("role_index:"+r.role,projected.roles.indexOf(r),r.index);
  add("role_current_path:"+r.role,!r.canonical_expected_path.includes(c.donor.runtime)&&!r.canonical_expected_path.includes(c.donor.prefix)&&!r.canonical_expected_path.includes(c.donor.staging),true,!r.canonical_expected_path.includes(c.donor.runtime)&&!r.canonical_expected_path.includes(c.donor.prefix)&&!r.canonical_expected_path.includes(c.donor.staging));
 }
 const beforeDecoder=donor["owned_decoder/decode_owned_original.js"].raw,afterDecoder=f["owned_decoder/decode_owned_original.js"].raw;
 identical("unchanged_leading_hash_helper",beforeDecoder.slice(0,beforeDecoder.indexOf("function "+J("metadata/current_construction_config.json").decoder_function+"(")),afterDecoder.slice(0,afterDecoder.indexOf("function "+c.decoder_function+"(")));
 const bc=o["owned_decoder/binding_contract.json"],intake=o["original_intake_contract.json"];
 for(const[key,path]of [["decoder","owned_decoder/decode_owned_original.js"],["producer","print_retained_diagnostics.py"]])identical("decoder_contract_current_"+key,{path,...p(path)},bc[key]);
 identical("decoder_scope_source",c.source,bc.scope.source);
 identical("decoder_scope_closure",[13,14,1],[bc.scope.accepted_dependencies,bc.scope.prospective_target_closure,bc.scope.endpoint_count]);
 identical("original_boundaries",[1,1,0,37,8192],[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget,intake.role_count,intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each]);
 identical("dispatch_count",27,o["metadata/named_dispatch_fields.json"].bindings.length);
 for(const r of o["metadata/named_dispatch_fields.json"].bindings)identical("dispatch_current_identity:"+r.field,r.path==="source_manifest.json"?null:p(r.path),r.identity);
 identical("review_field_counts",[120,49],[Object.keys(s.required_operations_fields).length,Object.keys(s.required_decoder_fields).length]);
 identical("dispatch_required_field_counts",[120,49],[o["activation_dispatch_contract.json"].required_review_fields_count,o["activation_dispatch_contract.json"].required_decoder_review_fields_count]);
 for(const [k,path]of Object.entries(s.digest_paths))if(k in s.required_operations_fields)identical("required_operation_digest:"+k,sha(path),s.required_operations_fields[k]);
 identical("required_source_peer",c.source_API.sha256,s.required_operations_fields.source_api_review_sha256);
 identical("required_source_Root",c.Root_source_API.sha256,s.required_operations_fields.source_Root_API_adoption_sha256);
 identical("required_current_schemas",[c.source_API_schema,c.Root_source_API_schema],[s.required_operations_fields.current_independent_source_API_schema,s.required_operations_fields.current_Root_source_API_schema]);
 for(const [label,obj]of [["plan",plan],["required_operations",s.required_operations_fields],["boundary",o["source_only_boundary.json"]]])for(const k of ["actual_source_commit","actual_run_id","actual_job_id","actual_object","actual_compile_receipt","actual_kernel_receipt","actual_axiom_receipt"])identical(label+":"+k,null,obj[k]);
 for(const label of ["compiler_calls","kernel_calls","producer_calls","decoder_evaluation_calls","original_log_reads","archive_reads","old_import_compiles","old_proof_replays"])if(label in s.required_operations_fields)identical("no_current_call:"+label,0,s.required_operations_fields[label]);
 for(const[path,key]of [["compile_source/harness/endpoint_plan.json","endpoint_count"],["compile_source/first_compile_contract.json","endpoint_count"],["stdout_export_contract.json","endpoint_count"],["original_intake_contract.json","endpoint_count"],["plan.json","endpoint_count"],["scope_and_acceptance_contract.json","endpoint_count"]])identical("one_current_endpoint:"+path,1,o[path][key]);
 identical("contract_current_endpoint_array",c.endpoints,o["compile_source/first_compile_contract.json"].endpoints);
 identical("one_planned_and_printed_endpoint",[1,1,1],[plan.planned_fresh_endpoint_count,plan.target_axiom_print_commands,s.required_operations_fields.target_axiom_print_commands]);
 identical("source_unchanged_no_prior_attempt",[false,false,0,0],[o["source_only_boundary.json"].prior_target_execution_known,o["scope_and_acceptance_contract.json"].prior_target_failure_claimed,plan.old_target_attempts,plan.current_source_attempts]);
 identical("two_distinct_source_API_statuses",[c.source_API_status,c.Root_source_API_status],[peer.status,Root.status]);
 for(const d of s.derivations)if(d.path!=="official/replay_owned_module.py"){
  const hasOld=f[d.path].raw.includes(c.donor.name)||/acceptance_iff|fresh_prefix_unique|first_alias_separated|original196_invariant_lifts/.test(f[d.path].raw);
  add("no_donor_target_or_endpoint_literals:"+d.path,!hasOld,false,hasOld);
 }
 text("official/run_same_object.py",JSON.stringify(c.short_endpoints),"one short endpoint literal");
 text("run_first_compile.py",JSON.stringify(c.endpoints),"one qualified endpoint literal");
 text("require_actual_dependencies.py","root_review['target_closure'] == source_review['total_closure'] == 14","actual closure field names");
 text("require_actual_dependencies.py","len(source_review['ordered_audit_endpoints']) == 1","actual independent endpoint field");
 return{schema:"p196.uniform_residue_parity.current_source_data_checks.v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,rows,accepted_donor_checks_replayed:0,accepted_source_API_checks_replayed:0,source_program_calls:0,proof_calls:0,original_calls:0,decoder_calls:0,ref_calls:0};
}
return inspectUniformResidueParityCurrentPacket;